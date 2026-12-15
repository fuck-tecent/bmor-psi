import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSelbergCoprimeCore

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Global Multi-Prime `h₁`-Coprimality Removal and Parameter Monotonicity (`ScsSelbergCoprime`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter BigOperators
open Goldbach.Dyadic2k.HighModulus

set_option maxHeartbeats 6400000 in
/-- Multi-prime expansion of `scsKlUnitSumAvoid S` over ALL primes `S ⊆ h₁.primeFactors`. -/
theorem scsKlUnitSumAvoid_expand (S : Finset ℕ) :
    ∀ {Qmax u h₁ k l : ℕ} {ε : ℤ} {g : ℕ → ℂ},
      (∀ q ∈ S, Nat.Prime q ∧ q ∣ h₁) →
      1 ≤ u → 1 ≤ h₁ → 1 ≤ k → 1 ≤ l → |ε| = 1 →
      let R := ∏ q ∈ S, q
      scsKlUnitSumAvoid S Qmax u h₁ ε k l g =
        ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
          ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k),
            ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l ∧ r_k * r_l ∣ (h₁ / r₃)),
              ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
              ∑ d ∈ (Finset.Icc 1 k).filter (fun d =>
                  d.Coprime (u * r₃) ∧ (∀ q ∈ d.primeFactors, q ∈ S) ∧ d ∣ k / r_k ∧ d ∣ l / r_l),
                (d : ℂ) *
                scsKlUnitSum (Qmax / (d * r_k * r_l * r₃)) (u * r₃) (h₁ / (r_k * r_l * r₃)) ε
                  ((k / r_k) / d) ((l / r_l) / d) (fun c => g (d * r_k * r_l * r₃ * c)) := by
  induction S using Finset.induction with
  | empty =>
    intro Qmax u h₁ k l ε g _ _ _ hk1 _ _
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.filter_singleton, Nat.coprime_one_left_eq_true,
      one_dvd, and_self, ↓reduceIte, Finset.sum_singleton, Nat.div_one, mul_one, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, Nat.cast_one, one_mul, Finset.notMem_empty, imp_false]
    have hd1 : (Finset.Icc 1 k).filter (fun d => d.Coprime u ∧ (∀ q ∈ d.primeFactors, False) ∧ d ∣ k ∧ d ∣ l) = {1} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd1, _⟩, _, hno, _, _⟩
        by_contra hne
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        exact hno q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)
      · rintro rfl; exact ⟨⟨le_rfl, hk1⟩, Nat.coprime_one_left u, fun q hq => by simp at hq, one_dvd _, one_dvd _⟩
    rw [hd1, Finset.sum_singleton]
    simp [scsKlUnitSumAvoid_empty]
  | @insert p S hpS ih =>
    intro Qmax u h₁ k l ε g hS_all hu1 hh1 hk1 hl1 hε
    have hp : Nat.Prime p := (hS_all p (Finset.mem_insert_self p S)).1
    have hph₁ : p ∣ h₁ := (hS_all p (Finset.mem_insert_self p S)).2
    have hp_pos : 0 < p := hp.pos
    have hS_sub : ∀ q ∈ S, Nat.Prime q ∧ q ∣ h₁ := fun q hq => hS_all q (Finset.mem_insert_of_mem hq)
    set R := ∏ q ∈ S, q
    have hR_pos : 0 < R := Finset.prod_pos fun q hq => (hS_sub q hq).1.pos
    have hp_cop_R : p.Coprime R := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := (hS_sub q hq).1
      exact (Nat.coprime_primes hp hq').mpr (fun h => hpS (h ▸ hq))
    have hR'_eq : ∏ q ∈ insert p S, q = p * R := Finset.prod_insert hpS
    have hR_dvd_h₁ : R ∣ h₁ := by
      have hsq : ∀ (T : Finset ℕ), (∀ q ∈ T, Nat.Prime q ∧ q ∣ h₁) → (∏ q ∈ T, q) ∣ h₁ := fun T => by
        induction T using Finset.induction with
        | empty => intro _; simp
        | @insert a T haT ihT =>
          intro hT
          rw [Finset.prod_insert haT]
          have ha := hT a (Finset.mem_insert_self a T)
          have hcop : a.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes ha.1 (hT q (Finset.mem_insert_of_mem hq)).1).mpr (fun h => haT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd ha.2 (ihT fun q hq => hT q (Finset.mem_insert_of_mem hq))
      exact hsq S hS_sub
    by_cases hpu : p ∣ u
    · -- Easy case `p ∣ u`: LHS and RHS are BOTH unchanged!
      rw [scsKlUnitSumAvoid_insert_of_dvd hp hpu, ih hS_sub hu1 hh1 hk1 hl1 hε]
      dsimp only; rw [hR'_eq]
      have hdiv_no_p : ∀ M : ℕ, p.Coprime M →
          ((p * M).divisors.filter (fun r => r.Coprime u)) = M.divisors.filter (fun r => r.Coprime u) := fun M hM => by
        ext r; simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hr, hne⟩, hru⟩
          have hnp : ¬ p ∣ r := fun hpr => hp.not_dvd_one (by
            have := Nat.dvd_gcd hpr hpu; rwa [hru.gcd_eq_one] at this)
          exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left hr, (Nat.mul_ne_zero_iff.mp hne).2⟩, hru⟩
        · rintro ⟨⟨hr, hne⟩, hru⟩
          exact ⟨⟨dvd_mul_of_dvd_right hr p, Nat.mul_ne_zero hp_pos.ne' hne⟩, hru⟩
      rw [hdiv_no_p R hp_cop_R]
      refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
      have hr₃_dvd : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
      have hdiv_eq : p * R / r₃ = p * (R / r₃) := Nat.mul_div_assoc p hr₃_dvd
      have hcop_Rr : p.Coprime (R / r₃) := hp_cop_R.coprime_dvd_right (Nat.div_dvd_of_dvd hr₃_dvd)
      rw [hdiv_eq]
      have hfk : ((p * (R / r₃)).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k)) =
          ((R / r₃).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k)) := by
        have hsub := Finset.ext_iff.mp (hdiv_no_p (R / r₃) hcop_Rr)
        ext r_k; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(Finset.mem_filter.mp ((hsub r_k).mp (Finset.mem_filter.mpr ⟨h1, h2⟩))).1, h2, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨(Finset.mem_filter.mp ((hsub r_k).mpr (Finset.mem_filter.mpr ⟨h1, h2⟩))).1, h2, h3⟩⟩
      have hfl : ∀ r_k, ((p * (R / r₃)).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃)) =
          ((R / r₃).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃)) := fun r_k => by
        have hsub := Finset.ext_iff.mp (hdiv_no_p (R / r₃) hcop_Rr)
        ext r_l; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(Finset.mem_filter.mp ((hsub r_l).mp (Finset.mem_filter.mpr ⟨h1, h2⟩))).1, h2, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨(Finset.mem_filter.mp ((hsub r_l).mpr (Finset.mem_filter.mpr ⟨h1, h2⟩))).1, h2, h3⟩⟩
      rw [hfk]; refine Finset.sum_congr rfl fun r_k _ => ?_
      rw [hfl r_k]; refine Finset.sum_congr rfl fun r_l _ => ?_
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hI, hdc, hpf, hdk, hdl⟩ => ⟨hI, hdc, fun q hq => Or.inr (hpf q hq), hdk, hdl⟩,
        fun ⟨hI, hdc, hpf, hdk, hdl⟩ => ⟨hI, hdc, fun q hq => (hpf q hq).resolve_left fun hqp => ?_, hdk, hdl⟩⟩
      rw [hqp] at hq
      have h1 : p ∣ Nat.gcd d (u * r₃) := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) (dvd_mul_of_dvd_left hpu r₃)
      rw [hdc.gcd_eq_one] at h1; exact hp.not_dvd_one h1
    · -- Main case `¬ p ∣ u`: apply `scsKlUnitSumAvoid_p_closed`, then `ih` on each term, then combine!
      rw [scsKlUnitSumAvoid_p_closed hp hpS (fun q hq => (hS_sub q hq).1) k le_rfl hk1 hl1 hph₁ hpu hε]
      have hh1_p : 1 ≤ h₁ / p := Nat.div_pos (Nat.le_of_dvd hh1 hph₁) hp_pos
      have hS_div_p : ∀ q ∈ S, Nat.Prime q ∧ q ∣ h₁ / p := fun q hq =>
        ⟨(hS_sub q hq).1, by
          have hcop_qp : q.Coprime p := (Nat.coprime_primes (hS_sub q hq).1 hp).mpr (fun h => hpS (h ▸ hq))
          have hd1 : q ∣ p * (h₁ / p) := by rw [Nat.mul_div_cancel' hph₁]; exact (hS_sub q hq).2
          exact hcop_qp.dvd_of_dvd_mul_left hd1⟩
      have htermA := ih (Qmax := Qmax / p) (g := fun c => g (p * c)) hS_div_p (Nat.mul_pos hu1 hp_pos) hh1_p hk1 hl1 hε
      dsimp only at htermA ⊢
      rw [hR'_eq, htermA]
      -- Split RHS over `r₃ ∈ (p * R).divisors` into `p ∣ r₃` (matches Term A!) and `¬ p ∣ r₃` (matches Term B!)
      have hR3_split : ∀ F : ℕ → ℂ,
          (∑ r₃ ∈ (p * R).divisors.filter (fun r₃ => r₃.Coprime u), F r₃) =
          (∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u), F (p * r₃)) +
          (∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u), F r₃) := fun F => by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun r₃ => p ∣ r₃)]
        congr 1
        · refine Finset.sum_bij (fun r₃ _ => r₃ / p) (fun r₃ hr₃ => ?_) (fun a ha b hb h => ?_) (fun r₃ hr₃ => ?_) (fun r₃ hr₃ => ?_)
          · obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hr₃
            obtain ⟨hd, hu⟩ := Finset.mem_filter.mp h1
            have hrR : r₃ / p ∣ R := by
              have h1' : p * (r₃ / p) ∣ p * R := by rw [Nat.mul_div_cancel' hpr]; exact Nat.dvd_of_mem_divisors hd
              exact (mul_dvd_mul_iff_left hp_pos.ne').mp h1'
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrR, hR_pos.ne'⟩, hu.coprime_dvd_left (Nat.div_dvd_of_dvd hpr)⟩
          · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', h]
          · obtain ⟨hd, hu⟩ := Finset.mem_filter.mp hr₃
            refine ⟨p * r₃, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
              ⟨mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd), Nat.mul_ne_zero hp_pos.ne' hR_pos.ne'⟩,
              (hp.coprime_iff_not_dvd.mpr hpu).mul_left hu⟩, dvd_mul_right p r₃⟩, Nat.mul_div_cancel_left r₃ hp_pos⟩
          · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hr₃).2]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r₃; simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨⟨hd, _⟩, hu⟩, hnp⟩
            exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left hd, hR_pos.ne'⟩, hu⟩
          · rintro ⟨⟨hd, _⟩, hu⟩
            have hnp : ¬ p ∣ r₃ := fun h => hp.not_dvd_one (by
              have := Nat.dvd_gcd (dvd_refl p) (h.trans hd); rwa [hp_cop_R.gcd_eq_one] at this)
            exact ⟨⟨⟨dvd_mul_of_dvd_right hd p, Nat.mul_ne_zero hp_pos.ne' hR_pos.ne'⟩, hu⟩, hnp⟩
      rw [hR3_split]
      congr 1
      · -- Match Term A (`p ∣ r₃`)!
        have hfilt_eq : R.divisors.filter (fun r₃ => r₃.Coprime (u * p)) = R.divisors.filter (fun r₃ => r₃.Coprime u) := by
          ext r₃; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
          refine ⟨fun ⟨hd, hu, _⟩ => ⟨hd, hu⟩, fun ⟨hd, hu⟩ => ⟨hd, hu, (hp_cop_R.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)).symm⟩⟩
        rw [hfilt_eq]; refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
        have hr₃R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
        have hdivR : p * R / (p * r₃) = R / r₃ := Nat.mul_div_mul_left R r₃ hp_pos
        have hdivh : h₁ / p / r₃ = h₁ / (p * r₃) := Nat.div_div_eq_div_mul h₁ p r₃
        rw [hdivR, hdivh]
        have hfk : (R / r₃).divisors.filter (fun r_k => r_k.Coprime (u * p) ∧ r_k ∣ k) =
            (R / r₃).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k) := by
          ext r_k; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
          refine ⟨fun ⟨hd, ⟨hu, _⟩, hk⟩ => ⟨hd, hu, hk⟩, fun ⟨hd, hu, hk⟩ => ⟨hd, ⟨hu,
            (hp_cop_R.coprime_dvd_right ((Nat.dvd_of_mem_divisors hd).trans (Nat.div_dvd_of_dvd hr₃R))).symm⟩, hk⟩⟩
        rw [hfk]; refine Finset.sum_congr rfl fun r_k _ => ?_
        have hfl : (R / r₃).divisors.filter (fun r_l => r_l.Coprime (u * p) ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / (p * r₃)) =
            (R / r₃).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / (p * r₃)) := by
          ext r_l; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
          refine ⟨fun ⟨hd, ⟨hu, _⟩, hl, hh⟩ => ⟨hd, hu, hl, hh⟩, fun ⟨hd, hu, hl, hh⟩ => ⟨hd, ⟨hu,
            (hp_cop_R.coprime_dvd_right ((Nat.dvd_of_mem_divisors hd).trans (Nat.div_dvd_of_dvd hr₃R))).symm⟩, hl, hh⟩⟩
        rw [hfl]; refine Finset.sum_congr rfl fun r_l _ => ?_
        congr 1
        have hfd : (Finset.Icc 1 k).filter (fun d => d.Coprime (u * p * r₃) ∧ (∀ q ∈ d.primeFactors, q ∈ S) ∧ d ∣ k / r_k ∧ d ∣ l / r_l) =
            (Finset.Icc 1 k).filter (fun d => d.Coprime (u * (p * r₃)) ∧ (∀ q ∈ d.primeFactors, q ∈ insert p S) ∧ d ∣ k / r_k ∧ d ∣ l / r_l) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_insert, mul_assoc]
          refine ⟨fun ⟨hI, hdc, hpf, hdk, hdl⟩ => ⟨hI, hdc, fun q hq => Or.inr (hpf q hq), hdk, hdl⟩,
            fun ⟨hI, hdc, hpf, hdk, hdl⟩ => ⟨hI, hdc, fun q hq => (hpf q hq).resolve_left fun hqp => ?_, hdk, hdl⟩⟩
          rw [hqp] at hq
          have h1 : p ∣ Nat.gcd d (u * (p * r₃)) := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) ⟨u * r₃, by ring⟩
          rw [hdc.gcd_eq_one] at h1; exact hp.not_dvd_one h1
        rw [hfd]; refine Finset.sum_congr rfl fun d _ => ?_
        congr 1
        have hqeq : Qmax / p / (d * r_k * r_l * r₃) = Qmax / (d * r_k * r_l * (p * r₃)) := by
          rw [Nat.div_div_eq_div_mul]; congr 1; ring
        have hheq : h₁ / p / (r_k * r_l * r₃) = h₁ / (r_k * r_l * (p * r₃)) := by
          rw [Nat.div_div_eq_div_mul]; congr 1; ring
        have hueq : u * p * r₃ = u * (p * r₃) := by ring
        rw [hqeq, hheq, hueq]
        congr 1; funext c; congr 1; ring
      · -- Match Term B (`¬ p ∣ r₃`)!
        -- Apply `ih` inside every `(r_kp, r_lp, s)` term on LHS!
        have hB_ih : (∑ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
            ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
              ((ArithmeticFunction.moebius r_kp * ArithmeticFunction.moebius r_lp : ℤ) : ℂ) * ((r_kp * r_lp : ℕ) : ℂ) *
              ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp),
                ((p ^ s : ℕ) : ℂ) *
                scsKlUnitSumAvoid S (Qmax / (p ^ s * r_kp * r_lp)) u (h₁ / (r_kp * r_lp)) ε
                  ((k / r_kp) / p ^ s) ((l / r_lp) / p ^ s) (fun c => g (p ^ s * r_kp * r_lp * c))) =
          ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
            ∑ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
              ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                  ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                    ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                      (((r_kp * r_k0) * (r_lp * r_l0) : ℕ) : ℂ) *
                    ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp / r_k0 ∧ p ^ s ∣ l / r_lp / r_l0),
                      ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                          d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                        ((p ^ s * d0 : ℕ) : ℂ) *
                        scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                          (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                          ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                          (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)) := by
          -- Step 1: Apply `ih` inside each `(r_kp, r_lp, s)` term!
          have hstep1 : ∀ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
              ∀ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
              ∀ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp),
              scsKlUnitSumAvoid S (Qmax / (p ^ s * r_kp * r_lp)) u (h₁ / (r_kp * r_lp)) ε
                ((k / r_kp) / p ^ s) ((l / r_lp) / p ^ s) (fun c => g (p ^ s * r_kp * r_lp * c)) =
              ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp / p ^ s),
                  ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp / p ^ s ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                    ((ArithmeticFunction.moebius r_k0 * ArithmeticFunction.moebius r_l0 : ℤ) : ℂ) * ((r_k0 * r_l0 : ℕ) : ℂ) *
                    ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                        d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                      (d0 : ℂ) *
                      scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                        (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                        ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                        (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)) := fun r_kp hrkp r_lp hrlp s hs => by
            have hrkp_pos : 0 < r_kp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrkp).1
            have hrlp_pos : 0 < r_lp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrlp).1
            have hrkp_k : r_kp ∣ k := (Finset.mem_filter.mp hrkp).2
            have hrlp_l : r_lp ∣ l := (Finset.mem_filter.mp hrlp).2.1
            have hkl_h : r_kp * r_lp ∣ h₁ := (Finset.mem_filter.mp hrlp).2.2
            have hps_k : p ^ s ∣ k / r_kp := (Finset.mem_filter.mp hs).2.1
            have hps_l : p ^ s ∣ l / r_lp := (Finset.mem_filter.mp hs).2.2
            have hk_pos' : 1 ≤ k / r_kp / p ^ s := Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hk1 hrkp_k) hrkp_pos) hps_k) (pow_pos hp_pos s)
            have hl_pos' : 1 ≤ l / r_lp / p ^ s := Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hl1 hrlp_l) hrlp_pos) hps_l) (pow_pos hp_pos s)
            have hh_pos' : 1 ≤ h₁ / (r_kp * r_lp) := Nat.div_pos (Nat.le_of_dvd hh1 hkl_h) (Nat.mul_pos hrkp_pos hrlp_pos)
            have hS_div' : ∀ q ∈ S, Nat.Prime q ∧ q ∣ h₁ / (r_kp * r_lp) := fun q hq => by
              refine ⟨(hS_sub q hq).1, ?_⟩
              have hqp : q.Coprime p := (Nat.coprime_primes (hS_sub q hq).1 hp).mpr (fun h => hpS (h ▸ hq))
              have hcop : q.Coprime (r_kp * r_lp) :=
                (hqp.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrkp).1)).mul_right
                  (hqp.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrlp).1))
              have hd1 : q ∣ (r_kp * r_lp) * (h₁ / (r_kp * r_lp)) := by
                rw [Nat.mul_div_cancel' hkl_h]; exact (hS_sub q hq).2
              exact hcop.dvd_of_dvd_mul_left hd1
            rw [ih (Qmax := Qmax / (p ^ s * r_kp * r_lp)) (g := fun c => g (p ^ s * r_kp * r_lp * c)) hS_div' hu1 hh_pos' hk_pos' hl_pos' hε]
            refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r_k0 _ => Finset.sum_congr rfl fun r_l0 _ => ?_
            refine congrArg (fun S => (((ArithmeticFunction.moebius r_k0 * ArithmeticFunction.moebius r_l0 : ℤ) : ℂ) *
                ((r_k0 * r_l0 : ℕ) : ℂ)) * S)
              (Finset.sum_congr rfl fun d0 _ => congrArg (fun V => (d0 : ℂ) * V) ?_)
            have hQ1 : Qmax / (p ^ s * r_kp * r_lp) / (d0 * r_k0 * r_l0 * r₃) =
                Qmax / (p ^ s * d0 * (r_kp * r_k0) * (r_lp * r_l0) * r₃) := by
              rw [Nat.div_div_eq_div_mul]; congr 1; ring
            have hH1 : h₁ / (r_kp * r_lp) / (r_k0 * r_l0 * r₃) = h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃) := by
              rw [Nat.div_div_eq_div_mul]; congr 1; ring
            have hK1 : k / r_kp / p ^ s / r_k0 / d0 = k / (r_kp * r_k0) / (p ^ s * d0) := by
              rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
              congr 1; ring
            have hL1 : l / r_lp / p ^ s / r_l0 / d0 = l / (r_lp * r_l0) / (p ^ s * d0) := by
              rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
              congr 1; ring
            have hg1 : (fun c => g (p ^ s * r_kp * r_lp * (d0 * r_k0 * r_l0 * r₃ * c))) =
                fun c => g (p ^ s * d0 * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c) :=
              funext fun c => congrArg g (by ring)
            rw [hQ1, hH1, hK1, hL1, hg1]
          -- Note: for `r_k0 ∣ R / r₃` (so `p ∤ r_k0`), `r_k0 ∣ k / r_kp / p ^ s ↔ r_k0 ∣ k / r_kp` (and `p^s ∣ k/r_kp ↔ p^s ∣ k/r_kp/r_k0`)!
          have hdvd_cop : ∀ (a b c : ℕ), b.Coprime c → b ∣ a → (c ∣ a / b ↔ c ∣ a) := fun a b c hbc hba => by
            constructor
            · exact fun h => h.trans (Nat.div_dvd_of_dvd hba)
            · intro hca
              have h1 : c ∣ b * (a / b) := by rw [Nat.mul_div_cancel' hba]; exact hca
              exact hbc.symm.dvd_of_dvd_mul_left h1
          -- Rewrite LHS via `hstep1` and commute finite sums into the exact order of the target!
          trans (∑ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
              ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp),
                  ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                    ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                      ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                        ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                          (((r_kp * r_k0) * (r_lp * r_l0) : ℕ) : ℂ) *
                        ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                            d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                          ((p ^ s * d0 : ℕ) : ℂ) *
                          scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                            (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                            ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                            (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)))
          · refine Finset.sum_congr rfl fun r_kp hrkp => Finset.sum_congr rfl fun r_lp hrlp => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
            rw [hstep1 r_kp hrkp r_lp hrlp s hs, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
            have hr₃R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
            have hcop_ps_Rr : ∀ x ∈ (R / r₃).divisors, (p ^ s).Coprime x := fun x hx =>
              (hp_cop_R.coprime_dvd_right ((Nat.dvd_of_mem_divisors hx).trans (Nat.div_dvd_of_dvd hr₃R))).pow_left s
            have hfk' : (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp / p ^ s) =
                (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp) := by
              ext x; simp only [Finset.mem_filter]
              refine ⟨fun ⟨hx, hu, hd⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_ps_Rr x hx) (Finset.mem_filter.mp hs).2.1).mp hd⟩,
                fun ⟨hx, hu, hd⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_ps_Rr x hx) (Finset.mem_filter.mp hs).2.1).mpr hd⟩⟩
            rw [hfk', Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r_k0 hrk0 => ?_
            have hfl' : (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp / p ^ s ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)) =
                (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)) := by
              ext x; simp only [Finset.mem_filter]
              refine ⟨fun ⟨hx, hu, hd, hh⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_ps_Rr x hx) (Finset.mem_filter.mp hs).2.2).mp hd, hh⟩,
                fun ⟨hx, hu, hd, hh⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_ps_Rr x hx) (Finset.mem_filter.mp hs).2.2).mpr hd, hh⟩⟩
            rw [hfl', Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r_l0 hrl0 => ?_
            have hcop_rk : r_kp.Coprime r_k0 :=
              (hp_cop_R.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrkp).1)).coprime_dvd_right
                ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrk0).1).trans (Nat.div_dvd_of_dvd hr₃R))
            have hcop_rl : r_lp.Coprime r_l0 :=
              (hp_cop_R.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrlp).1)).coprime_dvd_right
                ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrl0).1).trans (Nat.div_dvd_of_dvd hr₃R))
            have hmu_k : ArithmeticFunction.moebius (r_kp * r_k0) =
                ArithmeticFunction.moebius r_kp * ArithmeticFunction.moebius r_k0 :=
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk
            have hmu_l : ArithmeticFunction.moebius (r_lp * r_l0) =
                ArithmeticFunction.moebius r_lp * ArithmeticFunction.moebius r_l0 :=
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rl
            rw [hmu_k, hmu_l]
            conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d0 _ => ?_
            push_cast; ring
          · -- Commute sums `r_kp, r_lp, s, r₃, r_k0, r_l0` → `r₃, r_kp, r_k0, r_lp, r_l0, s`!
            -- Notice the inner `s`-filter `p^s ∣ k/r_kp/r_k0 ↔ p^s ∣ k/r_kp` (since `(p^s).Coprime r_k0`)!
            have hs_equiv : ∀ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                ∀ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
                ∀ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                ∀ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                ∀ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp) =
                (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp / r_k0 ∧ p ^ s ∣ l / r_lp / r_l0) := fun r₃ hr₃ r_kp _ r_k0 hrk0 r_lp _ r_l0 hrl0 => by
              have hr₃R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
              have hck : ∀ s, r_k0.Coprime (p ^ s) := fun s =>
                (hp_cop_R.coprime_dvd_right ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrk0).1).trans (Nat.div_dvd_of_dvd hr₃R))).symm.pow_right s
              have hcl : ∀ s, r_l0.Coprime (p ^ s) := fun s =>
                (hp_cop_R.coprime_dvd_right ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrl0).1).trans (Nat.div_dvd_of_dvd hr₃R))).symm.pow_right s
              ext s; simp only [Finset.mem_filter]
              rw [hdvd_cop _ _ _ (hck s) (Finset.mem_filter.mp hrk0).2.2,
                hdvd_cop _ _ _ (hcl s) (Finset.mem_filter.mp hrl0).2.2.1]
            -- Commute `s` past `r₃, r_k0, r_l0`, and `r₃` past `r_kp, r_lp`, and `r_k0` past `r_lp`:
            -- (Wait: `r_k0` does not depend on `r_lp`, `r₃` does not depend on `r_kp, r_lp, s`!)
            calc _ = ∑ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
                  ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                    ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                      ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                        ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                          ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                            (((r_kp * r_k0) * (r_lp * r_l0) : ℕ) : ℂ) *
                          ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp),
                            ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                                d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                              ((p ^ s * d0 : ℕ) : ℂ) *
                              scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                                (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                                ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                                (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)) := by
                  refine Finset.sum_congr rfl fun r_kp _ => Finset.sum_congr rfl fun r_lp _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₃ _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_k0 _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_l0 _ => ?_
                  rw [← Finset.mul_sum]
              _ = ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                    ∑ r_kp ∈ p.divisors.filter (fun r => r ∣ k),
                      ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                        ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                          ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                            ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                              (((r_kp * r_k0) * (r_lp * r_l0) : ℕ) : ℂ) *
                            ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp / r_k0 ∧ p ^ s ∣ l / r_lp / r_l0),
                              ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                                  d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                                ((p ^ s * d0 : ℕ) : ℂ) *
                                scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                                  (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                                  ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                                  (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)) := by
                  have h1 : ∀ r_kp, (∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                      ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                        ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                          ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                            ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                              (((r_kp * r_k0) * (r_lp * r_l0) : ℕ) : ℂ) *
                            ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp),
                              ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                                  d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                                ((p ^ s * d0 : ℕ) : ℂ) *
                                scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                                  (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                                  ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                                  (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c))) =
                    ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
                      ∑ r_k0 ∈ (R / r₃).divisors.filter (fun r_k0 => r_k0.Coprime u ∧ r_k0 ∣ k / r_kp),
                        ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ r_kp * r ∣ h₁),
                          ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ r_k0 * r_l0 ∣ (h₁ / (r_kp * r_lp) / r₃)),
                            ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                              (((r_kp * r_k0) * (r_lp * r_l0) : ℕ) : ℂ) *
                            ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp ∧ p ^ s ∣ l / r_lp),
                              ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                                  d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                                ((p ^ s * d0 : ℕ) : ℂ) *
                                scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                                  (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                                  ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                                  (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)) := fun r_kp => by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₃ _ => ?_
                    rw [Finset.sum_comm]
                  simp_rw [h1]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r₃ hr₃ => Finset.sum_congr rfl fun r_kp hrkp =>
                    Finset.sum_congr rfl fun r_k0 hrk0 => Finset.sum_congr rfl fun r_lp hrlp =>
                    Finset.sum_congr rfl fun r_l0 hrl0 => ?_
                  rw [hs_equiv r₃ hr₃ r_kp hrkp r_k0 hrk0 r_lp hrlp r_l0 hrl0]
        rw [hB_ih]
        -- Finally biject `(r_kp, r_k0) ↔ r_k`, `(r_lp, r_l0) ↔ r_l`, `(s, d0) ↔ d` for each `r₃`!
        refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
        have hr₃R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
        have hdivR : p * R / r₃ = p * (R / r₃) := Nat.mul_div_assoc p hr₃R
        have hcop_Rr : p.Coprime (R / r₃) := hp_cop_R.coprime_dvd_right (Nat.div_dvd_of_dvd hr₃R)
        rw [hdivR]
        -- Product bijection on `(r_kp, r_k0) ↦ r_kp * r_k0`!
        rw [← Finset.sum_sigma (f := fun (x : Σ _ : ℕ, ℕ) =>
          ∑ r_lp ∈ p.divisors.filter (fun r => r ∣ l ∧ x.1 * r ∣ h₁),
            ∑ r_l0 ∈ (R / r₃).divisors.filter (fun r_l0 => r_l0.Coprime u ∧ r_l0 ∣ l / r_lp ∧ x.2 * r_l0 ∣ h₁ / (x.1 * r_lp) / r₃),
              ((ArithmeticFunction.moebius (x.1 * x.2) * ArithmeticFunction.moebius (r_lp * r_l0) : ℤ) : ℂ) *
                (((x.1 * x.2) * (r_lp * r_l0) : ℕ) : ℂ) *
              ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / x.1 / x.2 ∧ p ^ s ∣ l / r_lp / r_l0),
                ∑ d0 ∈ (Finset.Icc 1 (k / x.1 / p ^ s)).filter (fun d0 =>
                    d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / x.1 / p ^ s / x.2 ∧ d0 ∣ l / r_lp / p ^ s / r_l0),
                  ((p ^ s * d0 : ℕ) : ℂ) *
                  scsKlUnitSum (Qmax / ((p ^ s * d0) * (x.1 * x.2) * (r_lp * r_l0) * r₃)) (u * r₃)
                    (h₁ / ((x.1 * x.2) * (r_lp * r_l0) * r₃)) ε
                    ((k / (x.1 * x.2)) / (p ^ s * d0)) ((l / (r_lp * r_l0)) / (p ^ s * d0))
                    (fun c => g ((p ^ s * d0) * (x.1 * x.2) * (r_lp * r_l0) * r₃ * c)))]
        refine Finset.sum_bij (fun x _ => x.1 * x.2) (fun x hx => ?_) (fun a ha b hb h => ?_) (fun r_k hrk => ?_) (fun x hx => ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
          obtain ⟨h1d, h1k⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2d, h2u, h2k⟩ := Finset.mem_filter.mp h2
          have h1u : x.1.Coprime u := (hp.coprime_iff_not_dvd.mpr hpu).coprime_dvd_left (Nat.dvd_of_mem_divisors h1d)
          have hmul_k : x.1 * x.2 ∣ k := by
            have := mul_dvd_mul_left x.1 h2k; rwa [Nat.mul_div_cancel' h1k] at this
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1d) (Nat.dvd_of_mem_divisors h2d),
            Nat.mul_ne_zero hp_pos.ne' (Nat.div_pos (Nat.le_of_dvd hR_pos hr₃R) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr₃).1)).ne'⟩,
            h1u.mul_left h2u, hmul_k⟩
        · have ha1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).1
          have ha2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1
          have hb1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).1
          have hb2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).1
          have hca : a.1.Coprime b.2 := (hcop_Rr.coprime_dvd_left ha1).coprime_dvd_right hb2
          have hcb : b.1.Coprime a.2 := (hcop_Rr.coprime_dvd_left hb1).coprime_dvd_right ha2
          have h1 : a.1 = b.1 := Nat.dvd_antisymm
            (hca.dvd_of_dvd_mul_right (h ▸ dvd_mul_right a.1 a.2))
            (hcb.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right b.1 b.2))
          have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).1) (h1 ▸ h)
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          dsimp only at h1 h2; rw [h1, h2]
        · obtain ⟨hd, hu, hdk⟩ := Finset.mem_filter.mp hrk
          set r1 := Nat.gcd r_k p
          set r2 := Nat.gcd r_k (R / r₃)
          have hmul : r1 * r2 = r_k := by
            have := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop_Rr (a := r_k) (b := p * (R / r₃))
            -- Direct: `r1 ∣ r_k`, `r2 ∣ r_k`, `r1.Coprime r2`, and `r_k ∣ p * (R/r₃)`!
            have h12 : r1.Coprime r2 := (hcop_Rr.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
            have hd1 : r1 * r2 ∣ r_k := h12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
            have hd2 : r_k ∣ r1 * r2 := by
              have h1 : r_k / r1 ∣ R / r₃ := by
                have hcop1 : p.Coprime (r_k / r1) := by
                  rcases (hp.eq_one_or_self_of_dvd r1 (Nat.gcd_dvd_right _ _)) with h1' | h1'
                  · exact hp.coprime_iff_not_dvd.mpr fun hpr => hp.not_dvd_one (by
                      have := Nat.dvd_gcd (hpr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) dvd_rfl
                      dsimp only [r1] at h1'; rwa [h1'] at this)
                  · have hpr : p ∣ r_k := h1' ▸ Nat.gcd_dvd_left r_k p
                    have hnp2 : ¬ p ∣ r_k / p := fun h => by
                      have hpp : p * p ∣ p * (R / r₃) := (mul_dvd_mul_left p h).trans
                        (show p * (r_k / p) ∣ p * (R / r₃) by rw [Nat.mul_div_cancel' hpr]; exact Nat.dvd_of_mem_divisors hd)
                      have hpR : p ∣ R / r₃ := (mul_dvd_mul_iff_left hp_pos.ne').mp hpp
                      exact hp.not_dvd_one (by have := Nat.dvd_gcd dvd_rfl hpR; rwa [hcop_Rr.gcd_eq_one] at this)
                    rw [h1']; exact hp.coprime_iff_not_dvd.mpr hnp2
                exact hcop1.symm.dvd_of_dvd_mul_left ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (Nat.dvd_of_mem_divisors hd))
              have h2 : r_k / r1 ∣ r2 := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) h1
              calc r_k = r1 * (r_k / r1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
                _ ∣ r1 * r2 := mul_dvd_mul_left r1 h2
            exact Nat.dvd_antisymm hd1 hd2
          refine ⟨⟨r1, r2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hp_pos.ne'⟩,
            (Nat.gcd_dvd_left _ _).trans hdk⟩, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,
            (Nat.div_pos (Nat.le_of_dvd hR_pos hr₃R) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr₃).1)).ne'⟩,
            hu.coprime_dvd_left (Nat.gcd_dvd_left _ _), ?_⟩⟩, hmul⟩
          have h1 : r1 * r2 ∣ k := hmul ▸ hdk
          rw [← Nat.mul_div_cancel' ((Nat.gcd_dvd_left r_k p).trans hdk)] at h1
          exact (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right r_k hp_pos).ne').mp h1
        · -- Now match the `r_l` sigma-sum and `d` sigma-sum!
          rcases x with ⟨r_kp, r_k0⟩
          dsimp only at hx ⊢
          obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
          have hrkp_p : r_kp ∣ p := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx1).1
          have hrk0_R : r_k0 ∣ R / r₃ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1
          have hrkp_pos : 0 < r_kp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hx1).1
          have hrk0_pos : 0 < r_k0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hx2).1
          rw [← Finset.sum_sigma (f := fun (y : Σ _ : ℕ, ℕ) =>
            ((ArithmeticFunction.moebius (r_kp * r_k0) * ArithmeticFunction.moebius (y.1 * y.2) : ℤ) : ℂ) *
              (((r_kp * r_k0) * (y.1 * y.2) : ℕ) : ℂ) *
            ∑ s ∈ (Finset.range (k + 1)).filter (fun s => p ^ s ∣ k / r_kp / r_k0 ∧ p ^ s ∣ l / y.1 / y.2),
              ∑ d0 ∈ (Finset.Icc 1 (k / r_kp / p ^ s)).filter (fun d0 =>
                  d0.Coprime (u * r₃) ∧ (∀ q ∈ d0.primeFactors, q ∈ S) ∧ d0 ∣ k / r_kp / p ^ s / r_k0 ∧ d0 ∣ l / y.1 / p ^ s / y.2),
                ((p ^ s * d0 : ℕ) : ℂ) *
                scsKlUnitSum (Qmax / ((p ^ s * d0) * (r_kp * r_k0) * (y.1 * y.2) * r₃)) (u * r₃)
                  (h₁ / ((r_kp * r_k0) * (y.1 * y.2) * r₃)) ε
                  ((k / (r_kp * r_k0)) / (p ^ s * d0)) ((l / (y.1 * y.2)) / (p ^ s * d0))
                  (fun c => g ((p ^ s * d0) * (r_kp * r_k0) * (y.1 * y.2) * r₃ * c)))]
          refine Finset.sum_bij (fun y _ => y.1 * y.2) (fun y hy => ?_) (fun a ha b hb h => ?_) (fun r_l hrl => ?_) (fun y hy => ?_)
          · obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
            obtain ⟨hy1d, hy1l, hy1h⟩ := Finset.mem_filter.mp hy1
            obtain ⟨hy2d, hy2u, hy2l, hy2h⟩ := Finset.mem_filter.mp hy2
            have hy1u : y.1.Coprime u := (hp.coprime_iff_not_dvd.mpr hpu).coprime_dvd_left (Nat.dvd_of_mem_divisors hy1d)
            have hmul_l : y.1 * y.2 ∣ l := by
              have := mul_dvd_mul_left y.1 hy2l; rwa [Nat.mul_div_cancel' hy1l] at this
            have hmul_h : (r_kp * r_k0) * (y.1 * y.2) ∣ h₁ / r₃ := by
              have hr₃_h : r₃ ∣ h₁ := hr₃R.trans hR_dvd_h₁
              have hcop_pr : (r_kp * y.1).Coprime r₃ :=
                ((hp_cop_R.coprime_dvd_left hrkp_p).mul_left (hp_cop_R.coprime_dvd_left (Nat.dvd_of_mem_divisors hy1d))).coprime_dvd_right hr₃R
              have h1 : r_kp * y.1 ∣ h₁ / r₃ := hcop_pr.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hr₃_h]; exact hy1h)
              have h2 : r_k0 * y.2 ∣ (h₁ / r₃) / (r_kp * y.1) := by
                rw [Nat.div_div_eq_div_mul, mul_comm r₃ (r_kp * y.1), ← Nat.div_div_eq_div_mul]; exact hy2h
              have h3 := mul_dvd_mul_left (r_kp * y.1) h2
              rw [Nat.mul_div_cancel' h1] at h3
              simpa only [show (r_kp * y.1) * (r_k0 * y.2) = (r_kp * r_k0) * (y.1 * y.2) by ring] using h3
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hy1d) (Nat.dvd_of_mem_divisors hy2d),
              Nat.mul_ne_zero hp_pos.ne' (Nat.div_pos (Nat.le_of_dvd hR_pos hr₃R) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr₃).1)).ne'⟩,
              hy1u.mul_left hy2u, hmul_l, hmul_h⟩
          · have ha1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).1
            have ha2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1
            have hb1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).1
            have hb2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).1
            have hca : a.1.Coprime b.2 := (hcop_Rr.coprime_dvd_left ha1).coprime_dvd_right hb2
            have hcb : b.1.Coprime a.2 := (hcop_Rr.coprime_dvd_left hb1).coprime_dvd_right ha2
            have h1 : a.1 = b.1 := Nat.dvd_antisymm
              (hca.dvd_of_dvd_mul_right (h ▸ dvd_mul_right a.1 a.2))
              (hcb.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right b.1 b.2))
            have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).1) (h1 ▸ h)
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
            dsimp only at h1 h2; rw [h1, h2]
          · obtain ⟨hd, hu, hdl, hdh⟩ := Finset.mem_filter.mp hrl
            set r1 := Nat.gcd r_l p
            set r2 := Nat.gcd r_l (R / r₃)
            have hmul : r1 * r2 = r_l := by
              have h12 : r1.Coprime r2 := (hcop_Rr.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
              have hd1 : r1 * r2 ∣ r_l := h12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
              have hd2 : r_l ∣ r1 * r2 := by
                have h1 : r_l / r1 ∣ R / r₃ := by
                  have hcop1 : p.Coprime (r_l / r1) := by
                    rcases (hp.eq_one_or_self_of_dvd r1 (Nat.gcd_dvd_right _ _)) with h1' | h1'
                    · exact hp.coprime_iff_not_dvd.mpr fun hpr => hp.not_dvd_one (by
                        have := Nat.dvd_gcd (hpr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) dvd_rfl
                        dsimp only [r1] at h1'; rwa [h1'] at this)
                    · have hpr : p ∣ r_l := h1' ▸ Nat.gcd_dvd_left r_l p
                      have hnp2 : ¬ p ∣ r_l / p := fun h => by
                        have hpp : p * p ∣ p * (R / r₃) := (mul_dvd_mul_left p h).trans
                          (show p * (r_l / p) ∣ p * (R / r₃) by rw [Nat.mul_div_cancel' hpr]; exact Nat.dvd_of_mem_divisors hd)
                        have hpR : p ∣ R / r₃ := (mul_dvd_mul_iff_left hp_pos.ne').mp hpp
                        exact hp.not_dvd_one (by have := Nat.dvd_gcd dvd_rfl hpR; rwa [hcop_Rr.gcd_eq_one] at this)
                      rw [h1']; exact hp.coprime_iff_not_dvd.mpr hnp2
                  exact hcop1.symm.dvd_of_dvd_mul_left ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (Nat.dvd_of_mem_divisors hd))
                have h2 : r_l / r1 ∣ r2 := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) h1
                calc r_l = r1 * (r_l / r1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
                  _ ∣ r1 * r2 := mul_dvd_mul_left r1 h2
              exact Nat.dvd_antisymm hd1 hd2
            have hr1_h : r_kp * r1 ∣ h₁ := by
              have h1 : r_kp * r1 ∣ (r_kp * r_k0) * (r1 * r2) := ⟨r_k0 * r2, by ring⟩
              exact h1.trans ((hmul ▸ hdh).trans (Nat.div_dvd_of_dvd (hr₃R.trans hR_dvd_h₁)))
            have hr2_l : r2 ∣ l / r1 := by
              have h1 : r1 * r2 ∣ l := hmul ▸ hdl
              rw [← Nat.mul_div_cancel' ((Nat.gcd_dvd_left r_l p).trans hdl)] at h1
              exact (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right r_l hp_pos).ne').mp h1
            have hr2_h : r_k0 * r2 ∣ h₁ / (r_kp * r1) / r₃ := by
              rw [Nat.div_div_eq_div_mul, mul_comm (r_kp * r1) r₃, ← Nat.div_div_eq_div_mul]
              have h1 : (r_kp * r1) * (r_k0 * r2) ∣ h₁ / r₃ := by
                simpa only [show (r_kp * r1) * (r_k0 * r2) = (r_kp * r_k0) * (r1 * r2) by ring, hmul] using hdh
              have h2 : r_kp * r1 ∣ h₁ / r₃ := (dvd_mul_right _ _).trans h1
              rw [← Nat.mul_div_cancel' h2] at h1
              exact (mul_dvd_mul_iff_left (Nat.mul_pos hrkp_pos (Nat.gcd_pos_of_pos_right r_l hp_pos)).ne').mp h1
            exact ⟨⟨r1, r2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hp_pos.ne'⟩,
              (Nat.gcd_dvd_left _ _).trans hdl, hr1_h⟩, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,
              (Nat.div_pos (Nat.le_of_dvd hR_pos hr₃R) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr₃).1)).ne'⟩,
              hu.coprime_dvd_left (Nat.gcd_dvd_left _ _), hr2_l, hr2_h⟩⟩, hmul⟩
          · -- Match the inner `(s, d0) ↦ p ^ s * d0` bijection!
            rcases y with ⟨r_lp, r_l0⟩
            dsimp only at hy ⊢
            obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
            congr 1
            rw [← Finset.sum_sigma (f := fun (z : Σ _ : ℕ, ℕ) =>
              ((p ^ z.1 * z.2 : ℕ) : ℂ) *
              scsKlUnitSum (Qmax / ((p ^ z.1 * z.2) * (r_kp * r_k0) * (r_lp * r_l0) * r₃)) (u * r₃)
                (h₁ / ((r_kp * r_k0) * (r_lp * r_l0) * r₃)) ε
                ((k / (r_kp * r_k0)) / (p ^ z.1 * z.2)) ((l / (r_lp * r_l0)) / (p ^ z.1 * z.2))
                (fun c => g ((p ^ z.1 * z.2) * (r_kp * r_k0) * (r_lp * r_l0) * r₃ * c)))]
            refine Finset.sum_bij (fun z _ => p ^ z.1 * z.2) (fun z hz => ?_) (fun a ha b hb h => ?_) (fun d hd => ?_) (fun _ _ => rfl)
            · obtain ⟨hz1, hz2⟩ := Finset.mem_sigma.mp hz
              obtain ⟨_, hz1k, hz1l⟩ := Finset.mem_filter.mp hz1
              obtain ⟨hz2I, hz2u, hz2pf, hz2k, hz2l⟩ := Finset.mem_filter.mp hz2
              have hdk : p ^ z.1 * z.2 ∣ k / (r_kp * r_k0) := by
                rw [← Nat.div_div_eq_div_mul]
                have h1 := mul_dvd_mul_left (p ^ z.1) hz2k
                rw [Nat.div_div_eq_div_mul, mul_comm (p ^ z.1) r_k0, ← Nat.div_div_eq_div_mul,
                  Nat.mul_div_cancel' hz1k] at h1
                exact h1
              have hdl : p ^ z.1 * z.2 ∣ l / (r_lp * r_l0) := by
                rw [← Nat.div_div_eq_div_mul]
                have h1 := mul_dvd_mul_left (p ^ z.1) hz2l
                rw [Nat.div_div_eq_div_mul, mul_comm (p ^ z.1) r_l0, ← Nat.div_div_eq_div_mul,
                  Nat.mul_div_cancel' hz1l] at h1
                exact h1
              have hd_pos : 1 ≤ p ^ z.1 * z.2 := Nat.mul_pos (pow_pos hp_pos z.1) (Finset.mem_Icc.mp hz2I).1
              have hd_le : p ^ z.1 * z.2 ≤ k := (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hk1 (by
                have h1 := mul_dvd_mul_left r_kp (Finset.mem_filter.mp hx2).2.2
                rwa [Nat.mul_div_cancel' (Finset.mem_filter.mp hx1).2] at h1)) (Nat.mul_pos hrkp_pos hrk0_pos)) hdk).trans (Nat.div_le_self _ _)
              have hcop_ps : (p ^ z.1).Coprime (u * r₃) :=
                ((hp.coprime_iff_not_dvd.mpr hpu).mul_right (hp_cop_R.coprime_dvd_right hr₃R)).pow_left z.1
              have hpf : ∀ q ∈ (p ^ z.1 * z.2).primeFactors, q ∈ insert p S := fun q hq => by
                rw [Nat.primeFactors_mul (pow_pos hp_pos z.1).ne' (by have := (Finset.mem_Icc.mp hz2I).1; omega)] at hq
                rcases Finset.mem_union.mp hq with hqp | hqd
                · have h1 := (Nat.prime_of_mem_primeFactors hqp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hqp)
                  have h2 := (hp.eq_one_or_self_of_dvd q h1).resolve_left (Nat.prime_of_mem_primeFactors hqp).ne_one
                  exact h2 ▸ Finset.mem_insert_self p S
                · exact Finset.mem_insert_of_mem (hz2pf q hqd)
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hcop_ps.mul_left hz2u, hpf, hdk, hdl⟩
            · have ha2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2.2.1
              have hb2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2.2.1
              have ha_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1).1
              have hb_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).1).1
              have hnp_a : ¬ p ∣ a.2 := fun hpa => hpS (ha2 p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩))
              have hnp_b : ¬ p ∣ b.2 := fun hpb => hpS (hb2 p (Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩))
              have hs_eq : a.1 = b.1 := by
                have hfac := congrArg (fun n => n.factorization p) h
                rw [Nat.factorization_mul (pow_pos hp_pos a.1).ne' (by omega : a.2 ≠ 0),
                  Nat.factorization_mul (pow_pos hp_pos b.1).ne' (by omega : b.2 ≠ 0),
                  Finsupp.add_apply, Finsupp.add_apply, hp.factorization_pow, hp.factorization_pow,
                  Finsupp.single_eq_same, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd hnp_a, Nat.factorization_eq_zero_of_not_dvd hnp_b] at hfac
                omega
              have hd_eq : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos a.1) (hs_eq ▸ h)
              rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
              dsimp only at hs_eq hd_eq; rw [hs_eq, hd_eq]
            · obtain ⟨hI, hdu, hpf, hdk, hdl⟩ := Finset.mem_filter.mp hd
              have hd_pos : 0 < d := (Finset.mem_Icc.mp hI).1
              set s := d.factorization p
              set d0 := ordCompl[p] d
              have hmul : p ^ s * d0 = d := Nat.ordProj_mul_ordCompl_eq_self d p
              have hd0_pos : 1 ≤ d0 := Nat.pos_of_ne_zero (Nat.ordCompl_pos p hd_pos.ne').ne'
              have hs_lt : s < k + 1 := by
                have hle : p ^ s ≤ d := Nat.le_of_dvd hd_pos (hmul ▸ dvd_mul_right _ _)
                have hlt : s < p ^ s := Nat.lt_pow_self hp.one_lt
                have := (Finset.mem_Icc.mp hI).2; omega
              have hps_k : p ^ s ∣ k / r_kp / r_k0 := by
                rw [Nat.div_div_eq_div_mul]; exact (hmul ▸ dvd_mul_right _ _).trans hdk
              have hps_l : p ^ s ∣ l / r_lp / r_l0 := by
                rw [Nat.div_div_eq_div_mul]; exact (hmul ▸ dvd_mul_right _ _).trans hdl
              have hd0_k : d0 ∣ k / r_kp / p ^ s / r_k0 := by
                rw [Nat.div_div_eq_div_mul, mul_comm (p ^ s) r_k0, ← Nat.div_div_eq_div_mul]
                have h1 : p ^ s * d0 ∣ k / r_kp / r_k0 := by rw [hmul, Nat.div_div_eq_div_mul]; exact hdk
                rw [← Nat.mul_div_cancel' hps_k] at h1
                exact (mul_dvd_mul_iff_left (pow_pos hp_pos s).ne').mp h1
              have hd0_l : d0 ∣ l / r_lp / p ^ s / r_l0 := by
                rw [Nat.div_div_eq_div_mul, mul_comm (p ^ s) r_l0, ← Nat.div_div_eq_div_mul]
                have h1 : p ^ s * d0 ∣ l / r_lp / r_l0 := by rw [hmul, Nat.div_div_eq_div_mul]; exact hdl
                rw [← Nat.mul_div_cancel' hps_l] at h1
                exact (mul_dvd_mul_iff_left (pow_pos hp_pos s).ne').mp h1
              have hdiv_pos : 0 < k / r_kp / p ^ s / r_k0 := by
                rw [Nat.div_div_eq_div_mul, mul_comm (p ^ s) r_k0, ← Nat.div_div_eq_div_mul]
                have hkr_pos : 0 < k / r_kp / r_k0 := Nat.div_pos
                  (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega : 0 < k) (Finset.mem_filter.mp hx1).2) hrkp_pos)
                    (Finset.mem_filter.mp hx2).2.2) hrk0_pos
                exact Nat.div_pos (Nat.le_of_dvd hkr_pos hps_k) (pow_pos hp_pos s)
              have hd0_le : d0 ≤ k / r_kp / p ^ s :=
                (Nat.le_of_dvd hdiv_pos hd0_k).trans (Nat.div_le_self (k / r_kp / p ^ s) r_k0)
              have hd0_pf : ∀ q ∈ d0.primeFactors, q ∈ S := fun q hq => by
                have hqd : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr
                  ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans (hmul ▸ dvd_mul_left _ _), hd_pos.ne'⟩
                refine (Finset.mem_insert.mp (hpf q hqd)).resolve_left fun hqp => ?_
                rw [hqp] at hq
                exact Nat.not_dvd_ordCompl hp hd_pos.ne' (Nat.dvd_of_mem_primeFactors hq)
              exact ⟨⟨s, d0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hps_k, hps_l⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0_pos, hd0_le⟩,
                  hdu.coprime_dvd_left (hmul ▸ dvd_mul_left _ _), hd0_pf, hd0_k, hd0_l⟩⟩, hmul⟩

set_option maxHeartbeats 1000000 in
/-- **Master Global Selberg + `h₁`-Coprimality Removal Identity**:
Converts the exact output of `scs_poisson2d_exact` (summed over `q' ≤ Qmax` with `q'.Coprime h₁ ∧ q'.Coprime (a * j)`)
into a finite sum over `(r₃, r_k, r_l, d)` of pure unrestricted `scsKlUnitSum` (`BilateralLocal.geom (a * (j * r₃)) 1`)! -/
theorem scs_selberg_coprime_global {Qmax a j h₁ k l : ℕ} {ε : ℤ} {g : ℕ → ℂ}
    (ha : 1 ≤ a) (hj : 1 ≤ j) (hh₁ : 1 ≤ h₁) (hk : 1 ≤ k) (hl : 1 ≤ l) (hε : |ε| = 1) :
    let R := ∏ p ∈ h₁.primeFactors, p
    (∑ q' ∈ (Finset.Icc 1 Qmax).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * j)),
      g q' * ∑ d ∈ (Nat.gcd (Nat.gcd k l) q').divisors,
        if hd : d ∣ q' ∧ 0 < d ∧ 0 < q' / d ∧ (a * j).Coprime (q' / d) then
          have : NeZero (q' / d) := ⟨hd.2.2.1.ne'⟩
          have hcop : (a * j).Coprime (q' / d) := hd.2.2.2
          (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
            ((↑(ZMod.unitOfCoprime (a * j) hcop)⁻¹ : ZMod (q' / d)) *
              ((ε : ZMod (q' / d)) * (((k / d) * (l / d) : ℕ) : ZMod (q' / d))))
        else 0) =
    ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime (a * j)),
      ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime (a * j) ∧ r_k ∣ k),
        ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime (a * j) ∧ r_l ∣ l ∧ r_k * r_l ∣ (h₁ / r₃)),
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
          ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d.Coprime (a * j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l),
            (d : ℂ) *
            scsKlUnitSum (Qmax / (d * r_k * r_l * r₃)) (a * j * r₃) (h₁ / (r_k * r_l * r₃)) ε
              ((k / r_k) / d) ((l / r_l) / d) (fun c => g (d * r_k * r_l * r₃ * c)) := by
  intro R
  set u := a * j
  have hu1 : 1 ≤ u := Nat.mul_pos ha hj
  -- Step 1: Rewrite LHS by swapping `q'` and `d₀` (`q' = d₀ * c`, `d₀.Coprime h₁`, `c.Coprime h₁`)!
  have hstep1 :
      (∑ q' ∈ (Finset.Icc 1 Qmax).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime u),
        g q' * ∑ d ∈ (Nat.gcd (Nat.gcd k l) q').divisors,
          if hd : d ∣ q' ∧ 0 < d ∧ 0 < q' / d ∧ u.Coprime (q' / d) then
            have : NeZero (q' / d) := ⟨hd.2.2.1.ne'⟩
            have hcop : u.Coprime (q' / d) := hd.2.2.2
            (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
              ((↑(ZMod.unitOfCoprime u hcop)⁻¹ : ZMod (q' / d)) *
                ((ε : ZMod (q' / d)) * (((k / d) * (l / d) : ℕ) : ZMod (q' / d))))
          else 0) =
      ∑ d₀ ∈ (Finset.Icc 1 k).filter (fun d₀ => d₀.Coprime h₁ ∧ d₀.Coprime u ∧ d₀ ∣ k ∧ d₀ ∣ l),
        (d₀ : ℂ) * scsKlUnitSumAvoid h₁.primeFactors (Qmax / d₀) u h₁ ε (k / d₀) (l / d₀) (fun c => g (d₀ * c)) := by
    have hcop_iff : ∀ c : ℕ, 1 ≤ c → (c.Coprime h₁ ↔ ∀ p ∈ h₁.primeFactors, ¬ p ∣ c) := fun c _ => by
      constructor
      · intro hc p hp hpc
        have h1 : p ∣ Nat.gcd c h₁ := Nat.dvd_gcd hpc (Nat.dvd_of_mem_primeFactors hp)
        rw [hc.gcd_eq_one] at h1; exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
      · intro hno
        rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact hno p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right c h₁), by omega⟩)
          (hpd.trans (Nat.gcd_dvd_left c h₁))
    -- Expand `g q' * ∑ d` and sigma-biject `(q', d) ↔ (d₀, c)` via `q' = d₀ * c`!
    have hlhs_sig : (∑ q' ∈ (Finset.Icc 1 Qmax).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime u),
        g q' * ∑ d ∈ (Nat.gcd (Nat.gcd k l) q').divisors,
          if hd : d ∣ q' ∧ 0 < d ∧ 0 < q' / d ∧ u.Coprime (q' / d) then
            have : NeZero (q' / d) := ⟨hd.2.2.1.ne'⟩
            have hcop : u.Coprime (q' / d) := hd.2.2.2
            (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
              ((↑(ZMod.unitOfCoprime u hcop)⁻¹ : ZMod (q' / d)) *
                ((ε : ZMod (q' / d)) * (((k / d) * (l / d) : ℕ) : ZMod (q' / d))))
          else 0) =
        ∑ p ∈ ((Finset.Icc 1 Qmax).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime u)).sigma
            (fun q' => (Nat.gcd (Nat.gcd k l) q').divisors),
          if h : u.Coprime (p.1 / p.2) ∧ p.1 / p.2 ≠ 0 then
            have : NeZero (p.1 / p.2) := ⟨h.2⟩
            (p.2 : ℂ) * (g p.1 * kloostermanSum (p.1 / p.2) (h₁ : ZMod (p.1 / p.2))
              ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod (p.1 / p.2)) *
                ((ε : ZMod (p.1 / p.2)) * (((k / p.2) * (l / p.2) : ℕ) : ZMod (p.1 / p.2)))))
          else 0 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q' hq' => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
      have hdq : d ∣ q' := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _)
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
      have hqd_pos : 0 < q' / d := Nat.div_pos (Nat.le_of_dvd hq'1 hdq) hd_pos
      have hcop : u.Coprime (q' / d) := (Finset.mem_filter.mp hq').2.2.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)
      rw [dif_pos ⟨hdq, hd_pos, hqd_pos, hcop⟩, dif_pos ⟨hcop, hqd_pos.ne'⟩]; ring
    rw [hlhs_sig]
    unfold scsKlUnitSumAvoid
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun (x : Σ _ : ℕ, ℕ) =>
      (x.1 : ℂ) *
      if h : u.Coprime x.2 ∧ x.2 ≠ 0 then
        have : NeZero x.2 := ⟨h.2⟩
        g (x.1 * x.2) * kloostermanSum x.2 (h₁ : ZMod x.2)
          ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod x.2) *
            ((ε : ZMod x.2) * (((k / x.1) * (l / x.1) : ℕ) : ZMod x.2)))
      else 0)]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) (fun p hp => ?_) (fun a ha b hb h => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨hq', hd⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hI, hqh, hqu⟩ := Finset.mem_filter.mp hq'
      have hd_pos : 0 < p.2 := Nat.pos_of_mem_divisors hd
      have hdq : p.2 ∣ p.1 := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _)
      have hdk : p.2 ∣ k := (Nat.dvd_of_mem_divisors hd).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      have hdl : p.2 ∣ l := (Nat.dvd_of_mem_divisors hd).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have hqd_pos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hdq) hd_pos
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_dvd hk hdk⟩,
        hqh.coprime_dvd_left hdq, hqu.coprime_dvd_left hdq, hdk, hdl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqd_pos, Nat.div_le_div_right (Finset.mem_Icc.mp hI).2⟩,
          hqu.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hdq), (hcop_iff _ hqd_pos).mp (hqh.coprime_dvd_left (Nat.div_dvd_of_dvd hdq))⟩⟩
    · have ha_d := (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp ha).2).trans (Nat.gcd_dvd_right _ _)
      have hb_d := (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hb).2).trans (Nat.gcd_dvd_right _ _)
      have h2 : a.2 = b.2 := congrArg Sigma.fst h
      have h1 : a.1 / a.2 = b.1 / b.2 := congrArg Sigma.snd h
      have h1' : a.1 = b.1 := by rw [← Nat.mul_div_cancel' ha_d, ← Nat.mul_div_cancel' hb_d, h1, h2]
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      dsimp only at h2 h1'; rw [h1', h2]
    · obtain ⟨hd0, hc⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hdI, hdh, hdu, hdk, hdl⟩ := Finset.mem_filter.mp hd0
      obtain ⟨hcI, huc, hch⟩ := Finset.mem_filter.mp hc
      have hd0_pos : 0 < p.1 := (Finset.mem_Icc.mp hdI).1
      have hc_pos : 1 ≤ p.2 := (Finset.mem_Icc.mp hcI).1
      have hch' : p.2.Coprime h₁ := (hcop_iff p.2 hc_pos).mpr hch
      have hq_le : p.1 * p.2 ≤ Qmax := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0_pos).mp (Finset.mem_Icc.mp hcI).2
      have hq_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hd0_pos hc_pos
      refine ⟨⟨p.1 * p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩,
        hdh.mul_left hch', hdu.mul_left huc.symm⟩, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_gcd hdk hdl) (dvd_mul_right _ _),
        (Nat.gcd_pos_of_pos_right _ hq_pos).ne'⟩⟩, by simp [Nat.mul_div_cancel_left p.2 hd0_pos]⟩
    · have hdq : p.2 ∣ p.1 := (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2).trans (Nat.gcd_dvd_right _ _)
      simp only [Nat.mul_div_cancel' hdq]
      split_ifs <;> ring
  rw [hstep1]
  -- Step 2: Apply `scsKlUnitSumAvoid_expand (S := h₁.primeFactors)` to every `d₀`!
  have hS_h1 : ∀ p ∈ h₁.primeFactors, Nat.Prime p ∧ p ∣ h₁ := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hexp : ∀ d₀ ∈ (Finset.Icc 1 k).filter (fun d₀ => d₀.Coprime h₁ ∧ d₀.Coprime u ∧ d₀ ∣ k ∧ d₀ ∣ l),
      (d₀ : ℂ) * scsKlUnitSumAvoid h₁.primeFactors (Qmax / d₀) u h₁ ε (k / d₀) (l / d₀) (fun c => g (d₀ * c)) =
      ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime u),
        ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k),
          ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l ∧ r_k * r_l ∣ (h₁ / r₃)),
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
            ∑ d_h ∈ (Finset.Icc 1 (k / d₀)).filter (fun d_h =>
                d_h.Coprime (u * r₃) ∧ (∀ q ∈ d_h.primeFactors, q ∈ h₁.primeFactors) ∧ d_h ∣ k / d₀ / r_k ∧ d_h ∣ l / d₀ / r_l),
              ((d₀ * d_h : ℕ) : ℂ) *
              scsKlUnitSum (Qmax / ((d₀ * d_h) * r_k * r_l * r₃)) (u * r₃) (h₁ / (r_k * r_l * r₃)) ε
                ((k / r_k) / (d₀ * d_h)) ((l / r_l) / (d₀ * d_h)) (fun c => g ((d₀ * d_h) * r_k * r_l * r₃ * c)) := fun d₀ hd₀ => by
    obtain ⟨hI, hdh, _, hdk, hdl⟩ := Finset.mem_filter.mp hd₀
    have hd₀_pos : 0 < d₀ := (Finset.mem_Icc.mp hI).1
    have hkd_pos : 1 ≤ k / d₀ := Nat.div_pos (Nat.le_of_dvd hk hdk) hd₀_pos
    have hld_pos : 1 ≤ l / d₀ := Nat.div_pos (Nat.le_of_dvd hl hdl) hd₀_pos
    rw [scsKlUnitSumAvoid_expand h₁.primeFactors hS_h1 hu1 hh₁ hkd_pos hld_pos hε]
    dsimp only [R]
    have hR_dvd_h1 : R ∣ h₁ := by
      have hsq : ∀ (T : Finset ℕ), (∀ q ∈ T, Nat.Prime q ∧ q ∣ h₁) → (∏ q ∈ T, q) ∣ h₁ := fun T => by
        induction T using Finset.induction with
        | empty => intro _; simp
        | @insert a T haT ihT =>
          intro hT; rw [Finset.prod_insert haT]
          have ha := hT a (Finset.mem_insert_self a T)
          have hcop : a.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes ha.1 (hT q (Finset.mem_insert_of_mem hq)).1).mpr (fun h => haT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd ha.2 (ihT fun q hq => hT q (Finset.mem_insert_of_mem hq))
      exact hsq h₁.primeFactors hS_h1
    have hdvd_cop : ∀ (a b c : ℕ), b.Coprime c → b ∣ a → (c ∣ a / b ↔ c ∣ a) := fun a b c hbc hba =>
      ⟨fun h => h.trans (Nat.div_dvd_of_dvd hba), fun hca => hbc.symm.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hba])⟩
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
    have hr₃R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
    have hcop_d0_R : ∀ x ∈ (R / r₃).divisors, d₀.Coprime x := fun x hx =>
      hdh.coprime_dvd_right (((Nat.dvd_of_mem_divisors hx).trans (Nat.div_dvd_of_dvd hr₃R)).trans hR_dvd_h1)
    have hfk : (R / r₃).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k / d₀) =
        (R / r₃).divisors.filter (fun r_k => r_k.Coprime u ∧ r_k ∣ k) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hu, hd⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_d0_R x hx) hdk).mp hd⟩,
        fun ⟨hx, hu, hd⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_d0_R x hx) hdk).mpr hd⟩⟩
    rw [hfk, Finset.mul_sum]; refine Finset.sum_congr rfl fun r_k _ => ?_
    have hfl : (R / r₃).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l / d₀ ∧ r_k * r_l ∣ h₁ / r₃) =
        (R / r₃).divisors.filter (fun r_l => r_l.Coprime u ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hu, hd, hh⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_d0_R x hx) hdl).mp hd, hh⟩,
        fun ⟨hx, hu, hd, hh⟩ => ⟨hx, hu, (hdvd_cop _ _ _ (hcop_d0_R x hx) hdl).mpr hd, hh⟩⟩
    rw [hfl, Finset.mul_sum]; refine Finset.sum_congr rfl fun r_l _ => ?_
    rw [← mul_assoc, mul_comm (d₀ : ℂ), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun d_h _ => ?_
    have hQ : Qmax / d₀ / (d_h * r_k * r_l * r₃) = Qmax / (d₀ * d_h * r_k * r_l * r₃) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hK : k / d₀ / r_k / d_h = k / r_k / (d₀ * d_h) := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
    have hL : l / d₀ / r_l / d_h = l / r_l / (d₀ * d_h) := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
    have hg : (fun c => g (d₀ * (d_h * r_k * r_l * r₃ * c))) = fun c => g (d₀ * d_h * r_k * r_l * r₃ * c) := by
      funext c; congr 1; ring
    rw [hQ, hK, hL, hg, Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl hexp]
  -- Step 3: Commute `d₀` inside `(r₃, r_k, r_l)` and biject `(d₀, d_h) ↔ d = d₀ * d_h`!
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_k hrk => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_l hrl => ?_
  rw [← Finset.mul_sum]; congr 1
  have hr₃_dvd : r₃ ∣ h₁ := by
    have hsq : ∀ (T : Finset ℕ), (∀ q ∈ T, Nat.Prime q ∧ q ∣ h₁) → (∏ q ∈ T, q) ∣ h₁ := fun T => by
      induction T using Finset.induction with
      | empty => intro _; simp
      | @insert q T hqT ihT =>
        intro hT; rw [Finset.prod_insert hqT]
        have hq := hT q (Finset.mem_insert_self q T)
        have hcop : q.Coprime (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hq.1 (hT p (Finset.mem_insert_of_mem hp)).1).mpr (fun h => hqT (h ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd hq.2 (ihT fun p hp => hT p (Finset.mem_insert_of_mem hp))
    exact (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1).trans (hsq h₁.primeFactors hS_h1)
  have hrk_h : r_k ∣ h₁ := ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrk).1).trans
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1))).trans (by
      have hsq : ∀ (T : Finset ℕ), (∀ q ∈ T, Nat.Prime q ∧ q ∣ h₁) → (∏ q ∈ T, q) ∣ h₁ := fun T => by
        induction T using Finset.induction with
        | empty => intro _; simp
        | @insert q T hqT ihT =>
          intro hT; rw [Finset.prod_insert hqT]
          have hq := hT q (Finset.mem_insert_self q T)
          have hcop : q.Coprime (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes hq.1 (hT p (Finset.mem_insert_of_mem hp)).1).mpr (fun h => hqT (h ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd hq.2 (ihT fun p hp => hT p (Finset.mem_insert_of_mem hp))
      exact hsq h₁.primeFactors hS_h1)
  have hrl_h : r_l ∣ h₁ := ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrl).1).trans
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1))).trans (by
      have hsq : ∀ (T : Finset ℕ), (∀ q ∈ T, Nat.Prime q ∧ q ∣ h₁) → (∏ q ∈ T, q) ∣ h₁ := fun T => by
        induction T using Finset.induction with
        | empty => intro _; simp
        | @insert q T hqT ihT =>
          intro hT; rw [Finset.prod_insert hqT]
          have hq := hT q (Finset.mem_insert_self q T)
          have hcop : q.Coprime (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes hq.1 (hT p (Finset.mem_insert_of_mem hp)).1).mpr (fun h => hqT (h ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd hq.2 (ihT fun p hp => hT p (Finset.mem_insert_of_mem hp))
      exact hsq h₁.primeFactors hS_h1)
  rw [← Finset.sum_sigma (f := fun (x : Σ _ : ℕ, ℕ) =>
    ((x.1 * x.2 : ℕ) : ℂ) *
    scsKlUnitSum (Qmax / (x.1 * x.2 * r_k * r_l * r₃)) (u * r₃) (h₁ / (r_k * r_l * r₃)) ε
      (k / r_k / (x.1 * x.2)) (l / r_l / (x.1 * x.2)) (fun c => g (x.1 * x.2 * r_k * r_l * r₃ * c)))]
  refine Finset.sum_bij (fun z _ => z.1 * z.2) (fun z hz => ?_) (fun a ha b hb h => ?_) (fun d hd => ?_) (fun _ _ => rfl)
  · obtain ⟨hz1, hz2⟩ := Finset.mem_sigma.mp hz
    obtain ⟨h1I, h1h, h1u, h1k, h1l⟩ := Finset.mem_filter.mp hz1
    obtain ⟨h2I, h2u, _, h2k, h2l⟩ := Finset.mem_filter.mp hz2
    have hcop_1 : z.1.Coprime (u * r₃) := h1u.mul_right (h1h.coprime_dvd_right hr₃_dvd)
    have hdk : z.1 * z.2 ∣ k / r_k := by
      have h1 : z.1 ∣ k / r_k := (h1h.coprime_dvd_right hrk_h).dvd_of_dvd_mul_left (by
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hrk).2.2]; exact h1k)
      have h2 := mul_dvd_mul_left z.1 h2k
      rw [Nat.div_div_eq_div_mul, mul_comm z.1 r_k, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h1] at h2
      exact h2
    have hdl : z.1 * z.2 ∣ l / r_l := by
      have h1 : z.1 ∣ l / r_l := (h1h.coprime_dvd_right hrl_h).dvd_of_dvd_mul_left (by
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hrl).2.2.1]; exact h1l)
      have h2 := mul_dvd_mul_left z.1 h2l
      rw [Nat.div_div_eq_div_mul, mul_comm z.1 r_l, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h1] at h2
      exact h2
    have hd_pos : 1 ≤ z.1 * z.2 := Nat.mul_pos (Finset.mem_Icc.mp h1I).1 (Finset.mem_Icc.mp h2I).1
    have hrk_pos : 0 < r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
    have hd_le : z.1 * z.2 ≤ k :=
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hk (Finset.mem_filter.mp hrk).2.2) hrk_pos) hdk).trans (Nat.div_le_self _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hcop_1.mul_left h2u, hdk, hdl⟩
  · have ha1h := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).2.1
    have hb1h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2.1
    have ha2pf := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2.2.1
    have hb2pf := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2.2.1
    have ha2_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1).1
    have hb2_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).1).1
    have hcop_ab : a.1.Coprime b.2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqh : q ∣ h₁ := Nat.dvd_of_mem_primeFactors (hb2pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.gcd_dvd_right _ _), by omega⟩))
      have h1 : q ∣ Nat.gcd a.1 h₁ := Nat.dvd_gcd (hqd.trans (Nat.gcd_dvd_left _ _)) hqh
      rw [ha1h.gcd_eq_one] at h1; exact hq.not_dvd_one h1
    have hcop_ba : b.1.Coprime a.2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqh : q ∣ h₁ := Nat.dvd_of_mem_primeFactors (ha2pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.gcd_dvd_right _ _), by omega⟩))
      have h1 : q ∣ Nat.gcd b.1 h₁ := Nat.dvd_gcd (hqd.trans (Nat.gcd_dvd_left _ _)) hqh
      rw [hb1h.gcd_eq_one] at h1; exact hq.not_dvd_one h1
    have h1 : a.1 = b.1 := Nat.dvd_antisymm
      (hcop_ab.dvd_of_dvd_mul_right (h ▸ dvd_mul_right a.1 a.2))
      (hcop_ba.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right b.1 b.2))
    have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).1).1 (h1 ▸ h)
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp only at h1 h2; rw [h1, h2]
  · obtain ⟨hI, hdu, hdk, hdl⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hI).1
    -- Factor `d = d₀ * d_h` where `d_h = ∏_{q ∈ d.primeFactors ∩ h₁.primeFactors} q^{v_q(d)}` and `d₀ = d / d_h`!
    set d_h : ℕ := ∏ q ∈ d.primeFactors.filter (fun q => q ∈ h₁.primeFactors), q ^ (d.factorization q)
    set d₀ : ℕ := ∏ q ∈ d.primeFactors.filter (fun q => q ∉ h₁.primeFactors), q ^ (d.factorization q)
    have hmul : d₀ * d_h = d := by
      have hprod_eq : ∀ (n m : ℕ), m.primeFactors.card = n → 0 < m →
          (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m := fun n => by
        induction n with
        | zero =>
          intro m hcard hm
          have hm1 : m = 1 := by
            by_contra hne; obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
            have := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩⟩; omega
          subst hm1; simp
        | succ n ihn =>
          intro m hcard hm
          obtain ⟨p, hpm⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
          have hpm_prime := Nat.prime_of_mem_primeFactors hpm
          set m' := ordCompl[p] m
          have hm_eq : p ^ m.factorization p * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
          have hm'0 : 0 < m' := Nat.ordCompl_pos p hm.ne'
          have hp_not : p ∉ m'.primeFactors := fun h => Nat.not_dvd_ordCompl hpm_prime hm.ne' (Nat.dvd_of_mem_primeFactors h)
          have hpf : m.primeFactors = insert p m'.primeFactors := by
            rw [← hm_eq, Nat.primeFactors_mul (pow_pos hpm_prime.pos _).ne' hm'0.ne',
              Nat.primeFactors_pow p (Nat.Prime.factorization_pos_of_dvd hpm_prime hm.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne',
              hpm_prime.primeFactors]; ext q; simp
          have hcard' : m'.primeFactors.card = n := by rw [hpf, Finset.card_insert_of_notMem hp_not] at hcard; omega
          rw [hpf, Finset.prod_insert hp_not]
          have hpow_fac : ∀ q ∈ m'.primeFactors, m.factorization q = m'.factorization q := fun q hq => by
            have hqp : q ≠ p := fun h => hp_not (h ▸ hq)
            rw [← hm_eq, Nat.factorization_mul (pow_pos hpm_prime.pos _).ne' hm'0.ne', Finsupp.add_apply,
              hpm_prime.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
          rw [Finset.prod_congr rfl fun q hq => by rw [hpow_fac q hq], ihn m' hcard' hm'0, hm_eq]
      have h1 := (Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun q => q ∈ h₁.primeFactors)
        (fun q => q ^ (d.factorization q)))
      rw [mul_comm] at h1
      exact h1.trans (hprod_eq d.primeFactors.card d rfl hd_pos)
    have hd0_pos : 1 ≤ d₀ := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
    have hdh_pos : 1 ≤ d_h := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
    have hd0_h : d₀.Coprime h₁ := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hq' := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primeFactors hq'.1
      have hnd : ¬ q ∣ h₁ := fun h => hq'.2 (Nat.mem_primeFactors.mpr ⟨hqp, h, by omega⟩)
      exact (hqp.coprime_iff_not_dvd.mpr hnd).pow_left _
    have hdh_pf : ∀ q ∈ d_h.primeFactors, q ∈ h₁.primeFactors := fun q hq => by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hdvd_prod : ∀ (T : Finset ℕ) (f : ℕ → ℕ), q ∣ ∏ p ∈ T, f p → ∃ p ∈ T, q ∣ f p := fun T f hqT => by
        induction T using Finset.induction with
        | empty => simp only [Finset.prod_empty] at hqT; exact False.elim (hqp.not_dvd_one hqT)
        | insert a s has ih =>
          rw [Finset.prod_insert has] at hqT
          rcases hqp.dvd_mul.mp hqT with ha | hs
          · exact ⟨a, Finset.mem_insert_self a s, ha⟩
          · obtain ⟨p, hp, hpf⟩ := ih hs; exact ⟨p, Finset.mem_insert_of_mem hp, hpf⟩
      obtain ⟨p, hp, hqpp⟩ := hdvd_prod _ _ hqd
      have hqeq : q = p := ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).eq_one_or_self_of_dvd q
        (hqp.dvd_of_dvd_pow hqpp)).resolve_left hqp.ne_one
      exact hqeq ▸ (Finset.mem_filter.mp hp).2
    have hd0_k : d₀ ∣ k := (hmul ▸ dvd_mul_right d₀ d_h).trans (hdk.trans (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hrk).2.2))
    have hd0_l : d₀ ∣ l := (hmul ▸ dvd_mul_right d₀ d_h).trans (hdl.trans (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hrl).2.2.1))
    have hdh_k : d_h ∣ k / d₀ / r_k := by
      rw [Nat.div_div_eq_div_mul, mul_comm d₀ r_k, ← Nat.div_div_eq_div_mul]
      have h1 : d₀ * d_h ∣ k / r_k := hmul ▸ hdk
      have h2 : d₀ ∣ k / r_k := (dvd_mul_right d₀ d_h).trans h1
      rw [← Nat.mul_div_cancel' h2] at h1
      exact (mul_dvd_mul_iff_left (by omega : d₀ ≠ 0)).mp h1
    have hdh_l : d_h ∣ l / d₀ / r_l := by
      rw [Nat.div_div_eq_div_mul, mul_comm d₀ r_l, ← Nat.div_div_eq_div_mul]
      have h1 : d₀ * d_h ∣ l / r_l := hmul ▸ hdl
      have h2 : d₀ ∣ l / r_l := (dvd_mul_right d₀ d_h).trans h1
      rw [← Nat.mul_div_cancel' h2] at h1
      exact (mul_dvd_mul_iff_left (by omega : d₀ ≠ 0)).mp h1
    have hdh_le : d_h ≤ k / d₀ := by
      have hrk_pos : 0 < r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
      have hkd_pos : 1 ≤ k / d₀ / r_k := by
        rw [Nat.div_div_eq_div_mul, mul_comm d₀ r_k, ← Nat.div_div_eq_div_mul]
        exact Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hk (Finset.mem_filter.mp hrk).2.2) hrk_pos)
          ((hmul ▸ dvd_mul_right d₀ d_h).trans hdk)) hd0_pos
      exact (Nat.le_of_dvd hkd_pos hdh_k).trans (Nat.div_le_self _ _)
    exact ⟨⟨d₀, d_h⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0_pos, Nat.le_of_dvd hk hd0_k⟩,
      hd0_h, (hdu.coprime_dvd_left (hmul ▸ dvd_mul_right d₀ d_h)).coprime_dvd_right (dvd_mul_right u r₃), hd0_k, hd0_l⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdh_pos, hdh_le⟩,
        hdu.coprime_dvd_left (hmul ▸ dvd_mul_left d_h d₀), hdh_pf, hdh_k, hdh_l⟩⟩, hmul⟩

/-! ### 3. Parameter Monotonicity of `B_np` and `B_pa` in `(r₃, d_eff)` -/

/-- Low-oscillation `B_pa` monotonicity: shrinking `(F, M)` by `1 / d_eff`, shrinking `h₁`,
growing `Q_r` by `r₃ ≥ 1`, and dividing by `√r₃` is ALWAYS `≤ (1 / d_eff)` times the base `B_pa`! -/
theorem scs_low_osc_Bpa_monotone
    {δ Q_r h₁ F M X A_c r₃ h₁' F' M' A_c' d_eff : ℝ}
    (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hQr : 0 < Q_r) (hh₁ : 0 ≤ h₁) (hF : 1 ≤ F) (hM : 1 ≤ M) (hX : 0 < X)
    (hAc : 0 ≤ A_c) (hr₃ : 1 ≤ r₃) (hh₁' : 0 ≤ h₁') (hh₁_le : h₁' ≤ h₁)
    (hd_eff : 1 ≤ d_eff) (hF' : 0 < F') (hM' : 0 < M')
    (hF_le : F' ≤ F / d_eff) (hM_le : M' ≤ M / d_eff)
    (hAc' : 0 ≤ A_c') (hAc_le : A_c' ≤ A_c) :
    let F_min := min F M
    let M_max := max F M
    let Y_tot := max 1 ((4 * Real.pi / X) ^ 2)
    let P_need := max 1 (max (4 * F_min / Q_r) (max (F * M / Q_r) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r)))
    let Q_w := Q_r * P_need
    let Y_L_w := max 1 (Y_tot * F_min / Q_w)
    let B_pa :=
      Real.sqrt P_need * X * A_c * Real.sqrt (1 + h₁ / Q_r) * Real.sqrt (F * M) +
      Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) +
      Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
    let Q_r' := Q_r * r₃
    let F_min' := min F' M'
    let M_max' := max F' M'
    let P_need' := max 1 (max (4 * F_min' / Q_r') (max (F' * M' / Q_r') ((F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) / Q_r')))
    let Q_w' := Q_r' * P_need'
    let Y_L_w' := max 1 (Y_tot * F_min' / Q_w')
    let B_pa' :=
      Real.sqrt P_need' * X * A_c' * Real.sqrt (1 + h₁' / Q_r') * Real.sqrt (F' * M') +
      Real.sqrt P_need' * Real.sqrt (A_c' + (P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (A_c' * (F' * M')) +
      Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (Q_w' * F' * M')
    (1 / Real.sqrt r₃) * B_pa' ≤ (1 / d_eff) * B_pa := by
  intro F_min M_max Y_tot P_need Q_w Y_L_w B_pa Q_r' F_min' M_max' P_need' Q_w' Y_L_w' B_pa'
  have hQr'_pos : 0 < Q_r' := mul_pos hQr (by linarith)
  have hQr_le : Q_r ≤ Q_r' := le_mul_of_one_le_right hQr.le hr₃
  have hF_le1 : F' ≤ F := hF_le.trans (div_le_self (by linarith) hd_eff)
  have hM_le1 : M' ≤ M := hM_le.trans (div_le_self (by linarith) hd_eff)
  have hFmin_le : F_min' ≤ F_min := min_le_min hF_le1 hM_le1
  have hMmax_le : M_max' ≤ M_max := max_le_max hF_le1 hM_le1
  have hFM_le : F' * M' ≤ (F * M) / d_eff ^ 2 := by
    calc F' * M' ≤ (F / d_eff) * (M / d_eff) := mul_le_mul hF_le hM_le hM'.le (by positivity)
      _ = (F * M) / d_eff ^ 2 := by ring
  have hFM_le1 : F' * M' ≤ F * M := hFM_le.trans (div_le_self (by positivity) (one_le_pow₀ hd_eff))
  have hsqFM : Real.sqrt (F' * M') ≤ (1 / d_eff) * Real.sqrt (F * M) := by
    calc Real.sqrt (F' * M') ≤ Real.sqrt ((F * M) / d_eff ^ 2) := Real.sqrt_le_sqrt hFM_le
      _ = Real.sqrt (F * M) / d_eff := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
      _ = (1 / d_eff) * Real.sqrt (F * M) := by ring
  have hP_le : P_need' ≤ P_need := by
    refine max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_))
    · exact (div_le_div₀ (by positivity) (by linarith) hQr hQr_le).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (div_le_div₀ (by positivity) hFM_le1 hQr hQr_le).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · have hpow : (F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) :=
        Real.rpow_le_rpow (by dsimp only [F_min', M_max']; positivity)
          (mul_le_mul (pow_le_pow_left₀ (le_min hF'.le hM'.le) hFmin_le 3) hMmax_le (le_trans hF'.le (le_max_left _ _)) (by positivity))
          (div_nonneg zero_le_one (by linarith))
      exact (div_le_div₀ (by positivity) hpow hQr hQr_le).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hQw_le_r3 : Q_w' ≤ r₃ * Q_w := by
    have h1 : Q_w' = max Q_r' (max (4 * F_min') (max (F' * M') ((F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w', P_need']
      rw [mul_max_of_nonneg _ _ hQr'_pos.le, mul_max_of_nonneg _ _ hQr'_pos.le, mul_max_of_nonneg _ _ hQr'_pos.le,
        mul_one, mul_div_cancel₀ _ hQr'_pos.ne', mul_div_cancel₀ _ hQr'_pos.ne', mul_div_cancel₀ _ hQr'_pos.ne']
    have h2 : Q_w = max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w, P_need]
      rw [mul_max_of_nonneg _ _ hQr.le, mul_max_of_nonneg _ _ hQr.le, mul_max_of_nonneg _ _ hQr.le,
        mul_one, mul_div_cancel₀ _ hQr.ne', mul_div_cancel₀ _ hQr.ne', mul_div_cancel₀ _ hQr.ne']
    rw [h1]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have : Q_r ≤ Q_w := h2 ▸ le_max_left _ _
      dsimp only [Q_r']; nlinarith only [hr₃, this, hQr]
    · have : 4 * F_min ≤ Q_w := h2 ▸ (le_max_left _ _).trans (le_max_right _ _)
      have hnn : 0 ≤ 4 * F_min := by dsimp only [F_min]; positivity
      nlinarith only [hr₃, hFmin_le, this, hnn]
    · have : F * M ≤ Q_w := h2 ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      nlinarith only [hr₃, hFM_le1, this, show 0 ≤ F * M by positivity]
    · have : (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) ≤ Q_w :=
        h2 ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hpow : (F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) :=
        Real.rpow_le_rpow (by dsimp only [F_min', M_max']; positivity)
          (mul_le_mul (pow_le_pow_left₀ (le_min hF'.le hM'.le) hFmin_le 3) hMmax_le (le_trans hF'.le (le_max_left _ _)) (by positivity))
          (div_nonneg zero_le_one (by linarith))
      have hnn : 0 ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) := by positivity
      nlinarith only [hr₃, hpow, this, hnn]
  have hYLP_le : Y_L_w' * P_need' ≤ Y_L_w * P_need := by
    have hP_pos : 0 < P_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hP'_pos : 0 < P_need' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : Y_L_w' * P_need' = max P_need' (Y_tot * F_min' / Q_r') := by
      dsimp only [Y_L_w', Q_w']
      rw [max_mul_of_nonneg _ _ hP'_pos.le, one_mul, div_mul_eq_mul_div,
        show Y_tot * F_min' * P_need' / (Q_r' * P_need') = Y_tot * F_min' / Q_r' by field_simp [hQr'_pos.ne', hP'_pos.ne']]
    have h2 : Y_L_w * P_need = max P_need (Y_tot * F_min / Q_r) := by
      dsimp only [Y_L_w, Q_w]
      rw [max_mul_of_nonneg _ _ hP_pos.le, one_mul, div_mul_eq_mul_div,
        show Y_tot * F_min * P_need / (Q_r * P_need) = Y_tot * F_min / Q_r by field_simp [hQr.ne', hP_pos.ne']]
    rw [h1, h2]
    exact max_le_max hP_le (div_le_div₀ (by dsimp only [Y_tot, F_min]; positivity)
      (mul_le_mul_of_nonneg_left hFmin_le (by dsimp only [Y_tot]; positivity)) hQr hQr_le)
  have hinv_r3 : 1 / Real.sqrt r₃ ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr₃)
  have ht1 : (1 / Real.sqrt r₃) * (Real.sqrt P_need' * X * A_c' * Real.sqrt (1 + h₁' / Q_r') * Real.sqrt (F' * M')) ≤
      (1 / d_eff) * (Real.sqrt P_need * X * A_c * Real.sqrt (1 + h₁ / Q_r) * Real.sqrt (F * M)) := by
    have h1 : Real.sqrt (1 + h₁' / Q_r') ≤ Real.sqrt (1 + h₁ / Q_r) :=
      Real.sqrt_le_sqrt (by linarith [div_le_div₀ hh₁ hh₁_le hQr hQr_le])
    calc _ ≤ 1 * (Real.sqrt P_need * X * A_c * Real.sqrt (1 + h₁ / Q_r) * ((1 / d_eff) * Real.sqrt (F * M))) := by
          gcongr
      _ = _ := by ring
  have ht2 : (1 / Real.sqrt r₃) * (Real.sqrt P_need' * Real.sqrt (A_c' + (P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (A_c' * (F' * M'))) ≤
      (1 / d_eff) * (Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M))) := by
    have h1 : Real.sqrt (A_c' + (P_need' * h₁') ^ (1 / 2 + δ)) ≤ Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) := by
      refine Real.sqrt_le_sqrt (add_le_add hAc_le (Real.rpow_le_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hh₁')
        (mul_le_mul hP_le hh₁_le hh₁' (le_trans zero_le_one (le_max_left _ _))) (by positivity)))
    have h2 : Real.sqrt (A_c' * (F' * M')) ≤ (1 / d_eff) * Real.sqrt (A_c * (F * M)) := by
      rw [Real.sqrt_mul hAc', Real.sqrt_mul hAc]
      calc Real.sqrt A_c' * Real.sqrt (F' * M') ≤ Real.sqrt A_c * ((1 / d_eff) * Real.sqrt (F * M)) :=
            mul_le_mul (Real.sqrt_le_sqrt hAc_le) hsqFM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (1 / d_eff) * (Real.sqrt A_c * Real.sqrt (F * M)) := by ring
    calc _ ≤ 1 * (Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * ((1 / d_eff) * Real.sqrt (A_c * (F * M)))) := by
          gcongr
      _ = _ := by ring
  have ht3 : (1 / Real.sqrt r₃) * (Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (Q_w' * F' * M')) ≤
      (1 / d_eff) * (Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) := by
    have h1 : Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) ≤
        Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) := by
      have hYLP_nn : 0 ≤ Y_L_w' * P_need' := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
      have hYLP_nn2 : 0 ≤ Y_L_w * P_need := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
      exact Real.sqrt_le_sqrt (add_le_add hAc_le (Real.rpow_le_rpow (mul_nonneg hYLP_nn hh₁')
        (mul_le_mul hYLP_le hh₁_le hh₁' hYLP_nn2) (by positivity)))
    have h2 : (1 / Real.sqrt r₃) * Real.sqrt (Q_w' * F' * M') ≤ (1 / d_eff) * Real.sqrt (Q_w * F * M) := by
      have hprod : Q_w' * F' * M' ≤ (r₃ / d_eff ^ 2) * (Q_w * F * M) := by
        calc Q_w' * F' * M' = Q_w' * (F' * M') := by ring
          _ ≤ (r₃ * Q_w) * ((F * M) / d_eff ^ 2) := mul_le_mul hQw_le_r3 hFM_le (by positivity) (by dsimp only [Q_w]; positivity)
          _ = (r₃ / d_eff ^ 2) * (Q_w * F * M) := by ring
      calc (1 / Real.sqrt r₃) * Real.sqrt (Q_w' * F' * M')
          ≤ (1 / Real.sqrt r₃) * Real.sqrt ((r₃ / d_eff ^ 2) * (Q_w * F * M)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity)
        _ = (1 / Real.sqrt r₃) * ((Real.sqrt r₃ / d_eff) * Real.sqrt (Q_w * F * M)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by linarith), Real.sqrt_sq (by linarith)]
        _ = (1 / d_eff) * Real.sqrt (Q_w * F * M) := by field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < r₃)).ne']
    calc (1 / Real.sqrt r₃) * (Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (Q_w' * F' * M'))
        = Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * ((1 / Real.sqrt r₃) * Real.sqrt (Q_w' * F' * M')) := by ring
      _ ≤ Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * ((1 / d_eff) * Real.sqrt (Q_w * F * M)) :=
          mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      _ = _ := by ring
  dsimp only [B_pa, B_pa']
  linarith only [ht1, ht2, ht3]

/-- High-oscillation `min B_np B_pa` monotonicity in `(r₃, d_eff)`. -/
theorem scs_high_osc_min_monotone
    {δ Q_r h₁ F M X lam A_c r₃ h₁' F' M' A_c' d_eff : ℝ}
    (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hQr : 0 < Q_r) (hh₁ : 0 ≤ h₁) (hF : 1 ≤ F) (hM : 1 ≤ M) (hX : 0 < X)
    (hAc : 0 ≤ A_c) (hr₃ : 1 ≤ r₃) (hh₁' : 0 ≤ h₁') (hh₁_le : h₁' ≤ h₁)
    (hd_eff : 1 ≤ d_eff) (hF' : 0 < F') (hM' : 0 < M')
    (hF_le : F' ≤ F / d_eff) (hM_le : M' ≤ M / d_eff)
    (hAc' : 0 ≤ A_c') (hAc_le : A_c' ≤ A_c) :
    let F_min := min F M
    let M_max := max F M
    let Y_tot := max 1 ((4 * Real.pi / X) ^ 2)
    let P_need := max 1 (max (4 * F_min / Q_r) (max (F * M / Q_r) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r)))
    let Q_w := Q_r * P_need
    let Y_L_w := max 1 (Y_tot * F_min / Q_w)
    let B_np :=
      Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (|lam| + Real.sqrt (1 + F * M / Q_r)) +
      (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M))
    let B_pa :=
      Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam| +
      (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
    let Q_r' := Q_r * r₃
    let F_min' := min F' M'
    let M_max' := max F' M'
    let P_need' := max 1 (max (4 * F_min' / Q_r') (max (F' * M' / Q_r') ((F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) / Q_r')))
    let Q_w' := Q_r' * P_need'
    let Y_L_w' := max 1 (Y_tot * F_min' / Q_w')
    let B_np' :=
      Real.sqrt (A_c' + h₁' ^ (1 / 2 + δ)) * Real.sqrt (A_c' * (F' * M')) * (|lam| + Real.sqrt (1 + F' * M' / Q_r')) +
      (1 / |lam| ^ 4) * Real.sqrt (A_c' + (Y_tot * h₁') ^ (1 / 2 + δ)) * Real.sqrt (A_c' * (1 + F' * M' / Q_r') * (F' * M'))
    let B_pa' :=
      Real.sqrt P_need' * Real.sqrt (A_c' + (P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (A_c' * (F' * M')) * |lam| +
      (1 / |lam| ^ 4) * Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (Q_w' * F' * M')
    (1 / Real.sqrt r₃) * min B_np' B_pa' ≤ (1 / d_eff) * min B_np B_pa := by
  intro F_min M_max Y_tot P_need Q_w Y_L_w B_np B_pa Q_r' F_min' M_max' P_need' Q_w' Y_L_w' B_np' B_pa'
  have hQr'_pos : 0 < Q_r' := mul_pos hQr (by linarith)
  have hQr_le : Q_r ≤ Q_r' := le_mul_of_one_le_right hQr.le hr₃
  have hF_le1 : F' ≤ F := hF_le.trans (div_le_self (by linarith) hd_eff)
  have hM_le1 : M' ≤ M := hM_le.trans (div_le_self (by linarith) hd_eff)
  have hFmin_le : F_min' ≤ F_min := min_le_min hF_le1 hM_le1
  have hMmax_le : M_max' ≤ M_max := max_le_max hF_le1 hM_le1
  have hFM_le : F' * M' ≤ (F * M) / d_eff ^ 2 := by
    calc F' * M' ≤ (F / d_eff) * (M / d_eff) := mul_le_mul hF_le hM_le hM'.le (by positivity)
      _ = (F * M) / d_eff ^ 2 := by ring
  have hFM_le1 : F' * M' ≤ F * M := hFM_le.trans (div_le_self (by positivity) (one_le_pow₀ hd_eff))
  have hsqFM : Real.sqrt (F' * M') ≤ (1 / d_eff) * Real.sqrt (F * M) := by
    calc Real.sqrt (F' * M') ≤ Real.sqrt ((F * M) / d_eff ^ 2) := Real.sqrt_le_sqrt hFM_le
      _ = Real.sqrt (F * M) / d_eff := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
      _ = (1 / d_eff) * Real.sqrt (F * M) := by ring
  have hinv_r3 : 1 / Real.sqrt r₃ ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr₃)
  have hP_le : P_need' ≤ P_need := by
    refine max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_))
    · exact (div_le_div₀ (by positivity) (by linarith) hQr hQr_le).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (div_le_div₀ (by positivity) hFM_le1 hQr hQr_le).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · have hpow : (F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) :=
        Real.rpow_le_rpow (by dsimp only [F_min', M_max']; positivity)
          (mul_le_mul (pow_le_pow_left₀ (le_min hF'.le hM'.le) hFmin_le 3) hMmax_le (le_trans hF'.le (le_max_left _ _)) (by positivity))
          (div_nonneg zero_le_one (by linarith))
      exact (div_le_div₀ (by positivity) hpow hQr hQr_le).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hQw_le_r3 : Q_w' ≤ r₃ * Q_w := by
    have h1 : Q_w' = max Q_r' (max (4 * F_min') (max (F' * M') ((F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w', P_need']
      rw [mul_max_of_nonneg _ _ hQr'_pos.le, mul_max_of_nonneg _ _ hQr'_pos.le, mul_max_of_nonneg _ _ hQr'_pos.le,
        mul_one, mul_div_cancel₀ _ hQr'_pos.ne', mul_div_cancel₀ _ hQr'_pos.ne', mul_div_cancel₀ _ hQr'_pos.ne']
    have h2 : Q_w = max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w, P_need]
      rw [mul_max_of_nonneg _ _ hQr.le, mul_max_of_nonneg _ _ hQr.le, mul_max_of_nonneg _ _ hQr.le,
        mul_one, mul_div_cancel₀ _ hQr.ne', mul_div_cancel₀ _ hQr.ne', mul_div_cancel₀ _ hQr.ne']
    rw [h1]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have : Q_r ≤ Q_w := h2 ▸ le_max_left _ _
      dsimp only [Q_r']; nlinarith only [hr₃, this, hQr]
    · have : 4 * F_min ≤ Q_w := h2 ▸ (le_max_left _ _).trans (le_max_right _ _)
      have hnn : 0 ≤ 4 * F_min := by dsimp only [F_min]; positivity
      nlinarith only [hr₃, hFmin_le, this, hnn]
    · have : F * M ≤ Q_w := h2 ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      nlinarith only [hr₃, hFM_le1, this, show 0 ≤ F * M by positivity]
    · have : (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) ≤ Q_w :=
        h2 ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hpow : (F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) :=
        Real.rpow_le_rpow (by dsimp only [F_min', M_max']; positivity)
          (mul_le_mul (pow_le_pow_left₀ (le_min hF'.le hM'.le) hFmin_le 3) hMmax_le (le_trans hF'.le (le_max_left _ _)) (by positivity))
          (div_nonneg zero_le_one (by linarith))
      have hnn : 0 ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) := by positivity
      nlinarith only [hr₃, hpow, this, hnn]
  have hYLP_le : Y_L_w' * P_need' ≤ Y_L_w * P_need := by
    have hP_pos : 0 < P_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hP'_pos : 0 < P_need' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : Y_L_w' * P_need' = max P_need' (Y_tot * F_min' / Q_r') := by
      dsimp only [Y_L_w', Q_w']
      rw [max_mul_of_nonneg _ _ hP'_pos.le, one_mul, div_mul_eq_mul_div,
        show Y_tot * F_min' * P_need' / (Q_r' * P_need') = Y_tot * F_min' / Q_r' by field_simp [hQr'_pos.ne', hP'_pos.ne']]
    have h2 : Y_L_w * P_need = max P_need (Y_tot * F_min / Q_r) := by
      dsimp only [Y_L_w, Q_w]
      rw [max_mul_of_nonneg _ _ hP_pos.le, one_mul, div_mul_eq_mul_div,
        show Y_tot * F_min * P_need / (Q_r * P_need) = Y_tot * F_min / Q_r by field_simp [hQr.ne', hP_pos.ne']]
    rw [h1, h2]
    exact max_le_max hP_le (div_le_div₀ (by dsimp only [Y_tot, F_min]; positivity)
      (mul_le_mul_of_nonneg_left hFmin_le (by dsimp only [Y_tot]; positivity)) hQr hQr_le)
  have hsqAFM : Real.sqrt (A_c' * (F' * M')) ≤ (1 / d_eff) * Real.sqrt (A_c * (F * M)) := by
    rw [Real.sqrt_mul hAc', Real.sqrt_mul hAc]
    calc Real.sqrt A_c' * Real.sqrt (F' * M') ≤ Real.sqrt A_c * ((1 / d_eff) * Real.sqrt (F * M)) :=
          mul_le_mul (Real.sqrt_le_sqrt hAc_le) hsqFM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (1 / d_eff) * (Real.sqrt A_c * Real.sqrt (F * M)) := by ring
  have hBnp_le : (1 / Real.sqrt r₃) * B_np' ≤ (1 / d_eff) * B_np := by
    have hratio : F' * M' / Q_r' ≤ F * M / Q_r := div_le_div₀ (by positivity) hFM_le1 hQr hQr_le
    have h1 : (1 / Real.sqrt r₃) * (Real.sqrt (A_c' + h₁' ^ (1 / 2 + δ)) * Real.sqrt (A_c' * (F' * M')) *
          (|lam| + Real.sqrt (1 + F' * M' / Q_r'))) ≤
        (1 / d_eff) * (Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
          (|lam| + Real.sqrt (1 + F * M / Q_r))) := by
      have ha : Real.sqrt (A_c' + h₁' ^ (1 / 2 + δ)) ≤ Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) :=
        Real.sqrt_le_sqrt (add_le_add hAc_le (Real.rpow_le_rpow hh₁' hh₁_le (by positivity)))
      have hb : |lam| + Real.sqrt (1 + F' * M' / Q_r') ≤ |lam| + Real.sqrt (1 + F * M / Q_r) :=
        (add_le_add_iff_left _).mpr (Real.sqrt_le_sqrt (by linarith [hratio]))
      calc _ ≤ 1 * (Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * ((1 / d_eff) * Real.sqrt (A_c * (F * M))) *
            (|lam| + Real.sqrt (1 + F * M / Q_r))) := by gcongr
        _ = _ := by ring
    have h2 : (1 / Real.sqrt r₃) * ((1 / |lam| ^ 4) * Real.sqrt (A_c' + (Y_tot * h₁') ^ (1 / 2 + δ)) *
          Real.sqrt (A_c' * (1 + F' * M' / Q_r') * (F' * M'))) ≤
        (1 / d_eff) * ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) *
          Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M))) := by
      have ha : Real.sqrt (A_c' + (Y_tot * h₁') ^ (1 / 2 + δ)) ≤ Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) :=
        Real.sqrt_le_sqrt (add_le_add hAc_le (Real.rpow_le_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hh₁')
          (mul_le_mul_of_nonneg_left hh₁_le (le_trans zero_le_one (le_max_left _ _))) (by positivity)))
      have hb : Real.sqrt (A_c' * (1 + F' * M' / Q_r') * (F' * M')) ≤
          (1 / d_eff) * Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M)) := by
        have hnn1 : 0 ≤ A_c' * (1 + F' * M' / Q_r') := mul_nonneg hAc' (by positivity)
        have hnn2 : 0 ≤ A_c * (1 + F * M / Q_r) := mul_nonneg hAc (by positivity)
        rw [Real.sqrt_mul hnn1, Real.sqrt_mul hnn2]
        have h1' : Real.sqrt (A_c' * (1 + F' * M' / Q_r')) ≤ Real.sqrt (A_c * (1 + F * M / Q_r)) :=
          Real.sqrt_le_sqrt (mul_le_mul hAc_le (by linarith) (by positivity) hAc)
        calc _ ≤ Real.sqrt (A_c * (1 + F * M / Q_r)) * ((1 / d_eff) * Real.sqrt (F * M)) :=
              mul_le_mul h1' hsqFM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = _ := by ring
      calc _ ≤ 1 * ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) *
            ((1 / d_eff) * Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M)))) := by gcongr
        _ = _ := by ring
    dsimp only [B_np, B_np']; linarith only [h1, h2]
  have hBpa_le : (1 / Real.sqrt r₃) * B_pa' ≤ (1 / d_eff) * B_pa := by
    have h1 : (1 / Real.sqrt r₃) * (Real.sqrt P_need' * Real.sqrt (A_c' + (P_need' * h₁') ^ (1 / 2 + δ)) *
          Real.sqrt (A_c' * (F' * M')) * |lam|) ≤
        (1 / d_eff) * (Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) *
          Real.sqrt (A_c * (F * M)) * |lam|) := by
      have ha : Real.sqrt (A_c' + (P_need' * h₁') ^ (1 / 2 + δ)) ≤ Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) :=
        Real.sqrt_le_sqrt (add_le_add hAc_le (Real.rpow_le_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hh₁')
          (mul_le_mul hP_le hh₁_le hh₁' (le_trans zero_le_one (le_max_left _ _))) (by positivity)))
      calc _ ≤ 1 * (Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) *
            ((1 / d_eff) * Real.sqrt (A_c * (F * M))) * |lam|) := by gcongr
        _ = _ := by ring
    have h2 : (1 / Real.sqrt r₃) * ((1 / |lam| ^ 4) * Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) *
          Real.sqrt (Q_w' * F' * M')) ≤
        (1 / d_eff) * ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) *
          Real.sqrt (Q_w * F * M)) := by
      have ha : Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) ≤
          Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) := by
        have hYLP_nn : 0 ≤ Y_L_w' * P_need' := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
        have hYLP_nn2 : 0 ≤ Y_L_w * P_need := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
        exact Real.sqrt_le_sqrt (add_le_add hAc_le (Real.rpow_le_rpow (mul_nonneg hYLP_nn hh₁')
          (mul_le_mul hYLP_le hh₁_le hh₁' hYLP_nn2) (by positivity)))
      have hb : (1 / Real.sqrt r₃) * Real.sqrt (Q_w' * F' * M') ≤ (1 / d_eff) * Real.sqrt (Q_w * F * M) := by
        have hprod : Q_w' * F' * M' ≤ (r₃ / d_eff ^ 2) * (Q_w * F * M) := by
          calc Q_w' * F' * M' = Q_w' * (F' * M') := by ring
            _ ≤ (r₃ * Q_w) * ((F * M) / d_eff ^ 2) := mul_le_mul hQw_le_r3 hFM_le (by positivity) (by dsimp only [Q_w]; positivity)
            _ = (r₃ / d_eff ^ 2) * (Q_w * F * M) := by ring
        calc (1 / Real.sqrt r₃) * Real.sqrt (Q_w' * F' * M')
            ≤ (1 / Real.sqrt r₃) * Real.sqrt ((r₃ / d_eff ^ 2) * (Q_w * F * M)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity)
          _ = (1 / Real.sqrt r₃) * ((Real.sqrt r₃ / d_eff) * Real.sqrt (Q_w * F * M)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by linarith), Real.sqrt_sq (by linarith)]
          _ = (1 / d_eff) * Real.sqrt (Q_w * F * M) := by field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < r₃)).ne']
      calc (1 / Real.sqrt r₃) * ((1 / |lam| ^ 4) * Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * Real.sqrt (Q_w' * F' * M'))
          = (1 / |lam| ^ 4) * Real.sqrt (A_c' + (Y_L_w' * P_need' * h₁') ^ (1 / 2 + δ)) * ((1 / Real.sqrt r₃) * Real.sqrt (Q_w' * F' * M')) := by ring
        _ ≤ (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * ((1 / d_eff) * Real.sqrt (Q_w * F * M)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb (by positivity) (by positivity)
        _ = _ := by ring
    dsimp only [B_pa, B_pa']; linarith only [h1, h2]
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min hBnp_le hBpa_le

end Bfi47Scs
