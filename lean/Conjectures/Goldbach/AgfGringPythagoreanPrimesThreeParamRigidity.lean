import Conjectures.Goldbach.OddPrimeInterpolation

/- Adapted from the Goldbach community proofs OddPrimeInterpolation and
AlgfGringLemoineBipartiteClassification (Apache-2.0). Restrict both measures
to 1 modulo 4 by Fourier projection. In the sieve, replace the condition at
2 by a fixed progression. Sample the resulting correlations at steps of 12. -/
open Finset Filter PolynomialTransfer
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open OddSieve OddPrimeTransfer
open scoped Classical Topology
noncomputable section
namespace PythInterp

def mask (f : ℕ → ℝ) (k : ℕ) : ℝ := if k % 4 = 1 then f k else 0

private def shiftZero (p t : ℕ) : Finset ℕ :=
  (range p).filter (fun r => p ∣ r + t)

private def tripleBad (a b p : ℕ) : Finset ℕ :=
  (shiftZero p 0 ∪ shiftZero p (6*a)) ∪ shiftZero p (6*(a+b))

private lemma shiftZero_card (p t : ℕ) :
    (shiftZero p t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi0, hid⟩ := mem_filter.mp hi
  obtain ⟨hj0, hjd⟩ := mem_filter.mp hj
  have hi' : i + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hid
  have hj' : j + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hjd
  have h : i ≡ j [MOD p] :=
    Nat.ModEq.add_right_cancel' t (hi'.trans hj'.symm)
  exact h.eq_of_lt_of_lt (mem_range.mp hi0) (mem_range.mp hj0)

private lemma shiftZero_mem {p : ℕ} (hp : 0 < p) (k t : ℕ) :
    k % p ∈ shiftZero p t ↔ p ∣ k + t := by
  have e : (k % p + t) % p = (k + t) % p :=
    (Nat.mod_modEq k p).add_right t
  unfold shiftZero
  rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt k hp)]
  simp only [Nat.dvd_iff_mod_eq_zero, e]

private lemma tripleBad_card (a b p : ℕ) :
    (tripleBad a b p).card ≤ 3 := by
  unfold tripleBad
  calc
    _ ≤ (shiftZero p 0 ∪ shiftZero p (6*a)).card +
          (shiftZero p (6*(a+b))).card :=
      Finset.card_union_le _ _
    _ ≤ ((shiftZero p 0).card + (shiftZero p (6*a)).card) +
          (shiftZero p (6*(a+b))).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 :=
      Nat.add_le_add
        (Nat.add_le_add (shiftZero_card _ _) (shiftZero_card _ _))
        (shiftZero_card _ _)
    _ = 3 := by norm_num

private lemma tripleBad_small (a b p : ℕ) (h6 : p ∣ 6) :
    (tripleBad a b p).card ≤ 1 := by
  have ha : p ∣ 6*a := dvd_mul_of_dvd_left h6 a
  have hb : p ∣ 6*(a+b) := dvd_mul_of_dvd_left h6 (a+b)
  have e : tripleBad a b p = shiftZero p 0 := by
    ext i
    simp only [tripleBad, shiftZero, mem_union, mem_filter, Nat.add_zero,
      Nat.dvd_add_left ha, Nat.dvd_add_left hb]
    tauto
  rw [e]
  exact shiftZero_card _ _

private lemma triple_valid (Q a b : ℕ) :
    InterpSieve.Valid Q (tripleBad a b) (ps Q) := by
  intro p hp
  obtain ⟨hpr, hpQ⟩ := mem_ps.mp hp
  refine ⟨hpr, hpQ, ?_, tripleBad_card a b p⟩
  unfold tripleBad shiftZero
  exact Finset.union_subset
    (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)

private lemma tripleBad_mem {p : ℕ} (hp : 0 < p) (k a b : ℕ) :
    k % p ∈ tripleBad a b p ↔
      (p ∣ k ∨ p ∣ k + 6*a) ∨ p ∣ k + 6*(a+b) := by
  simp only [tripleBad, mem_union, shiftZero_mem hp, Nat.add_zero]

private lemma triple_pass (Q k a b : ℕ) :
    (∀ p ∈ ps Q, k % p ∉ tripleBad a b p) ↔
      (∀ p ∈ ps Q, ¬ p ∣ k) ∧
      (∀ p ∈ ps Q, ¬ p ∣ k + 6*a) ∧
      (∀ p ∈ ps Q, ¬ p ∣ k + 6*(a+b)) := by
  have hm (p : ℕ) (hp : p ∈ ps Q) :=
    tripleBad_mem (mem_ps.mp hp).1.pos k a b
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp ((hm p hp).mpr (Or.inl (Or.inl hd))),
      fun p hp hd => h p hp ((hm p hp).mpr (Or.inl (Or.inr hd))),
      fun p hp hd => h p hp ((hm p hp).mpr (Or.inr hd))⟩
  · rintro ⟨h₀, h₁, h₂⟩ p hp h
    rcases (hm p hp).mp h with (hd | hd) | hd
    · exact h₀ p hp hd
    · exact h₁ p hp hd
    · exact h₂ p hp hd

/-- The polynomial remainder is nonnegative on 0 ≤ u ≤ 1/5. -/
private lemma fifth_bound {u : ℝ} (h0 : 0 ≤ u) (h5 : 5*u ≤ 1) :
    (1-u)^5 ≤ 1-3*u := by
  have h₂ : 0 ≤ 10 - 5*u + u^2 := by
    linarith [sq_nonneg u]
  have h₃ : 0 ≤ 1 - 5*u := by linarith
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤ u^3 * (10 - 5*u + u^2) + 2*u * (1 - 5*u) := by positivity
    _ = 1 - 3*u - (1-u)^5 := by ring

private lemma triple_factor (a b p : ℕ) (hp : p.Prime) :
    (1 - 1/(p : ℝ))^5 ≤
      1 - ((tripleBad a b p).card : ℝ) / p := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have h0 : 0 ≤ 1 - 1/(p : ℝ) :=
    sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
  have h1 : 1 - 1/(p : ℝ) ≤ 1 :=
    sub_le_self _ (by positivity)
  by_cases h5 : 5 ≤ p
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have hu : 5 * (1/(p : ℝ)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hp0).mpr hp5
    have hc : ((tripleBad a b p).card : ℝ) ≤ 3 := by
      exact_mod_cast tripleBad_card a b p
    calc
      _ ≤ 1 - 3 * (1/(p : ℝ)) := fifth_bound (by positivity) hu
      _ = 1 - 3/(p : ℝ) := by rw [mul_one_div]
      _ ≤ _ := sub_le_sub_left
        (div_le_div_of_nonneg_right hc hp0.le) 1
  · have hp2 := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have h23 : p = 2 ∨ p = 3 := by omega
    have h6 : p ∣ 6 := by
      rcases h23 with rfl | rfl <;> decide
    have hc : ((tripleBad a b p).card : ℝ) ≤ 1 := by
      exact_mod_cast tripleBad_small a b p h6
    exact (pow_le_of_le_one h0 h1 (by decide : (5 : ℕ) ≠ 0)).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right hc hp0.le) 1)


lemma sieve4 {N Q : ℕ} (h : Room (24*N) Q) (a b : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (N : ℝ) / 4 * rho (ps Q)^5 ≤
      (∑ k ∈ range N, mask (weight Q) k * mask (weight Q) (k+6*a) *
        mask (weight Q) (k+6*(a+b))) +
      3 * (Q : ℝ) * ((24*N : ℕ) : ℝ)^(255/256 : ℝ) * cost (ps Q) := by
  let S := (ps Q).erase 2
  have hs : S ⊆ ps Q := erase_subset _ _
  have h2 : 2 ∈ ps Q := mem_ps.mpr ⟨by decide,h.pq⟩
  have ins : insert 2 S = ps Q := insert_erase h2
  have hn : 2 ∉ S := notMem_erase _ _
  have hco (p : ℕ) (hp : p ∈ S) : Nat.Coprime 4 p := by
    have hpr := (mem_ps.mp (hs hp)).1
    have ho := hpr.odd_of_ne_two (mem_erase.mp hp).1
    rw [show 4 = 2^2 by decide]
    exact (Nat.coprime_two_left.mpr ho).pow_left 2
  have hX := h.eight
  have hQ : 1 ≤ Q := by have := h.pq; omega
  have he := InterpSieve.error_bound
    (X := 24*N) (Q := Q) (n := N) (s := (255/256 : ℝ))
    hQ h.qx (by omega) (by norm_num) (by norm_num)
    (tripleBad a b) S (fun p hp => triple_valid Q a b p (hs hp))
    4 1 (by decide) (le_trans (by omega : 4 ≤ 24*N) (Nat.le_mul_of_pos_right _ hQ))
      (by decide) hco
  have hlo := (abs_le.mp he).1
  have raw : InterpSieve.raw (tripleBad a b) S N 4 1 =
      ∑ k ∈ range N, mask (weight Q) k * mask (weight Q) (k+6*a) *
          mask (weight Q) (k+6*(a+b)) := by
    unfold InterpSieve.raw
    apply sum_congr rfl
    intro k _
    by_cases hk : k % 4 = 1
    · have hh : (∀ p ∈ S, k % p ∉ tripleBad a b p) ↔
          (∀ p ∈ ps Q, k % p ∉ tripleBad a b p) := by
        constructor
        · intro hw p hp
          by_cases hp2 : p = 2
          · subst p
            rw [tripleBad_mem (by decide : 0 < 2)]
            omega
          exact hw p (mem_erase.mpr ⟨hp2,hp⟩)
        exact fun hw p hp => hw p (hs hp)
      have h1 : (k+6*a) % 4 = 1 := by omega
      have h2' : (k+6*(a+b)) % 4 = 1 := by omega
      simp only [mask, hk, h1, h2', ite_true, true_and, hh, triple_pass, weight]
      split_ifs <;> first | norm_num1; done | exfalso; tauto
    · simp [mask,hk]
  have hr : rho (ps Q) ≤ rho S := by
    have hp := (rho_bound Q).1
    have e : rho (ps Q) = (1 - 1/(2:ℝ)) * rho S := by
      conv => lhs; rw [← ins]
      simp only [rho,prod_insert hn,Nat.cast_ofNat]
    linarith
  have hm : (N:ℝ) / 4 * rho (ps Q)^5 ≤ InterpSieve.model (tripleBad a b) S N 4 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_bound Q).1.le hr 5) (by positivity : 0 ≤ (N:ℝ)/4)).trans ?_
    unfold rho InterpSieve.model
    rw [Nat.cast_ofNat, ← Finset.prod_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp
      have hpr := (mem_ps.mp (hs hp)).1
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      exact pow_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp1)) 5
    · intro p hp
      exact triple_factor a b p (mem_ps.mp (hs hp)).1
  have hc : cost S ≤ cost (ps Q) := by
    conv => rhs; rw [← ins]
    unfold cost
    rw [prod_insert hn]
    exact le_mul_of_one_le_left (cost_pos S).le (by simp; positivity)
  have hbudget : InterpSieve.budget (24*N) Q (255/256 : ℝ) S 4 ≤
      3 * (Q : ℝ) * ((24*N : ℕ) : ℝ)^(255/256 : ℝ) * cost (ps Q) := by
    unfold InterpSieve.budget
    apply mul_le_mul _ hc (cost_pos S).le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) (by norm_num)) (by norm_num)
  rw [raw] at hlo
  linarith only [hm,hlo,hbudget]

lemma mass4 {N Q : ℕ} (h : Room (24*N) Q) (a b : ℕ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (N:ℝ) / (Real.log (↑(24*N:ℕ) : ℝ))^12 ≤
      ∑ k ∈ range N, mask (weight Q) k * mask (weight Q) (k+6*a) * mask (weight Q) (k+6*(a+b)) := by
  let L := Real.log (↑(24*N:ℕ) : ℝ)
  have hl : 100000 ≤ L := h.large
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L := h.hl
  have ht := sieve4 h a b ha hb
  have hn : 0 ≤ (N:ℝ) := by positivity
  have hc := cost_pos (ps Q)
  have he : 3*(Q:ℝ)*((24*N:ℕ):ℝ)^(255/256:ℝ)*cost (ps Q) ≤ (N:ℝ)/L^12 := by
    calc
      _ ≤ _ := le_trans (by
        apply mul_le_mul_of_nonneg_right _ hc.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) (by norm_num)) h.error
      _ = 24*((N:ℝ)/L^300) := by change ((24*N:ℕ):ℝ)/L^300 = _; rw [Nat.cast_mul,Nat.cast_ofNat];ring
      _ ≤ _ := power_div hn h1 (k:=1) (by rw [pow_one]; linarith) (by decide)
  have hd : 1 ≤ rho (ps Q) * (2+L)^2 := rho_large (by have := h.eight; omega) h.sieve
  have hr := (rho_bound Q).1
  have ht' : 1 ≤ rho (ps Q)^5 * (2+L)^10 := by
    have ha := one_le_pow₀ hd (n:=5)
    rw [mul_pow,← pow_mul] at ha
    exact ha
  have h2 : 8*(2+L)^10 ≤ L^12 := by
    calc
      _ ≤ 8*(2*L)^10 := by gcongr;linarith
      _ = 8192*L^10 := by ring
      _ ≤ L^2*L^10 := by gcongr; nlinarith only [hl,sq_nonneg (L-100000)]
      _ = _ := by ring
  have h3 : 8*((N:ℝ)/L^12) ≤ (N:ℝ)*rho (ps Q)^5 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hj : 8 ≤ rho (ps Q)^5 * L^12 := by
      linarith only [ht',mul_le_mul_of_nonneg_left h2 (pow_nonneg hr.le 5)]
    linarith only [mul_le_mul_of_nonneg_left hj hn]
  change (N:ℝ)/L^12 ≤ _
  linarith only [ht,he,h3]

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_modulo {q : ℕ} (hq : 0 < q) (k a : ℕ) :
    phase ((k : ℝ) * ((a : ℝ) / q)) = phase (((k % q : ℕ) : ℝ) * ((a : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (k : ℝ) = ((k % q : ℕ) : ℝ) + q * ((k / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  have harg : (k : ℝ) * ((a : ℝ) / q) =
      ((k % q : ℕ) : ℝ) * ((a : ℝ) / q) + (((k / q * a : ℕ) : ℝ)) := by
    push_cast
    nth_rw 1 [hk]
    field_simp
  rw [harg, phase_add, phase_nat, mul_one]


open Complex (I)

lemma quarter (k : ℕ) :
    (1 - phase (k * (1/4)) ^ 2) * (1 - I * phase (k * (1/4))) =
      if k % 4 = 1 then 4 else 0 := by
  have h := phase_modulo (by decide : 0 < 4) k 1
  norm_num at h
  rw [h]
  have h0 : phase 0 = 1 := by simp [phase]
  have h1 : phase (1/4) = I := by
    unfold phase
    rw [show 2 * Real.pi * (1/4) = Real.pi/2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h2 : phase (2*(1/4)) = -1 := by
    rw [show (2:ℝ)*(1/4) = 1/4 + 1/4 by ring, phase_add,h1,Complex.I_mul_I]
  have h3 : phase (3*(1/4)) = -I := by
    rw [show (3:ℝ)*(1/4) = 2*(1/4) + 1/4 by ring, phase_add,h2,h1,neg_one_mul]
  have hh := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases k % 4 <;>
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,h0,h1,h2,h3] <;>
    norm_num [Complex.I_sq,Complex.I_mul_I]

lemma proj (w : ℕ → ℝ) (n : ℕ) (D : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖circle w n t‖ ≤ D)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖circle (mask w) n t‖ ≤ D := by
  have h' (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2) : ‖circle w n s‖ ≤ D := by
    by_cases hle : s ≤ 1
    · exact h s ⟨hs,hle⟩
    have he : circle w n s = circle w n (s-1) := by
      unfold circle
      refine sum_congr rfl fun k _ => ?_
      rw [show (k:ℝ)*s = k*(s-1) + k by ring, phase_add, phase_nat, mul_one]
    rw [he]
    exact h _ ⟨by linarith,by linarith⟩
  have e : 4 * circle (mask w) n t =
      (circle w n t - circle w n (t+1/4+1/4)) -
      I * (circle w n (t+1/4) - circle w n (t+1/4+1/4+1/4)) := by
    simp only [circle, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_add,phase_add]
    calc
      _ = (w k : ℂ) * phase (k*t) *
          ((1 - phase (k * (1/4)) ^ 2) * (1 - I * phase (k * (1/4)))) := by
        rw [quarter]
        unfold mask
        split <;> push_cast <;> ring
      _ = _ := by ring
  have ht0 := ht.1
  have ht1 := ht.2
  have hbound : ‖4 * circle (mask w) n t‖ ≤ (D+D)+(D+D) := by
    rw [e]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_I, one_mul]
    apply add_le_add
    · exact (norm_sub_le _ _).trans (add_le_add (h t ht) (h' _ (by linarith) (by linarith)))
    · exact (norm_sub_le _ _).trans (add_le_add (h' _ (by linarith) (by linarith)) (h' _ (by linarith) (by linarith)))
  rw [norm_mul, Complex.norm_ofNat] at hbound
  linarith


def Good (p : ℕ) := p.Prime ∧ p % 4 = 1

def Three (a b : ℕ) := ∃ k : ℕ, Good k ∧ Good (k+6*a) ∧ Good (k+6*(a+b))

def missing (N a : ℕ) := (range (N+1)).filter
  (fun b => a % 2 = 0 ∧ b % 2 = 0 ∧ ¬ Three a b)

private lemma cut24_prime (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k ≠ 0 → Good k)
    {k : ℕ} (hk : cut24 N f k ≠ 0) :
    Good k := by
  apply hf k
  intro he
  exact hk (by simp [cut24, he])

theorem zero4 (N : ℕ) (f : ℕ → ℝ) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N)
    (hf : ∀ k, f k ≠ 0 → Good k)
    (ht : ¬ Three a b) :
    tr3 (pad24 N f) (pad24 N f) (pad24 N f)
      (sam6 (64*N+1) (a,b)).1 (sam6 (64*N+1) (a,b)).2 = 0 := by
  rw [pad24_tr3_exact N f ha hb]
  have hz (k : ℕ) :
      cut24 N f k * cut24 N f (k+6*a) *
        cut24 N f (k+6*(a+b)) = 0 := by
    by_cases h₀ : cut24 N f k = 0
    · rw [h₀, zero_mul, zero_mul]
    by_cases h₁ : cut24 N f (k+6*a) = 0
    · rw [h₁, mul_zero, zero_mul]
    by_cases h₂ : cut24 N f (k+6*(a+b)) = 0
    · rw [h₂, mul_zero]
    exact (ht ⟨k, cut24_prime N f hf h₀, cut24_prime N f hf h₁, cut24_prime N f hf h₂⟩).elim
  rw [Finset.sum_eq_zero (fun k _ => hz k), zero_div]

theorem bound4 (N : ℕ) (f g : ℕ → ℝ) (D A L : ℝ)
    (hfourier : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ k ∈ range (24*N+1),
        ((f k - g k : ℝ) : ℂ) *
          GoldbachMajorArc.phase ((k : ℝ) * θ)‖ ≤ D)
    (hf : ∀ k, f k ≠ 0 → Good k)
    (hg : ∀ k, 0 ≤ g k)
    (hf2 : ∀ k ≤ 24*N, (f k)^2 ≤ L^2)
    (hg2 : ∀ k ≤ 24*N, (g k)^2 ≤ L^2)
    (hmodel : ∀ a b : ℕ, a % 2 = 0 → b % 2 = 0 →
      A ≤ ∑ k ∈ range N, g k * g (k+6*a) * g (k+6*(a+b)))
    (hA : 0 ≤ A) :
    ((∑ a ∈ range (N+1),
        (missing N a).card : ℕ) : ℝ) *
      (A / ((64*N+1 : ℕ) : ℝ))^2 ≤
    9 * (D / ((64*N+1 : ℕ) : ℝ))^2 *
      (L^2)^2 * ((64*N+1 : ℕ) : ℝ)^2 := by
  have hs : ∀ p ∈ range (N+1) ×ˢ range (N+1),
      6*(p.1+p.2) < 64*N+1 := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ := mem_range.mp hp₁
    have h₂ := mem_range.mp hp₂
    omega
  have htr := transfer_sample6 (pad24 N f) (pad24 N g)
    (pad24_fourier_le N f g hfourier)
    (pad24_square_bound N f L hf2)
    (pad24_square_bound N g L hg2)
    (range (N+1) ×ˢ range (N+1)) hs
  refine le_trans ?_ htr
  rw [Finset.sum_product, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : a ≤ N := Nat.le_of_lt_succ (mem_range.mp ha)
  calc
    _ = ∑ b ∈ range (N+1),
        if a % 2 = 0 ∧ b % 2 = 0 ∧ ¬ Three a b then
          (A / ((64*N+1 : ℕ) : ℝ))^2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' : b ≤ N := Nat.le_of_lt_succ (mem_range.mp hb)
      split
      · rename_i ht
        rw [zero4 N f ha' hb' hf ht.2.2, zero_sub, neg_sq]
        exact pow_le_pow_left₀
          (div_nonneg hA (Nat.cast_nonneg _))
          (pad24_tr3_lower N g ha' hb' hg (hmodel a b ht.1 ht.2.1)) 2
      · exact sq_nonneg _

theorem few4 : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (missing N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4 := by
  have ht : Tendsto (fun N : ℕ => 24*N) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually room_at,ht.eventually all_circle]
    with N hN h he
  let X := 24*N
  let Q := cutoff 64 X
  let L := Real.log X
  let f := fun k => rho (ps Q) * primeWeight k
  have hL : 1 ≤ L := h.hl
  have hl0 : 0 < L := h.pl
  have hn : (0:ℝ)<N := by positivity
  have f0 (k : ℕ) (hk : f k ≠ 0) : Nat.Prime k := by
    by_contra hnk
    exact hk (by simp [f,primeWeight,hnk])
  have g0 (k : ℕ) : 0 ≤ weight Q k := by unfold weight; split <;> norm_num
  have f2 (k : ℕ) (hk : k ≤ 24*N) : (f k)^2 ≤ L^2 := by
    by_cases hp : k.Prime
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hp.one_le
      have hk0 : (0:ℝ) < k := by linarith
      have hlog := Real.log_nonneg hk1
      simp only [f,primeWeight,hp,ite_true]
      apply pow_le_pow_left₀ (mul_nonneg (rho_bound Q).1.le hlog)
      exact (mul_le_of_le_one_left hlog (rho_bound Q).2).trans
        (Real.log_le_log hk0 (by exact_mod_cast hk))
    · simpa [f,primeWeight,hp] using sq_nonneg L
  have g2 (k : ℕ) (_ : k ≤ 24*N) : (weight Q k)^2 ≤ L^2 := by
    exact pow_le_pow_left₀ (g0 k) (le_trans (by unfold weight; split <;> norm_num) hL) _
  have em (k : ℕ) : mask f k - mask (weight Q) k = mask (err Q) k := by
    simp only [mask, err, f]
    split <;> simp
  have hh := bound4 N (mask f) (mask (weight Q)) ((X:ℝ)/L^20) ((N:ℝ)/L^12) L
    (by
      intro t ht'
      simp only [em]
      exact proj (err Q) X _ he t ht')
    (by
      intro k hk
      by_cases hk' : k % 4 = 1
      · exact ⟨f0 k (by simpa [mask,hk'] using hk),hk'⟩
      · simp [mask,hk'] at hk)
    (by intro k; unfold mask; split; exact g0 k; exact le_rfl)
    (by intro k hk; unfold mask; split; exact f2 k hk; simpa using sq_nonneg L)
    (by intro k hk; unfold mask; split; exact g2 k hk; simpa using sq_nonneg L)
    (mass4 h) (by positivity)
  have hnlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hxlog : Real.log N ≤ L := Real.log_le_log hn
    (by exact_mod_cast (show N ≤ X by unfold X;omega))
  refine le_trans (b:=(N:ℝ)^2/L^4) ?_
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hnlog.le hxlog _))
  apply pay hn (M:=((64*N+1:ℕ):ℝ)) (by positivity) _ h.large
  · have e : (X:ℝ) = 24*(N:ℝ) := by simp [X]
    rw [e] at hh
    exact hh
  · exact_mod_cast (show 64*N+1 ≤ 65*N by omega)


private noncomputable def row (M a : ℕ) : Finset ℕ :=
  (range (M+1)).filter (fun b => ¬ Three (2*a) (2*b))

private noncomputable def cls (K M a : ℕ) : Finset ℕ :=
  (Icc K M).filter (fun t => t.Prime ∧ t % 12 = a % 12)

private def Supply536 (K M r : ℕ) : Prop :=
  128*r ≤ M ∧ 0 < M ∧
  (∑ a ∈ range (M+1), (row M a).card) ≤ M*r ∧
  ∀ a : ℕ, (a % 12).Coprime 12 → 18*r < (cls K M a).card

-- The map (a,b) ↦ (2a,2b) is injective into the larger square.
private lemma row_sum (M N : ℕ) (hMN : 2*M ≤ N) :
    (∑ a ∈ range (M+1), (row M a).card) ≤
      2 * (∑ a ∈ range (N+1), (missing N a).card) := by
  let T := (range (M+1)).image (fun a => 2*a)
  have hi : Function.Injective (fun a : ℕ => 2*a) := by intro a b h; change 2*a=2*b at h; omega
  have hs : T ⊆ range (N+1) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [mem_range] at ha ⊢
    omega
  have hrow (a : ℕ) : (row M a).card ≤
      (missing N a).card + (missing N (2*a)).card := by
    apply le_trans _ (Nat.le_add_left _ _)
    apply card_le_card_of_injOn (fun b => 2*b) _ hi.injOn
    intro b hb
    obtain ⟨hm, hne⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (by change 2*b<N+1; have := mem_range.mp hm; omega),
      by omega, by change 2*b % 2 = 0; omega, hne⟩
  have hsub : range (M+1) ⊆ range (N+1) := range_mono (by omega)
  refine (sum_le_sum (fun a _ => hrow a)).trans ?_
  rw [sum_add_distrib, two_mul]
  refine Nat.add_le_add (sum_le_sum_of_subset hsub) ?_
  have h := sum_le_sum_of_subset (f := fun a => (missing N a).card) hs
  unfold T at h
  rw [sum_image hi.injOn] at h
  exact h

variable {H : Type} [AddCommGroup H]
private lemma class_mass (K M a : ℕ) (hKM : K ≤ M) :
    classMass (M+1) 12 (a % 12) - classMass K 12 (a % 12) ≤
      ((cls K M a).card : ℝ) * Real.log M := by
  let F : ℕ → ℝ := fun t => if t % 12 = a % 12 then primeWeight t else 0
  have he := Finset.sum_Ico_eq_sub F (show K ≤ M+1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at he
  calc
    _ = ∑ t ∈ Icc K M, F t := by
      simpa only [classMass, sum_filter, F] using he.symm
    _ = ∑ t ∈ cls K M a, Real.log (t : ℝ) := by
      unfold cls
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro t _
      by_cases hp : Nat.Prime t <;> by_cases hm : t % 12 = a % 12 <;>
        simp [F, primeWeight, hp, hm]
    _ ≤ ∑ _t ∈ cls K M a, Real.log M := by
      refine sum_le_sum ?_
      intro t ht
      obtain ⟨htI,hp,_⟩ := mem_filter.mp ht
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos)
        (by exact_mod_cast (mem_Icc.mp htI).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma many {K N r a : ℕ} (hKN : 8*K ≤ N) (hN : 8 ≤ N)
    (hL : 4096 ≤ Real.log N)
    (hr : (r : ℝ) * (Real.log N)^2 ≤ N)
    (ha : (a % 12).Coprime 12)
    (hi : |classError (N/2+1) 12 (a % 12)| ≤ (N : ℝ) / (Real.log N)^2)
    (lo : |classError K 12 (a % 12)| ≤ (N : ℝ) / (Real.log N)^2) :
    18 * (6*r) < (cls K (N/2) a).card := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hφ : (12 : ℕ).totient = 4 := by decide
  have hi' := (abs_le.mp hi).1
  have lo' := (abs_le.mp lo).2
  rw [classError, ite_eq_left ha, hφ] at hi' lo'
  push_cast at hi' lo'
  have hL0 : 0 < Real.log N := by linarith
  have hKN' : (8 : ℝ)*K ≤ N := by exact_mod_cast hKN
  have hhalf : (N : ℝ) ≤ 2 * (((N/2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show N ≤ 2 * (N/2 + 1) by omega)
  have hsq : (128 : ℝ) ≤ (Real.log N)^2 := by
    nlinarith only [hL, sq_nonneg (Real.log N - 4096)]
  have herr : (N : ℝ)/(Real.log N)^2 ≤ (N : ℝ)/128 :=
    div_le_div_of_nonneg_left hn.le (by norm_num) hsq
  have hmass : (N : ℝ)/16 ≤
      classMass (N/2+1) 12 (a % 12) - classMass K 12 (a % 12) := by
    linarith only [hi',lo',hKN',hhalf,herr,hn]
  have hcount := hmass.trans (class_mass K (N/2) a (by omega))
  have hrL : 4096 * ((r : ℝ) * Real.log N) ≤ N := by
    calc
      _ ≤ (r : ℝ) * (Real.log N)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hL
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hL0.le)]
      _ ≤ _ := hr
  by_contra! h
  have h' : ((cls K (N/2) a).card : ℝ) ≤ 18 * (6*(r : ℝ)) := by exact_mod_cast h
  have hlog : Real.log ((N/2 : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast (show 0 < N/2 by omega))
      (by exact_mod_cast (show N/2 ≤ N by omega))
  have hsmall := (hcount.trans (mul_le_mul_of_nonneg_left hlog (by positivity))).trans
    (mul_le_mul_of_nonneg_right h' hL0.le)
  linarith only [hsmall,hrL,hn]

private lemma supply
    (hbad : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (missing N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4)
    (hclass : ∀ᶠ n : ℕ in atTop, ∀ q b m : ℕ, 0 < q → q ≤ cutoff 64 n →
      b < q → m ≤ n+1 → |classError m q b| ≤ (n:ℝ)/(Real.log n)^2)
    (K : ℕ) : ∃ M r : ℕ, Supply536 K M r := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hratio : Tendsto (fun N : ℕ => (Real.log N)^2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  suffices h : ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, Supply536 K (N/2) r by
    obtain ⟨N,r,hN⟩ := h.exists
    exact ⟨N/2,r,hN⟩
  filter_upwards [hbad, hclass, eventually_ge_atTop (8 : ℕ), eventually_ge_atTop (8*K),
      hlog.eventually_ge_atTop 4096, hsmall] with N hb hc h8 hK hL hs
  change (4096 : ℝ) ≤ Real.log N at hL
  change (Real.log N)^2 / (N : ℝ) < 1 at hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlarge : (Real.log N)^2 < (N : ℝ) := (div_lt_one hn).mp hs
  let r := ⌊(N : ℝ)/(Real.log N)^2⌋₊
  have hb' : 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (missing N a).card) ≤ N*r ∧
      (r : ℝ) * (Real.log N)^2 ≤ N := OddRepair.floor_budget hn (by linarith) hlarge hb
  have hr : 4096 * r ≤ N := by
    have hsq : (4096 : ℝ) ≤ (Real.log N)^2 := by
      nlinarith only [hL, sq_nonneg (Real.log N - 4096)]
    have hx := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) r)).trans hb'.2.2
    rw [mul_comm] at hx
    exact_mod_cast hx
  have hcut : 12 ≤ cutoff 64 N := by
    have h2 : 2 ≤ Nat.log 2 (N+2) := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
      (by norm_num; omega)
    exact (show 12 ≤ (2 : ℕ)^64 by norm_num).trans (Nat.pow_le_pow_left h2 64)
  refine ⟨6*r, by omega, by omega, ?_, ?_⟩
  · calc
      _ ≤ _ := row_sum (N/2) N (by omega)
      _ ≤ 2 * (N*r) := Nat.mul_le_mul_left 2 hb'.2.1
      _ = (2*N)*r := by ring
      _ ≤ (6*(N/2))*r := Nat.mul_le_mul_right r (by omega)
      _ = (N/2)*(6*r) := by ring
  · intro a ha
    exact many hK h8 hL hb'.2.2 ha
      (hc 12 (a % 12) (N/2 + 1) (by decide) hcut (Nat.mod_lt _ (by decide)) (by omega))
      (hc 12 (a % 12) K (by decide) hcut (Nat.mod_lt _ (by decide)) (by omega))


def Preserves (g : ℕ → H) :=
  ∀ a b c d : ℕ, a.Prime → b.Prime → c.Prime → d.Prime →
    a % 4 = 1 → b % 4 = 1 → c % 4 = 1 → d % 4 = 1 →
    a + b = c + d → g a + g b = g c + g d

noncomputable def diff12 (g : ℕ → H) (d : ℕ) : H :=
  if h : ∃ p : ℕ, Good p ∧ Good (p + 12*d) then
    g (Classical.choose h + 12*d) - g (Classical.choose h)
  else 0

lemma diff12_at (g : ℕ → H) (hg : Preserves g) {p d : ℕ}
    (hp : Good p) (hq : Good (p + 12*d)) :
    diff12 g d = g (p + 12*d) - g p := by
  classical
  have hw : ∃ z : ℕ, Good z ∧ Good (z + 12*d) := ⟨p,hp,hq⟩
  let z := Classical.choose hw
  have hz : Good z ∧ Good (z + 12*d) := Classical.choose_spec hw
  have he : g (z + 12*d) + g p = g (p + 12*d) + g z :=
    hg (z + 12*d) p (p + 12*d) z
      hz.2.1 hp.1 hq.1 hz.1.1
      hz.2.2 hp.2 hq.2 hz.1.2 (by omega)
  rw [diff12, dite_eq_left hw]
  change g (z + 12*d) - g z = g (p + 12*d) - g p
  calc
    _ = (g (z + 12*d) + g p) - (g z + g p) := by abel
    _ = _ := by rw [he]; abel

lemma diff12_add (g : ℕ → H) (hg : Preserves g) {a b : ℕ}
    (ht : Three (2*a) (2*b)) :
    diff12 g (a+b) = diff12 g a + diff12 g b := by
  obtain ⟨p,hp,ha,hab⟩ := ht
  rw [show 6*(2*a) = 12*a by omega] at ha
  rw [show 6*(2*a+2*b) = 12*(a+b) by omega] at hab
  have he : p + 12*a + 12*b = p + 12*(a+b) := by omega
  have hb : Good (p + 12*a + 12*b) := by rwa [he]
  rw [diff12_at g hg (p:=p) (d:=a+b) hp hab,
      diff12_at g hg (p:=p) (d:=a) hp ha,
      diff12_at g hg (p:=p+12*a) (d:=b) ha hb, he]
  abel

lemma repair_diff12 (g : ℕ → H) (hg : Preserves g) {N r : ℕ}
    (hr : 128*r ≤ N)
    (herr : (∑ a ∈ range (N+1), (row N a).card) ≤ N*r) :
    ∃ c : H, ∃ P : Finset ℕ, P.card ≤ 8*r ∧
      ∀ x ≤ N/4, x ∉ P → diff12 g x = x • c := by
  classical
  apply OddRepair.repair (diff12 g) hr
  apply le_trans _ herr
  refine sum_le_sum ?_
  intro a _
  apply card_le_card
  intro b hb
  obtain ⟨hb,hne⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,fun ht => hne (diff12_add g hg ht)⟩

lemma walk12 (g : ℕ → H) (hg : Preserves g)
    {K N r : ℕ} {c : H} {P : Finset ℕ}
    (hP : P.card ≤ 8*r)
    (hlin : ∀ x ≤ N/4, x ∉ P → diff12 g x = x • c)
    (p a d : ℕ) (hp : Good p) (ha : Good a)
    (hpK : p ≤ K) (hpa : p = a + 12*d)
    (hmany : 16*r < (cls K N a).card) :
    g p = g a + d • c := by
  classical
  let W : ℕ → Finset ℕ := fun x => P.image (fun i => x + 12*i)
  have hW (x : ℕ) : (W x).card ≤ P.card := card_image_le
  have ex : ∃ t ∈ cls K N a, t ∉ W p ∪ W a := by
    by_contra! h
    have hsub : cls K N a ⊆ W p ∪ W a := fun t ht => h t ht
    have hle := card_le_card hsub
    have huni := card_union_le (W p) (W a)
    have hp' := hW p
    have ha' := hW a
    omega
  obtain ⟨t,ht,htbad⟩ := ex
  obtain ⟨htI,htprime,htmod⟩ := mem_filter.mp ht
  obtain ⟨htK,htN⟩ := mem_Icc.mp htI
  let m := t/12 - (a/12+d)
  have htp : t = p + 12*m := by
    have hdivt := Nat.mod_add_div t 12
    have hdiva := Nat.mod_add_div a 12
    dsimp [m]
    omega
  have hta : t = a + 12*(d+m) := by omega
  have hto : t % 4 = 1 := by have := hp.2; omega
  have htOP : Good t := ⟨htprime,hto⟩
  have hmP : m ∉ P := by
    intro hm
    apply htbad
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨m,hm,htp.symm⟩))
  have hdmP : d+m ∉ P := by
    intro hdm
    apply htbad
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨d+m,hdm,hta.symm⟩))
  have hmt : Good (p + 12*m) := by rwa [← htp]
  have hdmt : Good (a + 12*(d+m)) := by rwa [← hta]
  have ep : g t - g p = m • c := by
    have e := diff12_at g hg (p:=p) (d:=m) hp hmt
    rw [← htp] at e
    exact e.symm.trans (hlin m (by omega) hmP)
  have ea : g t - g a = d • c + m • c := by
    have e := diff12_at g hg (p:=a) (d:=d+m) ha hdmt
    rw [← hta] at e
    rw [← e, hlin (d+m) (by omega) hdmP, add_nsmul]
  calc
    g p = g a + ((g t - g a) - (g t - g p)) := by abel
    _ = _ := by rw [ea,ep]; abel


end PythInterp
end

open PythInterp

theorem Conjectures.Goldbach.AgfGringPythagoreanPrimesThreeParamRigidity : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
    (∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      p₁ % 4 = 1 → q₁ % 4 = 1 → p₂ % 4 = 1 → q₂ % 4 = 1 →
      p₁ + q₁ = p₂ + q₂ →
      g p₁ + g q₁ = g p₂ + g q₂) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (3 : ℕ) • g p =
        (if p % 3 = 1 then (3 : ℕ) • g 13 + ((p - 13) / 4) • (g 29 - g 17)
         else (3 : ℕ) • g 5 + ((p - 5) / 4) • (g 29 - g 17))) := by
  intro H _ g hg p hp hm
  obtain ⟨M,r,hr,_,herr,hmany⟩ := supply few4 (OddSieve.tiny_classes 2) (p+29)
  obtain ⟨c,P,hP,hlin⟩ := repair_diff12 g hg hr herr
  have step (x a d : ℕ) (hx : Good x) (ha : Good a)
      (hK : x ≤ p+29) (hd : x = a+12*d) (hco : (a % 12).Coprime 12) :
      g x = g a + d • c := by
    exact walk12 g hg hP hlin x a d hx ha hK hd
      (lt_of_le_of_lt (by omega : 16*r ≤ 18*r) (hmany a hco))
  have hc : g 29 - g 17 = c := by
    rw [step 29 17 1 ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ (by omega) rfl (by decide), one_smul]
    abel
  have hmin := hp.two_le
  have hn : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have finish (a : ℕ) (ha : Good a) (hco : (a % 12).Coprime 12)
      (hd : p = a + 12*((p-a)/12)) :
      (3 : ℕ) • g p = (3 : ℕ) • g a + ((p-a)/4) • (g 29 - g 17) := by
    rw [step p a ((p-a)/12) ⟨hp,hm⟩ ha (by omega) hd hco, hc, smul_add,
      ← mul_smul, show 3*((p-a)/12) = (p-a)/4 by omega]
  split
  · exact finish 13 ⟨by decide,rfl⟩ (by decide) (by omega)
  · exact finish 5 ⟨by decide,rfl⟩ (by decide) (by omega)
