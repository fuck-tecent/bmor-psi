import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqReduction.CompletedKernel
import Mathlib

namespace RemainingFreqReduction

section
namespace Task3.Bonferroni

open Finset

def shared (P n : ℕ) : Finset ℕ := P.primeFactors.filter (fun p => p ∣ n)

def divisor (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def layer (P n j : ℕ) : ℕ :=
  ((P.primeFactors.powersetCard j).filter (fun s => divisor s ∣ n)).card

def trunc (P L n : ℕ) : ℤ := ∑ j ∈ range (L+1), (-1 : ℤ)^j * layer P n j

def indicator (P n : ℕ) : ℤ := if n.Coprime P then 1 else 0

theorem shared_eq_empty {P n : ℕ} (hP : P ≠ 0) :
    shared P n = ∅ ↔ n.Coprime P := by
  simp only [shared, filter_eq_empty_iff, Nat.mem_primeFactors, and_imp]
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp, hn', hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h hp hpP hP hn'
  · intro h p hp hpP _ hpn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpn, hpP⟩) h

theorem divisor_dvd_iff {P : ℕ} {s : Finset ℕ} (h : s ⊆ P.primeFactors) (n : ℕ) :
    divisor s ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  constructor
  · intro hdiv p hp
    exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp).trans hdiv
  · intro hall
    rcases eq_or_ne n 0 with rfl | hn
    · exact dvd_zero _
    have hsub : s ⊆ n.primeFactors := fun p hp =>
      (Nat.prime_of_mem_primeFactors (h hp)).mem_primeFactors (hall p hp) hn
    exact (Finset.prod_dvd_prod_of_subset s n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)

theorem layer_eq_choose (P n j : ℕ) :
    layer P n j = (shared P n).card.choose j := by
  rw [← Finset.card_powersetCard]
  unfold layer
  congr 1
  ext s
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hd⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hsub hp, (divisor_dvd_iff hsub n).mp hd p hp⟩, hcard⟩
  · rintro ⟨hsub, hcard⟩
    have hs : s ⊆ P.primeFactors := hsub.trans (filter_subset _ _)
    exact ⟨⟨hs, hcard⟩, (divisor_dvd_iff hs n).mpr (fun p hp => (mem_filter.mp (hsub hp)).2)⟩

theorem trunc_eq_signed_layers (P L n : ℕ) : trunc P L n =
    ∑ j ∈ range (L+1), ∑ s ∈ P.primeFactors.powersetCard j,
      (if divisor s ∣ n then (-1 : ℤ)^j else 0) := by
  unfold trunc layer
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  simp [mul_comm]

theorem divisor_le_pow {P w L j : ℕ} {s : Finset ℕ}
    (hw : 1 ≤ w) (hp : ∀ p ∈ P.primeFactors, p ≤ w)
    (hj : j ≤ L) (hs : s ∈ P.primeFactors.powersetCard j) : divisor s ≤ w^L := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
  calc
    divisor s ≤ w^s.card := Finset.prod_le_pow_card s id w (fun p h => hp p (hsub h))
    _ ≤ w^L := Nat.pow_le_pow_right hw (hcard ▸ hj)

theorem exact_remainder {P : ℕ} (hP : P ≠ 0) (L n : ℕ) :
    let m := (shared P n).card
    indicator P n - trunc P L n =
      if m = 0 then 0 else (-1 : ℤ)^(L+1) * (m-1).choose L := by
  dsimp only
  unfold trunc
  simp_rw [layer_eq_choose]
  have he := (card_eq_zero (s := shared P n)).trans (shared_eq_empty hP)
  cases hm : (shared P n).card with
  | zero =>
    have hc := he.mp hm
    rw [indicator, ite_eq_left hc]
    simp [sum_range_succ']
  | succ m =>
    have hc : ¬ n.Coprime P := fun h => (Nat.succ_ne_zero m) (hm.symm.trans (he.mpr h))
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [indicator, hc, pow_succ]

theorem abs_remainder {P : ℕ} (hP : P ≠ 0) (L n : ℕ) :
    |indicator P n - trunc P L n| =
      if (shared P n).card = 0 then 0 else (((shared P n).card-1).choose L : ℤ) := by
  rw [exact_remainder hP]
  split <;> simp [abs_mul]

theorem trunc_exact_of_card_le {P L n : ℕ} (hP : P ≠ 0)
    (hm : (shared P n).card ≤ L) : trunc P L n = indicator P n := by
  have h := exact_remainder hP L n
  dsimp only at h
  split at h
  · omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : (shared P n).card-1 < L)] at h
    simp only [Nat.cast_zero, mul_zero, sub_eq_zero] at h
    exact h.symm

theorem abs_remainder_le_next {P : ℕ} (hP : P ≠ 0) (L n : ℕ) :
    |indicator P n - trunc P L n| ≤ (layer P n (L+1) : ℤ) := by
  rw [abs_remainder hP, layer_eq_choose]
  cases (shared P n).card with
  | zero => simp
  | succ m => simp [Nat.choose_succ_succ]

theorem shared_subset_primeFactors {n : ℕ} (hn : n ≠ 0) (P : ℕ) :
    shared P n ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hpP, hd⟩ := mem_filter.mp hp
  exact (Nat.prime_of_mem_primeFactors hpP).mem_primeFactors hd hn

theorem shared_card_le_omega {n : ℕ} (hn : n ≠ 0) (P : ℕ) :
    (shared P n).card ≤ n.primeFactors.card := card_le_card (shared_subset_primeFactors hn P)

theorem two_pow_omega_le_tau {n : ℕ} (hn : n ≠ 0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn divisor
  · intro s hs
    apply Nat.mem_divisors.mpr
    have hsub := mem_powerset.mp hs
    exact ⟨(divisor_dvd_iff hsub n).mpr (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp)), hn⟩
  · intro s hs t ht he
    have hpfs : (divisor s).primeFactors = s :=
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) hp))
    have hpft : (divisor t).primeFactors = t :=
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp))
    exact hpfs.symm.trans ((congrArg Nat.primeFactors he).trans hpft)

theorem two_pow_shared_le_tau {n : ℕ} (hn : n ≠ 0) (P : ℕ) :
    2^(shared P n).card ≤ n.divisors.card :=
  (Nat.pow_le_pow_right (by decide) (shared_card_le_omega hn P)).trans (two_pow_omega_le_tau hn)

theorem tau_mono_dvd {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d.divisors.card ≤ n.divisors.card := card_le_card (Nat.divisors_subset_of_dvd hn hd)

theorem pointwise_tau_remainder {n P : ℕ} (hn : n ≠ 0) (hP : P ≠ 0) (L : ℕ) :
    |((indicator P n - trunc P L n : ℤ) : ℝ)| ≤ (n.divisors.card : ℝ)^2 / (2:ℝ)^L := by
  by_cases hm : (shared P n).card ≤ L
  · rw [trunc_exact_of_card_le hP hm, sub_self, Int.cast_zero, abs_zero]
    positivity
  have ht := two_pow_shared_le_tau hn P
  have hl : (2:ℝ)^L ≤ n.divisors.card := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ (shared P n).card)).trans ht
  have he := abs_remainder_le_next hP L n
  rw [layer_eq_choose] at he
  have hbin := (Nat.choose_le_two_pow (shared P n).card (L+1)).trans ht
  have hab : |((indicator P n - trunc P L n : ℤ) : ℝ)| ≤ n.divisors.card := by
    rw [← Int.cast_abs]
    exact_mod_cast he.trans (by exact_mod_cast hbin)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sq]
  exact mul_le_mul hab hl (by positivity) (Nat.cast_nonneg _)

theorem pointwise_tau_remainder_of_dvd {n d P : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hP : P ≠ 0) (L : ℕ) :
    |((indicator P d - trunc P L d : ℤ) : ℝ)| ≤ (n.divisors.card : ℝ)^2 / (2:ℝ)^L := by
  have hd0 : d ≠ 0 := by rintro rfl; simp_all
  apply (pointwise_tau_remainder hd0 hP L).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (tau_mono_dvd hn hd)) _

end Task3.Bonferroni
end

section
namespace Task3Boundary

open Finset

lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at h1
      have h2 : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
        field_simp [hm1_pos.ne']; ring
      push_cast; linarith
    linarith

lemma divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image f := by
    intro d hd
    have hda : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hda
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
      Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩
  calc (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image f).card := card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := card_image_le
    _ = a.divisors.card * b.divisors.card := card_product _ _

theorem harmonic_step (X j : ℕ) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^(j+1) / n) ≤
       (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^j / n)^2 := by
  let U := Icc 1 X
  let f := fun d : ℕ => (d.divisors.card : ℝ)^j / d
  have hf (d : ℕ) : 0 ≤ f d := by dsimp [f]; positivity
  have hd (n : ℕ) (hn : n ∈ U) :
      (n.divisors.card : ℝ)^(j+1) / n ≤
      ∑ p ∈ (U ×ˢ U).filter (fun p => p.1*p.2=n), f p.1*f p.2 := by
    obtain ⟨hn1,hnX⟩ := mem_Icc.mp hn
    have he : (U ×ˢ U).filter (fun p => p.1*p.2=n) = n.divisorsAntidiagonal := by
      ext p
      simp only [mem_filter, mem_product, U, mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · intro hp; exact ⟨hp.2, by omega⟩
      · rintro ⟨h,_⟩
        obtain ⟨hd1,hd2⟩ : 0 < p.1 ∧ 0 < p.2 := by constructor <;> apply Nat.pos_of_ne_zero <;> intro hz <;> simp [hz] at h <;> omega
        exact ⟨⟨⟨hd1, (Nat.le_of_dvd hn1 (h ▸ dvd_mul_right _ _)).trans hnX⟩,
          ⟨hd2, (Nat.le_of_dvd hn1 (h ▸ dvd_mul_left _ _)).trans hnX⟩⟩,h⟩
    rw [he, Nat.sum_divisorsAntidiagonal (fun d e => f d*f e)]
    calc
      _ = ∑ _d ∈ n.divisors, (n.divisors.card : ℝ)^j/n := by simp [pow_succ, div_eq_mul_inv]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro d hdn
        have h := Nat.mul_div_cancel' (Nat.mem_divisors.mp hdn).1
        have ht : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (n/d).divisors.card := by
          exact_mod_cast (h ▸ divisors_card_mul_le d (n/d))
        unfold f
        rw [div_mul_div_comm, ←Nat.cast_mul, h, ←mul_pow]
        gcongr
  change _ ≤ (∑ n ∈ U, f n)^2
  apply (sum_le_sum hd).trans
  rw [sum_fiberwise_eq_sum_filter]
  calc
    _ ≤ ∑ p ∈ U ×ˢ U, f p.1 * f p.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => mul_nonneg (hf _) (hf _))
    _ = _ := by rw [sum_product, sq, sum_mul]; simp_rw [mul_sum]

theorem harmonic_moments (X j : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^j / n) ≤ (1 + Real.log X)^(2^j) := by
  induction j with
  | zero => simpa using harmonic_sum_le X hX
  | succ j ih =>
    apply (harmonic_step X j).trans
    rw [pow_succ 2 j, pow_mul]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) ih 2

theorem unweighted_moments (X j : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^j) ≤ X * (1 + Real.log X)^(2^j) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_moments X j hX) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [← mul_div_assoc, le_div_iff₀ hn0]
  calc
    _ ≤ (n.divisors.card : ℝ)^j * X := by gcongr; exact_mod_cast (mem_Icc.mp hn).2
    _ = _ := mul_comm _ _

end Task3Boundary
end

section
namespace Task3Boundary

open Finset Task3HB

noncomputable section

def L (H : ℕ) : ℝ := 1 + Real.log H
def tau (n : ℕ) : ℝ := n.divisors.card

theorem one_le_L (H : ℕ) (hH : 1 ≤ H) : 1 ≤ L H := by
  have := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)
  unfold L
  linarith

theorem reciprocal_polylog (H J : ℕ) (hH : 1 ≤ H) (R : Finset ℕ) (c : ℕ → ℝ)
    (hr : R ⊆ Icc 1 H) (hc : ∀ r ∈ R, |c r| ≤ (J+1 : ℝ)*(tau r)^J) :
    ∑ r ∈ R, |c r| / r.totient ≤ (J+1 : ℝ)*(L H)^(2^(J+1)) := by
  calc
    _ ≤ ∑ r ∈ R, (J+1 : ℝ) * ((tau r)^(J+1) / r) := by
      apply sum_le_sum
      intro r hm
      have hr0 := (mem_Icc.mp (hr hm)).1
      have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr0
      have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
      have he : (r : ℝ) ≤ tau r * r.totient := by unfold tau; exact_mod_cast le_divisorCard_mul_totient r
      calc
        _ ≤ |c r| * tau r / r := by
          apply (div_le_div_iff₀ hφ hrr).mpr
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (abs_nonneg (c r))
        _ ≤ ((J+1 : ℝ) * tau r ^ J) * tau r / r := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc r hm) (Nat.cast_nonneg _)) hrr.le
        _ = _ := by ring
    _ ≤ (J+1 : ℝ) * ∑ r ∈ Icc 1 H, tau r ^ (J+1) / r := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hr (fun r _ _ => by unfold tau; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_moments H (J+1) hH) (by positivity)

theorem kernel_point (H J n : ℕ) (hn : n < H) (R : Finset ℕ) (c : ℕ → ℝ)
    (hr : R ⊆ Icc 1 H) (hc : ∀ r ∈ R, |c r| ≤ (J+1 : ℝ)*(tau r)^J) :
    |combinedKernel H R c n| ≤ (J+1 : ℝ)*(tau (H-n)^(J+1) + (L H)^(2^(J+1))) := by
  let V := R.filter (fun r => Odd n ∧ n % r = H % r)
  have hv : V ⊆ (H-n).divisors := by
    intro r hm
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hn.le).mp (mem_filter.mp hm).2.2,
      Nat.sub_ne_zero_of_lt hn⟩
  have hs : |∑ r ∈ V, c r| ≤ (J+1 : ℝ) * tau (H-n)^(J+1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ V, (J+1 : ℝ) * tau (H-n)^J := by
        apply sum_le_sum
        intro r hm
        apply (hc r (mem_filter.mp hm).1).trans
        have hd := Nat.mem_divisors.mp (hv hm)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hd.2 hd.1))) J) (by positivity)
      _ = V.card * ((J+1 : ℝ) * tau (H-n)^J) := by simp
      _ ≤ tau (H-n) * ((J+1 : ℝ) * tau (H-n)^J) := by
        apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hv)) (by unfold tau; positivity)
      _ = _ := by ring
  unfold combinedKernel reducedKernel
  simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, ← sum_filter]
  apply (abs_sub _ _).trans
  rw [mul_add]
  apply add_le_add hs
  apply (abs_sum_le_sum_abs _ _).trans
  have hpos (r : ℕ) : |(r.totient : ℝ)| = r.totient := abs_of_nonneg (Nat.cast_nonneg _)
  simp only [mul_one_div, abs_div, hpos]
  apply le_trans _ (reciprocal_polylog H J (by omega) R c hr hc)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem sparse_moment (H j : ℕ) (hH : 1 ≤ H) (S : Finset ℕ) (v : ℕ → ℕ)
    (hm : ∀ n ∈ S, v n ∈ Icc 1 H) (hi : Set.InjOn v S) :
    (∑ n ∈ S, tau (v n)^j) ≤ Real.sqrt (S.card * (H:ℝ)) * L H ^ (2^(2*j)) := by
  have hs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun n => tau (v n)^j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at hs
  apply hs.trans
  rw [Real.sqrt_mul (Nat.cast_nonneg S.card)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hx : (∑ n ∈ S, tau (v n)^(j*2)) ≤ H * L H ^ (2^(2*j)) := by
    rw [← sum_image (f := fun x => tau x ^ (j*2)) hi]
    apply le_trans _ (unweighted_moments H (2*j) hH)
    rw [mul_comm 2 j]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m h; obtain ⟨n,hh,rfl⟩ := mem_image.mp h; exact hm n hh
    · intro r _ _; unfold tau; positivity
  apply (Real.sqrt_le_sqrt hx).trans
  rw [Real.sqrt_mul (Nat.cast_nonneg H)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h1 : 1 ≤ (L H)^(2^(2*j)) := one_le_pow₀ (one_le_L H hH)
  exact (Real.sqrt_le_left (zero_le_one.trans h1)).mpr (by nlinarith only [h1, sq_nonneg ((L H)^(2^(2*j)) - 1)])

end

end Task3Boundary
end

section
namespace Task3Boundary

open Finset Task3HB

def loss (a J : ℕ) : ℕ :=
  2^(2*(2*a)) + 2^(2*(2*(J+1))) + 2^(J+1) + 2^(2*a)

theorem sparse_absolute (H a J : ℕ) (hH : 1 ≤ H) (S R : Finset ℕ)
    (hs : S ⊆ Ico 1 H) (hr : R ⊆ Icc 1 H) (c f : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hc : ∀ r ∈ R, |c r| ≤ (J+1 : ℝ)*(tau r)^J)
    (hf : ∀ n ∈ S, |f n| ≤ W * tau n ^ a) :
    (∑ n ∈ S, |f n * combinedKernel H R c n|) ≤
      (3 * W * (J+1 : ℝ)) * Real.sqrt (S.card * (H:ℝ)) * (L H)^loss a J := by
  let b := J+1
  let M := Real.sqrt (S.card * (H : ℝ))
  let E := loss a J
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hL := one_le_L H hH
  have hself (j : ℕ) : ∑ n ∈ S, tau n ^ j ≤ M * (L H)^(2^(2*j)) :=
    sparse_moment H j hH S id (fun _ h => Ico_subset_Icc_self (hs h)) (Set.injOn_id _)
  have href (j : ℕ) : ∑ n ∈ S, tau (H-n) ^ j ≤ M * (L H)^(2^(2*j)) := by
    apply sparse_moment H j hH S (fun n => H-n)
    · intro n hn
      have := mem_Ico.mp (hs hn)
      exact mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩
    · intro n hn m hm
      have h1 := mem_Ico.mp (hs hn)
      have h2 := mem_Ico.mp (hs hm)
      dsimp only
      omega
  have bounds (x y z t : ℕ) : x ≤ x+y+z+t ∧ y ≤ x+y+z+t ∧ t+z ≤ x+y+z+t := by omega
  have hE := bounds (2^(2*(2*a))) (2^(2*(2*b))) (2^b) (2^(2*a))
  have hmixed : ∑ n ∈ S, tau n ^ a * tau (H-n)^b ≤ 2*M*(L H)^E := by
    calc
      _ ≤ ∑ n ∈ S, (tau n ^(2*a) + tau (H-n)^(2*b)) := by
        apply sum_le_sum
        intro n _
        simp only [mul_comm 2 a, mul_comm 2 b, pow_mul]
        nlinarith only [sq_nonneg (tau n^a - tau (H-n)^b), sq_nonneg (tau n^a), sq_nonneg (tau (H-n)^b)]
      _ ≤ M*(L H)^E + M*(L H)^E := by
        rw [sum_add_distrib]
        apply add_le_add
        · apply (hself _).trans
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hE.1) hM
        · apply (href _).trans
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hE.2.1) hM
      _ = _ := by ring
  have hmain : (∑ n ∈ S, tau n^a) * (L H)^(2^b) ≤ M * (L H)^E := by
    calc
      _ ≤ (M*(L H)^(2^(2*a))) * (L H)^(2^b) :=
        mul_le_mul_of_nonneg_right (hself _) (pow_nonneg (zero_le_one.trans hL) _)
      _ = M*(L H)^(2^(2*a)+2^b) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hE.2.2) hM
  calc
    _ ≤ ∑ n ∈ S, (W*(J+1 : ℝ)) * (tau n^a * tau (H-n)^b + tau n^a * (L H)^(2^b)) := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul]
      apply (mul_le_mul (hf n hn) (kernel_point H J n (mem_Ico.mp (hs hn)).2 R c hr hc)
        (abs_nonneg _) (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))).trans_eq
      dsimp only [b]
      ring
    _ = (W*(J+1 : ℝ)) * ((∑ n ∈ S, tau n^a * tau (H-n)^b) + (∑ n ∈ S, tau n^a) * (L H)^(2^b)) := by
      rw [← mul_sum, sum_add_distrib, sum_mul]
    _ ≤ (W*(J+1 : ℝ)) * (2*M*(L H)^E + M*(L H)^E) :=
      mul_le_mul_of_nonneg_left (add_le_add hmixed hmain) (by positivity)
    _ = _ := by dsimp [M,E]; ring

theorem sparse_centered (H a J : ℕ) (hH : 1 ≤ H) (S R : Finset ℕ)
    (hs : S ⊆ Ico 1 H) (hr : R ⊆ Icc 1 H) (c f : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hc : ∀ r ∈ R, |c r| ≤ (J+1 : ℝ)*(tau r)^J)
    (hf : ∀ n ∈ S, |f n| ≤ W * tau n ^ a) :
    |∑ n ∈ S, f n * combinedKernel H R c n| ≤
      (3 * W * (J+1 : ℝ)) * Real.sqrt (S.card * (H:ℝ)) * (L H)^loss a J := by
  exact (abs_sum_le_sum_abs _ _).trans (sparse_absolute H a J hH S R hs hr c f W hW hc hf)

end Task3Boundary
end

section
namespace Task3.Boxes

open Finset Dyadic2k Task3Boundary Task3HB
noncomputable section

def depth (k b : ℕ) := b*(Nat.log 2 (k+1)+1)

theorem depth_pays (k b : ℕ) : (L (height k))^b ≤ (2:ℝ)^depth k b := by
  have hl : L (height k) ≤ (k:ℝ)+1 := by
    unfold L height
    push_cast
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k : (0:ℝ)≤k)]
  have ha : (k:ℝ)+1 ≤ (2:ℝ)^(Nat.log 2 (k+1)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (k+1)).le
  rw [depth,mul_comm b, pow_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_L _ Nat.one_le_two_pow)) (hl.trans ha) b

theorem retained_size (k b M : ℕ) (hk : 2^(M*b) ≤ k+1) :
    (w k ^ depth k b)^M ≤ height k := by
  let t := 16+Nat.log 2 (k+1)
  have hh : M*b ≤ Nat.log 2 (k+1) := Nat.le_log_of_pow_le (by decide) hk
  have hmul : b*(Nat.log 2 (k+1)+1)*M ≤ t^2 := by
    rw [show b*(Nat.log 2 (k+1)+1)*M = (M*b)*(Nat.log 2 (k+1)+1) by ring,pow_two]
    apply Nat.mul_le_mul <;> dsimp [t] <;> omega
  have he := (Nat.mul_le_mul_left (k/t^2) hmul).trans (Nat.div_mul_le_self k (t^2))
  change ((2^(k/t^2))^(b*(Nat.log 2 (k+1)+1)))^M ≤ 2^k
  rw [← pow_mul,← pow_mul,Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_assoc] using he)

theorem truncation_on_progressions (k a J A P : ℕ) (hP : P ≠ 0)
    (S R : Finset ℕ) (hs : S ⊆ Ico 1 (height k)) (hr : R ⊆ Icc 1 (height k))
    (c f : ℕ → ℝ) (v : ℕ → ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hc : ∀ r ∈ R, |c r| ≤ (J+1:ℝ)*(tau r)^J)
    (hf : ∀ n ∈ S, |f n| ≤ W*(tau n)^a) (hv : ∀ n ∈ S, v n ∣ n) :
    let t := depth k (loss (a+2) J+A)
    |∑ n ∈ S, (f n * ((Bonferroni.indicator P (v n) - Bonferroni.trunc P t (v n) : ℤ):ℝ)) *
      combinedKernel (height k) R c n| ≤ (3*W*(J+1:ℝ))*(height k:ℝ)/(L (height k))^A := by
  intro t
  let H := height k
  let U := (2:ℝ)^t
  have hU : 0 < U := by dsimp [U]; positivity
  have hL : 0 < L H := zero_lt_one.trans_le (one_le_L _ Nat.one_le_two_pow)
  let g := fun n => f n * ((Bonferroni.indicator P (v n) - Bonferroni.trunc P t (v n) : ℤ):ℝ)
  have hg (n : ℕ) (hn : n ∈ S) : |g n| ≤ (W/U)*(tau n)^(a+2) := by
    have hpos := (mem_Ico.mp (hs hn)).1
    have hd := Bonferroni.pointwise_tau_remainder_of_dvd (Nat.ne_of_gt hpos) (hv n hn) hP t
    unfold g
    rw [abs_mul]
    calc
      _ ≤ (W*(tau n)^a)*((tau n)^2/U) :=
        mul_le_mul (hf n hn) hd (abs_nonneg _) (mul_nonneg hW (pow_nonneg (Nat.cast_nonneg _) _))
      _ = _ := by rw [pow_add]; ring
  apply (sparse_centered H (a+2) J Nat.one_le_two_pow S R hs hr c g (W/U)
    (div_nonneg hW hU.le) hc hg).trans
  have hcard : S.card ≤ H := (card_le_card hs).trans (by simp [H])
  have hh : Real.sqrt (S.card*(H:ℝ)) ≤ H := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
  have hp : (L H)^loss (a+2) J * (L H)^A ≤ U := by
    simpa only [pow_add] using depth_pays k (loss (a+2) J+A)
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  calc
    _ ≤ (3*(W/U)*(J+1:ℝ))*(H:ℝ)*(L H)^loss (a+2) J*(L H)^A := by gcongr
    _ = ((3*W*(J+1:ℝ))*(H:ℝ)/U)*((L H)^loss (a+2) J*(L H)^A) := by ring
    _ ≤ ((3*W*(J+1:ℝ))*(H:ℝ)/U)*U := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := div_mul_cancel₀ _ hU.ne'

end
end Task3.Boxes
end

section
namespace Task3.R2Rows

open Finset Task3HB Task3Boundary Task3.Boxes Dyadic2k
noncomputable section

theorem word_le (H y j n : ℕ) (i : slots j) (hn : 0 < n) (hH : n ≤ H) :
    |word y j i n| ≤ L H := by
  have h₁ := one_le_L H (hn.trans_le hH)
  rcases i with t | (s | t)
  · change |Real.log n| ≤ L H
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (Real.log_nonneg hn')]
    have hh := Real.log_le_log (zero_lt_one.trans_le hn') (Nat.cast_le.mpr hH)
    unfold L
    linarith
  · change |if n ≤ y then (ArithmeticFunction.moebius n : ℝ) else 0| ≤ _
    split
    · exact le_trans (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)) :
          |(ArithmeticFunction.moebius n : ℝ)| ≤ 1) h₁
    · simpa using zero_le_one.trans h₁
  · have h : ArithmeticFunction.zeta n = 1 := ArithmeticFunction.zeta_apply_ne hn.ne'
    simpa [word,h] using h₁

theorem convolution_majorant {H b : ℕ} {L₀ C : ℝ} (hL : 0 ≤ L₀) (hC : 0 ≤ C)
    (f g : Arith)
    (hf : ∀ n, 0 < n → n ≤ H → |f n| ≤ L₀)
    (hg : ∀ n, 0 < n → n ≤ H → |g n| ≤ C * tau n ^ b)
    (n : ℕ) (hn : 0 < n) (hnH : n ≤ H) :
    |(f*g) n| ≤ (L₀*C) * tau n ^ (b+1) := by
  rw [ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _u ∈ n.divisorsAntidiagonal, L₀*(C*tau n^b) := by
      apply sum_le_sum
      intro u hu
      have h1 := Nat.fst_mem_divisors_of_mem_antidiagonal hu
      have h2 := Nat.snd_mem_divisors_of_mem_antidiagonal hu
      have ht : tau u.2 ≤ tau n := by
        unfold tau
        exact_mod_cast Task3.Bonferroni.tau_mono_dvd hn.ne' (Nat.mem_divisors.mp h2).1
      rw [abs_mul]
      apply mul_le_mul (hf _ (Nat.pos_of_mem_divisors h1) ((Nat.divisor_le h1).trans hnH)) _ (abs_nonneg _) hL
      exact (hg _ (Nat.pos_of_mem_divisors h2) ((Nat.divisor_le h2).trans hnH)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht b) hC)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => L₀*(C*tau n^b))]
      simp only [sum_const,nsmul_eq_mul,pow_succ,tau]
      ring

theorem box_majorant (H y j k : ℕ) (d : slots j → Fin (k+1)) (n : ℕ)
    (hn : 0 < n) (hnH : n ≤ H) :
    |box y j k d n| ≤ (L H)^(2*j+2) * (tau n)^(2*j+2) := by
  classical
  have hp (S : Finset (slots j)) : ∀ m, 0 < m → m ≤ H →
      |(∏ i ∈ S, slice (word y j i) (d i).val) m| ≤ (L H)^S.card * tau m^S.card := by
    induction S using Finset.induction_on with
    | empty =>
      intro m _ _
      by_cases h : m = 1 <;> simp [h]
    | insert a S ha ih =>
      intro m hm hmH
      rw [prod_insert ha,card_insert_of_notMem ha,pow_succ (L H)]
      rw [mul_comm ((L H)^S.card)]
      have hL := zero_le_one.trans (one_le_L H (hm.trans_le hmH))
      apply convolution_majorant hL (pow_nonneg hL _) _ _ _ ih m hm hmH
      intro v hv hvH
      change |if Nat.log 2 v = _ then _ else 0| ≤ _
      split
      · exact word_le H y j v a hv hvH
      · simpa using hL
  have hcard : (univ : Finset (slots j)).card = 2*j+2 := by
    simp [slots]; omega
  simpa only [Task3.Boxes.box,hcard] using hp univ n hn hnH

theorem box_truncation (k j J A P : ℕ) (hP : P ≠ 0) (d : slots j → Fin (k+1))
    (R : Finset ℕ) (hr : R ⊆ Icc 1 (height k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ R, |c r| ≤ (J+1:ℝ)*(tau r)^J) (y : ℕ) :
    let H := height k
    let z := 2*j+2
    let t := depth k (loss (z+2) J+A)
    |test H (combinedKernel H R c) (sift P (box y j k d)) -
     test H (combinedKernel H R c) (fun n => box y j k d n * (Task3.Bonferroni.trunc P t n : ℝ))| ≤
     (3*(L H)^z*(J+1:ℝ))*(H:ℝ)/(L H)^A := by
  dsimp only
  let H := height k
  let z := 2*j+2
  let t := depth k (loss (z+2) J+A)
  have h := truncation_on_progressions k z J A P hP (Ico 1 H) R (Subset.rfl) hr c
    (fun n => box y j k d n) id ((L H)^z)
    (pow_nonneg (zero_le_one.trans (one_le_L H Nat.one_le_two_pow)) _) hc
    (fun n hn => box_majorant H y j k d n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2.le)
    (fun n _ => dvd_refl n)
  apply le_trans _ h
  apply le_of_eq
  congr 1
  unfold test
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  dsimp only [id, z]
  by_cases hp : n.Coprime P
  · have h₁ : sift P (Task3.Boxes.box y j k d) n = Task3.Boxes.box y j k d n := ite_eq_left hp
    have h₂ : Task3.Bonferroni.indicator P n = 1 := ite_eq_left hp
    rw [h₁,h₂,Int.cast_sub,Int.cast_one]
    ring
  · have h₁ : sift P (Task3.Boxes.box y j k d) n = 0 := ite_eq_right hp
    have h₂ : Task3.Bonferroni.indicator P n = 0 := ite_eq_right hp
    rw [h₁,h₂,Int.cast_sub,Int.cast_zero]
    ring

open scoped Pointwise

theorem interval_multiples_sum (a b t : ℕ) (ht : 0 < t) (F : ℕ → ℝ) :
    (∑ m ∈ (Ico a b).filter (fun m => t ∣ m), F m) =
      ∑ v ∈ Ico (a ⌈/⌉ t) (b ⌈/⌉ t), F (t*v) := by
  classical
  symm
  apply sum_nbij' (fun v => t*v) (fun m => m/t)
  · intro v hv
    obtain ⟨hl,hu⟩ := mem_Ico.mp hv
    have h' : t*v < b := by
      by_contra! hh
      exact hu.not_ge ((ceilDiv_le_iff_le_mul ht).mpr hh)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(ceilDiv_le_iff_le_mul ht).mp hl,h'⟩,dvd_mul_right t v⟩
  · intro m hm
    obtain ⟨hh,hd⟩ := mem_filter.mp hm
    have he : t*(m/t) = m := Nat.mul_div_cancel' hd
    refine mem_Ico.mpr ⟨(ceilDiv_le_iff_le_mul ht).mpr (he.symm ▸ (mem_Ico.mp hh).1),?_⟩
    by_contra! hu
    exact (mem_Ico.mp hh).2.not_ge (he ▸ (ceilDiv_le_iff_le_mul ht).mp hu)
  · intro v _
    exact Nat.mul_div_cancel_left v ht
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro _ _
    rfl

theorem retained_row_abel (H e r a b t : ℕ) (ht : 0 < t) (hr : Odd r)
    (hH : H.Coprime r) (F : ℕ → ℝ) (hF : Monotone F) (hF₀ : ∀ m, 0 ≤ F m) :
    |∑ m ∈ (Ico a b).filter (fun m => t ∣ m), F m * reducedKernel H r (e*m)| ≤
      4 * F (t*(b ⌈/⌉ t)) := by
  rw [interval_multiples_sum _ _ _ ht]
  have heq (v : ℕ) : reducedKernel H r (e*(t*v)) = Task3Disp.productKernel H (e*t) r v := by
    rw [← mul_assoc]
    unfold reducedKernel Task3Disp.productKernel
    split_ifs <;> simp
  simp_rw [heq]
  exact Task3Disp.typeI_abel H (e*t) r _ _ hr hH (fun v => F (t*v))
    (fun u v huv => hF (Nat.mul_le_mul_left t huv)) (fun v => hF₀ _)

theorem product_divisor_test (d e m : ℕ) (hd : 0 < d) :
    d ∣ e*m ↔ d / d.gcd e ∣ m := by
  let g := d.gcd e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have h₁ : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g*(e/g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp : (d/g).Coprime (e/g) := Nat.coprime_div_gcd_div_gcd hg
  calc
    d ∣ e*m ↔ g*(d/g) ∣ g*((e/g)*m) := by rw [← mul_assoc, h₁, h₂]
    _ ↔ (d/g) ∣ m := (Nat.mul_dvd_mul_iff_left hg).trans hp.dvd_mul_left

theorem product_divisor_row (H e r a b d : ℕ) (hd : 0 < d) (hr : Odd r)
    (hH : H.Coprime r) (F : ℕ → ℝ) (hF : Monotone F) (hF₀ : ∀ m, 0 ≤ F m) :
    |∑ m ∈ (Ico a b).filter (fun m => d ∣ e*m), F m * reducedKernel H r (e*m)| ≤ 4 * F b := by
  let t := d / d.gcd e
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)
  have heq : (Ico a b).filter (fun m => d ∣ e*m) = (Ico a b).filter (fun m => t ∣ m) :=
    filter_congr (fun m _ => product_divisor_test d e m hd)
  rw [heq]
  let G := fun m => F (min m b)
  have hg := retained_row_abel H e r a b t ht hr hH G
    (fun _ _ huv => hF (min_le_min_right _ huv)) (fun _ => hF₀ _)
  apply le_trans _ (hg.trans (mul_le_mul_of_nonneg_left (hF (min_le_right _ _)) (by norm_num)))
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun m hm => by
    dsimp [G]
    rw [min_eq_left (mem_Ico.mp (mem_filter.mp hm).1).2.le]

theorem retained_layer_card (P w t j : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w) (hj : j ≤ t) :
    (P.primeFactors.powersetCard j).card ≤ w^t := by
  let S := P.primeFactors.powersetCard j
  let val := Task3.Bonferroni.divisor
  have eqpr (s : Finset ℕ) (hs : s ∈ S) : (val s).primeFactors = s :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hs).1 hp))
  have hinj : Set.InjOn val S := by
    intro s hs u hu he
    rw [← eqpr s hs,← eqpr u hu,he]
  have hsub : S.image val ⊆ Icc 1 (w^t) := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    refine mem_Icc.mpr ⟨?_,Task3.Bonferroni.divisor_le_pow hw hP hj hs⟩
    change 0 < ∏ p ∈ s, p
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hs).1 hp)).pos
  simpa [card_image_of_injOn hinj, S] using card_le_card hsub

theorem truncated_typeI_row (H e r a b P w t : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w) (hr : Odd r) (hH : H.Coprime r)
    (F : ℕ → ℝ) (hF : Monotone F) (hF₀ : ∀ m, 0 ≤ F m) :
    |∑ m ∈ Ico a b, (Task3.Bonferroni.trunc P t (e*m) : ℝ) *
       (F m * reducedKernel H r (e*m))| ≤ (t+1:ℝ) * (w:ℝ)^t * (4*F b) := by
  let K := fun m => F m * reducedKernel H r (e*m)
  have expn (n : ℕ) :
      (Task3.Bonferroni.trunc P t n : ℝ) =
      ∑ j ∈ range (t+1), ∑ s ∈ P.primeFactors.powersetCard j,
        if Task3.Bonferroni.divisor s ∣ n then (-1:ℝ)^j else 0 := by
    rw [Task3.Bonferroni.trunc_eq_signed_layers]
    push_cast
    rfl
  change |∑ m ∈ Ico a b, (Task3.Bonferroni.trunc P t (e*m) : ℝ)*K m| ≤ _
  simp_rw [expn, sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (t+1), (w:ℝ)^t * (4*F b) := by
      apply sum_le_sum
      intro j hj
      have hjt := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [sum_comm]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _s ∈ P.primeFactors.powersetCard j, 4*F b := by
          apply sum_le_sum
          intro s hs
          have hd : 0 < Task3.Bonferroni.divisor s := Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hs).1 hp)).pos
          simp_rw [ite_mul,zero_mul,← sum_filter,← mul_sum,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          exact product_divisor_row H e r a b _ hd hr hH F hF hF₀
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (hF₀ b))
          exact_mod_cast retained_layer_card P w t j hw hP hjt
    _ = _ := by simp; ring

theorem antidiagonal_rows (H : ℕ) (V : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ico 1 H, ∑ z ∈ n.divisorsAntidiagonal, V z.1 z.2) =
      ∑ e ∈ Ico 1 H, ∑ m ∈ Ico 1 (H ⌈/⌉ e), V e m := by
  classical
  rw [sum_sigma' (Ico 1 H) (fun n => n.divisorsAntidiagonal) (fun _ z => V z.1 z.2),
    sum_sigma' (Ico 1 H) (fun e => Ico 1 (H ⌈/⌉ e)) V]
  apply sum_nbij' (fun z => ⟨z.2.1,z.2.2⟩) (fun z => ⟨z.1*z.2,z.1,z.2⟩)
  · intro z hz
    obtain ⟨hn,hp⟩ := mem_sigma.mp hz
    have he := Nat.fst_mem_divisors_of_mem_antidiagonal hp
    have hm := Nat.snd_mem_divisors_of_mem_antidiagonal hp
    have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
    refine mem_sigma.mpr ⟨mem_Ico.mpr ⟨Nat.pos_of_mem_divisors he,
      (Nat.divisor_le he).trans_lt (mem_Ico.mp hn).2⟩,mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hm,?_⟩⟩
    by_contra! hc
    exact (mem_Ico.mp hn).2.not_ge (hp' ▸ (ceilDiv_le_iff_le_mul (Nat.pos_of_mem_divisors he)).mp hc)
  · intro z hz
    obtain ⟨he,hm⟩ := mem_sigma.mp hz
    have ep := (mem_Ico.mp he).1
    have mp := (mem_Ico.mp hm).1
    have hv : 0 < z.1*z.2 := Nat.mul_pos ep mp
    refine mem_sigma.mpr ⟨mem_Ico.mpr ⟨hv,?_⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hv.ne'⟩⟩
    by_contra! hc
    exact (mem_Ico.mp hm).2.not_ge ((ceilDiv_le_iff_le_mul ep).mpr hc)
  · rintro ⟨n,e,m⟩ hz
    have hh := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    dsimp only at hh ⊢
    rw [hh]
  · intro _ _
    rfl
  · intro _ _
    rfl

theorem truncated_convolution (H r P w t a b : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w) (hr : Odd r) (hH : H.Coprime r)
    (g f : Arith) (F : ℕ → ℝ) (hF : Monotone F) (hF₀ : ∀ m, 0 ≤ F m)
    (hlong : ∀ m, 0 < m → f m = if m ∈ Ico a b then F m else 0) :
    |test H (reducedKernel H r) (fun n => (g*f) n * (Task3.Bonferroni.trunc P t n : ℝ))| ≤
      (∑ e ∈ Ico 1 H, |g e|) * ((t+1:ℝ)*(w:ℝ)^t*(4*F b)) := by
  let V := fun e m => g e * ((Task3.Bonferroni.trunc P t (e*m) : ℝ) *
    ((f m) * reducedKernel H r (e*m)))
  have heq : test H (reducedKernel H r) (fun n => (g*f) n * (Task3.Bonferroni.trunc P t n : ℝ)) =
      ∑ e ∈ Ico 1 H, ∑ m ∈ Ico 1 (H ⌈/⌉ e), V e m := by
    rw [← antidiagonal_rows]
    unfold test
    apply sum_congr rfl
    intro n _
    dsimp only
    rw [ArithmeticFunction.mul_apply,sum_mul,mul_sum]
    apply sum_congr rfl
    intro z hz
    dsimp [V]
    rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
    ring
  rw [heq,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  dsimp only [V]
  rw [← mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let S := Ico 1 (H ⌈/⌉ e)
  have hI : S.filter (fun m => m ∈ Ico a b) = Ico (max 1 a) (min (H ⌈/⌉ e) b) := by
    ext m; simp [S, Nat.max_le]; omega
  have hrow : (∑ m ∈ S, (Task3.Bonferroni.trunc P t (e*m) : ℝ)*(f m*reducedKernel H r (e*m))) =
    ∑ m ∈ Ico (max 1 a) (min (H ⌈/⌉ e) b), (Task3.Bonferroni.trunc P t (e*m) : ℝ)*
      (F m*reducedKernel H r (e*m)) := by
    rw [← hI,sum_filter]
    apply sum_congr rfl
    intro m hm
    rw [hlong m (mem_Ico.mp hm).1]
    split <;> simp_all
  rw [hrow]
  apply (truncated_typeI_row H e r _ _ P w t hw hP hr hH F hF hF₀).trans
  gcongr
  exact hF (min_le_right _ _)

def rest (y j k : ℕ) (d : slots j → Fin (k+1)) (i : slots j) : Arith :=
  ∏ v ∈ ({i}ᶜ : Finset (slots j)), Task3.Boxes.slice (word y j v) (d v).val

theorem smooth_slot_truncated_box (H y j k P w t r : ℕ) (d : slots j → Fin (k+1))
    (i : slots j) (hw : 0 < w) (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (hr : Odd r) (hH : H.Coprime r) (F : ℕ → ℝ) (hF : Monotone F)
    (hF₀ : ∀ m, 0 ≤ F m) (hf : ∀ m, 0 < m → word y j i m = F m) :
    |test H (reducedKernel H r) (fun n =>
      Task3.Boxes.box y j k d n * (Task3.Bonferroni.trunc P t n : ℝ))| ≤
      (∑ e ∈ Ico 1 H, |rest y j k d i e|) *
      ((t+1:ℝ)*(w:ℝ)^t*(4*F (2^((d i).val+1)))) := by
  classical
  have heq : Task3.Boxes.box y j k d = rest y j k d i * Task3.Boxes.slice (word y j i) (d i).val := by
    simpa only [rest, prod_singleton,mul_comm] using box_split y j k d {i}
  rw [heq]
  apply truncated_convolution H r P w t (2^(d i).val) _ hw hP hr hH _ _ F hF hF₀
  intro m hm
  have hmem : Nat.log 2 m = (d i).val ↔ m ∈ Ico (2^(d i).val) (2^((d i).val+1)) :=
    (Nat.log_eq_iff (b := 2) (Or.inr ⟨by decide,hm.ne'⟩)).trans mem_Ico.symm
  change (if Nat.log 2 m = (d i).val then _ else 0) = _
  split
  · next h => rw [ite_eq_left (hmem.mp h),hf m hm]
  · next h => rw [ite_eq_right (hmem.not.mp h)]

end
end Task3.R2Rows
end

section
namespace Task3.Ranges

theorem fixed_level_margins :
    let s : ℚ := 7/64
    let t : ℚ := 1121/2000
    let b : ℚ := 439/1000
    (4-4*s)/(7-6*s) = 114/203 ∧ (114/203:ℚ)-14/25 = 8/5075 ∧
    (∀ ν : ℚ, 1/3 ≤ ν → ν ≤ 1/2 →
      332/1000 ≤ ν-1/8000 ∧ ν-1/8000 ≤ 14/25 ∧ 14/25-ν+1/8000 ≤ t-ν) ∧
    (∀ ν : ℚ, 1/3 ≤ ν → ν ≤ b →
      1/2000 ≤ 1-ν-t ∧ 31/600 ≤ 2-4*s*ν-5*t+3*ν ∧ 137/1500 ≤ 2-4*t+ν) ∧
    (∀ ν : ℚ, b ≤ ν → ν ≤ 1/2 →
      71/12800 ≤ 1-s*(4*ν-2*t)-4*t+3*ν ∧ 151/4000 ≤ 1-5*t/2+ν) := by
  dsimp only
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · intro ν h₁ h₂; exact ⟨by linarith,by linarith,by linarith⟩
  · intro ν h₁ h₂; exact ⟨by linarith,by linarith,by linarith⟩
  · intro ν h₁ h₂; exact ⟨by linarith,by linarith⟩

end Task3.Ranges
end

section
namespace Task3.R2Boxes

open Finset Task3.Boxes Task3HB

def smoothSlot {j : ℕ} : slots j → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def oneSmooth {j : ℕ} (k : ℕ) (d : slots j → ℕ) : Prop :=
  ∃ i, smoothSlot i ∧ 100 * (∑ z, d z) ≤ 100 * d i + 43 * k

def twoSmooth {j : ℕ} (k : ℕ) (d : slots j → ℕ) : Prop :=
  ∃ i l, i ≠ l ∧ smoothSlot i ∧ smoothSlot l ∧
    20 * (∑ z, d z) ≤ 20 * (d i + d l) + 3 * k

theorem elementary_margins :
    1 - (43/100 : ℚ) - 1/1000 - 14/25 = 9/1000 ∧
    1 - (3/20 : ℚ) - 2/1000 - (3/2)*(14/25) = 1/125 := by norm_num

def lowerLedger (ν : ℚ) : Prop :=
  ν ≤ 439/1000 ∧
  1/2000 ≤ 1-ν-1121/2000 ∧
  31/600 ≤ 2-4*(7/64)*ν-5*(1121/2000)+3*ν ∧
  137/1500 ≤ 2-4*(1121/2000)+ν

def upperLedger (ν : ℚ) : Prop :=
  439/1000 < ν ∧
  71/12800 ≤ 1-(7/64)*(4*ν-2*(1121/2000))-4*(1121/2000)+3*ν ∧
  151/4000 ≤ 1-5*(1121/2000)/2+ν

def splitAt (ratio ν : ℚ) : ℚ := ratio*(ν-1/8000)

def columnsFit (ratio ν : ℚ) : Prop :=
  332/1000 ≤ splitAt ratio ν ∧ splitAt ratio ν ≤ 14/25 ∧
    14/25 - splitAt ratio ν ≤ ratio*(1121/2000-ν-43517/127992000)

theorem columns_fit {ratio ν : ℚ} (h₀ : 15999/16000 ≤ ratio) (h₁ : ratio ≤ 1)
    (hv₀ : 1/3 ≤ ν) (hv₁ : ν ≤ 1/2) : columnsFit ratio ν := by
  have hl : 0 ≤ ratio := by linarith
  have hv : 0 ≤ ν - 1/8000 := by linarith
  refine ⟨?_,?_,?_⟩
  · change 332/1000 ≤ ratio*(ν-1/8000)
    calc
      _ ≤ (15999/16000 : ℚ)*(1/3-1/8000) := by norm_num
      _ ≤ _ := mul_le_mul h₀ (by linarith) (by norm_num) hl
  · change ratio*(ν-1/8000) ≤ 14/25
    calc
      _ ≤ (1 : ℚ)*(1/2-1/8000) := mul_le_mul h₁ (by linarith) hv (by norm_num)
      _ ≤ _ := by norm_num
  · change 14/25 - ratio*(ν-1/8000) ≤ _
    have e := mul_le_mul_of_nonneg_right h₀
      (by norm_num : (0 : ℚ) ≤ 1121/2000-1/8000-43517/127992000)
    linarith only [e]

theorem ledger_cover {ν : ℚ} (hv₀ : 1/3 ≤ ν) (hv₁ : ν ≤ 1/2) :
    lowerLedger ν ∨ upperLedger ν := by
  obtain ⟨_,_,_,lo,hi⟩ := Task3.Ranges.fixed_level_margins
  by_cases h : ν ≤ 439/1000
  · exact Or.inl ⟨h, lo ν hv₀ h⟩
  · exact Or.inr ⟨lt_of_not_ge h, hi ν (le_of_not_ge h) hv₁⟩

theorem partition {j k : ℕ} (d : slots j → ℕ) (hk : 0 < k)
    (hl : 15999*k ≤ 16000*∑ i, d i) (hu : (∑ i, d i) ≤ k)
    (hm : ∀ i, ¬smoothSlot i → 4*d i ≤ k) :
    (oneSmooth k d ∧ (9/1000 : ℚ) ≤ 1-43/100-1/1000-14/25) ∨
    (¬oneSmooth k d ∧ twoSmooth k d ∧
      (1/125 : ℚ) ≤ 1-3/20-2/1000-(3/2)*(14/25)) ∨
    (¬oneSmooth k d ∧ ¬twoSmooth k d ∧ ∃ s : Finset (slots j),
      let L := ∑ i, d i
      let N := ∑ i ∈ s, d i
      let ν := (N : ℚ)/L
      let ratio := (L : ℚ)/k
      L ≤ 3*N ∧ 2*N ≤ L ∧ 1/3 ≤ ν ∧ ν ≤ 1/2 ∧
        columnsFit ratio ν ∧ (lowerLedger ν ∨ upperLedger ν)) := by
  classical
  by_cases h₁ : oneSmooth k d
  · exact Or.inl ⟨h₁, elementary_margins.1.ge⟩
  by_cases h₂ : twoSmooth k d
  · exact Or.inr (Or.inl ⟨h₁,h₂,elementary_margins.2.ge⟩)
  refine Or.inr (Or.inr ⟨h₁,h₂,?_⟩)
  let L := ∑ i, d i
  have hL : 0 < L := by dsimp [L]; omega
  have hall (i : slots j) : 3*d i ≤ 2*L := by
    by_cases hi : smoothSlot i
    · have ha : ¬ (100*L ≤ 100*d i+43*k) := fun e => h₁ ⟨i,hi,e⟩
      dsimp only [L] at *
      omega
    · have ha := hm i hi
      dsimp only [L] at *
      omega
  obtain ⟨s,hs,ht⟩ := middle_slots d hall
  refine ⟨s,hs,ht,?_⟩
  let N := ∑ i ∈ s, d i
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hn₁ : (L : ℚ) ≤ 3*N := by exact_mod_cast hs
  have hn₂ : (2 : ℚ)*N ≤ L := by exact_mod_cast ht
  have hv₀ : (1/3 : ℚ) ≤ N/L := (le_div_iff₀ hLq).mpr (by linarith)
  have hv₁ : (N : ℚ)/L ≤ 1/2 := (div_le_iff₀ hLq).mpr (by linarith)
  have hcast : (15999 : ℚ)*k ≤ 16000*L := by exact_mod_cast hl
  have hratio : (15999/16000 : ℚ) ≤ L/k := (le_div_iff₀ hkq).mpr (by linarith)
  have hle : (L : ℚ)/k ≤ 1 := (div_le_iff₀ hkq).mpr (by simpa using (Nat.cast_le.mpr hu : (L:ℚ) ≤ k))
  exact ⟨hv₀,hv₁,columns_fit hratio hle hv₀ hv₁,ledger_cover hv₀ hv₁⟩

end Task3.R2Boxes
end

section
namespace Task3.R2Rows

open Finset Task3HB Task3Boundary Task3.Boxes Task3.R2Boxes Dyadic2k
noncomputable section

def mass (H : ℕ) (g : Arith) : ℝ := ∑ e ∈ Ico 1 H, |g e|

theorem mass_nonneg (H : ℕ) (g : Arith) : 0 ≤ mass H g :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mass_mul (H : ℕ) (g f : Arith) : mass H (g*f) ≤ mass H g * mass H f := by
  unfold mass
  calc
    _ ≤ ∑ n ∈ Ico 1 H, ∑ z ∈ n.divisorsAntidiagonal, |g z.1| * |f z.2| := by
      apply sum_le_sum
      intro n _
      rw [ArithmeticFunction.mul_apply]
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun z : ℕ × ℕ => g z.1 * f z.2) n.divisorsAntidiagonal
    _ ≤ _ := by
      rw [antidiagonal_rows H (fun e m => |g e| * |f m|),sum_mul]
      apply sum_le_sum
      intro e he
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      have ep := (mem_Ico.mp he).1
      apply Ico_subset_Ico le_rfl
      exact (ceilDiv_le_iff_le_mul ep).mpr (by simpa using Nat.mul_le_mul_right H ep)

theorem mass_slice (H y j k : ℕ) (d : slots j → Fin (k+1)) (i : slots j) (hH : 1 ≤ H) :
    mass H (Task3.Boxes.slice (word y j i) (d i).val) ≤ (2:ℝ)^(d i).val * L H := by
  let v := (d i).val
  let S := (Ico 1 H).filter (fun n => Nat.log 2 n = v)
  have hS : S ⊆ Ico (2^v) (2^(v+1)) := by
    intro n hn
    obtain ⟨hh,h⟩ := mem_filter.mp hn
    exact mem_Ico.mpr ((Nat.log_eq_iff (b := 2) (Or.inr ⟨by decide, Nat.ne_of_gt (mem_Ico.mp hh).1⟩)).mp h)
  have heq : mass H (Task3.Boxes.slice (word y j i) v) = ∑ n ∈ S, |word y j i n| := by
    simp only [mass,S,sum_filter,Task3.Boxes.slice,ArithmeticFunction.coe_mk,apply_ite abs,abs_zero]
  rw [heq]
  apply (sum_le_sum (fun n hn => word_le H y j n i (mem_Ico.mp (mem_filter.mp hn).1).1
    (mem_Ico.mp (mem_filter.mp hn).1).2.le)).trans
  simp only [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_L H hH))
  have hh := card_le_card hS
  rw [Nat.card_Ico,pow_succ,Nat.mul_two,Nat.add_sub_cancel_left] at hh
  exact_mod_cast hh

theorem mass_group (H y j k : ℕ) (hH : 1 ≤ H) (d : slots j → Fin (k+1)) (S : Finset (slots j)) :
    mass H (∏ v ∈ S, Task3.Boxes.slice (word y j v) (d v).val) ≤
      (2:ℝ)^(∑ v ∈ S, (d v).val)*(L H)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,card_empty,pow_zero,mul_one]
    unfold mass
    simp [ArithmeticFunction.one_apply,apply_ite abs]
    split <;> norm_num
  | insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha, card_insert_of_notMem ha]
    apply (mass_mul ..).trans
    apply (mul_le_mul (mass_slice H y j k d a hH) ih (mass_nonneg _ _)
      (mul_nonneg (by positivity) (zero_le_one.trans (one_le_L H hH)))).trans_eq
    rw [pow_add,pow_succ (L H)]
    ring

theorem smooth_slot_weight (H y j : ℕ) (hH : 1 ≤ H) (i : slots j) (hi : smoothSlot i) :
    ∃ F : ℕ → ℝ, Monotone F ∧ (∀ m, 0 ≤ F m) ∧
      (∀ m, 0 < m → word y j i m = F m) ∧ ∀ m, m ≤ 2*H → F m ≤ 2 * L H := by
  have hL := one_le_L H hH
  rcases i with t | (u | u)
  · refine ⟨fun m => Real.log m,?_,?_,fun _ _ => rfl,?_⟩
    · apply monotone_nat_of_le_succ
      intro n
      cases n with
      | zero => simp
      | succ n => exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n.succ)
    · intro m
      cases m with
      | zero => simp
      | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    · intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hmp
      · simp; linarith
      · have hh := Real.log_le_log (by exact_mod_cast hmp : (0:ℝ) < m) (by exact_mod_cast hm : (m:ℝ)≤(2*H:ℕ))
        rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast (Nat.ne_of_gt hH))] at hh
        have hl₂ := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
        unfold L at *
        linarith
  · exact False.elim hi
  · refine ⟨fun _ => 1,monotone_const,fun _ => zero_le_one,?_,fun _ _ => by linarith⟩
    intro m hm
    simp [word,ArithmeticFunction.zeta_apply_ne hm.ne']

theorem oneSmooth_truncated (k j y r t : ℕ) (d : slots j → Fin (k+1))
    (hi : oneSmooth k (fun i => (d i).val)) (hr : Odd r) :
    let H := height k
    |test H (reducedKernel H r) (fun n => Task3.Boxes.box y j k d n *
        (Task3.Bonferroni.trunc (smallPrimeProduct k) t n : ℝ))| ≤
      (H:ℝ)^(43/100:ℝ) * (L H)^(2*j+2) * ((t+1:ℝ)*(w k:ℝ)^t*(8*L H)) := by
  intro H
  obtain ⟨i,his,hi⟩ := hi
  let S : Finset (slots j) := {i}ᶜ
  have hlen : 100*(∑ v ∈ S, (d v).val) ≤ 43*k := by
    have hh := sum_add_sum_compl ({i} : Finset (slots j)) (fun v => (d v).val)
    simp only [sum_singleton] at hh
    dsimp only at hi
    dsimp only [S]
    omega
  have hpow : (2:ℝ)^(∑ v ∈ S, (d v).val) ≤ (H:ℝ)^(43/100:ℝ) := by
    change _ ≤ ((2^k:ℕ):ℝ)^(43/100:ℝ)
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := (by exact_mod_cast hlen : (100:ℝ)*↑(∑ v ∈ S, (d v).val) ≤ 43*(k:ℝ))
    linarith
  have hcard : S.card ≤ 2*j+2 := by
    have hx := card_le_card (subset_univ S)
    simpa [slots,show 2*j+2 = 1+(j+1+j) by omega] using hx
  have hL := one_le_L H Nat.one_le_two_pow
  obtain ⟨F,hF,hF₀,hf,hcap⟩ := smooth_slot_weight H y j Nat.one_le_two_pow i his
  apply (smooth_slot_truncated_box H y j k _ (w k) t r d i Nat.one_le_two_pow
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp))
    hr (hr.coprime_two_left.pow_left k) F hF hF₀ hf).trans
  have hrest := (mass_group H y j k Nat.one_le_two_pow d S).trans
    (mul_le_mul hpow (pow_le_pow_right₀ hL hcard) (pow_nonneg (zero_le_one.trans hL) _) (by positivity))
  have he := hcap (2^((d i).val+1)) (show 2^((d i).val+1) ≤ 2*H by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (d i).isLt)))
  apply mul_le_mul hrest _ (by have := hF₀ (2^((d i).val+1)); positivity)
    (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hL) _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem oneSmooth_rough (k j y J A : ℕ) (d : slots j → Fin (k+1))
    (hi : oneSmooth k (fun i => (d i).val))
    (R : Finset ℕ) (hr : R ⊆ Icc 1 (height k)) (hodd : ∀ r ∈ R, Odd r) (c : ℕ → ℝ)
    (hc : ∀ r ∈ R, |c r| ≤ (J+1:ℝ)*(tau r)^J) :
    let H := height k
    let z := 2*j+2
    let t := depth k (loss (z+2) J + A)
    let B := (H:ℝ)^(43/100:ℝ) * (L H)^z * ((t+1:ℝ)*(w k:ℝ)^t*(8*L H))
    |test H (combinedKernel H R c) (sift (smallPrimeProduct k) (Task3.Boxes.box y j k d))| ≤
      (3*(L H)^z*(J+1:ℝ))*(H:ℝ)/(L H)^A + (∑ r ∈ R, |c r|)*B := by
  intro H z t B
  let f := fun n => Task3.Boxes.box y j k d n * (Task3.Bonferroni.trunc (smallPrimeProduct k) t n : ℝ)
  let Y := test H (combinedKernel H R c) f
  let X := test H (combinedKernel H R c) (sift (smallPrimeProduct k) (Task3.Boxes.box y j k d))
  have ht : |X-Y| ≤ (3*(L H)^z*(J+1:ℝ))*(H:ℝ)/(L H)^A :=
    box_truncation k j J A _ (Nat.factorial_ne_zero (w k)) d R hr c hc y
  have hY : |Y| ≤ (∑ r ∈ R, |c r|)*B := by
    dsimp only [Y]
    rw [test_combinedKernel,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro r hr'
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (oneSmooth_truncated k j y r t d hi (hodd r hr')) (abs_nonneg _)
  exact (show |X| ≤ |X-Y| + |Y| by simpa only [sub_add_cancel] using abs_add_le (X-Y) Y).trans
    (add_le_add ht hY)

theorem eventually_absorb (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, C*((k:ℝ)+1)^m ≤ (height k:ℝ)^δ := by
  let a := (2:ℝ)^δ
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hδ
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt m ha).const_mul (C*2^m)
  have h := lim.eventually_lt_const (show (C*2^m)*0 < 1 by simp)
  filter_upwards [h,Filter.eventually_ge_atTop 1] with k hk hk'
  change C*2^m*((k:ℝ)^m / a^k) < 1 at hk
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  have hu : (k:ℝ)+1 ≤ 2*k := by linarith
  have hH : a^k = (height k:ℝ)^δ := by
    dsimp [a,height]
    push_cast
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast_mul (by norm_num), mul_comm]
  rw [← hH]
  have hp := (div_lt_iff₀ (pow_pos (zero_lt_one.trans ha) k)).mp
    (show (C*2^m*(k:ℝ)^m)/a^k < 1 by simpa only [mul_div_assoc] using hk)
  calc
    _ ≤ C*(2*(k:ℝ))^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) hC
    _ ≤ a^k := by rw [mul_pow]; linarith only [hp]

theorem band_weight_cap (k J : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ n ≤ height k, (tau n)^J ≤ C*(height k:ℝ)^(1/1000:ℝ))
    (c : ℕ → ℝ) (hc : ∀ r ∈ band (height k), |c r| ≤ (J+1:ℝ)*(tau r)^J) :
    (∑ r ∈ band (height k), |c r|) ≤
      (J+1:ℝ)*C*(height k:ℝ)^(14/25+1/1000:ℝ) := by
  let H := height k
  have hH : 0 < (H:ℝ) := by exact_mod_cast (Nat.two_pow_pos k)
  have hcard : ((band H).card:ℝ) ≤ (H:ℝ)^(14/25:ℝ) := by
    have h := card_le_card (filter_subset Odd (Ioc ⌊(H:ℝ)^(499/1000:ℝ)⌋₊ ⌊(H:ℝ)^(14/25:ℝ)⌋₊))
    apply (Nat.cast_le.mpr (h.trans (show (Ioc _ _).card ≤ ⌊(H:ℝ)^(14/25:ℝ)⌋₊ by simp))).trans
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ _r ∈ band H, (J+1:ℝ)*(C*(H:ℝ)^(1/1000:ℝ)) := by
      apply sum_le_sum
      intro r hr
      exact (hc r hr).trans (mul_le_mul_of_nonneg_left
        (hcap r (band_bounds Nat.one_le_two_pow hr).2.2) (by positivity))
    _ ≤ (H:ℝ)^(14/25:ℝ)*((J+1:ℝ)*(C*(H:ℝ)^(1/1000:ℝ))) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [Real.rpow_add hH]; ring

theorem retained_cap (k b : ℕ) (hk : 2^(1000*b) ≤ k+1) :
    (w k:ℝ)^(depth k b) ≤ (height k:ℝ)^(1/1000:ℝ) := by
  have h : (((w k:ℝ)^(depth k b))^1000) ≤ (height k:ℝ) := by
    exact_mod_cast retained_size k b 1000 hk
  have h' := Real.rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (1/1000:ℝ))
  rw [← Real.rpow_natCast_mul (by positivity)] at h'
  norm_num only [Nat.cast_ofNat,one_div,mul_inv_cancel₀ (by norm_num : (1000:ℝ) ≠ 0),Real.rpow_one] at h' ⊢
  exact h'

set_option maxHeartbeats 1200000 in

theorem oneSmooth_high_band (j J A : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y, ∀ d : slots j → Fin (k+1),
      oneSmooth k (fun i => (d i).val) → ∀ c : ℕ → ℝ,
      (∀ r ∈ band (height k), |c r| ≤ (J+1:ℝ)*(tau r)^J) →
      |test (height k) (combinedKernel (height k) (band (height k)) c)
         (sift (smallPrimeProduct k) (Task3.Boxes.box y j k d))| ≤
        (3*(J+1:ℝ)+1)*(height k:ℝ)/(L (height k))^A := by
  let z := 2*j+2
  let b := loss (z+2) J + (z+A)
  obtain ⟨C,hC,hτ⟩ := Task3Disp.tau_power_cap J (1/1000) (by norm_num)
  let G := 16*(J+1:ℝ)*C*(b+1:ℝ)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  filter_upwards [eventually_absorb G (1/125) hG (by norm_num) (z+A+2),
    Filter.eventually_ge_atTop (2^(1000*b))] with k hpoly hk
  intro y d hi c hc
  let H := height k
  let T := (k:ℝ)+1
  let t := depth k b
  have hH : 1 ≤ H := Nat.one_le_two_pow
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hL : 0 < L H := zero_lt_one.trans_le (one_le_L H hH)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hLT : L H ≤ T := by
    dsimp only [H,height,T,L]
    push_cast
    rw [Real.log_pow]
    have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hdepth : (t+1:ℝ) ≤ 2*(b+1:ℝ)*T := by
    have hlog : ((Nat.log 2 (k+1)):ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast Nat.log_le_self 2 (k+1)
    dsimp only [t,depth,T]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b : (0:ℝ) ≤ b),
      (Nat.cast_nonneg k : (0:ℝ) ≤ k), (Nat.cast_nonneg b : (0:ℝ) ≤ b),
      mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have hcap := band_weight_cap k J C hC.le (fun n hn => hτ H n hH hn) c hc
  have hret := retained_cap k b (hk.trans (Nat.le_succ _))
  have hR : band H ⊆ Icc 1 H := by
    intro r hr
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simpa using (mem_filter.mp hr).2),
      (band_bounds hH hr).2.2⟩
  apply (oneSmooth_rough k j y J (z+A) d hi (band H) hR (fun _ h => (mem_filter.mp h).2) c hc).trans
  let V := (∑ r ∈ band H, |c r|)*((H:ℝ)^(43/100:ℝ)*(L H)^z*((t+1:ℝ)*(w k:ℝ)^t*(8*L H)))
  have hv : V ≤ (H:ℝ)/(L H)^A := by
    apply (le_div_iff₀ (pow_pos hL A)).mpr
    calc
      V * (L H)^A ≤ ((J+1:ℝ)*C*(H:ℝ)^(14/25+1/1000:ℝ)) *
        ((H:ℝ)^(43/100:ℝ)*T^z*((2*(b+1:ℝ)*T)*(H:ℝ)^(1/1000:ℝ)*(8*T)))*T^A := by
        dsimp only [V]
        gcongr
      _ = (G*T^(z+A+2))*((H:ℝ)^(124/125:ℝ)) := by
        dsimp only [G]
        rw [show (124/125:ℝ) = (14/25+1/1000)+43/100+1/1000 by norm_num,
          Real.rpow_add hHp ((14/25+1/1000)+43/100) (1/1000),
          Real.rpow_add hHp (14/25+1/1000) (43/100),pow_add T (z+A) 2,pow_add T z A]
        ring
      _ ≤ (H:ℝ)^(1/125:ℝ)*(H:ℝ)^(124/125:ℝ) :=
        mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hHp.le _)
      _ = H := by rw [← Real.rpow_add hHp]; norm_num
  have he : (3*(L H)^z*(J+1:ℝ))*(H:ℝ)/(L H)^(z+A) =
      (3*(J+1:ℝ))*(H:ℝ)/(L H)^A := by
    rw [pow_add (L H) z A]
    field_simp
  change (3*(L H)^z*(J+1:ℝ))*(H:ℝ)/(L H)^(z+A) + V ≤ _
  rw [he]
  calc
    _ ≤ (3*(J+1:ℝ))*(H:ℝ)/(L H)^A + (H:ℝ)/(L H)^A := add_le_add le_rfl hv
    _ = (3*(J+1:ℝ)+1)*(H:ℝ)/(L H)^A := by ring

end
end Task3.R2Rows
end

section
namespace Task3.HardAssembly

open Finset Dyadic2k Task3HB Task3.Boxes Task3.FrequencyAssembly Task3Boundary
open Filter
noncomputable section

theorem convolution_divisor_bound {J k : ℕ} {x y : ℝ} {α β : ℕ → ℝ}
    (ha : Split.factor J k x α) (hb : Split.factor J k y β) {r : ℕ} (hr : r ≠ 0) :
    |Split.conv α β r| ≤ ((2*J+1 : ℕ)+1 : ℝ) * (tau r)^(2*J+1) := by
  have ht (m : ℕ) (hm : m ∣ r) : (tau m)^J ≤ (tau r)^J :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hr hm))) _
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ r.divisors, (tau r)^J * (tau r)^J := by
      apply sum_le_sum
      intro d hd
      have h := Nat.dvd_of_mem_divisors hd
      rw [abs_mul]
      exact mul_le_mul ((ha.1 d).trans (ht _ h))
        ((hb.1 _).trans (ht _ ⟨d,(Nat.div_mul_cancel h).symm⟩)) (abs_nonneg _)
        (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (tau r)^(2*J+1) := by simp [tau,pow_succ,two_mul,pow_add]; ring
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _)
      (by have hJ := (Nat.cast_nonneg (2*J+1) : (0:ℝ) ≤ ((2*J+1 : ℕ):ℝ)); linarith)

theorem log_budget (k A : ℕ) :
    (1+(k:ℝ))^A * (Real.log 2)^A ≤ (L (height k))^A := by
  rw [← mul_pow]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  unfold L height
  push_cast
  rw [Real.log_pow]
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

def RemainingFrequencyBound : Prop :=
  DirichletGRHProp → ∀ J A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ,
    ∀ k ≥ K, ∀ j ≤ 3, ∀ d : slots j → Fin (k+1),
      ¬ R2Boxes.oneSmooth k (fun i => (d i).val) →
      ∃ (s : Finset (slots j)) (x : ℝ), 332/1000 ≤ x ∧ x ≤ 14/25 ∧
        ∀ α β, Split.factor J k x α → Split.factor J k (14/25-x) β →
          ‖frequencySum k (level k x) (level k (14/25-x)) α β
            (group (smallPrimeProduct k) k j d s) (group (smallPrimeProduct k) k j d sᶜ)‖ ≤
            C * (height k : ℝ) / (1+(k:ℝ))^A

theorem completed_of_remaining (h : RemainingFrequencyBound) : CompletedBoxBound := by
  intro grh J A
  obtain ⟨C,hC,K,hfreq⟩ := h grh J A
  let J' := 2*J+1
  let B : ℝ := 3*((J':ℝ)+1)+1
  let C' := B / (Real.log 2)^A
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨K',hK'⟩ := eventually_atTop.mp
    ((R2Rows.oneSmooth_high_band 0 J' A).and ((R2Rows.oneSmooth_high_band 1 J' A).and
      ((R2Rows.oneSmooth_high_band 2 J' A).and (R2Rows.oneSmooth_high_band 3 J' A))))
  refine ⟨max C C',hC.trans (le_max_left _ _),max K K',?_⟩
  intro k hk j hj d
  have posH : 0 ≤ (height k : ℝ) := Nat.cast_nonneg _
  have term (D : ℝ) (hd : D ≤ max C C') :
      D*(height k:ℝ)/(1+(k:ℝ))^A ≤ max C C'*(height k:ℝ)/(1+(k:ℝ))^A := by gcongr
  by_cases ho : R2Boxes.oneSmooth k (fun i => (d i).val)
  · let x : ℝ := 14/25
    refine ⟨∅,x,by norm_num [x],le_rfl,?_⟩
    intro α β ha hb
    have hc (r : ℕ) (hr : r ∈ Task3HB.band (height k)) :
        |Split.conv α β r| ≤ ((J':ℝ)+1) * (tau r)^J' :=
      convolution_divisor_bound ha hb (by rintro rfl; simpa using (mem_filter.mp hr).2)
    let y := cutoff (height k) 4
    have hsmall : |test (height k) (combinedKernel (height k) (Task3HB.band (height k)) (Split.conv α β))
        (sift (smallPrimeProduct k) (box y j k d))| ≤ B*(height k:ℝ)/(L (height k))^A := by
      obtain ⟨p₀,p₁,p₂,p₃⟩ := hK' k ((le_max_right _ _).trans hk)
      interval_cases j
      · exact p₀ y d ho _ hc
      · exact p₁ y d ho _ hc
      · exact p₂ y d ho _ hc
      · exact p₃ y d ho _ hc
    rw [frequencySum_eq _ _ _ _ _ _ _ _ _ ha.2 hb.2,Complex.norm_real,Real.norm_eq_abs]
    rw [test_combinedKernel] at hsmall
    apply hsmall.trans
    apply le_trans _ (term C' (le_max_right _ _))
    dsimp only [C']
    rw [div_mul_eq_mul_div,div_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hB posH) (by positivity)
      (by simpa only [mul_comm] using log_budget k A)
  · obtain ⟨s,x,hl,hu,he⟩ := hfreq k ((le_max_left _ _).trans hk) j hj d ho
    exact ⟨s,x,hl,hu,fun α β ha hb => (he α β ha hb).trans (term C (le_max_left _ _))⟩

theorem stmt_of_remaining_frequencies (h : RemainingFrequencyBound) : stmt_lit_3 :=
  stmt_lit_3_of_completedBoxBound (completed_of_remaining h)

end
end Task3.HardAssembly
end

end RemainingFreqReduction

open RemainingFreqReduction in
theorem Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqReduction : (((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ J A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ j ≤ 3, ∀ d : (Unit ⊕ (Fin (j+1) ⊕ Fin j)) → Fin (k+1), let smooth : (Unit ⊕ (Fin (j+1) ⊕ Fin j)) → Prop := fun i => match i with | .inl _ => True | .inr (.inl _) => False | .inr (.inr _) => True; let single := ∃ i, smooth i ∧ 100 * Finset.univ.sum (fun z => (d z).val) ≤ 100 * (d i).val + 43*k; ¬ single → ∃ (s : Finset (Unit ⊕ (Fin (j+1) ⊕ Fin j))) (x : ℝ), 332/1000 ≤ x ∧ x ≤ 14/25 ∧ let H : ℕ := 2^k; let lev := fun u : ℝ => (⌊(H:ℝ)^u⌋₊ : ℕ); let factor := fun (u : ℝ) (a : ℕ → ℝ) => (∀ n, |a n| ≤ (n.divisors.card:ℝ)^J) ∧ (∀ n, lev u < n → a n = 0); ∀ α β : ℕ → ℝ, factor x α → factor (14/25-x) β → let y : ℕ := ⌊(H:ℝ)^((4:ℝ)⁻¹)⌋₊; let mu : ArithmeticFunction ℝ := ⟨fun n => if n ≤ y then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩; let word : (Unit ⊕ (Fin (j+1) ⊕ Fin j)) → ArithmeticFunction ℝ := Sum.elim (fun _ => ArithmeticFunction.log) (Sum.elim (fun _ => mu) (fun _ => ArithmeticFunction.zeta)); let slice := fun i : (Unit ⊕ (Fin (j+1) ⊕ Fin j)) => (⟨fun n => if Nat.log 2 n = (d i).val then word i n else 0, by simp⟩ : ArithmeticFunction ℝ); let P := Nat.factorial (2 ^ (k / (16 + Nat.log 2 (k+1))^2)); let group : Finset (Unit ⊕ (Fin (j+1) ⊕ Fin j)) → ArithmeticFunction ℝ := fun t => t.prod (fun i => (⟨fun n => if n.Coprime P then slice i n else 0, by simp⟩ : ArithmeticFunction ℝ)); let R := (Finset.Ioc (⌊(H:ℝ)^(499/1000:ℝ)⌋₊ : ℕ) ⌊(H:ℝ)^(14/25:ℝ)⌋₊).filter Odd; let row := fun r m n : ℕ => if hr : Odd r then (haveI : NeZero r := ⟨by rintro rfl; simp at hr⟩; let a := ZMod.unitOfCoprime H (hr.coprime_two_left.pow_left k); let wave := fun h z : ZMod r => ZMod.stdAddChar (z*h); let ram := fun h : ZMod r => Finset.univ.sum (fun u : (ZMod r)ˣ => wave h u); let coeff := fun h l : ZMod r => Finset.univ.sum (fun u : (ZMod r)ˣ => wave h u * wave l (↑(a*u⁻¹))) - ram h * ram l / (r.totient:ℂ); if Odd (m*n) then (Finset.univ.erase (0 : ZMod r)).sum (fun h => (Finset.univ.erase (0 : ZMod r)).sum (fun l => (((r:ℂ)⁻¹ * wave (-h) m) * ((r:ℂ)⁻¹ * wave (-l) n)) * coeff h l)) else 0) else 0; let rect := ((Finset.Icc 1 (lev x)).product (Finset.Icc 1 (lev (14/25-x)))).filter (fun z => z.1*z.2 ∈ R); ‖rect.sum (fun z => ((α z.1 * β z.2 : ℝ):ℂ) * (Finset.Ico 1 H).sum (fun n => n.divisorsAntidiagonal.sum (fun p => (((group s) p.1 * (group sᶜ) p.2 : ℝ):ℂ) * row (z.1*z.2) p.1 p.2)))‖ ≤ C*(H:ℝ)/(1+(k:ℝ))^A) → ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ, let H : ℕ := 2 ^ k; let scale : ℝ := (H : ℝ) / Real.log (H : ℝ); let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊; let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊; let progErr := fun r : ℕ => ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ); let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => c r * progErr r); ((∀ r : ℕ, T < r → r ≤ D → Odd r → |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧ (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 → ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ), Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧ (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧ (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧ (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧ ∀ r : ℕ, T < r → r ≤ D → Odd r → c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) → |highErr| ≤ ε * scale)) := Task3.HardAssembly.stmt_of_remaining_frequencies
