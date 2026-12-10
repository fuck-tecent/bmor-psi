import Mathlib
import Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQ
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.SelbergSharpLargeSieve

namespace Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitiveAux

open Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

private lemma icc_one_eq_ico (N : ℕ) : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

private lemma phase_match (n : ℕ) (t : ℝ) :
    sieveHalfPhase (2 * ((1 : ℝ) + (n : ℝ)) * t) = Ex (((1 + n : ℕ) : ℝ) * t) := by
  unfold sieveHalfPhase Ex
  congr 1
  push_cast
  ring

private lemma fin_sum_eq_ico {G : Type*} [AddCommMonoid G] (N : ℕ) (f : ℕ → G) :
    (∑ j : Fin N, f (1 + j.val)) = ∑ n ∈ Finset.Ico 1 (1 + N), f n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (1 + j)) N, Finset.sum_Ico_eq_sum_range]
  simp

private lemma abstract_sum_le_primChars (N q k : ℕ) (hq : 1 ≤ q)
    (χ : Fin k → ℕ → ℂ)
    (hdist : ∀ i j : Fin k, i ≠ j → ∃ n : ℕ, χ i n ≠ χ j n)
    (hchar : ∀ i : Fin k,
      χ i 1 = 1 ∧
      (∀ m n : ℕ, χ i (m * n) = χ i m * χ i n) ∧
      (∀ n : ℕ, χ i (n + q) = χ i n) ∧
      (∀ n : ℕ, Nat.Coprime n q → ‖χ i n‖ = 1) ∧
      (∀ n : ℕ, ¬Nat.Coprime n q → χ i n = 0) ∧
      (∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
        ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ χ i a ≠ 1))
    (a : ℕ → ℂ) :
    Finset.sum Finset.univ (fun i : Fin k =>
      ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ i n)‖ ^ 2) ≤
      Finset.sum (primChars q) (fun φ : DirichletCharacter ℂ q =>
        ‖charSum a 1 N q φ‖ ^ 2) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let ψ : Fin k → DirichletCharacter ℂ q := fun i =>
    toChar q (χ i) (hchar i).1 (hchar i).2.1 (hchar i).2.2.1 (hchar i).2.2.2.2.1
  have happ : ∀ (i : Fin k) (n : ℕ), ψ i (n : ZMod q) = χ i n := fun i n =>
    toChar_apply q (χ i) (hchar i).1 (hchar i).2.1 (hchar i).2.2.1 (hchar i).2.2.2.2.1 n
  have hinj : Function.Injective ψ := by
    intro i j hij
    by_contra hne
    obtain ⟨n, hn⟩ := hdist i j hne
    have h1 := happ i n
    have h2 := happ j n
    rw [hij] at h1
    exact hn (h1.symm.trans h2)
  have hmem : ∀ i : Fin k, ψ i ∈ primChars q := by
    intro i
    rw [primChars, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, primitive_of q (χ i) (ψ i) (happ i) (hchar i).2.2.2.2.2⟩
  have hterm : ∀ i : Fin k,
      ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ i n)‖ ^ 2 =
        ‖charSum a 1 N q (ψ i)‖ ^ 2 := by
    intro i
    rw [icc_one_eq_ico, charSum]
    congr 2
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [happ i n]
  calc
    Finset.sum Finset.univ (fun i : Fin k =>
        ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ i n)‖ ^ 2)
      = Finset.sum Finset.univ (fun i : Fin k => ‖charSum a 1 N q (ψ i)‖ ^ 2) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
    _ = Finset.sum (Finset.univ.image ψ) (fun φ : DirichletCharacter ℂ q =>
          ‖charSum a 1 N q φ‖ ^ 2) := by
          rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    _ ≤ Finset.sum (primChars q) (fun φ : DirichletCharacter ℂ q =>
          ‖charSum a 1 N q φ‖ ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro φ hφ
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
          exact hmem i

private lemma per_modulus_bound (N q k : ℕ) (hq : 1 ≤ q)
    (χ : Fin k → ℕ → ℂ)
    (hdist : ∀ i j : Fin k, i ≠ j → ∃ n : ℕ, χ i n ≠ χ j n)
    (hchar : ∀ i : Fin k,
      χ i 1 = 1 ∧
      (∀ m n : ℕ, χ i (m * n) = χ i m * χ i n) ∧
      (∀ n : ℕ, χ i (n + q) = χ i n) ∧
      (∀ n : ℕ, Nat.Coprime n q → ‖χ i n‖ = 1) ∧
      (∀ n : ℕ, ¬Nat.Coprime n q → χ i n = 0) ∧
      (∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
        ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ χ i a ≠ 1))
    (a : ℕ → ℂ) :
    ((q : ℝ) / (Nat.totient q : ℝ)) *
      Finset.sum Finset.univ (fun i : Fin k =>
        ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ i n)‖ ^ 2) ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 := by
  have hcoeff : 0 ≤ (q : ℝ) / (Nat.totient q : ℝ) := by positivity
  calc
    ((q : ℝ) / (Nat.totient q : ℝ)) *
      Finset.sum Finset.univ (fun i : Fin k =>
        ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ i n)‖ ^ 2)
      ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
          Finset.sum (primChars q) (fun φ : DirichletCharacter ℂ q =>
            ‖charSum a 1 N q φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (abstract_sum_le_primChars N q k hq χ hdist hchar a) hcoeff
    _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 :=
        per_modulus a 1 N q hq

private lemma farey_sep_bound {Q q₁ r₁ q₂ r₂ : ℕ} (hQ : 2 ≤ Q)
    (hq₁1 : 1 ≤ q₁) (hq₁Q : q₁ ≤ Q) (hr₁lt : r₁ < q₁) (hc₁ : Nat.Coprime r₁ q₁)
    (hq₂1 : 1 ≤ q₂) (hq₂Q : q₂ ≤ Q) (hr₂lt : r₂ < q₂) (hc₂ : Nat.Coprime r₂ q₂)
    (hne : (q₁, r₁) ≠ (q₂, r₂)) (m : ℤ) :
    1 / ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (m : ℝ)| := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
  by_cases hqeq : q₁ = q₂
  · subst hqeq
    have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
    let num : ℤ := (r₁ : ℤ) - (r₂ : ℤ) - m * (q₁ : ℤ)
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdiv : (r₁ : ℤ) - (r₂ : ℤ) = m * (q₁ : ℤ) := by dsimp [num] at h0; linarith
      have hm0 : m = 0 := by
        by_contra hm
        rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
        · have : m * (q₁ : ℤ) ≤ -(q₁ : ℤ) := by nlinarith
          omega
        · have : (q₁ : ℤ) ≤ m * (q₁ : ℤ) := by nlinarith
          omega
      rw [hm0, zero_mul] at hdiv
      exact hrne (by omega)
    have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast h1
    have hrew : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₁ : ℝ) - (m : ℝ) = (num : ℝ) / (q₁ : ℝ) := by
      dsimp [num]
      push_cast
      field_simp [hq₁_pos.ne']
    rw [hrew, abs_div, abs_of_pos hq₁_pos]
    have hden : (q₁ : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) := by
      have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁Q
      have h2 : (1 : ℝ) ≤ (Q : ℝ) - 1 := by
        have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        linarith
      nlinarith
    calc
      1 / ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 / (q₁ : ℝ) :=
        one_div_le_one_div_of_le hq₁_pos hden
      _ ≤ |(num : ℝ)| / (q₁ : ℝ) := div_le_div_of_nonneg_right hnum_ge hq₁_pos.le
  · let num : ℤ := (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ)
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hd1 : (q₁ : ℤ) ∣ (r₁ : ℤ) * (q₂ : ℤ) := by
        refine ⟨(r₂ : ℤ) + m * (q₂ : ℤ), ?_⟩
        dsimp [num] at h0
        linarith
      have hd2 : (q₂ : ℤ) ∣ (r₂ : ℤ) * (q₁ : ℤ) := by
        refine ⟨(r₁ : ℤ) - m * (q₁ : ℤ), ?_⟩
        dsimp [num] at h0
        linarith
      have hcop1 : IsCoprime (q₁ : ℤ) (r₁ : ℤ) :=
        (Nat.isCoprime_iff_coprime).mpr hc₁.symm
      have hcop2 : IsCoprime (q₂ : ℤ) (r₂ : ℤ) :=
        (Nat.isCoprime_iff_coprime).mpr hc₂.symm
      have h12 : q₁ ∣ q₂ := Int.ofNat_dvd.mp (hcop1.dvd_of_dvd_mul_left hd1)
      have h21 : q₂ ∣ q₁ := Int.ofNat_dvd.mp (hcop2.dvd_of_dvd_mul_left hd2)
      exact hqeq (Nat.dvd_antisymm h12 h21)
    have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast h1
    have hrew : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) =
        (num : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      dsimp [num]
      push_cast
      field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    have hden_nat : q₁ * q₂ ≤ Q * (Q - 1) := by
      rcases lt_or_gt_of_ne hqeq with hlt | hgt
      · have h1 : q₁ ≤ Q - 1 := by omega
        calc
          q₁ * q₂ ≤ (Q - 1) * Q := Nat.mul_le_mul h1 hq₂Q
          _ = Q * (Q - 1) := Nat.mul_comm _ _
      · have h2 : q₂ ≤ Q - 1 := by omega
        exact Nat.mul_le_mul hq₁Q h2
    have hden : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) := by
      have hQ1 : 1 ≤ Q := by omega
      have hcast : ((q₁ * q₂ : ℕ) : ℝ) ≤ ((Q * (Q - 1) : ℕ) : ℝ) := by exact_mod_cast hden_nat
      simpa [Nat.cast_mul, Nat.cast_sub hQ1, Nat.cast_one] using hcast
    calc
      1 / ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hden
      _ ≤ |(num : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right hnum_ge (mul_pos hq₁_pos hq₂_pos).le

private lemma farey_additive_bound (N Q : ℕ) (hN : 1 ≤ N) (hQ : 2 ≤ Q) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 ≤
      ((N - 1 + Q ^ 2 : ℕ) : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2) := by
  let F : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 Q).biUnion (fun q =>
      ((Finset.range q).filter (fun r => Nat.Coprime r q)).image (fun r => (q, r)))
  let x : { p : ℕ × ℕ // p ∈ F } → ℝ := fun p => (p.val.2 : ℝ) / (p.val.1 : ℝ)
  let δ : ℝ := 1 / ((Q : ℝ) * ((Q : ℝ) - 1))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmemF : ∀ p ∈ F, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
    intro p hp
    obtain ⟨q, hq, himg⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp himg
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hrlt, hrcop⟩ := Finset.mem_filter.mp hr
    exact ⟨hq1, hqQ, Finset.mem_range.mp hrlt, hrcop⟩
  have hsep : CircleSeparated x δ := by
    intro s t hst m
    have hs := hmemF s.val s.prop
    have ht := hmemF t.val t.prop
    have hne : s.val ≠ t.val := fun h => hst (Subtype.ext h)
    exact farey_sep_bound hQ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (by simpa [Prod.ext_iff] using hne) m
  have hsieve := separated_additive_sieve x δ hδ hsep N (1 : ℝ) (fun j : Fin N => a (1 + j.val))
  have hinner : ∀ p : { p : ℕ × ℕ // p ∈ F },
      (∑ j : Fin N, a (1 + j.val) * sieveHalfPhase (2 * ((1 : ℝ) + (j.val : ℝ)) * x p)) =
        ∑ n ∈ Finset.Ico 1 (1 + N),
          a n * Ex ((n : ℝ) * ((p.val.2 : ℝ) / (p.val.1 : ℝ))) := by
    intro p
    rw [← fin_sum_eq_ico N (fun n => a n * Ex ((n : ℝ) * ((p.val.2 : ℝ) / (p.val.1 : ℝ))))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [phase_match]
  have hlhs :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2) =
      ∑ p : { p : ℕ × ℕ // p ∈ F },
        ‖∑ j : Fin N, a (1 + j.val) * sieveHalfPhase (2 * ((1 : ℝ) + (j.val : ℝ)) * x p)‖ ^ 2 := by
    simp_rw [hinner]
    rw [Finset.sum_coe_sort F (fun p =>
      ‖∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2)]
    dsimp only [F]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_image]
      intro r₁ _ r₂ _ h
      exact (Prod.mk.inj h).2
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨q, r⟩ h₁ h₂
      obtain ⟨_, _, ha⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, hb⟩ := Finset.mem_image.mp h₂
      exact hne (Prod.mk.inj (ha.trans hb.symm)).1
  have hrhs_sum :
      (∑ j : Fin N, ‖a (1 + j.val)‖ ^ 2) = Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2) := by
    rw [fin_sum_eq_ico N (fun n => ‖a n‖ ^ 2), icc_one_eq_ico]
  have hconst : (N : ℝ) + 1 / δ ≤ ((N - 1 + Q ^ 2 : ℕ) : ℝ) := by
    have hinv : 1 / δ = (Q : ℝ) * ((Q : ℝ) - 1) := by
      dsimp [δ]
      rw [one_div_one_div]
    have hcast : ((N - 1 + Q ^ 2 : ℕ) : ℝ) = (N : ℝ) - 1 + (Q : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one, Nat.cast_pow]
    have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    rw [hinv, hcast]
    nlinarith
  have hnn : 0 ≤ Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hlhs]
  calc
    (∑ p : { p : ℕ × ℕ // p ∈ F },
        ‖∑ j : Fin N, a (1 + j.val) * sieveHalfPhase (2 * ((1 : ℝ) + (j.val : ℝ)) * x p)‖ ^ 2)
      ≤ ((N : ℝ) + 1 / δ) * ∑ j : Fin N, ‖a (1 + j.val)‖ ^ 2 := hsieve
    _ = ((N : ℝ) + 1 / δ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2) := by
        rw [hrhs_sum]
    _ ≤ ((N - 1 + Q ^ 2 : ℕ) : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hconst hnn

private lemma q_eq_one_bound (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ) :
    ∑ r ∈ (Finset.range 1).filter (fun r => Nat.Coprime r 1),
      ‖∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * ((r : ℝ) / (1 : ℝ)))‖ ^ 2 ≤
      ((N - 1 + 1 ^ 2 : ℕ) : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2) := by
  have hfilt : (Finset.range 1).filter (fun r => Nat.Coprime r 1) = {0} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; exact ⟨by omega, Nat.coprime_one_right 0⟩
  rw [hfilt, Finset.sum_singleton]
  have hex : ∀ n : ℕ, Ex ((n : ℝ) * (((0 : ℕ) : ℝ) / (1 : ℝ))) = 1 := by
    intro n
    simp [Ex]
  have hsum_eq :
      (∑ n ∈ Finset.Ico 1 (1 + N), a n * Ex ((n : ℝ) * (((0 : ℕ) : ℝ) / (1 : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, a n := by
    rw [icc_one_eq_ico]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hex, mul_one]
  rw [hsum_eq]
  have hnorm : ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ :=
    norm_sum_le _ _
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := fun n => ‖a n‖)
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hcoeff : ((N - 1 + 1 ^ 2 : ℕ) : ℝ) = (N : ℝ) := by
    have hnat : N - 1 + 1 ^ 2 = N := by omega
    rw [hnat]
  rw [hcard] at hcs
  rw [hcoeff]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

end Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitiveAux

open Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitiveAux

theorem Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitive : (letI := Classical.propDecidable;
∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q →
  ∀ k : ℕ → ℕ,
    ∀ χ : (q : ℕ) → Fin (k q) → ℕ → ℂ,
      (∀ q : ℕ, 1 ≤ q → q ≤ Q →
        (∀ i j : Fin (k q), i ≠ j → ∃ n : ℕ, χ q i n ≠ χ q j n) ∧
        ∀ i : Fin (k q),
          χ q i 1 = 1 ∧
          (∀ m n : ℕ, χ q i (m * n) = χ q i m * χ q i n) ∧
          (∀ n : ℕ, χ q i (n + q) = χ q i n) ∧
          (∀ n : ℕ, Nat.Coprime n q → ‖χ q i n‖ = 1) ∧
          (∀ n : ℕ, ¬Nat.Coprime n q → χ q i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
            ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ χ q i a ≠ 1)) →
      ∀ a : ℕ → ℂ,
        Finset.sum (Finset.Icc 1 Q) (fun q : ℕ =>
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            Finset.sum Finset.univ (fun i : Fin (k q) =>
              ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ q i n)‖ ^ 2)) ≤
          ((N - 1 + Q ^ 2 : ℕ) : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2)) := by
  intro N Q hN hQ k χ hχ a
  have hstep :
      Finset.sum (Finset.Icc 1 Q) (fun q : ℕ =>
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          Finset.sum Finset.univ (fun i : Fin (k q) =>
            ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ q i n)‖ ^ 2)) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ico 1 (1 + N), a n *
              Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hdist, hchar⟩ := hχ q hq1 hqQ
    exact per_modulus_bound N q (k q) hq1 (χ q) hdist hchar a
  refine hstep.trans ?_
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    exact q_eq_one_bound N hN a
  · exact farey_additive_bound N Q hN (by omega) a
