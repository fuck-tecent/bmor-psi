import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.Weight1D
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

open Finset BigOperators

namespace TZPS

/-!
Admissible tuples, Chinese Remainder Theorem for shifted divisor systems,
progressions counting (`Icc X (2*X)`), GRH prime-counting on `[X, 2X]`,
prime-power error bound, inverse-square `totient2` tail, and tuple boxes.
-/

def Admissible {K : ℕ} (h : Fin K → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin K, ¬ (p ∣ r + h i)

lemma exists_good_v0 {K : ℕ} {h : Fin K → ℕ} (hadm : Admissible h) (D : ℕ) :
    ∃ v0 : ℕ, v0 < primorial D ∧ ∀ i : Fin K, Nat.Coprime (v0 + h i) (primorial D) := by
  have hgen : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∃ v : ℕ, v < ∏ p ∈ P, p ∧ ∀ p ∈ P, ∀ i : Fin K, ¬ (p ∣ v + h i) := by
    intro P hP
    induction P using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert q P hq ih =>
      have hqp : q.Prime := hP q (mem_insert_self q P)
      have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
      obtain ⟨v1, _, hv1⟩ := ih hP'
      obtain ⟨r, hr⟩ := hadm q hqp
      set M := ∏ p ∈ P, p
      have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP' p hp).pos
      have hcop : Nat.Coprime q M :=
        Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hqp (hP' p hp)).mpr (fun heq => hq (heq ▸ hp))
      let res := Nat.chineseRemainder hcop r v1
      have hQM_pos : 0 < q * M := Nat.mul_pos hqp.pos hM_pos
      refine ⟨res.val % (q * M), ?_, ?_⟩
      · rw [Finset.prod_insert hq]; exact Nat.mod_lt _ hQM_pos
      intro p hp i
      have hmod_q : res.val % (q * M) ≡ r [MOD q] := by
        have h1 : res.val % (q * M) ≡ res.val [MOD q] :=
          (Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_right q M)
        exact h1.trans res.property.1
      have hmod_M : res.val % (q * M) ≡ v1 [MOD M] := by
        have h1 : res.val % (q * M) ≡ res.val [MOD M] :=
          (Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_left M q)
        exact h1.trans res.property.2
      rw [mem_insert] at hp
      rcases hp with rfl | hpP
      · intro hdvd
        have h0 : (res.val % (p * M) + h i) ≡ r + h i [MOD p] := hmod_q.add_right (h i)
        have hd2 : p ∣ r + h i := (Nat.ModEq.dvd_iff h0 (dvd_refl p)).mp hdvd
        exact hr i hd2
      · intro hdvd
        have hpM : p ∣ M := Finset.dvd_prod_of_mem id hpP
        have h0 : (res.val % (q * M) + h i) ≡ v1 + h i [MOD p] := (hmod_M.of_dvd hpM).add_right (h i)
        have hd2 : p ∣ v1 + h i := (Nat.ModEq.dvd_iff h0 (dvd_refl p)).mp hdvd
        exact hv1 p hpP i hd2
  obtain ⟨v0, hvlt, hvnd⟩ := hgen ((Finset.Icc 2 D).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)
  refine ⟨v0, hvlt, fun i => ?_⟩
  rw [primorial]
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpp : p.Prime := (mem_filter.mp hp).2
  exact (hpp.coprime_iff_not_dvd.mpr (hvnd p hp i)).symm

lemma coprime_of_dvd_shifted {K D n a b : ℕ} {h : Fin K → ℕ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    {i j : Fin K} (hne : i ≠ j)
    (ha : a ∣ n + h i) (hb : b ∣ n + h j)
    (hca : Nat.Coprime a (primorial D)) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  have hmin := Nat.minFac_prime hne1
  have hpg : (Nat.gcd a b).minFac ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hpa : (Nat.gcd a b).minFac ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
  have hpb : (Nat.gcd a b).minFac ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
  have hp_gt : D < (Nat.gcd a b).minFac := by
    by_contra hle
    have hpW : (Nat.gcd a b).minFac ∣ primorial D := (prime_dvd_primorial_iff hmin).mpr (by omega)
    exact hmin.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd hpa hpW)
  have hpi : (Nat.gcd a b).minFac ∣ n + h i := hpa.trans ha
  have hpj : (Nat.gcd a b).minFac ∣ n + h j := hpb.trans hb
  have hdiff_ne : h i ≠ h j := fun heq => hne (hinj heq)
  rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
  · have hsub : n + h j - (n + h i) = h j - h i := by omega
    have hpd : (Nat.gcd a b).minFac ∣ h j - h i := by
      rw [← hsub]; exact Nat.dvd_sub hpj hpi
    have hle := Nat.le_of_dvd (by omega) hpd
    have := hbd j
    omega
  · have hsub : n + h i - (n + h j) = h i - h j := by omega
    have hpd : (Nat.gcd a b).minFac ∣ h i - h j := by
      rw [← hsub]; exact Nat.dvd_sub hpi hpj
    have hle := Nat.le_of_dvd (by omega) hpd
    have := hbd i
    omega

lemma crt_shifted_system {K W : ℕ} (hW : 1 ≤ W) (v0 : ℕ) (h : Fin K → ℕ)
    (L : Fin K → ℕ) (hL_pos : ∀ i, 1 ≤ L i)
    (hL_copW : ∀ i, Nat.Coprime (L i) W)
    (hL_pair : ∀ i j, i ≠ j → Nat.Coprime (L i) (L j)) :
    ∃ a : ℕ, a < W * ∏ i : Fin K, L i ∧
      ∀ n : ℕ, (n % W = v0 % W ∧ ∀ i : Fin K, L i ∣ n + h i) ↔
        n % (W * ∏ i : Fin K, L i) = a := by
  have hgen : ∀ s : Finset (Fin K),
      ∃ a : ℕ, a < W * ∏ i ∈ s, L i ∧
        ∀ n : ℕ, (n % W = v0 % W ∧ ∀ i ∈ s, L i ∣ n + h i) ↔
          n % (W * ∏ i ∈ s, L i) = a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨v0 % W, ?_, fun n => ?_⟩
      · simpa using Nat.mod_lt v0 (by omega)
      · simp
    | insert i s hi ih =>
      obtain ⟨a0, ha0_lt, ha0⟩ := ih
      set Q0 := W * ∏ j ∈ s, L j
      have hQ0_pos : 0 < Q0 := Nat.mul_pos (by omega) (Finset.prod_pos fun j _ => hL_pos j)
      have hcop : Nat.Coprime Q0 (L i) := by
        refine Nat.Coprime.mul_left (hL_copW i).symm ?_
        exact Nat.Coprime.prod_left fun j hj => hL_pair j i (fun heq => hi (heq ▸ hj))
      set ri := (L i - h i % L i) % L i
      have hri_dvd : ∀ n : ℕ, L i ∣ n + h i ↔ n ≡ ri [MOD L i] := fun n => by
        have hLi_pos : 0 < L i := hL_pos i
        have hadd : ri + h i ≡ 0 [MOD L i] := by
          change (ri + h i) % L i = 0 % L i
          rw [Nat.zero_mod, Nat.add_mod, Nat.mod_mod]
          have hlt := Nat.mod_lt (h i) hLi_pos
          by_cases h0 : h i % L i = 0
          · simp [h0]
          · have hsub : L i - h i % L i < L i := by omega
            simp [Nat.mod_eq_of_lt hsub, show L i - h i % L i + h i % L i = L i by omega]
        constructor
        · intro hd
          have h1 : n + h i ≡ 0 [MOD L i] := Nat.modEq_zero_iff_dvd.mpr hd
          have h2 : n + h i ≡ ri + h i [MOD L i] := h1.trans hadd.symm
          exact Nat.ModEq.add_right_cancel' (h i) h2
        · intro hmod
          have h1 : n + h i ≡ ri + h i [MOD L i] := hmod.add_right (h i)
          exact Nat.modEq_zero_iff_dvd.mp (h1.trans hadd)
      let res := Nat.chineseRemainder hcop a0 ri
      have hQ_eq : W * ∏ j ∈ insert i s, L j = Q0 * L i := by
        rw [Finset.prod_insert hi]; dsimp only [Q0]; ring
      have hQ_pos : 0 < Q0 * L i := Nat.mul_pos hQ0_pos (hL_pos i)
      refine ⟨res.val % (Q0 * L i), ?_, fun n => ?_⟩
      · rw [hQ_eq]; exact Nat.mod_lt _ hQ_pos
      rw [hQ_eq]
      constructor
      · rintro ⟨hnW, hnd⟩
        have hn0 : n % Q0 = a0 := (ha0 n).mp ⟨hnW, fun j hj => hnd j (mem_insert_of_mem hj)⟩
        have hni : n ≡ ri [MOD L i] := (hri_dvd n).mp (hnd i (mem_insert_self i s))
        have h1 : n ≡ res.val [MOD Q0] := by
          have : n ≡ a0 [MOD Q0] := by change n % Q0 = a0 % Q0; rw [hn0, Nat.mod_eq_of_lt ha0_lt]
          exact this.trans res.property.1.symm
        have h2 : n ≡ res.val [MOD L i] := hni.trans res.property.2.symm
        have h3 : n ≡ res.val [MOD Q0 * L i] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        exact h3
      · intro hmod
        have hmodQ0 : n % Q0 = a0 := by
          have h1 : n ≡ res.val % (Q0 * L i) [MOD Q0] := by
            have : n ≡ res.val % (Q0 * L i) [MOD Q0 * L i] := by
              change n % (Q0 * L i) = (res.val % (Q0 * L i)) % (Q0 * L i)
              rw [Nat.mod_mod]; exact hmod
            exact this.of_dvd (dvd_mul_right Q0 (L i))
          have h2 : res.val % (Q0 * L i) ≡ res.val [MOD Q0] :=
            (Nat.mod_modEq res.val (Q0 * L i)).of_dvd (dvd_mul_right Q0 (L i))
          have h3 : n ≡ a0 [MOD Q0] := (h1.trans h2).trans res.property.1
          change n % Q0 = a0 % Q0 at h3
          rwa [Nat.mod_eq_of_lt ha0_lt] at h3
        have hmodLi : n ≡ ri [MOD L i] := by
          have h1 : n ≡ res.val % (Q0 * L i) [MOD L i] := by
            have : n ≡ res.val % (Q0 * L i) [MOD Q0 * L i] := by
              change n % (Q0 * L i) = (res.val % (Q0 * L i)) % (Q0 * L i)
              rw [Nat.mod_mod]; exact hmod
            exact this.of_dvd (dvd_mul_left (L i) Q0)
          have h2 : res.val % (Q0 * L i) ≡ res.val [MOD L i] :=
            (Nat.mod_modEq res.val (Q0 * L i)).of_dvd (dvd_mul_left (L i) Q0)
          exact (h1.trans h2).trans res.property.2
        have hrest := (ha0 n).mpr hmodQ0
        refine ⟨hrest.1, fun j hj => ?_⟩
        rw [mem_insert] at hj
        rcases hj with rfl | hjs
        · exact (hri_dvd n).mpr hmodLi
        · exact hrest.2 j hjs
  obtain ⟨a, ha_lt, ha⟩ := hgen Finset.univ
  exact ⟨a, ha_lt, fun n => by simpa using ha n⟩

lemma coprime_shift_of_crt {K D v0 a : ℕ} {h : Fin K → ℕ} {L : Fin K → ℕ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (m : Fin K) (hLm : L m = 1) (hv0_cop : Nat.Coprime (v0 + h m) (primorial D))
    (hL_copW : ∀ i, Nat.Coprime (L i) (primorial D))
    (ha_W : a % primorial D = v0 % primorial D)
    (ha_L : ∀ i, L i ∣ a + h i) :
    Nat.Coprime (a + h m) (primorial D * ∏ i : Fin K, L i) := by
  refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun i _ => ?_)
  · have hmod : a + h m ≡ v0 + h m [MOD primorial D] := Nat.ModEq.add_right (h m) ha_W
    rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
    exact hv0_cop
  · by_cases him : i = m
    · subst him; rw [hLm]; exact Nat.coprime_one_right _
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      have hmin := Nat.minFac_prime hne1
      have hpg : (Nat.gcd (a + h m) (L i)).minFac ∣ Nat.gcd (a + h m) (L i) := Nat.minFac_dvd _
      have hpm : (Nat.gcd (a + h m) (L i)).minFac ∣ a + h m := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpL : (Nat.gcd (a + h m) (L i)).minFac ∣ L i := hpg.trans (Nat.gcd_dvd_right _ _)
      have hpi : (Nat.gcd (a + h m) (L i)).minFac ∣ a + h i := hpL.trans (ha_L i)
      have hp_gt : D < (Nat.gcd (a + h m) (L i)).minFac := by
        by_contra hle
        have hpW : (Nat.gcd (a + h m) (L i)).minFac ∣ primorial D :=
          (prime_dvd_primorial_iff hmin).mpr (by omega)
        exact hmin.not_dvd_one ((hL_copW i).gcd_eq_one ▸ Nat.dvd_gcd hpL hpW)
      have hne_h : h i ≠ h m := fun heq => him (hinj heq)
      rcases lt_or_gt_of_ne hne_h with hlt | hgt
      · have hsub : a + h m - (a + h i) = h m - h i := by omega
        have hpd : (Nat.gcd (a + h m) (L i)).minFac ∣ h m - h i := by rw [← hsub]; exact Nat.dvd_sub hpm hpi
        have hle := Nat.le_of_dvd (by omega) hpd
        have := hbd m
        omega
      · have hsub : a + h i - (a + h m) = h i - h m := by omega
        have hpd : (Nat.gcd (a + h m) (L i)).minFac ∣ h i - h m := by rw [← hsub]; exact Nat.dvd_sub hpi hpm
        have hle := Nat.le_of_dvd (by omega) hpd
        have := hbd i
        omega

lemma card_range_mod_approx {Q a M : ℕ} (hQ : 1 ≤ Q) (ha : a < Q) :
    |(((Finset.range (M + 1)).filter (fun n => n % Q = a)).card : ℝ) - (M : ℝ) / (Q : ℝ)| ≤ 1 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  by_cases hMa : M < a
  · have hemp : (Finset.range (M + 1)).filter (fun n => n % Q = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      have hlt : n < Q := lt_trans (lt_of_lt_of_le (mem_range.mp hn) (by omega)) ha
      rw [Nat.mod_eq_of_lt hlt]
      have := mem_range.mp hn; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_one hQ_pos]
    exact_mod_cast (lt_trans hMa ha).le
  · push Not at hMa
    have hbij : (Finset.range (M + 1)).filter (fun n => n % Q = a) =
        (Finset.range ((M - a) / Q + 1)).image (fun k => k * Q + a) := by
      ext n
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hnM, hmod⟩
        refine ⟨n / Q, ?_, ?_⟩
        · have h1 : n / Q * Q + a = n := by
            have := Nat.div_add_mod n Q; rw [hmod, mul_comm] at this; exact this
          have h2 : n / Q * Q ≤ M - a := by omega
          have h3 : n / Q ≤ (M - a) / Q := (Nat.le_div_iff_mul_le (by omega)).mpr h2
          omega
        · have := Nat.div_add_mod n Q; rw [hmod, mul_comm] at this; exact this
      · rintro ⟨k, hk, rfl⟩
        have hk' : k ≤ (M - a) / Q := by omega
        have hmul : k * Q ≤ M - a := (Nat.le_div_iff_mul_le (by omega)).mp hk'
        refine ⟨by omega, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
    have hinj : Set.InjOn (fun k => k * Q + a) (Finset.range ((M - a) / Q + 1) : Set ℕ) := by
      intro x _ y _ heq; dsimp only at heq
      have h1 : x * Q = y * Q := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have hdiv_le : (((M - a) / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have h1 : (M - a) / Q * Q ≤ M - a := Nat.div_mul_le_self (M - a) Q
      exact_mod_cast (h1.trans (Nat.sub_le M a))
    have hdiv_gt : (M : ℝ) / (Q : ℝ) - 1 ≤ (((M - a) / Q : ℕ) : ℝ) + 1 := by
      have hlt : M - a < ((M - a) / Q + 1) * Q := by
        have := Nat.lt_div_mul_add (by omega : 0 < Q) (a := M - a); linarith
      have hM_lt : M < ((M - a) / Q + 2) * Q := by
        have : ((M - a) / Q + 2) * Q = ((M - a) / Q + 1) * Q + Q := by ring
        omega
      have hR : (M : ℝ) ≤ ((((M - a) / Q : ℕ) : ℝ) + 2) * (Q : ℝ) := by
        exact_mod_cast hM_lt.le
      have hdiv : (M : ℝ) / (Q : ℝ) ≤ (((M - a) / Q : ℕ) : ℝ) + 2 := (div_le_iff₀ hQ_pos).mpr hR
      linarith
    rw [abs_le]
    constructor <;> linarith

lemma card_Icc_mod_approx {Q a X : ℕ} (hQ : 1 ≤ Q) (ha : a < Q) (hX : 1 ≤ X) :
    |(((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).card : ℝ) - (X : ℝ) / (Q : ℝ)| ≤ 3 := by
  have hdisj : Disjoint ((Finset.range X).filter (fun n => n % Q = a))
      ((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [mem_filter, mem_range, mem_Icc] at h1 h2; omega
  have hunion : (Finset.range (2 * X + 1)).filter (fun n => n % Q = a) =
      (Finset.range X).filter (fun n => n % Q = a) ∪ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a) := by
    ext n; simp only [mem_filter, mem_range, mem_Icc, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hn : n < X
      · left; exact ⟨hn, h2⟩
      · right; exact ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hcard : ((Finset.range (2 * X + 1)).filter (fun n => n % Q = a)).card =
      ((Finset.range X).filter (fun n => n % Q = a)).card +
      ((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hX1 : X = (X - 1) + 1 := by omega
  have h1 := card_range_mod_approx (M := 2 * X) hQ ha
  have h2 := card_range_mod_approx (M := X - 1) hQ ha
  rw [← hX1] at h2
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdiff_R : (((2 * X : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ)) / (Q : ℝ) = (X : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub hX, Nat.cast_one]; ring
  have h1Q : (1 : ℝ) / (Q : ℝ) ≤ 1 := by rw [div_le_one hQ_pos]; exact_mod_cast hQ
  have h1Q_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have hcardR : (((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).card : ℝ) =
      (((Finset.range (2 * X + 1)).filter (fun n => n % Q = a)).card : ℝ) -
      (((Finset.range X).filter (fun n => n % Q = a)).card : ℝ) := by
    have : (((Finset.range (2 * X + 1)).filter (fun n => n % Q = a)).card : ℝ) =
        (((Finset.range X).filter (fun n => n % Q = a)).card : ℝ) +
        (((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).card : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcardR]
  rw [abs_le] at h1 h2 ⊢
  have hsub : ((2 * X : ℕ) : ℝ) / (Q : ℝ) - ((X - 1 : ℕ) : ℝ) / (Q : ℝ) = (X : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by
    rw [← sub_div, hdiff_R]
  constructor <;> linarith

lemma sum_vonMangoldt_Icc_mod_approx {C_grh : ℝ} (hC : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {Q a X hm : ℕ} (hQ : 1 ≤ Q) (ha : a < Q) (hcop : Nat.Coprime (a + hm) Q)
    (hX : 3 ≤ X) (hhm : hm ≤ X) :
    |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + hm)) -
      (X : ℝ) / (Q.totient : ℝ)| ≤
      1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 := by
  have hshift : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + hm)) =
      ∑ k ∈ (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => k % Q = (a + hm) % Q),
        ArithmeticFunction.vonMangoldt k := by
    have hbij : (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => k % Q = (a + hm) % Q) =
        ((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).image (fun n => n + hm) := by
      ext k; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hmod⟩
        refine ⟨k - hm, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have h1 : (k - hm + hm) % Q = (a + hm) % Q := by rwa [Nat.sub_add_cancel (by omega)]
        have h2 : k - hm + hm ≡ a + hm [MOD Q] := h1
        have h3 : k - hm ≡ a [MOD Q] := Nat.ModEq.add_right_cancel' hm h2
        change (k - hm) % Q = a % Q at h3
        rwa [Nat.mod_eq_of_lt ha] at h3
      · rintro ⟨n, ⟨⟨hn1, hn2⟩, hmod⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_mod, hmod, ← Nat.mod_eq_of_lt ha, ← Nat.add_mod, Nat.mod_eq_of_lt ha]
    rw [hbij, Finset.sum_image (fun x _ y _ heq => by omega)]
  rw [hshift]
  have hdisj : Disjoint ((Finset.range (X + hm)).filter (fun k => k % Q = (a + hm) % Q))
      ((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => k % Q = (a + hm) % Q)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [mem_filter, mem_range, mem_Icc] at h1 h2; omega
  have hunion : (Finset.range (2 * X + hm + 1)).filter (fun k => k % Q = (a + hm) % Q) =
      (Finset.range (X + hm)).filter (fun k => k % Q = (a + hm) % Q) ∪
      (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => k % Q = (a + hm) % Q) := by
    ext k; simp only [mem_filter, mem_range, mem_Icc, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : k < X + hm
      · left; exact ⟨hk, h2⟩
      · right; exact ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hsum_split : (∑ k ∈ (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => k % Q = (a + hm) % Q),
        ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ (Finset.range (2 * X + hm + 1)).filter (fun k => k % Q = (a + hm) % Q),
        ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ (Finset.range (X + hm)).filter (fun k => k % Q = (a + hm) % Q),
        ArithmeticFunction.vonMangoldt k) := by
    have h := Finset.sum_union hdisj (f := fun k => ArithmeticFunction.vonMangoldt k)
    rw [← hunion] at h; linarith
  rw [hsum_split]
  have h1 := hgrh Q (a + hm) (2 * X + hm) (by omega) hcop (by omega)
  have h2 := hgrh Q (a + hm) (X + hm - 1) (by omega) hcop (by omega)
  rw [show X + hm - 1 + 1 = X + hm by omega] at h2
  have hphi_pos : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hphi_ge1 : (1 : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have h1phi : (1 : ℝ) / (Q.totient : ℝ) ≤ 1 := by rw [div_le_one hphi_pos]; exact hphi_ge1
  have h1phi_nn : (0 : ℝ) ≤ 1 / (Q.totient : ℝ) := by positivity
  have hmain_diff : ((2 * X + hm : ℕ) : ℝ) / (Q.totient : ℝ) - ((X + hm - 1 : ℕ) : ℝ) / (Q.totient : ℝ) =
      (X : ℝ) / (Q.totient : ℝ) + 1 / (Q.totient : ℝ) := by
    rw [← sub_div, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  have herr_mono : ∀ M : ℕ, 2 ≤ M → M ≤ 3 * X →
      C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (Q : ℝ) * (M : ℝ))) ^ 2 ≤
      C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 := by
    intro M hM2 hM3
    have hM_le : (M : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hM3
    have hs_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (3 * (X : ℝ)) := Real.sqrt_le_sqrt hM_le
    have hQ_R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hM_pos : (0 : ℝ) < 2 * (Q : ℝ) * (M : ℝ) := by positivity
    have harg_le : 2 * (Q : ℝ) * (M : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ) := by nlinarith
    have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (M : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    have hlog_le : Real.log (2 * (Q : ℝ) * (M : ℝ)) ≤ Real.log (6 * (Q : ℝ) * (X : ℝ)) :=
      Real.log_le_log hM_pos harg_le
    have hsq_le : (Real.log (2 * (Q : ℝ) * (M : ℝ))) ^ 2 ≤ (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs_le hC.le) hsq_le (sq_nonneg _) (by positivity)
  have he1 := herr_mono (2 * X + hm) (by omega) (by omega)
  have he2 := herr_mono (X + hm - 1) (by omega) (by omega)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma sum_vonMangoldt_nonprime_le {X hm : ℕ} (hX : 3 ≤ X) (hhm : hm ≤ X) :
    (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => ¬ (n + hm).Prime),
      ArithmeticFunction.vonMangoldt (n + hm)) ≤
      4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 := by
  have hshift : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => ¬ (n + hm).Prime),
        ArithmeticFunction.vonMangoldt (n + hm)) =
      ∑ k ∈ (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k := by
    have hbij : (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime) =
        ((Finset.Icc X (2 * X)).filter (fun n => ¬ (n + hm).Prime)).image (fun n => n + hm) := by
      ext k; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hnp⟩
        exact ⟨k - hm, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
      · rintro ⟨n, ⟨⟨hn1, hn2⟩, hnp⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, hnp⟩
    rw [hbij, Finset.sum_image (fun x _ y _ heq => by omega)]
  rw [hshift]
  set S := (Finset.Icc 2 (Nat.sqrt (3 * X))) ×ˢ (Finset.Icc 2 (Nat.log 2 (3 * X)))
  have hsub : ((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime)).filter
      (fun k => ArithmeticFunction.vonMangoldt k ≠ 0) ⊆ S.image (fun x => x.1 ^ x.2) := by
    intro k hk
    obtain ⟨hk1, hne⟩ := mem_filter.mp hk
    obtain ⟨hkI, hnp⟩ := mem_filter.mp hk1
    have hpp : IsPrimePow k := by
      by_contra hnot
      exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnot])
    obtain ⟨p, e, hp_prime, he_pos, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_prime
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1; simp at hnp; exact hnp hp
    have hpe_le : p ^ e ≤ 3 * X := (mem_Icc.mp hkI).2.trans (by omega)
    have hp_sq : p ≤ Nat.sqrt (3 * X) := by
      rw [Nat.le_sqrt]
      have h1 : p * p = p ^ 2 := by ring
      rw [h1]; exact (Nat.pow_le_pow_right hp.pos he2).trans hpe_le
    have he_log : e ≤ Nat.log 2 (3 * X) := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      exact (Nat.pow_le_pow_left hp.two_le e).trans hpe_le
    exact mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_sq⟩, mem_Icc.mpr ⟨he2, he_log⟩⟩, rfl⟩
  have hfilt : (∑ k ∈ (Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ ((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime)).filter
        (fun k => ArithmeticFunction.vonMangoldt k ≠ 0), ArithmeticFunction.vonMangoldt k := by
    symm
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs with h <;> simp_all
  rw [hfilt]
  have hX3R : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog3X_nn : 0 ≤ Real.log (3 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hterm : ∀ k ∈ ((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime)).filter
      (fun k => ArithmeticFunction.vonMangoldt k ≠ 0),
      ArithmeticFunction.vonMangoldt k ≤ Real.log (3 * (X : ℝ)) := by
    intro k hk
    have hk_le : k ≤ 3 * X := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).2.trans (by omega)
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := k)
    have hk_pos : 1 ≤ k := by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1; omega
    have h2 : Real.log (k : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hk_pos) (by exact_mod_cast hk_le)
    exact h1.trans h2
  have hsum1 : (∑ k ∈ ((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime)).filter
        (fun k => ArithmeticFunction.vonMangoldt k ≠ 0), ArithmeticFunction.vonMangoldt k) ≤
      ((S.image (fun x => x.1 ^ x.2)).card : ℝ) * Real.log (3 * (X : ℝ)) := by
    calc
      _ ≤ ∑ _k ∈ ((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime)).filter
            (fun k => ArithmeticFunction.vonMangoldt k ≠ 0), Real.log (3 * (X : ℝ)) := Finset.sum_le_sum hterm
      _ = ((((Finset.Icc (X + hm) (2 * X + hm)).filter (fun k => ¬ k.Prime)).filter
            (fun k => ArithmeticFunction.vonMangoldt k ≠ 0)).card : ℝ) * Real.log (3 * (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.image (fun x => x.1 ^ x.2)).card : ℝ) * Real.log (3 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hlog3X_nn
  have hcardS : ((S.image (fun x => x.1 ^ x.2)).card : ℝ) ≤
      Real.sqrt (3 * (X : ℝ)) * (2 * Real.log (3 * (X : ℝ))) := by
    have h1 : (S.image (fun x => x.1 ^ x.2)).card ≤ S.card := Finset.card_image_le
    have h2 : S.card = (Finset.Icc 2 (Nat.sqrt (3 * X))).card * (Finset.Icc 2 (Nat.log 2 (3 * X))).card :=
      Finset.card_product _ _
    have h3 : (Finset.Icc 2 (Nat.sqrt (3 * X))).card ≤ Nat.sqrt (3 * X) := by
      rw [Nat.card_Icc]; omega
    have h4 : (Finset.Icc 2 (Nat.log 2 (3 * X))).card ≤ Nat.log 2 (3 * X) := by
      rw [Nat.card_Icc]; omega
    have hsqrt_le : (Nat.sqrt (3 * X) : ℝ) ≤ Real.sqrt (3 * (X : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq, ← Nat.cast_mul]
      have hsq : ((Nat.sqrt (3 * X) * Nat.sqrt (3 * X) : ℕ) : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by
        exact_mod_cast Nat.sqrt_le (3 * X)
      push_cast at hsq ⊢; exact hsq
    have hlog2_le : (Nat.log 2 (3 * X) : ℝ) ≤ 2 * Real.log (3 * (X : ℝ)) := by
      have hpow : 2 ^ Nat.log 2 (3 * X) ≤ 3 * X := Nat.pow_log_le_self 2 (by omega)
      have hpowR : (2 : ℝ) ^ (Nat.log 2 (3 * X)) ≤ 3 * (X : ℝ) := by exact_mod_cast hpow
      have hl := Real.log_le_log (by positivity) hpowR
      rw [Real.log_pow] at hl
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt
        have h4eq : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (3 * X))]
    have hprod : ((S.image (fun x => x.1 ^ x.2)).card : ℝ) ≤
        (Nat.sqrt (3 * X) : ℝ) * (Nat.log 2 (3 * X) : ℝ) := by
      have : (S.image (fun x => x.1 ^ x.2)).card ≤ Nat.sqrt (3 * X) * Nat.log 2 (3 * X) :=
        h1.trans (h2.symm ▸ Nat.mul_le_mul h3 h4)
      exact_mod_cast this
    exact hprod.trans (mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hfinal := hsum1.trans (mul_le_mul_of_nonneg_right hcardS hlog3X_nn)
  have hre : Real.sqrt (3 * (X : ℝ)) * (2 * Real.log (3 * (X : ℝ))) * Real.log (3 * (X : ℝ)) =
      2 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 := by ring
  have hnn : 0 ≤ Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 := by positivity
  linarith

lemma sum_inv_totient2_sq_gt1_le {D R : ℕ} (hD : 10 ≤ D) :
    (∑ d ∈ (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial D)),
      (1 : ℝ) / ((totient2 d : ℝ) ^ 2)) ≤ 8 / (D : ℝ) := by
  set P := (Finset.Icc (D + 1) R).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime ∧ D < p := fun p hp => ⟨(mem_filter.mp hp).2, by have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega⟩
  have hsub : (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial D)) ⊆
      (P.powerset.erase ∅).image (fun s => ∏ p ∈ s, p) := by
    intro d hd
    obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
    have hd2 : 2 ≤ d := (mem_Icc.mp hdI).1
    have hdR : d ≤ R := (mem_Icc.mp hdI).2
    have hpfP : d.primeFactors ⊆ P := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp_gt : D < p := by
        by_contra hle
        exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd ((prime_dvd_primorial_iff hpp).mpr (by omega)))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd (by omega) hpd).trans hdR⟩, hpp⟩
    have hne : d.primeFactors ≠ ∅ := by
      intro hemp
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [hemp, Finset.prod_empty] at hprod; omega
    exact mem_image.mpr ⟨d.primeFactors, mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hpfP⟩,
      Nat.prod_primeFactors_of_squarefree hsq⟩
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset.erase ∅ : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have hsub1 : s1 ⊆ P := Finset.mem_powerset.mp (mem_erase.mp (Finset.mem_coe.mp hs1)).2
    have hsub2 : s2 ⊆ P := Finset.mem_powerset.mp (mem_erase.mp (Finset.mem_coe.mp hs2)).2
    have hpf : ∀ s ⊆ P, (∏ p ∈ s, p).primeFactors = s := fun s hs => by
      have hne0 : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hP p (hs hp)).1.pos).ne'
      ext p; rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        obtain ⟨q, hqs, hqp⟩ := (prime_dvd_finset_prod_iff hpp _ _).mp hpd
        exact ((Nat.prime_dvd_prime_iff_eq hpp (hP q (hs hqs)).1).mp hqp) ▸ hqs
      · intro hp; exact ⟨(hP p (hs hp)).1, Finset.dvd_prod_of_mem id hp, hne0⟩
    dsimp only at heq
    rw [← hpf s1 hsub1, ← hpf s2 hsub2, heq]
  have h1 : (∑ d ∈ (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial D)),
        (1 : ℝ) / ((totient2 d : ℝ) ^ 2)) ≤
      ∑ s ∈ P.powerset.erase ∅, (1 : ℝ) / ((totient2 (∏ p ∈ s, p) : ℝ) ^ 2) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((totient2 d : ℝ) ^ 2))
    rwa [Finset.sum_image hinj] at hle
  have htot2_prod : ∀ s ⊆ P, (1 : ℝ) / ((totient2 (∏ p ∈ s, p) : ℝ) ^ 2) =
      ∏ p ∈ s, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [totient2_one]
    | insert a s ha ih =>
      have hap := hP a (hs (mem_insert_self a s))
      have hs' : s ⊆ P := fun p hp => hs (mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hap.1 (hP q (hs' hq)).1).mpr (fun h => ha (h ▸ hq))
      have hs_ne0 : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun q hq => (hP q (hs' hq)).1.pos).ne'
      rw [Finset.prod_insert ha, Finset.prod_insert ha, totient2_mul_coprime hcop hap.1.ne_zero hs_ne0,
          totient2_prime hap.1, Nat.cast_mul, mul_pow, ← ih hs', Nat.cast_sub hap.1.two_le, Nat.cast_two]
      rw [one_div, mul_inv, ← one_div, ← one_div]
  have h2 : (∑ s ∈ P.powerset.erase ∅, (1 : ℝ) / ((totient2 (∏ p ∈ s, p) : ℝ) ^ 2)) =
      (∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 2) ^ 2))) - 1 := by
    have h3 : (∑ s ∈ P.powerset.erase ∅, (1 : ℝ) / ((totient2 (∏ p ∈ s, p) : ℝ) ^ 2)) =
        ∑ s ∈ P.powerset.erase ∅, ∏ p ∈ s, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) :=
      Finset.sum_congr rfl fun s hs => htot2_prod s (Finset.mem_powerset.mp (mem_erase.mp hs).2)
    rw [h3, prod_one_add_eq_sum_powerset]
    have hmem : (∅ : Finset ℕ) ∈ P.powerset := Finset.empty_mem_powerset P
    rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty]; ring
  have h3 : (∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 2) ^ 2))) ≤
      Real.exp (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_nonneg (fun p _ => by positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 2) ^ 2))]
  have hsum_tail : (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) ≤ 2 / (D : ℝ) := by
    have hsubI : P ⊆ Finset.Icc (D + 1) R := Finset.filter_subset _ _
    have hpt : ∀ m ∈ Finset.Icc (D + 1) R, (1 : ℝ) / (((m : ℝ) - 2) ^ 2) ≤
        1 / ((m : ℝ) - 3) - 1 / ((m : ℝ) - 2) := by
      intro m hm
      have hm11 : (11 : ℝ) ≤ (m : ℝ) := by have := (mem_Icc.mp hm).1; exact_mod_cast (show 11 ≤ m by omega)
      have hpos1 : (0 : ℝ) < (m : ℝ) - 3 := by linarith
      have hpos2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
      have heq : 1 / ((m : ℝ) - 3) - 1 / ((m : ℝ) - 2) = 1 / (((m : ℝ) - 3) * ((m : ℝ) - 2)) := by
        field_simp [hpos1.ne', hpos2.ne']; ring
      rw [heq]
      refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (mul_pos hpos1 hpos2) ?_
      nlinarith
    have hs1 : (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) ≤
        ∑ m ∈ Finset.Icc (D + 1) R, (1 : ℝ) / (((m : ℝ) - 2) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity
    have hs2 := Finset.sum_le_sum hpt
    have htel : (∑ m ∈ Finset.Icc (D + 1) R, (1 / ((m : ℝ) - 3) - 1 / ((m : ℝ) - 2))) ≤ 1 / ((D : ℝ) - 2) := by
      by_cases hDR : D + 1 ≤ R
      · have hrec : ∀ k : ℕ, (∑ m ∈ Finset.Icc (D + 1) (D + 1 + k), (1 / ((m : ℝ) - 3) - 1 / ((m : ℝ) - 2))) =
            1 / ((D : ℝ) - 2) - 1 / (((D + 1 + k : ℕ) : ℝ) - 2) := by
          intro k
          induction k with
          | zero => simp; ring
          | succ k ih =>
            have heq : Finset.Icc (D + 1) (D + 1 + (k + 1)) = insert (D + 1 + k + 1) (Finset.Icc (D + 1) (D + 1 + k)) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [heq, Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
            have hsub : (((D + 1 + k + 1 : ℕ) : ℝ) - 3) = (((D + 1 + k : ℕ) : ℝ) - 2) := by push_cast; ring
            rw [hsub]; ring
        have hRk : R = D + 1 + (R - (D + 1)) := by omega
        rw [hRk, hrec (R - (D + 1))]
        have hD10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hpos : (0 : ℝ) ≤ 1 / (((D + 1 + (R - (D + 1)) : ℕ) : ℝ) - 2) := by
          have : (9 : ℝ) ≤ (((D + 1 + (R - (D + 1)) : ℕ) : ℝ) - 2) := by push_cast; linarith
          positivity
        linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have hD10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have : (0 : ℝ) < (D : ℝ) - 2 := by linarith
        positivity
    have hD10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD2 : 1 / ((D : ℝ) - 2) ≤ 2 / (D : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact ((hs1.trans hs2).trans htel).trans hD2
  have hexp_le : Real.exp (2 / (D : ℝ)) - 1 ≤ 8 / (D : ℝ) := by
    have hD10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have ht : 2 / (D : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 := Real.add_one_le_exp (-(2 / (D : ℝ)))
    have hpos : (0 : ℝ) < 1 - 2 / (D : ℝ) := by linarith
    have heinv : 1 - 2 / (D : ℝ) ≤ (Real.exp (2 / (D : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; linarith
    have he_ub : Real.exp (2 / (D : ℝ)) ≤ 1 / (1 - 2 / (D : ℝ)) := by
      rw [le_div_iff₀ hpos]
      have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (2 / (D : ℝ))).le
      rwa [mul_inv_cancel₀ (Real.exp_pos (2 / (D : ℝ))).ne'] at hm
    have h4eq : 4 / (D : ℝ) = 2 * (2 / (D : ℝ)) := by ring
    have h8eq : 8 / (D : ℝ) = 4 * (2 / (D : ℝ)) := by ring
    have hnn : (0 : ℝ) ≤ 2 / (D : ℝ) := by positivity
    have h2 : 1 / (1 - 2 / (D : ℝ)) - 1 ≤ 4 / (D : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hpos]
      nlinarith only [ht, hnn, h4eq]
    linarith only [he_ub, h2, h4eq, h8eq, hnn]
  exact (h1.trans (h2.symm ▸ (sub_le_sub_right (h3.trans (Real.exp_le_exp.mpr hsum_tail)) 1))).trans hexp_le

/-- Coordinate set of squarefree integers in `[1, M]` coprime to `W`. -/
def CoordSqf (M W : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d W)

/-- Cartesian product of `K` copies of `CoordSqf M W`. -/
def SqfTupleBox (K M W : ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun _ : Fin K => CoordSqf M W)

/-- Pairwise-coprime truncated Maynard tuple box (`∏ d_i ≤ R`). -/
def TupleBox (K R W : ℕ) : Finset (Fin K → ℕ) :=
  (SqfTupleBox K R W).filter (fun d => Squarefree (∏ i : Fin K, d i) ∧ (∏ i : Fin K, d i) ≤ R)

lemma mem_CoordSqf_iff {M W d : ℕ} :
    d ∈ CoordSqf M W ↔ 1 ≤ d ∧ d ≤ M ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [CoordSqf, mem_filter, mem_Icc, and_assoc]

lemma mem_SqfTupleBox_iff {K M W : ℕ} {d : Fin K → ℕ} :
    d ∈ SqfTupleBox K M W ↔ ∀ i : Fin K, 1 ≤ d i ∧ d i ≤ M ∧ Squarefree (d i) ∧ Nat.Coprime (d i) W := by
  simp only [SqfTupleBox, Fintype.mem_piFinset, mem_CoordSqf_iff]

lemma pairwise_coprime_of_squarefree_prod {K : ℕ} {d : Fin K → ℕ} (hsq : Squarefree (∏ i : Fin K, d i)) :
    ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (d j) := by
  intro i j hne
  have hdvd : d i * d j ∣ ∏ k : Fin K, d k := by
    have hsub : ({i, j} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hp := Finset.prod_dvd_prod_of_subset ({i, j} : Finset (Fin K)) Finset.univ d hsub
    rwa [Finset.prod_pair hne] at hp
  have hsq2 : Squarefree (d i * d j) := squarefree_of_dvd hsq hdvd
  exact (Nat.squarefree_mul_iff.mp hsq2).1

lemma squarefree_prod_of_pairwise_coprime {K : ℕ} {d : Fin K → ℕ}
    (hsq : ∀ i : Fin K, Squarefree (d i))
    (hcop : ∀ i j : Fin K, i ≠ j → Nat.Coprime (d i) (d j)) :
    Squarefree (∏ i : Fin K, d i) := by
  have hgen : ∀ s : Finset (Fin K), Squarefree (∏ i ∈ s, d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
      refine ⟨Nat.Coprime.prod_right fun j hj => hcop a j (fun heq => ha (heq ▸ hj)), hsq a, ih⟩
  exact hgen Finset.univ

lemma card_TupleBox_le {K R W : ℕ} (hR : 1 ≤ R) :
    ((TupleBox K R W).card : ℝ) ≤ (R : ℝ) * (Real.log (R : ℝ) + 1) ^ K := by
  have h1 : ((TupleBox K R W).card : ℝ) ≤ (R : ℝ) * ∑ d ∈ TupleBox K R W, (1 : ℝ) / ((∏ i : Fin K, d i : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ((TupleBox K R W).card : ℝ) = ∑ _d ∈ TupleBox K R W, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ d ∈ TupleBox K R W, (R : ℝ) * ((1 : ℝ) / ((∏ i : Fin K, d i : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_box := mem_filter.mp hd
        have hd_pos : 0 < ∏ i : Fin K, d i :=
          Finset.prod_pos fun i _ => (mem_SqfTupleBox_iff.mp hd_box.1 i).1
        rw [mul_one_div, one_le_div (by exact_mod_cast hd_pos)]
        exact_mod_cast hd_box.2.2
  have h2 : (∑ d ∈ TupleBox K R W, (1 : ℝ) / ((∏ i : Fin K, d i : ℕ) : ℝ)) ≤
      ∑ d ∈ Fintype.piFinset (fun _ : Fin K => Finset.Icc 1 R), (1 : ℝ) / ((∏ i : Fin K, d i : ℕ) : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    rw [Fintype.mem_piFinset]
    intro i
    have hi := mem_SqfTupleBox_iff.mp (mem_filter.mp hd).1 i
    exact mem_Icc.mpr ⟨hi.1, hi.2.1⟩
  have h3 : (∑ d ∈ Fintype.piFinset (fun _ : Fin K => Finset.Icc 1 R), (1 : ℝ) / ((∏ i : Fin K, d i : ℕ) : ℝ)) =
      (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) ^ K := by
    have hpt : ∀ d : Fin K → ℕ, (1 : ℝ) / ((∏ i : Fin K, d i : ℕ) : ℝ) = ∏ i : Fin K, (1 : ℝ) / (d i : ℝ) := fun d => by
      push_cast; rw [one_div, ← Finset.prod_inv_distrib]; simp only [one_div]
    simp_rw [hpt]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin K => Finset.Icc 1 R) (f := fun (_ : Fin K) (n : ℕ) => (1 : ℝ) / (n : ℝ)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)) ≤ Real.log (R : ℝ) + 1 := by
    have := (abs_le.mp (harmonic_approx R hR)).2; linarith
  have h4_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.symm ▸ pow_le_pow_left₀ h4_nn h4 K)) (Nat.cast_nonneg R)))

end TZPS
