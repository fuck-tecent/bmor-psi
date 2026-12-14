import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.Defs

open Finset BigOperators

namespace FouvryRadziwillDiv

/-! ### Section 1: Properties of `tauK` -/

private def tauKNat (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin n)).filter
    (fun f : Fin k → Fin n => (∏ i : Fin k, ((f i).val + 1)) = n)).card

private lemma tauK_eq_cast (k n : ℕ) : tauK k n = (tauKNat k n : ℝ) := rfl

private lemma tauKNat_zero_k (n : ℕ) : tauKNat 0 n = if n = 1 then 1 else 0 := by
  unfold tauKNat
  split_ifs with hn
  · subst hn
    simp
  · have hfilt : (Finset.univ : Finset (Fin 0 → Fin n)).filter
        (fun f : Fin 0 → Fin n => (∏ i : Fin 0, ((f i).val + 1)) = n) = ∅ := by
      ext f
      simp [Ne.symm hn]
    rw [hfilt, Finset.card_empty]

private lemma tauKNat_succ (k n : ℕ) (hn : 1 ≤ n) :
    tauKNat (k + 1) n = ∑ d ∈ n.divisors, tauKNat k (n / d) := by
  have hn0 : n ≠ 0 := by omega
  let S : Finset (Fin (k + 1) → Fin n) :=
    (Finset.univ : Finset (Fin (k + 1) → Fin n)).filter
      (fun f : Fin (k + 1) → Fin n => (∏ i : Fin (k + 1), ((f i).val + 1)) = n)
  have hmaps : ∀ f ∈ S, (f 0).val + 1 ∈ n.divisors := by
    intro f hf
    have hprod : (∏ i : Fin (k + 1), ((f i).val + 1)) = n := (Finset.mem_filter.mp hf).2
    rw [Fin.prod_univ_succ] at hprod
    exact Nat.mem_divisors.mpr ⟨⟨∏ i : Fin k, ((f i.succ).val + 1), hprod.symm⟩, hn0⟩
  have hfib : S.card = ∑ d ∈ n.divisors, (S.filter (fun f => (f 0).val + 1 = d)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  change S.card = ∑ d ∈ n.divisors, tauKNat k (n / d)
  rw [hfib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
  have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd1
  have hnd_le : n / d ≤ n := Nat.div_le_self n d
  have hd_le : d ≤ n := Nat.le_of_dvd hn hdn
  unfold tauKNat
  refine Finset.card_bij
    (fun (f : Fin (k + 1) → Fin n) (hf : f ∈ S.filter (fun f => (f 0).val + 1 = d)) =>
      fun j : Fin k => ⟨(f j.succ).val, by
        have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
        have hf0 : (f 0).val + 1 = d := (Finset.mem_filter.mp hf).2
        have hprod : (∏ i : Fin (k + 1), ((f i).val + 1)) = n := (Finset.mem_filter.mp hfS).2
        rw [Fin.prod_univ_succ, hf0] at hprod
        have htail : (∏ i : Fin k, ((f i.succ).val + 1)) = n / d :=
          Nat.eq_div_of_mul_eq_right (by omega) hprod
        have hdvd : (f j.succ).val + 1 ∣ n / d := by
          rw [← htail]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hle : (f j.succ).val + 1 ≤ n / d := Nat.le_of_dvd hnd1 hdvd
        omega⟩)
    ?_ ?_ ?_
  · intro f hf
    have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
    have hf0 : (f 0).val + 1 = d := (Finset.mem_filter.mp hf).2
    have hprod : (∏ i : Fin (k + 1), ((f i).val + 1)) = n := (Finset.mem_filter.mp hfS).2
    rw [Fin.prod_univ_succ, hf0] at hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Nat.eq_div_of_mul_eq_right (by omega) hprod
  · intro f₁ hf₁ f₂ hf₂ heq
    have hf₁0 : (f₁ 0).val + 1 = d := (Finset.mem_filter.mp hf₁).2
    have hf₂0 : (f₂ 0).val + 1 = d := (Finset.mem_filter.mp hf₂).2
    funext i
    refine Fin.cases ?_ ?_ i
    · exact Fin.ext (by omega)
    · intro j
      have hj := congrArg (fun g : Fin k → Fin (n / d) => (g j).val) heq
      exact Fin.ext hj
  · intro g hg
    have hg_prod : (∏ j : Fin k, ((g j).val + 1)) = n / d := (Finset.mem_filter.mp hg).2
    let f : Fin (k + 1) → Fin n :=
      Fin.cons ⟨d - 1, by omega⟩ (fun j : Fin k => ⟨(g j).val, lt_of_lt_of_le (g j).isLt hnd_le⟩)
    refine ⟨f, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Fin.prod_univ_succ]
        simp only [f, Fin.cons_zero, Fin.cons_succ]
        rw [show d - 1 + 1 = d by omega, hg_prod, Nat.mul_div_cancel' hdn]
      · simp only [f, Fin.cons_zero]
        omega
    · funext j
      exact Fin.ext (by simp [f])

theorem tauK_nonneg (k n : ℕ) : 0 ≤ tauK k n :=
  Nat.cast_nonneg _

theorem tauK_zero (k : ℕ) (hk : 1 ≤ k) : tauK k 0 = 0 := by
  rw [tauK_eq_cast]
  have h0 : tauKNat k 0 = 0 := by
    unfold tauKNat
    have hempty : (Finset.univ : Finset (Fin k → Fin 0)).filter
        (fun f : Fin k → Fin 0 => (∏ i : Fin k, ((f i).val + 1)) = 0) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact Fin.elim0 (f ⟨0, hk⟩)
    rw [hempty, Finset.card_empty]
  simp [h0]

private lemma tauKNat_one (k : ℕ) : tauKNat k 1 = 1 := by
  induction k with
  | zero => simp [tauKNat_zero_k]
  | succ k ih =>
    rw [tauKNat_succ k 1 (by norm_num)]
    simp [ih]

theorem tauK_one (k : ℕ) : tauK k 1 = 1 := by
  rw [tauK_eq_cast, tauKNat_one, Nat.cast_one]

private lemma tauKNat_prime (k p : ℕ) (hp : p.Prime) : tauKNat k p = k := by
  induction k with
  | zero =>
    simp [tauKNat_zero_k, hp.ne_one]
  | succ k ih =>
    rw [tauKNat_succ k p hp.pos, hp.divisors]
    have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
    rw [Finset.sum_pair hne, Nat.div_one, Nat.div_self hp.pos, ih, tauKNat_one]

theorem tauK_prime (k p : ℕ) (hp : p.Prime) : tauK k p = (k : ℝ) := by
  rw [tauK_eq_cast, tauKNat_prime k p hp]

private lemma gcd_mul_of_dvd_coprime {a b m : ℕ} (ha : a ∣ m) (hb : Nat.Coprime b m) :
    Nat.gcd (a * b) m = a := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right a b) ha)
  have hcop : Nat.Coprime (Nat.gcd (a * b) m) b :=
    hb.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * b) m)
  exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (a * b) m)

private lemma tauKNat_mul_of_coprime (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    tauKNat k (m * n) = tauKNat k m * tauKNat k n := by
  induction k generalizing m n with
  | zero =>
    rw [tauKNat_zero_k, tauKNat_zero_k, tauKNat_zero_k]
    by_cases hm1 : m = 1 <;> by_cases hn1 : n = 1 <;> simp [hm1, hn1, mul_eq_one]
  | succ k ih =>
    have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
    rw [tauKNat_succ k (m * n) hmn, tauKNat_succ k m hm, tauKNat_succ k n hn]
    have hdiv_eq : (m * n).divisors =
        (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hd, _⟩
        obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd
        exact ⟨(d₁, d₂), ⟨⟨hd₁, by omega⟩, ⟨hd₂, by omega⟩⟩, rfl⟩
      · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd₁, _⟩, ⟨hd₂, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hd₁ hd₂, by omega⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
        ((m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      have ha₁ : a₁ ∣ m := (Nat.mem_divisors.mp h₁'.1).1
      have hb₁ : b₁ ∣ n := (Nat.mem_divisors.mp h₁'.2).1
      have ha₂ : a₂ ∣ m := (Nat.mem_divisors.mp h₂'.1).1
      have hb₂ : b₂ ∣ n := (Nat.mem_divisors.mp h₂'.2).1
      have hcop_b1_m : Nat.Coprime b₁ m := hcop.symm.coprime_dvd_left hb₁
      have hcop_b2_m : Nat.Coprime b₂ m := hcop.symm.coprime_dvd_left hb₂
      have hg1 : Nat.gcd (a₁ * b₁) m = a₁ := gcd_mul_of_dvd_coprime ha₁ hcop_b1_m
      have hg2 : Nat.gcd (a₂ * b₂) m = a₂ := gcd_mul_of_dvd_coprime ha₂ hcop_b2_m
      have ha_eq : a₁ = a₂ := by rw [← hg1, ← hg2, heq]
      have ha₁_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha₁ hm
      have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (by rwa [← ha_eq] at heq)
      exact Prod.ext ha_eq hb_eq
    rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd₁m : d₁ ∣ m := (Nat.mem_divisors.mp hd₁).1
    have hd₂n : d₂ ∣ n := (Nat.mem_divisors.mp hd₂).1
    have hm' : 1 ≤ m / d₁ := Nat.div_pos (Nat.le_of_dvd hm hd₁m) (Nat.pos_of_dvd_of_pos hd₁m hm)
    have hn' : 1 ≤ n / d₂ := Nat.div_pos (Nat.le_of_dvd hn hd₂n) (Nat.pos_of_dvd_of_pos hd₂n hn)
    have hdiv_mul : (m * n) / (d₁ * d₂) = (m / d₁) * (n / d₂) := by
      have hmul : (d₁ * d₂) * ((m / d₁) * (n / d₂)) = m * n := by
        calc
          (d₁ * d₂) * ((m / d₁) * (n / d₂))
            = (d₁ * (m / d₁)) * (d₂ * (n / d₂)) := by ring
          _ = m * n := by rw [Nat.mul_div_cancel' hd₁m, Nat.mul_div_cancel' hd₂n]
      have hd12_pos : 0 < d₁ * d₂ :=
        Nat.mul_pos (Nat.pos_of_dvd_of_pos hd₁m hm) (Nat.pos_of_dvd_of_pos hd₂n hn)
      exact (Nat.eq_div_of_mul_eq_right hd12_pos.ne' hmul).symm
    have hcop' : Nat.Coprime (m / d₁) (n / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁m)).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂n)
    rw [hdiv_mul, ih (m / d₁) (n / d₂) hm' hn' hcop']

theorem tauK_mul_of_coprime (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    tauK k (m * n) = tauK k m * tauK k n := by
  rw [tauK_eq_cast, tauK_eq_cast, tauK_eq_cast, tauKNat_mul_of_coprime k m n hm hn hcop,
    Nat.cast_mul]

private lemma tauKNat_mul_le (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tauKNat k (m * n) ≤ tauKNat k m * tauKNat k n := by
  induction k generalizing m n with
  | zero =>
    rw [tauKNat_zero_k, tauKNat_zero_k, tauKNat_zero_k]
    by_cases hm1 : m = 1 <;> by_cases hn1 : n = 1 <;> simp [hm1, hn1, mul_eq_one]
  | succ k ih =>
    have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
    rw [tauKNat_succ k (m * n) hmn, tauKNat_succ k m hm, tauKNat_succ k n hn]
    let split : ℕ → ℕ × ℕ := fun d => (Nat.gcd d m, d / Nat.gcd d m)
    have hsplit_mul : ∀ d : ℕ, (split d).1 * (split d).2 = d := fun d =>
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
    have hsplit_mem : ∀ d ∈ (m * n).divisors, split d ∈ m.divisors ×ˢ n.divisors := by
      intro d hd
      have hdmn : d ∣ m * n := (Nat.mem_divisors.mp hd).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdmn hmn
      have hg_pos : 1 ≤ Nat.gcd d m := Nat.gcd_pos_of_pos_left m hd1
      have hg_dvd_m : Nat.gcd d m ∣ m := Nat.gcd_dvd_right d m
      have hd2_dvd_n : d / Nat.gcd d m ∣ n := by
        have hmul_dvd : Nat.gcd d m * (d / Nat.gcd d m) ∣
            Nat.gcd d m * ((m / Nat.gcd d m) * n) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m), ← mul_assoc,
            Nat.mul_div_cancel' hg_dvd_m]
          exact hdmn
        have h1 : d / Nat.gcd d m ∣ (m / Nat.gcd d m) * n :=
          Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd
        have hcop : Nat.Coprime (d / Nat.gcd d m) (m / Nat.gcd d m) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        exact hcop.dvd_of_dvd_mul_left h1
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hg_dvd_m, by omega⟩, Nat.mem_divisors.mpr ⟨hd2_dvd_n, by omega⟩⟩
    have hinj : Set.InjOn split ((m * n).divisors : Set ℕ) := by
      intro d₁ _ d₂ _ heq
      have h1 := hsplit_mul d₁
      have h2 := hsplit_mul d₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have hterm : ∀ d ∈ (m * n).divisors,
        tauKNat k ((m * n) / d) ≤ tauKNat k (m / (split d).1) * tauKNat k (n / (split d).2) := by
      intro d hd
      have hmem := hsplit_mem d hd
      have hd₁m : (split d).1 ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp hmem).1).1
      have hd₂n : (split d).2 ∣ n := (Nat.mem_divisors.mp (Finset.mem_product.mp hmem).2).1
      have hm' : 1 ≤ m / (split d).1 :=
        Nat.div_pos (Nat.le_of_dvd hm hd₁m) (Nat.pos_of_dvd_of_pos hd₁m hm)
      have hn' : 1 ≤ n / (split d).2 :=
        Nat.div_pos (Nat.le_of_dvd hn hd₂n) (Nat.pos_of_dvd_of_pos hd₂n hn)
      have hdiv_eq : (m * n) / d = (m / (split d).1) * (n / (split d).2) := by
        have hmul : d * ((m / (split d).1) * (n / (split d).2)) = m * n := by
          calc
            d * ((m / (split d).1) * (n / (split d).2))
              = ((split d).1 * (split d).2) * ((m / (split d).1) * (n / (split d).2)) := by
                  rw [hsplit_mul d]
            _ = ((split d).1 * (m / (split d).1)) * ((split d).2 * (n / (split d).2)) := by ring
            _ = m * n := by rw [Nat.mul_div_cancel' hd₁m, Nat.mul_div_cancel' hd₂n]
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hmn
        exact (Nat.eq_div_of_mul_eq_right hd_pos.ne' hmul).symm
      rw [hdiv_eq]
      exact ih (m / (split d).1) (n / (split d).2) hm' hn'
    have himg_sub : (m * n).divisors.image split ⊆ m.divisors ×ˢ n.divisors := by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      exact hsplit_mem d hd
    calc
      ∑ d ∈ (m * n).divisors, tauKNat k ((m * n) / d)
        ≤ ∑ d ∈ (m * n).divisors, tauKNat k (m / (split d).1) * tauKNat k (n / (split d).2) :=
          Finset.sum_le_sum hterm
      _ = ∑ p ∈ (m * n).divisors.image split, tauKNat k (m / p.1) * tauKNat k (n / p.2) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => tauKNat k (m / p.1) * tauKNat k (n / p.2))
            hinj).symm
      _ ≤ ∑ p ∈ m.divisors ×ˢ n.divisors, tauKNat k (m / p.1) * tauKNat k (n / p.2) :=
          Finset.sum_le_sum_of_subset himg_sub
      _ = (∑ d₁ ∈ m.divisors, tauKNat k (m / d₁)) * (∑ d₂ ∈ n.divisors, tauKNat k (n / d₂)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]

theorem tauK_mul_le (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tauK k (m * n) ≤ tauK k m * tauK k n := by
  rw [tauK_eq_cast, tauK_eq_cast, tauK_eq_cast]
  have h := tauKNat_mul_le k m n hm hn
  exact_mod_cast h

private lemma tauKNat_le_tau_pow (k n : ℕ) (hn : 1 ≤ n) :
    tauKNat k n ≤ (n.divisors.card) ^ k := by
  induction k generalizing n with
  | zero =>
    rw [tauKNat_zero_k, pow_zero]
    split_ifs <;> omega
  | succ k ih =>
    rw [tauKNat_succ k n hn, pow_succ']
    calc
      ∑ d ∈ n.divisors, tauKNat k (n / d)
        ≤ ∑ d ∈ n.divisors, ((n / d).divisors.card) ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hnd1 : 1 ≤ n / d :=
            Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
          exact ih (n / d) hnd1
      _ ≤ ∑ _d ∈ n.divisors, (n.divisors.card) ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hsub : (n / d).divisors ⊆ n.divisors := by
            intro u hu
            exact Nat.mem_divisors.mpr
              ⟨(Nat.mem_divisors.mp hu).1.trans (Nat.div_dvd_of_dvd hdn), by omega⟩
          exact Nat.pow_le_pow_left (Finset.card_le_card hsub) k
      _ = n.divisors.card * (n.divisors.card) ^ k := by
          rw [Finset.sum_const, smul_eq_mul]

theorem tauK_le_tau_pow (k n : ℕ) (hn : 1 ≤ n) :
    tauK k n ≤ ((n.divisors.card : ℝ) ^ k) := by
  rw [tauK_eq_cast]
  have h := tauKNat_le_tau_pow k n hn
  exact_mod_cast h

theorem tauK_zero_k (n : ℕ) : tauK 0 n = if n = 1 then 1 else 0 := by
  rw [tauK_eq_cast, tauKNat_zero_k]
  split_ifs <;> simp

theorem tauK_succ_eq (k n : ℕ) (hn : 1 ≤ n) :
    tauK (k + 1) n = ∑ d ∈ n.divisors, tauK k (n / d) := by
  simp only [tauK_eq_cast]
  rw [tauKNat_succ k n hn, Nat.cast_sum]

theorem tauK_le_sq (k n : ℕ) : tauK k n ≤ (tauK k n) ^ 2 := by
  rw [tauK_eq_cast, sq]
  have h : tauKNat k n ≤ tauKNat k n * tauKNat k n := Nat.le_mul_self _
  exact_mod_cast h

/-! ### Section 2: Elementary Selberg `Λ²` Upper-Bound Sieve in APs -/

private lemma prod_one_add_powerset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ S, (1 + f i) = ∑ T ∈ S.powerset, ∏ i ∈ T, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun T hT1 hT2 => by
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U)))]
    have himg : ∑ T ∈ S.powerset.image (insert a), ∏ i ∈ T, f i =
        f a * ∑ U ∈ S.powerset, ∏ i ∈ U, f i := by
      rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq => by
        have h1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
        have h2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
        have := congrArg (fun s => Finset.erase s a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.prod_insert haU]
    rw [himg]
    ring

private lemma primeFactors_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  have hprod0 : ∏ p ∈ T, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero
  ext r
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hr, hrdvd, _⟩
    obtain ⟨p, hpT, hrp⟩ := hr.prime.exists_mem_finset_dvd hrdvd
    have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hT p hpT)).mp hrp
    exact hreq ▸ hpT
  · intro hrT
    exact ⟨hT r hrT, Finset.dvd_prod_of_mem _ hrT, hprod0⟩

private lemma squarefree_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hp : p.Prime := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hT' q hq
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd)
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ih hT'⟩

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hfac : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ n.factorization p :=
      hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hge2 : 2 ≤ n.factorization p := by omega
    have hp2 : p * p ∣ n := by
      have h1 : p ^ 2 ∣ p ^ n.factorization p := Nat.pow_dvd_pow p hge2
      have h2 : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      simpa [sq] using h1.trans h2
    exact hp'.ne_one (Nat.isUnit_iff.mp (hn p hp2))
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  calc
    ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac p hp, pow_one]
    _ = n := hprod

private lemma totient_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
    have hp : p.Prime := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hT' q hq
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd)
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hT']

private lemma totient_eq_prod_of_squarefree {n : ℕ} (hn : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  conv_lhs => rw [← prod_primeFactors_eq_of_squarefree hn]
  exact totient_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma self_div_totient_eq_sum_inv_totient_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ r ∈ d.divisors, (1 / (Nat.totient r : ℝ)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree hd
  have htot_prod : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
    totient_eq_prod_of_squarefree hd
  have hdiv_eq : d.divisors = d.primeFactors.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p) := by
    ext r
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hrd, _⟩
      have hrsq : Squarefree r := hd.squarefree_of_dvd hrd
      refine ⟨r.primeFactors, fun p hp => ?_, prod_primeFactors_eq_of_squarefree hrsq⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hrd, hd0⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨?_, hd0⟩
      rw [← hd_prod]
      exact Finset.prod_dvd_prod_of_subset T d.primeFactors (fun p => p) hT
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 := primeFactors_prod_of_primes (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp))
    have h2 := primeFactors_prod_of_primes (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp))
    rw [← h1, ← h2, heq]
  have hratio : (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ d.primeFactors, (1 + 1 / ((p - 1 : ℕ) : ℝ)) := by
    calc
      (d : ℝ) / (Nat.totient d : ℝ)
        = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) / ((∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) := by
            rw [hd_prod, htot_prod]
      _ = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
      _ = ∏ p ∈ d.primeFactors, (1 + 1 / ((p - 1 : ℕ) : ℝ)) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
            have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
            have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hsub] at hp1_pos ⊢
            field_simp [hp1_pos.ne']
            ring
  rw [hratio, prod_one_add_powerset, hdiv_eq, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT_primes : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  rw [totient_prod_of_primes hT_primes, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]

private lemma self_div_totient_eq_rad {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) =
      ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ q.primeFactors, p) : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have htot_eq_nat : q * ∏ p ∈ q.primeFactors, (p - 1) =
      q.totient * ∏ p ∈ q.primeFactors, p := by
    have hself : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hq0
      simpa [Finsupp.prod, Nat.support_factorization] using h.symm
    have htot : q.totient = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1)) := by
      have h := Nat.totient_eq_prod_factorization hq0
      simpa [Finsupp.prod, Nat.support_factorization] using h
    calc
      q * ∏ p ∈ q.primeFactors, (p - 1)
        = (∏ p ∈ q.primeFactors, p ^ (q.factorization p)) * ∏ p ∈ q.primeFactors, (p - 1) :=
            congrArg (· * _) hself
      _ = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p) * (p - 1)) :=
            (Finset.prod_mul_distrib).symm
      _ = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1) * p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpos : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd
              (Nat.prime_of_mem_primeFactors hp) hq0 (Nat.dvd_of_mem_primeFactors hp)
            have hpow : p ^ q.factorization p = p ^ (q.factorization p - 1) * p := by
              conv_lhs =>
                rw [show q.factorization p = (q.factorization p - 1) + 1 by omega, pow_succ]
            rw [hpow]
            ring
      _ = (∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1))) *
            ∏ p ∈ q.primeFactors, p := Finset.prod_mul_distrib
      _ = q.totient * ∏ p ∈ q.primeFactors, p := congrArg (· * _) htot.symm
  have hrad_tot : Nat.totient (∏ p ∈ q.primeFactors, p) = ∏ p ∈ q.primeFactors, (p - 1) :=
    totient_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hrad_pos : (0 : ℝ) < (Nat.totient (∏ p ∈ q.primeFactors, p) : ℝ) := by
    rw [hrad_tot]
    have hpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) := Finset.prod_pos fun p hp => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    exact_mod_cast hpos
  rw [div_eq_div_iff htot_pos.ne' hrad_pos.ne', hrad_tot]
  have hcast : ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) =
      ((q.totient * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast htot_eq_nat
  rw [mul_comm (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ)) (q.totient : ℝ)]
  simpa [Nat.cast_mul] using hcast

private lemma sum_moebius_divisors_real (u : ℕ) (hu : 1 ≤ u) :
    ∑ k ∈ u.divisors, (ArithmeticFunction.moebius k : ℝ) = if u = 1 then 1 else 0 := by
  have hZ : ∑ k ∈ u.divisors, ArithmeticFunction.moebius k = if u = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f u)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) y)] at hmul
    have hsimp : ∑ k ∈ u.divisors, ArithmeticFunction.moebius k *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (u / k) =
        ∑ k ∈ u.divisors, ArithmeticFunction.moebius k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hku : k ∣ u := (Nat.mem_divisors.mp hk).1
      have huk_ne : u / k ≠ 0 := by
        have hpos : 1 ≤ u / k := Nat.div_pos (Nat.le_of_dvd hu hku) (Nat.pos_of_dvd_of_pos hku hu)
        omega
      simp [ArithmeticFunction.zeta_apply, huk_ne]
    rw [hsimp] at hmul
    exact hmul
  have hcast : ((∑ k ∈ u.divisors, ArithmeticFunction.moebius k : ℤ) : ℝ) =
      ((if u = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hZ
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

private lemma abs_moebius_eq_one_of_squarefree {r : ℕ} (hr : Squarefree r) :
    |(ArithmeticFunction.moebius r : ℝ)| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr]
  push_cast
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma sq_moebius_eq_one_of_squarefree {r : ℕ} (hr : Squarefree r) :
    (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma card_Ioc_zero_mod_bounds {X M c : ℕ} (hM : 1 ≤ M) (hc : c < M) :
    X / M ≤ ((Finset.Ioc 0 X).filter (fun n => n % M = c)).card ∧
    ((Finset.Ioc 0 X).filter (fun n => n % M = c)).card ≤ X / M + 1 := by
  constructor
  · by_cases hc0 : c = 0
    · subst hc0
      have himg : (Finset.Icc 1 (X / M)).image (fun j => M * j) ⊆
          (Finset.Ioc 0 X).filter (fun n => n % M = 0) := by
        intro n hn
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hj1, hjX⟩ := Finset.mem_Icc.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hM hj1, ?_⟩,
          Nat.mul_mod_right M j⟩
        exact (Nat.mul_le_mul_left M hjX).trans (Nat.mul_div_le X M)
      have hinj : Set.InjOn (fun j => M * j) (Finset.Icc 1 (X / M) : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hM h
      calc
        X / M = (Finset.Icc 1 (X / M)).card := by simp
        _ = ((Finset.Icc 1 (X / M)).image (fun j => M * j)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ioc 0 X).filter (fun n => n % M = 0)).card := Finset.card_le_card himg
    · have hc1 : 1 ≤ c := by omega
      have himg : (Finset.range (X / M)).image (fun j => M * j + c) ⊆
          (Finset.Ioc 0 X).filter (fun n => n % M = c) := by
        intro n hn
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
        have hjlt : j < X / M := Finset.mem_range.mp hj
        have hle : M * j + c ≤ X := by
          have h1 : M * j + M = M * (j + 1) := by ring
          have h2 : M * (j + 1) ≤ M * (X / M) := Nat.mul_le_mul_left M hjlt
          have h3 : M * (X / M) ≤ X := Nat.mul_div_le X M
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hle⟩, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hinj : Set.InjOn (fun j => M * j + c) (Finset.range (X / M) : Set ℕ) := by
        intro j₁ _ j₂ _ heq
        dsimp only at heq
        have h1 : M * j₁ = M * j₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hM h1
      calc
        X / M = (Finset.range (X / M)).card := (Finset.card_range _).symm
        _ = ((Finset.range (X / M)).image (fun j => M * j + c)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ioc 0 X).filter (fun n => n % M = c)).card := Finset.card_le_card himg
  · have himg : ((Finset.Ioc 0 X).filter (fun n => n % M = c)).image (fun n => n / M) ⊆
        Finset.range (X / M + 1) := by
      intro q hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      have hnX : n ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX))
    have hinj : Set.InjOn (fun n => n / M)
        (((Finset.Ioc 0 X).filter (fun n => n % M = c)) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have hm1 : n₁ % M = c := (Finset.mem_filter.mp hn₁).2
      have hm2 : n₂ % M = c := (Finset.mem_filter.mp hn₂).2
      have h1 := Nat.div_add_mod n₁ M
      have h2 := Nat.div_add_mod n₂ M
      rw [heq, hm1] at h1
      rw [hm2] at h2
      omega
    calc
      ((Finset.Ioc 0 X).filter (fun n => n % M = c)).card
        = (((Finset.Ioc 0 X).filter (fun n => n % M = c)).image (fun n => n / M)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (X / M + 1)).card := Finset.card_le_card himg
      _ = X / M + 1 := Finset.card_range _

private lemma card_Ioc_mod_abs_sub_le {Y : ℝ} {M c : ℕ} (hY : 0 ≤ Y) (hM : 1 ≤ M) (hc : c < M) :
    |(((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) - Y / (M : ℝ)| ≤ 3 := by
  have hfl_le : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c))
      ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => n % M = c)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hunion : ((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)) ∪
      ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => n % M = c)) =
      (Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h0, h1⟩, hm⟩ | ⟨⟨h1, h2⟩, hm⟩)
      · exact ⟨⟨h0, h1.trans hfl_le⟩, hm⟩
      · exact ⟨⟨by omega, h2⟩, hm⟩
    · rintro ⟨⟨h0, h2⟩, hm⟩
      by_cases h1 : n ≤ ⌊Y⌋₊
      · exact Or.inl ⟨⟨h0, h1⟩, hm⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hm⟩
  have hcard_add : ((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)).card +
      ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card =
      ((Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA := card_Ioc_zero_mod_bounds (X := ⌊Y⌋₊) hM hc
  have hB := card_Ioc_zero_mod_bounds (X := ⌊2 * Y⌋₊) hM hc
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdiv_bounds : ∀ X : ℕ, (X : ℝ) / (M : ℝ) - 1 < ((X / M : ℕ) : ℝ) ∧
      ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    intro X
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]
      have h1 : X < (X / M + 1) * M := by
        have := Nat.div_add_mod X M
        have := Nat.mod_lt X hM
        nlinarith
      have h1R : (X : ℝ) < (((X / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1R
      linarith
    · rw [le_div_iff₀ hM_pos]
      have h1 : (X / M) * M ≤ X := Nat.div_mul_le_self X M
      exact_mod_cast h1
  have hA_lo : (⌊Y⌋₊ : ℝ) / (M : ℝ) - 1 ≤
      (((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)).card : ℝ) := by
    have h1 : ((⌊Y⌋₊ / M : ℕ) : ℝ) ≤
        (((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)).card : ℝ) := by exact_mod_cast hA.1
    linarith [(hdiv_bounds ⌊Y⌋₊).1]
  have hA_hi : (((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)).card : ℝ) ≤
      (⌊Y⌋₊ : ℝ) / (M : ℝ) + 1 := by
    have h1 : (((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)).card : ℝ) ≤
        ((⌊Y⌋₊ / M : ℕ) : ℝ) + 1 := by exact_mod_cast hA.2
    linarith [(hdiv_bounds ⌊Y⌋₊).2]
  have hB_lo : (⌊2 * Y⌋₊ : ℝ) / (M : ℝ) - 1 ≤
      (((Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) := by
    have h1 : ((⌊2 * Y⌋₊ / M : ℕ) : ℝ) ≤
        (((Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) := by exact_mod_cast hB.1
    linarith [(hdiv_bounds ⌊2 * Y⌋₊).1]
  have hB_hi : (((Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) ≤
      (⌊2 * Y⌋₊ : ℝ) / (M : ℝ) + 1 := by
    have h1 : (((Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) ≤
        ((⌊2 * Y⌋₊ / M : ℕ) : ℝ) + 1 := by exact_mod_cast hB.2
    linarith [(hdiv_bounds ⌊2 * Y⌋₊).2]
  have haddR : (((Finset.Ioc 0 ⌊Y⌋₊).filter (fun n => n % M = c)).card : ℝ) +
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) =
      (((Finset.Ioc 0 ⌊2 * Y⌋₊).filter (fun n => n % M = c)).card : ℝ) := by
    exact_mod_cast hcard_add
  have hfl1 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
  have hfl2 : Y - 1 < (⌊Y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Y]
  have hfl3 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hfl4 : 2 * Y - 1 < (⌊2 * Y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (2 * Y)]
  have hinv_le : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact hM1
  have hdiff_hi : ((⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ)) / (M : ℝ) ≤ Y / (M : ℝ) + 1 := by
    have h1 : (⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ) ≤ Y + 1 := by linarith
    have h2 : ((⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ)) / (M : ℝ) ≤ (Y + 1) / (M : ℝ) :=
      div_le_div_of_nonneg_right h1 hM_pos.le
    rw [add_div] at h2
    linarith
  have hdiff_lo : Y / (M : ℝ) - 1 ≤ ((⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ)) / (M : ℝ) := by
    have h1 : Y - 1 ≤ (⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ) := by linarith
    have h2 : (Y - 1) / (M : ℝ) ≤ ((⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ)) / (M : ℝ) :=
      div_le_div_of_nonneg_right h1 hM_pos.le
    rw [sub_div] at h2
    linarith
  have hsub_div : (⌊2 * Y⌋₊ : ℝ) / (M : ℝ) - (⌊Y⌋₊ : ℝ) / (M : ℝ) =
      ((⌊2 * Y⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ)) / (M : ℝ) := (sub_div _ _ _).symm
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_primeFactors_eq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (D : ℕ) :
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = S), (1 / (n : ℝ)) ≤
      ∏ p ∈ S, (1 / ((p - 1 : ℕ) : ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 D).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hnI, hpf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_empty] at hprod
      exact Finset.mem_singleton.mpr hprod.symm
    calc
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = ∅), (1 / (n : ℝ))
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let T := (Finset.Icc 1 D).filter (fun n => n.primeFactors = S)
    have hcov : (Finset.Icc 1 D).filter (fun n => n.primeFactors = insert p S) ⊆
        (Finset.Icc 1 D ×ˢ T).image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
      intro n hn
      obtain ⟨hnI, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hnI
      have hn0 : n ≠ 0 := by omega
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (hpf.symm ▸ Finset.mem_insert_self p S)
      set e := n.factorization p
      have he1 : 1 ≤ e := hp.factorization_pos_of_dvd hn0 hpn
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      obtain ⟨n₀, hn_eq⟩ := hpe_dvd
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have hn₀1 : 1 ≤ n₀ := by
        by_contra h0
        push Not at h0
        have h0' : n₀ = 0 := by omega
        rw [h0', mul_zero] at hn_eq
        omega
      have hn₀D : n₀ ≤ D := by
        have h1 : n₀ ≤ p ^ e * n₀ := Nat.le_mul_of_pos_left n₀ hpe_pos
        omega
      have heD : e ≤ D := by
        have h1 : e ≤ 2 ^ e := Nat.lt_two_pow_self.le
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ n := Nat.le_of_dvd hn1 ⟨n₀, hn_eq⟩
        omega
      have hn₀_pf : n₀.primeFactors = S := by
        have hp_not_dvd : ¬ (p ∣ n₀) := by
          intro hd
          have hfac : n.factorization p = (p ^ e).factorization p + n₀.factorization p := by
            rw [hn_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hfac
          have hpos : 1 ≤ n₀.factorization p := hp.factorization_pos_of_dvd (by omega) hd
          omega
        ext q
        constructor
        · intro hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqn₀ : q ∣ n₀ := Nat.dvd_of_mem_primeFactors hq
          have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right hqn₀ _
          have hq_mem : q ∈ insert p S := hpf ▸ Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩
          rcases Finset.mem_insert.mp hq_mem with rfl | hqS
          · exact absurd hqn₀ hp_not_dvd
          · exact hqS
        · intro hqS
          have hqp : q.Prime := hS' q hqS
          have hqn : q ∣ n :=
            Nat.dvd_of_mem_primeFactors (hpf.symm ▸ Finset.mem_insert_of_mem hqS)
          rw [hn_eq] at hqn
          have hcop : Nat.Coprime q (p ^ e) := by
            have hne : q ≠ p := fun h => hpS (h ▸ hqS)
            exact ((hqp.coprime_iff_not_dvd).mpr fun hd =>
              hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hd)).pow_right e
          exact Nat.mem_primeFactors.mpr ⟨hqp, hcop.dvd_of_dvd_mul_left hqn, by omega⟩
      exact Finset.mem_image.mpr ⟨(e, n₀),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1, heD⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₀1, hn₀D⟩, hn₀_pf⟩⟩,
        hn_eq.symm⟩
    have hgeom : ∑ e ∈ Finset.Icc 1 D, (1 / ((p ^ e : ℕ) : ℝ)) ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hsubR : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hr_lt1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hp_pos]; linarith
      have h1mr_pos : 0 < 1 - 1 / (p : ℝ) := by linarith
      have hshift : ∑ e ∈ Finset.Icc 1 D, (1 / ((p ^ e : ℕ) : ℝ)) =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range D, (1 / (p : ℝ)) ^ j := by
        have himg : Finset.Icc 1 D = (Finset.range D).image (fun j => j + 1) := by
          ext e
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨e - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        rw [himg, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [pow_succ', one_div_pow, one_div_mul_one_div]
      rw [hshift, geom_sum_eq hr_lt1.ne]
      have heq : ((1 / (p : ℝ)) ^ D - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ D) / (1 - 1 / (p : ℝ)) := by
        have h1 : 1 / (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
        rw [div_eq_div_iff h1 h2]
        ring
      rw [heq]
      have hnum : 1 - (1 / (p : ℝ)) ^ D ≤ 1 := by
        have : 0 ≤ (1 / (p : ℝ)) ^ D := by positivity
        linarith
      calc
        (1 / (p : ℝ)) * ((1 - (1 / (p : ℝ)) ^ D) / (1 - 1 / (p : ℝ)))
          ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum h1mr_pos.le) (by positivity)
        _ = 1 / ((p - 1 : ℕ) : ℝ) := by
            rw [hsubR]
            field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
    rw [Finset.prod_insert hpS]
    calc
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = insert p S), (1 / (n : ℝ))
        ≤ ∑ n ∈ (Finset.Icc 1 D ×ˢ T).image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ Finset.Icc 1 D ×ˢ T, (1 / ((p ^ x.1 * x.2 : ℕ) : ℝ)) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = (∑ e ∈ Finset.Icc 1 D, (1 / ((p ^ e : ℕ) : ℝ))) * (∑ n₀ ∈ T, (1 / (n₀ : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₀ _ => ?_
          push_cast
          ring
      _ ≤ (1 / ((p - 1 : ℕ) : ℝ)) * ∏ q ∈ S, (1 / ((q - 1 : ℕ) : ℝ)) :=
          mul_le_mul hgeom (ih hS') (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma log_le_sum_inv_Icc (D : ℕ) :
    Real.log ((D : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 D, (1 / (n : ℝ)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hIcc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : D + 1 ∉ Finset.Icc 1 D := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    have hstep : Real.log (((D + 1 : ℕ) : ℝ) + 1) - Real.log ((D : ℝ) + 1) ≤
        1 / ((D + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.log_div (by positivity) hD1_pos.ne']
      have hlog := Real.log_le_sub_one_of_pos
        (show 0 < ((D : ℝ) + 1 + 1) / ((D : ℝ) + 1) by positivity)
      have hsub : ((D : ℝ) + 1 + 1) / ((D : ℝ) + 1) - 1 = 1 / ((D : ℝ) + 1) := by
        field_simp [hD1_pos.ne']
        ring
      linarith
    linarith

private noncomputable def selbergSet (D q : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc 1 D).filter (fun d : ℕ => Squarefree d ∧ Nat.Coprime d q)

private lemma mem_selbergSet {D q d : ℕ} :
    d ∈ selbergSet D q ↔ 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ Nat.Coprime d q := by
  unfold selbergSet
  simp only [Finset.mem_filter, Finset.mem_Icc, and_assoc]

private noncomputable def selbergG (D q : ℕ) : ℝ :=
  ∑ d ∈ selbergSet D q, (1 / (Nat.totient d : ℝ))

private noncomputable def selbergLam (D q d : ℕ) : ℝ :=
  if d ∈ selbergSet D q then
    ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / ((Nat.totient d : ℝ) * selbergG D q)) *
      ∑ m ∈ (selbergSet D q).filter (fun m => d * m ≤ D ∧ Nat.Coprime m d),
        (1 / (Nat.totient m : ℝ))
  else 0

private lemma one_mem_selbergSet {D q : ℕ} (hD : 1 ≤ D) : 1 ∈ selbergSet D q :=
  mem_selbergSet.mpr ⟨le_rfl, hD, squarefree_one, Nat.coprime_one_left q⟩

private lemma one_le_selbergG {D q : ℕ} (hD : 1 ≤ D) : 1 ≤ selbergG D q := by
  unfold selbergG
  have h := Finset.single_le_sum (f := fun u : ℕ => (1 : ℝ) / (Nat.totient u : ℝ))
    (fun _ _ => by positivity) (one_mem_selbergSet (q := q) hD)
  simpa only [Nat.totient_one, Nat.cast_one, div_one] using h

private lemma selberg_G_lower {D q : ℕ} (hq : 1 ≤ q) :
    Real.log ((D : ℝ) + 1) ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * selbergG D q := by
  classical
  let rad_q : ℕ := ∏ p ∈ q.primeFactors, p
  have hrad_sq : Squarefree rad_q :=
    squarefree_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hrad_dvd_q : rad_q ∣ q := by
    have hq0 : q ≠ 0 := by omega
    have h1 : ∏ p ∈ q.primeFactors, p ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ q.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0
          (Nat.dvd_of_mem_primeFactors hp)
      exact dvd_pow_self p (by omega)
    have h2 : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq0
    rwa [h2] at h1
  have hq_ratio : (q : ℝ) / (Nat.totient q : ℝ) =
      ∑ r ∈ rad_q.divisors, (1 / (Nat.totient r : ℝ)) := by
    rw [self_div_totient_eq_rad hq]
    exact self_div_totient_eq_sum_inv_totient_of_squarefree hrad_sq
  let Sq_D : Finset ℕ := (Finset.Icc 1 D).filter Squarefree
  have hmul_eq : ((q : ℝ) / (Nat.totient q : ℝ)) * selbergG D q =
      ∑ x ∈ rad_q.divisors ×ˢ selbergSet D q, (1 / (Nat.totient (x.1 * x.2) : ℝ)) := by
    rw [hq_ratio, selbergG, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hr_rad : r ∣ rad_q := (Nat.mem_divisors.mp hr).1
    have hdq : Nat.Coprime d q := (mem_selbergSet.mp hd).2.2.2
    have hcop_rd : Nat.Coprime r d := hdq.symm.coprime_dvd_left (hr_rad.trans hrad_dvd_q)
    rw [Nat.totient_mul hcop_rd, Nat.cast_mul]
    ring
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ((rad_q.divisors ×ˢ selbergSet D q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨r₁, d₁⟩ h₁ ⟨r₂, d₂⟩ h₂ heq
    dsimp only at heq
    have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hr₁ : r₁ ∣ rad_q := (Nat.mem_divisors.mp h₁'.1).1
    have hr₂ : r₂ ∣ rad_q := (Nat.mem_divisors.mp h₂'.1).1
    have hd₁q : Nat.Coprime d₁ q := (mem_selbergSet.mp h₁'.2).2.2.2
    have hd₂q : Nat.Coprime d₂ q := (mem_selbergSet.mp h₂'.2).2.2.2
    have hcop1 : Nat.Coprime d₁ rad_q := hd₁q.coprime_dvd_right hrad_dvd_q
    have hcop2 : Nat.Coprime d₂ rad_q := hd₂q.coprime_dvd_right hrad_dvd_q
    have hg1 : Nat.gcd (r₁ * d₁) rad_q = r₁ := gcd_mul_of_dvd_coprime hr₁ hcop1
    have hg2 : Nat.gcd (r₂ * d₂) rad_q = r₂ := gcd_mul_of_dvd_coprime hr₂ hcop2
    have hr_eq : r₁ = r₂ := by rw [← hg1, ← hg2, heq]
    have hr₁_pos : 0 < r₁ := Nat.pos_of_dvd_of_pos hr₁ (Nat.pos_of_ne_zero hrad_sq.ne_zero)
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left hr₁_pos (by rwa [← hr_eq] at heq)
    exact Prod.ext hr_eq hd_eq
  have hSq_sub : Sq_D ⊆ (rad_q.divisors ×ˢ selbergSet D q).image (fun x : ℕ × ℕ => x.1 * x.2) := by
    intro m hm
    obtain ⟨hmI, hmsq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hmI
    let r := Nat.gcd m rad_q
    let d := m / r
    have hrm : r ∣ m := Nat.gcd_dvd_left m rad_q
    have hrrad : r ∣ rad_q := Nat.gcd_dvd_right m rad_q
    have hrd_eq : r * d = m := Nat.mul_div_cancel' hrm
    have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hm1 hrm) (Nat.pos_of_dvd_of_pos hrm hm1)
    have hd_le : d ≤ D := (Nat.div_le_self m r).trans hmD
    have hdsq : Squarefree d := hmsq.squarefree_of_dvd ⟨r, by rw [mul_comm]; exact hrd_eq.symm⟩
    have hdcop_q : Nat.Coprime d q := by
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left d q)
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right d q)
      have hprad : p ∣ rad_q :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩)
      have hpm : p ∣ m := hpd.trans ⟨r, by rw [mul_comm]; exact hrd_eq.symm⟩
      have hpr : p ∣ r := Nat.dvd_gcd hpm hprad
      have hp2 : p * p ∣ m := by
        rw [← hrd_eq]
        exact mul_dvd_mul hpr hpd
      exact hp.ne_one (Nat.isUnit_iff.mp (hmsq p hp2))
    refine Finset.mem_image.mpr ⟨(r, d), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hrrad, hrad_sq.ne_zero⟩,
       mem_selbergSet.mpr ⟨hd_pos, hd_le, hdsq, hdcop_q⟩⟩, hrd_eq⟩
  have hSq_ge_harm : ∑ n ∈ Finset.Icc 1 D, (1 / (n : ℝ)) ≤
      ∑ m ∈ Sq_D, (1 / (Nat.totient m : ℝ)) := by
    let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    have hmaps : ∀ n ∈ Finset.Icc 1 D, rad n ∈ Sq_D := by
      intro n hn
      obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hrad_sq_n : Squarefree (rad n) :=
        squarefree_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hrad_dvd_n : rad n ∣ n := by
        have h1 : ∏ p ∈ n.primeFactors, p ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          have hpos : 1 ≤ n.factorization p :=
            (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
              (Nat.dvd_of_mem_primeFactors hp)
          exact dvd_pow_self p (by omega)
        have h2 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
          simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
        rwa [h2] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hrad_dvd_n hn1, (Nat.le_of_dvd hn1 hrad_dvd_n).trans hnD⟩,
        hrad_sq_n⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmsq : Squarefree m := (Finset.mem_filter.mp hm).2
    have hfib_eq : (Finset.Icc 1 D).filter (fun n => rad n = m) =
        (Finset.Icc 1 D).filter (fun n => n.primeFactors = m.primeFactors) := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hnI, hrad_eq⟩
        refine ⟨hnI, ?_⟩
        have h2 : (rad n).primeFactors = n.primeFactors :=
          primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
        rw [← h2, hrad_eq]
      · rintro ⟨hnI, hpf_eq⟩
        refine ⟨hnI, ?_⟩
        dsimp only [rad]
        rw [hpf_eq, prod_primeFactors_eq_of_squarefree hmsq]
    rw [hfib_eq]
    have hle := sum_inv_primeFactors_eq_le m.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) D
    have htot_inv : ∏ p ∈ m.primeFactors, (1 / ((p - 1 : ℕ) : ℝ)) =
        1 / (Nat.totient m : ℝ) := by
      rw [totient_eq_prod_of_squarefree hmsq, Nat.cast_prod, Finset.prod_div_distrib,
        Finset.prod_const_one]
    exact hle.trans_eq htot_inv
  calc
    Real.log ((D : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 D, (1 / (n : ℝ)) := log_le_sum_inv_Icc D
    _ ≤ ∑ m ∈ Sq_D, (1 / (Nat.totient m : ℝ)) := hSq_ge_harm
    _ ≤ ∑ u ∈ (rad_q.divisors ×ˢ selbergSet D q).image (fun x : ℕ × ℕ => x.1 * x.2),
          (1 / (Nat.totient u : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSq_sub fun _ _ _ => by positivity
    _ = ∑ x ∈ rad_q.divisors ×ˢ selbergSet D q, (1 / (Nat.totient (x.1 * x.2) : ℝ)) :=
        Finset.sum_image (f := fun u : ℕ => (1 : ℝ) / (Nat.totient u : ℝ)) hinj
    _ = ((q : ℝ) / (Nat.totient q : ℝ)) * selbergG D q := hmul_eq.symm

private lemma selberg_lam_abs_le_one {D q : ℕ} (hD : 2 ≤ D) :
    ∀ d ∈ selbergSet D q, |selbergLam D q d| ≤ 1 := by
  intro d hd
  have hG_ge1 : 1 ≤ selbergG D q := one_le_selbergG (by omega)
  have hG_pos : 0 < selbergG D q := by linarith
  have hd_props := mem_selbergSet.mp hd
  have hd1 : 1 ≤ d := hd_props.1
  have hdsq : Squarefree d := hd_props.2.2.1
  have hdq : Nat.Coprime d q := hd_props.2.2.2
  let M_d := (selbergSet D q).filter (fun m => d * m ≤ D ∧ Nat.Coprime m d)
  have hsum_nn : 0 ≤ ∑ m ∈ M_d, (1 / (Nat.totient m : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have habs_eq : |selbergLam D q d| = ((d : ℝ) / (Nat.totient d : ℝ)) *
      (∑ m ∈ M_d, (1 / (Nat.totient m : ℝ))) / selbergG D q := by
    unfold selbergLam
    simp only [hd, ite_true]
    change |((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) /
      ((Nat.totient d : ℝ) * selbergG D q)) * (∑ m ∈ M_d, (1 / (Nat.totient m : ℝ)))| = _
    rw [abs_mul, abs_div, abs_mul, abs_moebius_eq_one_of_squarefree hdsq, one_mul,
      abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hG_pos.le),
      abs_of_nonneg hsum_nn]
    ring
  rw [habs_eq, div_le_one hG_pos]
  rw [self_div_totient_eq_sum_inv_totient_of_squarefree hdsq, Finset.sum_mul]
  have hprod : ∑ r ∈ d.divisors, (1 / (Nat.totient r : ℝ)) *
      ∑ m ∈ M_d, (1 / (Nat.totient m : ℝ)) =
      ∑ x ∈ d.divisors ×ˢ M_d, (1 / (Nat.totient (x.1 * x.2) : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hrd : r ∣ d := (Nat.mem_divisors.mp hr).1
    have hmd : Nat.Coprime m d := (Finset.mem_filter.mp hm).2.2
    have hrm : Nat.Coprime r m := hmd.symm.coprime_dvd_left hrd
    rw [Nat.totient_mul hrm, Nat.cast_mul]
    ring
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ((d.divisors ×ˢ M_d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨r₁, m₁⟩ h₁ ⟨r₂, m₂⟩ h₂ heq
    dsimp only at heq
    have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hr₁ : r₁ ∣ d := (Nat.mem_divisors.mp h₁'.1).1
    have hr₂ : r₂ ∣ d := (Nat.mem_divisors.mp h₂'.1).1
    have hm₁d : Nat.Coprime m₁ d := (Finset.mem_filter.mp h₁'.2).2.2
    have hm₂d : Nat.Coprime m₂ d := (Finset.mem_filter.mp h₂'.2).2.2
    have hg1 : Nat.gcd (r₁ * m₁) d = r₁ := gcd_mul_of_dvd_coprime hr₁ hm₁d
    have hg2 : Nat.gcd (r₂ * m₂) d = r₂ := gcd_mul_of_dvd_coprime hr₂ hm₂d
    have hr_eq : r₁ = r₂ := by rw [← hg1, ← hg2, heq]
    have hr₁_pos : 0 < r₁ := Nat.pos_of_dvd_of_pos hr₁ hd1
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hr₁_pos (by rwa [← hr_eq] at heq)
    exact Prod.ext hr_eq hm_eq
  have himg_sub : (d.divisors ×ˢ M_d).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ selbergSet D q := by
    intro u hu
    obtain ⟨⟨r, m⟩, hrm, rfl⟩ := Finset.mem_image.mp hu
    have hrd : r ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hrm).1).1
    have hmM := Finset.mem_filter.mp (Finset.mem_product.mp hrm).2
    have hmS := mem_selbergSet.mp hmM.1
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hrd hd1
    have hr_le : r ≤ d := Nat.le_of_dvd hd1 hrd
    have hm1 : 1 ≤ m := hmS.1
    have hcop_rm : Nat.Coprime r m := hmM.2.2.symm.coprime_dvd_left hrd
    refine mem_selbergSet.mpr ⟨Nat.mul_pos hr1 hm1, ?_, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right m hr_le).trans hmM.2.1
    · exact Nat.squarefree_mul_iff.mpr ⟨hcop_rm, hdsq.squarefree_of_dvd hrd, hmS.2.2.1⟩
    · exact (hdq.coprime_dvd_left hrd).mul_left hmS.2.2.2
  rw [hprod]
  calc
    ∑ x ∈ d.divisors ×ˢ M_d, (1 / (Nat.totient (x.1 * x.2) : ℝ))
      = ∑ u ∈ (d.divisors ×ˢ M_d).image (fun x : ℕ × ℕ => x.1 * x.2),
          (1 / (Nat.totient u : ℝ)) :=
          (Finset.sum_image (f := fun u : ℕ => (1 : ℝ) / (Nat.totient u : ℝ)) hinj).symm
    _ ≤ selbergG D q := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity

private lemma selberg_y_eval {D q : ℕ} (hD : 2 ≤ D) :
    ∀ r ∈ selbergSet D q,
      ∑ d ∈ (selbergSet D q).filter (fun d => r ∣ d), (selbergLam D q d / (d : ℝ)) =
        (ArithmeticFunction.moebius r : ℝ) / ((Nat.totient r : ℝ) * selbergG D q) := by
  intro r hr
  have hG_pos : 0 < selbergG D q := by linarith [one_le_selbergG (D := D) (q := q) (by omega)]
  have hr_props := mem_selbergSet.mp hr
  have hr1 : 1 ≤ r := hr_props.1
  have hrD : r ≤ D := hr_props.2.1
  have hrsq : Squarefree r := hr_props.2.2.1
  have hrq : Nat.Coprime r q := hr_props.2.2.2
  let T_r : Finset ℕ := (selbergSet D q).filter (fun u => r * u ≤ D ∧ Nat.Coprime u r)
  have hfilt_eq : (selbergSet D q).filter (fun d => r ∣ d) = T_r.image (fun k => r * k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, T_r]
    constructor
    · rintro ⟨hdS, hrd⟩
      obtain ⟨k, rfl⟩ := hrd
      have hd_props := mem_selbergSet.mp hdS
      obtain ⟨hcop_rk, _, hksq⟩ := Nat.squarefree_mul_iff.mp hd_props.2.2.1
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hd_props; omega
      have hkD : k ≤ D := (Nat.le_mul_of_pos_left k hr1).trans hd_props.2.1
      have hkq : Nat.Coprime k q := hd_props.2.2.2.coprime_dvd_left (dvd_mul_left k r)
      exact ⟨k, ⟨mem_selbergSet.mpr ⟨hk1, hkD, hksq, hkq⟩, hd_props.2.1, hcop_rk.symm⟩, rfl⟩
    · rintro ⟨k, ⟨hkS, hrkD, hcop_kr⟩, rfl⟩
      have hk_props := mem_selbergSet.mp hkS
      exact ⟨mem_selbergSet.mpr ⟨Nat.mul_pos hr1 hk_props.1, hrkD,
        Nat.squarefree_mul_iff.mpr ⟨hcop_kr.symm, hrsq, hk_props.2.2.1⟩,
        hrq.mul_left hk_props.2.2.2⟩, dvd_mul_right r k⟩
  have hinj_r : Set.InjOn (fun k => r * k) (T_r : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr1 h
  rw [hfilt_eq, Finset.sum_image hinj_r]
  have hstep1 : ∑ k ∈ T_r, (selbergLam D q (r * k) / ((r * k : ℕ) : ℝ)) =
      ((ArithmeticFunction.moebius r : ℝ) / ((Nat.totient r : ℝ) * selbergG D q)) *
        ∑ k ∈ T_r, ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
          ∑ m ∈ (selbergSet D q).filter (fun m => r * k * m ≤ D ∧ Nat.Coprime m (r * k)),
            (1 / (Nat.totient m : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkT := Finset.mem_filter.mp hk
    have hkS := mem_selbergSet.mp hkT.1
    have hk1 : 1 ≤ k := hkS.1
    have hcop_rk : Nat.Coprime r k := hkT.2.2.symm
    have hrkS : r * k ∈ selbergSet D q := mem_selbergSet.mpr
      ⟨Nat.mul_pos hr1 hk1, hkT.2.1,
       Nat.squarefree_mul_iff.mpr ⟨hcop_rk, hrsq, hkS.2.2.1⟩, hrq.mul_left hkS.2.2.2⟩
    have hrk_pos : (0 : ℝ) < ((r * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr1 hk1
    have htot_r_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
    have htot_k_pos : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
    unfold selbergLam
    simp only [hrkS, ite_true]
    have hmu : ArithmeticFunction.moebius (r * k) =
        ArithmeticFunction.moebius r * ArithmeticFunction.moebius k :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk
    have htot : Nat.totient (r * k) = Nat.totient r * Nat.totient k :=
      Nat.totient_mul hcop_rk
    rw [hmu, htot]
    push_cast
    field_simp [hrk_pos.ne', htot_r_pos.ne', htot_k_pos.ne', hG_pos.ne']
  rw [hstep1]
  have hdouble : ∑ k ∈ T_r, ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
      ∑ m ∈ (selbergSet D q).filter (fun m => r * k * m ≤ D ∧ Nat.Coprime m (r * k)),
        (1 / (Nat.totient m : ℝ)) =
      ∑ u ∈ T_r, (1 / (Nat.totient u : ℝ)) *
        ∑ k ∈ u.divisors, (ArithmeticFunction.moebius k : ℝ) := by
    let P_km := T_r.sigma (fun k =>
      (selbergSet D q).filter (fun m => r * k * m ≤ D ∧ Nat.Coprime m (r * k)))
    let P_uk := T_r.sigma (fun u => u.divisors)
    have hL : ∑ k ∈ T_r, ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
        ∑ m ∈ (selbergSet D q).filter (fun m => r * k * m ≤ D ∧ Nat.Coprime m (r * k)),
          (1 / (Nat.totient m : ℝ)) =
        ∑ p ∈ P_km, (ArithmeticFunction.moebius p.1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hcop_m_rk : Nat.Coprime m (r * k) := (Finset.mem_filter.mp hm).2.2
      have hcop_km : Nat.Coprime k m := hcop_m_rk.symm.coprime_dvd_left (dvd_mul_left k r)
      rw [Nat.totient_mul hcop_km, Nat.cast_mul]
      ring
    have hR : ∑ u ∈ T_r, (1 / (Nat.totient u : ℝ)) *
        ∑ k ∈ u.divisors, (ArithmeticFunction.moebius k : ℝ) =
        ∑ p ∈ P_uk, (ArithmeticFunction.moebius p.2 : ℝ) / (Nat.totient p.1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR]
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_
    · rintro ⟨k, m⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have hkT := Finset.mem_filter.mp hp'.1
      have hkS := mem_selbergSet.mp hkT.1
      have hmF := Finset.mem_filter.mp hp'.2
      have hmS := mem_selbergSet.mp hmF.1
      have hk1 : 1 ≤ k := hkS.1
      have hm1 : 1 ≤ m := hmS.1
      have hcop_mk : Nat.Coprime m k := hmF.2.2.coprime_dvd_right (dvd_mul_left k r)
      have hcop_mr : Nat.Coprime m r := hmF.2.2.coprime_dvd_right (dvd_mul_right r k)
      have hkm_pos : 1 ≤ k * m := Nat.mul_pos hk1 hm1
      have hkm_le : r * (k * m) ≤ D := by rw [← mul_assoc]; exact hmF.2.1
      have hkm_D : k * m ≤ D := (Nat.le_mul_of_pos_left (k * m) hr1).trans hkm_le
      have hkm_sq : Squarefree (k * m) :=
        Nat.squarefree_mul_iff.mpr ⟨hcop_mk.symm, hkS.2.2.1, hmS.2.2.1⟩
      have hkm_q : Nat.Coprime (k * m) q := hkS.2.2.2.mul_left hmS.2.2.2
      have hkm_r : Nat.Coprime (k * m) r := hkT.2.2.mul_left hcop_mr
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_selbergSet.mpr ⟨hkm_pos, hkm_D, hkm_sq, hkm_q⟩, hkm_le, hkm_r⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right k m, Nat.ne_of_gt hkm_pos⟩⟩
    · rintro ⟨k₁, m₁⟩ hp₁ ⟨k₂, m₂⟩ hp₂ heq
      have hk₁ : 1 ≤ k₁ :=
        (mem_selbergSet.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).1).1
      have hfst : k₁ * m₁ = k₂ * m₂ := congrArg Sigma.fst heq
      have hsnd : k₁ = k₂ := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
      subst hsnd
      have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hk₁ hfst
      subst hm_eq
      rfl
    · rintro ⟨u, k⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have huT := Finset.mem_filter.mp hp'.1
      have huS := mem_selbergSet.mp huT.1
      have hu1 : 1 ≤ u := huS.1
      have huD : u ≤ D := huS.2.1
      have hku : k ∣ u := (Nat.mem_divisors.mp hp'.2).1
      let m := u / k
      have hkm : k * m = u := Nat.mul_div_cancel' hku
      obtain ⟨hcop_km, hksq, hmsq⟩ := Nat.squarefree_mul_iff.mp (hkm.symm ▸ huS.2.2.1)
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hku hu1
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hu1 hku) hk1
      have hk_le_u : k ≤ u := Nat.le_of_dvd hu1 hku
      have hm_le_u : m ≤ u := Nat.div_le_self u k
      have hkq : Nat.Coprime k q := huS.2.2.2.coprime_dvd_left hku
      have hmq : Nat.Coprime m q := huS.2.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hku)
      have hkr : Nat.Coprime k r := huT.2.2.coprime_dvd_left hku
      have hmr : Nat.Coprime m r := huT.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hku)
      refine ⟨⟨k, m⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨mem_selbergSet.mpr ⟨hk1, hk_le_u.trans huD, hksq, hkq⟩,
           (Nat.mul_le_mul_left r hk_le_u).trans huT.2.1, hkr⟩
      · exact Finset.mem_filter.mpr
          ⟨mem_selbergSet.mpr ⟨hm1, hm_le_u.trans huD, hmsq, hmq⟩,
           by rw [mul_assoc, hkm]; exact huT.2.1, hmr.mul_right hcop_km.symm⟩
      · simp [hkm]
    · intro p _
      rfl
  rw [hdouble]
  have h1T : 1 ∈ T_r := Finset.mem_filter.mpr
    ⟨one_mem_selbergSet (by omega), by simpa using hrD, Nat.coprime_one_left r⟩
  have hcollapse : ∑ u ∈ T_r, (1 / (Nat.totient u : ℝ)) *
      ∑ k ∈ u.divisors, (ArithmeticFunction.moebius k : ℝ) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro u hu hne
      have hu1 : 1 ≤ u := (mem_selbergSet.mp (Finset.mem_filter.mp hu).1).1
      rw [sum_moebius_divisors_real u hu1]
      simp [hne]
    · intro hnot
      exact absurd h1T hnot
  rw [hcollapse, mul_one]

open Classical in
theorem selberg_rough_ap_upper :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Y z : ℝ) (q r : ℕ),
      2 ≤ Y → 2 ≤ z → 1 ≤ q → Nat.Coprime r q →
      z ^ (4 : ℕ) ≤ Y / (q : ℝ) →
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun n : ℕ => n % q = r % q ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ (p ∣ n))).card : ℝ) ≤
        C * (Y / ((Nat.totient q : ℝ) * Real.log z)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro Y z q r hY hz hq hcop_rq hz4
  have _ := hcop_rq
  let D : ℕ := ⌊z⌋₊
  have hD2 : 2 ≤ D := Nat.le_floor (by norm_cast)
  have hD_le_z : (D : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hz_lt_D1 : z < (D : ℝ) + 1 := Nat.lt_floor_add_one z
  have h1S : 1 ∈ selbergSet D q := one_mem_selbergSet (by omega)
  have hG_ge1 : 1 ≤ selbergG D q := one_le_selbergG (by omega)
  have hG_pos : 0 < selbergG D q := by linarith
  have hlam1 : selbergLam D q 1 = 1 := by
    unfold selbergLam
    simp only [h1S, ite_true]
    have hfilt : (selbergSet D q).filter (fun m => 1 * m ≤ D ∧ Nat.Coprime m 1) =
        selbergSet D q := by
      ext m
      simp only [Finset.mem_filter, one_mul, and_iff_left_iff_imp]
      intro hm
      exact ⟨(mem_selbergSet.mp hm).2.1, Nat.coprime_one_right m⟩
    rw [hfilt]
    change ((ArithmeticFunction.moebius 1 : ℝ) * (1 : ℝ) /
      ((Nat.totient 1 : ℝ) * selbergG D q)) * selbergG D q = 1
    simp [hG_pos.ne']
  let A : Finset ℕ := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n : ℕ => n % q = r % q)
  let A_rough : Finset ℕ := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
    (fun n : ℕ => n % q = r % q ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ (p ∣ n))
  have hA_sub : A_rough ⊆ A := by
    intro n hn
    obtain ⟨hnI, hmod, _⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI, hmod⟩
  have hrough_sq : ∀ n ∈ A_rough, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 = 1 := by
    intro n hn
    have hno := (Finset.mem_filter.mp hn).2.2
    rw [Finset.sum_eq_single 1]
    · simp [hlam1]
    · intro d hd hne
      have hnot_dvd : ¬ (d ∣ n) := by
        intro hdn
        have hd_props := mem_selbergSet.mp hd
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp_le_z : (p : ℝ) ≤ z := by
          have h1 : p ≤ d := Nat.le_of_dvd hd_props.1 hpd
          have h2 : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast h1.trans hd_props.2.1
          linarith
        exact hno p hp hp_le_z (hpd.trans hdn)
      simp [hnot_dvd]
    · intro hnot
      exact absurd h1S hnot
  have hsieve_le : (A_rough.card : ℝ) ≤
      ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q, selbergLam D q d₁ * selbergLam D q d₂ *
        ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have h1 : (A_rough.card : ℝ) =
        ∑ n ∈ A_rough, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 := by
      calc
        (A_rough.card : ℝ) = ∑ _n ∈ A_rough, (1 : ℝ) := by simp
        _ = ∑ n ∈ A_rough, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 :=
            Finset.sum_congr rfl fun n hn => (hrough_sq n hn).symm
    have h2 : ∑ n ∈ A_rough, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 ≤
        ∑ n ∈ A, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => sq_nonneg _
    have h3 : ∑ n ∈ A, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 =
        ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q, selbergLam D q d₁ * selbergLam D q d₂ *
          ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
      have hexp : ∀ n ∈ A, (∑ d ∈ selbergSet D q, if d ∣ n then selbergLam D q d else 0) ^ 2 =
          ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
            if Nat.lcm d₁ d₂ ∣ n then selbergLam D q d₁ * selbergLam D q d₂ else 0 := by
        intro n _
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n
        · simp [h1, h2, Nat.lcm_dvd h1 h2]
        · have hnot : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
          simp [h1, h2, hnot]
        · have hnot : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
          simp [h1, h2, hnot]
        · have hnot : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
          simp [h1, h2, hnot]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hcount : ∀ d₁ ∈ selbergSet D q, ∀ d₂ ∈ selbergSet D q,
      |((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
        Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ))| ≤ 3 := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_props := mem_selbergSet.mp hd₁
    have hd₂_props := mem_selbergSet.mp hd₂
    have hd₁_pos : 1 ≤ d₁ := hd₁_props.1
    have hd₂_pos : 1 ≤ d₂ := hd₂_props.1
    have hd₁q : Nat.Coprime d₁ q := hd₁_props.2.2.2
    have hd₂q : Nat.Coprime d₂ q := hd₂_props.2.2.2
    let L := Nat.lcm d₁ d₂
    have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hcop_qL : Nat.Coprime q L :=
      (hd₁q.mul_left hd₂q).symm.coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂)
    have hqL_pos : 1 ≤ q * L := Nat.mul_pos hq hL_pos
    let cr := Nat.chineseRemainder hcop_qL (r % q) 0
    let c := cr.val % (q * L)
    have hc_lt : c < q * L := Nat.mod_lt _ hqL_pos
    have hc_q : c % q = r % q := by
      have h1 : c % q = cr.val % q := Nat.mod_mod_of_dvd cr.val (dvd_mul_right q L)
      have h2 : cr.val % q = (r % q) % q := cr.property.1
      rw [h1, h2, Nat.mod_mod]
    have hc_L : c % L = 0 := by
      have h1 : c % L = cr.val % L := Nat.mod_mod_of_dvd cr.val (dvd_mul_left L q)
      have h2 : cr.val % L = 0 % L := cr.property.2
      simpa using h1.trans h2
    have hfilt_eq : A.filter (fun n => L ∣ n) =
        (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun n => n % (q * L) = c) := by
      ext n
      simp only [Finset.mem_filter, A]
      constructor
      · rintro ⟨⟨hnI, hnq⟩, hnL⟩
        refine ⟨hnI, ?_⟩
        have hq_mod : n % q = c % q := hnq.trans hc_q.symm
        have hL_mod : n % L = c % L := (Nat.mod_eq_zero_of_dvd hnL).trans hc_L.symm
        have hmodEq : n ≡ c [MOD q * L] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop_qL).mp ⟨hq_mod, hL_mod⟩
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] using hmodEq
      · rintro ⟨hnI, hnM⟩
        have hnq : n % q = r % q := by
          have h1 : n % q = (n % (q * L)) % q := (Nat.mod_mod_of_dvd n (dvd_mul_right q L)).symm
          rw [h1, hnM, hc_q]
        have hnL : L ∣ n := by
          have h1 : n % L = (n % (q * L)) % L := (Nat.mod_mod_of_dvd n (dvd_mul_left L q)).symm
          rw [hnM, hc_L] at h1
          exact Nat.dvd_of_mod_eq_zero h1
        exact ⟨⟨hnI, hnq⟩, hnL⟩
    rw [hfilt_eq]
    have hbound := card_Ioc_mod_abs_sub_le (Y := Y) (M := q * L) (c := c) (by linarith) hqL_pos hc_lt
    simpa [Nat.cast_mul, L] using hbound
  have hmain : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
      (selbergLam D q d₁ * selbergLam D q d₂) / (Nat.lcm d₁ d₂ : ℝ) = 1 / selbergG D q := by
    have hstep1 : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
        (selbergLam D q d₁ * selbergLam D q d₂) / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
          ∑ r ∈ selbergSet D q, if r ∣ d₁ ∧ r ∣ d₂ then
            (Nat.totient r : ℝ) * (selbergLam D q d₁ / (d₁ : ℝ)) *
              (selbergLam D q d₂ / (d₂ : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd₁_props := mem_selbergSet.mp hd₁
      have hd₂_props := mem_selbergSet.mp hd₂
      have hd₁_pos : 1 ≤ d₁ := hd₁_props.1
      have hd₂_pos : 1 ≤ d₂ := hd₂_props.1
      have hg_pos : 1 ≤ Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
      have hl_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hgl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hdiv_eq : (selbergLam D q d₁ * selbergLam D q d₂) / (Nat.lcm d₁ d₂ : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) * ((selbergLam D q d₁ / (d₁ : ℝ)) *
            (selbergLam D q d₂ / (d₂ : ℝ))) := by
        have hd1R : (d₁ : ℝ) ≠ 0 := by positivity
        have hd2R : (d₂ : ℝ) ≠ 0 := by positivity
        have hlR : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by positivity
        field_simp [hd1R, hd2R, hlR]
        linarith [congrArg (fun t => selbergLam D q d₁ * selbergLam D q d₂ * t) hgl]
      have htot_sum : (Nat.gcd d₁ d₂ : ℝ) =
          ∑ r ∈ (selbergSet D q).filter (fun r => r ∣ d₁ ∧ r ∣ d₂), (Nat.totient r : ℝ) := by
        have hset : (Nat.gcd d₁ d₂).divisors =
            (selbergSet D q).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
          ext r
          simp only [Nat.mem_divisors, Finset.mem_filter, mem_selbergSet]
          constructor
          · rintro ⟨hrg, _⟩
            have hrd1 : r ∣ d₁ := hrg.trans (Nat.gcd_dvd_left d₁ d₂)
            have hrd2 : r ∣ d₂ := hrg.trans (Nat.gcd_dvd_right d₁ d₂)
            exact ⟨⟨Nat.pos_of_dvd_of_pos hrd1 hd₁_pos,
              (Nat.le_of_dvd hd₁_pos hrd1).trans hd₁_props.2.1,
              hd₁_props.2.2.1.squarefree_of_dvd hrd1,
              hd₁_props.2.2.2.coprime_dvd_left hrd1⟩, hrd1, hrd2⟩
          · rintro ⟨_, hrd1, hrd2⟩
            exact ⟨Nat.dvd_gcd hrd1 hrd2, by omega⟩
        rw [← hset]
        exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
      rw [hdiv_eq, htot_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hstep1]
    have hswap : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
        ∑ r ∈ selbergSet D q, (if r ∣ d₁ ∧ r ∣ d₂ then
          (Nat.totient r : ℝ) * (selbergLam D q d₁ / (d₁ : ℝ)) *
            (selbergLam D q d₂ / (d₂ : ℝ)) else 0) =
        ∑ r ∈ selbergSet D q, (Nat.totient r : ℝ) *
          (∑ d ∈ (selbergSet D q).filter (fun d => r ∣ d), (selbergLam D q d / (d : ℝ))) ^ 2 := by
      trans ∑ r ∈ selbergSet D q, ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (Nat.totient r : ℝ) * (selbergLam D q d₁ / (d₁ : ℝ)) *
              (selbergLam D q d₂ / (d₂ : ℝ)) else 0
      · calc
          ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q, ∑ r ∈ selbergSet D q,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (Nat.totient r : ℝ) * (selbergLam D q d₁ / (d₁ : ℝ)) *
                  (selbergLam D q d₂ / (d₂ : ℝ)) else 0)
            = ∑ d₁ ∈ selbergSet D q, ∑ r ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
                (if r ∣ d₁ ∧ r ∣ d₂ then
                  (Nat.totient r : ℝ) * (selbergLam D q d₁ / (d₁ : ℝ)) *
                    (selbergLam D q d₂ / (d₂ : ℝ)) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r ∈ selbergSet D q, ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
                (if r ∣ d₁ ∧ r ∣ d₂ then
                  (Nat.totient r : ℝ) * (selbergLam D q d₁ / (d₁ : ℝ)) *
                    (selbergLam D q d₂ / (d₂ : ℝ)) else 0) := Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases h1 : r ∣ d₁
        · simp only [h1, ite_true]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h2 : r ∣ d₂
          · simp only [h2, and_self, ite_true]
            ring
          · simp only [h2, and_false, ite_false]
        · simp only [h1, false_and, ite_false, Finset.sum_const_zero]
    rw [hswap]
    have hy := selberg_y_eval (D := D) (q := q) hD2
    calc
      ∑ r ∈ selbergSet D q, (Nat.totient r : ℝ) *
          (∑ d ∈ (selbergSet D q).filter (fun d => r ∣ d), (selbergLam D q d / (d : ℝ))) ^ 2
        = ∑ r ∈ selbergSet D q, (Nat.totient r : ℝ) *
            ((ArithmeticFunction.moebius r : ℝ) / ((Nat.totient r : ℝ) * selbergG D q)) ^ 2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [hy r hr]
      _ = (1 / selbergG D q ^ 2) * ∑ r ∈ selbergSet D q, (1 / (Nat.totient r : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_props := mem_selbergSet.mp hr
          have hrsq : Squarefree r := hr_props.2.2.1
          have hr1 : 1 ≤ r := hr_props.1
          have htot_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
          rw [div_pow, sq_moebius_eq_one_of_squarefree hrsq, mul_pow]
          field_simp [htot_pos.ne', hG_pos.ne']
      _ = 1 / selbergG D q := by
          change (1 / selbergG D q ^ 2) * selbergG D q = 1 / selbergG D q
          field_simp [hG_pos.ne']
  have hlam_abs := selberg_lam_abs_le_one (D := D) (q := q) hD2
  have hsum_lam_abs : ∑ d ∈ selbergSet D q, |selbergLam D q d| ≤ z := by
    have h1 : ∑ d ∈ selbergSet D q, |selbergLam D q d| ≤ ((selbergSet D q).card : ℝ) := by
      calc
        ∑ d ∈ selbergSet D q, |selbergLam D q d| ≤ ∑ _d ∈ selbergSet D q, (1 : ℝ) :=
          Finset.sum_le_sum hlam_abs
        _ = ((selbergSet D q).card : ℝ) := by simp
    have h2 : ((selbergSet D q).card : ℝ) ≤ (D : ℝ) := by
      have hsub : selbergSet D q ⊆ Finset.Icc 1 D := fun d hd =>
        Finset.mem_Icc.mpr ⟨(mem_selbergSet.mp hd).1, (mem_selbergSet.mp hd).2.1⟩
      have hc : (selbergSet D q).card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hsub
      have hc' : (selbergSet D q).card ≤ D := by simpa using hc
      exact_mod_cast hc'
    linarith
  have hsplit : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
      selbergLam D q d₁ * selbergLam D q d₂ *
        ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
      Y / ((q : ℝ) * selbergG D q) + 3 * z ^ 2 := by
    have hdiff : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
        selbergLam D q d₁ * selbergLam D q d₂ *
          (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ))) ≤ 3 * z ^ 2 := by
      calc
        ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q, selbergLam D q d₁ * selbergLam D q d₂ *
            (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ)))
          ≤ ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
              |selbergLam D q d₁ * selbergLam D q d₂ *
                (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                  Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ)))| :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
              |selbergLam D q d₁| * |selbergLam D q d₂| * 3 := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hcount d₁ hd₁ d₂ hd₂) (by positivity)
        _ = 3 * (∑ d ∈ selbergSet D q, |selbergLam D q d|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
        _ ≤ 3 * z ^ 2 := by
            have hnn : 0 ≤ ∑ d ∈ selbergSet D q, |selbergLam D q d| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hsum_lam_abs 2) (by norm_num)
    have hident : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
        selbergLam D q d₁ * selbergLam D q d₂ *
          ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - Y / ((q : ℝ) * selbergG D q) =
        ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q, selbergLam D q d₁ * selbergLam D q d₂ *
          (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ))) := by
      have hmain_scaled : ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
          selbergLam D q d₁ * selbergLam D q d₂ *
            (Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ))) = Y / ((q : ℝ) * selbergG D q) := by
        calc
          ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q, selbergLam D q d₁ * selbergLam D q d₂ *
              (Y / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ)))
            = (Y / (q : ℝ)) * ∑ d₁ ∈ selbergSet D q, ∑ d₂ ∈ selbergSet D q,
                (selbergLam D q d₁ * selbergLam D q d₂) / (Nat.lcm d₁ d₂ : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d₂ _ => by ring
          _ = (Y / (q : ℝ)) * (1 / selbergG D q) := by rw [hmain]
          _ = Y / ((q : ℝ) * selbergG D q) := by ring
      rw [← hmain_scaled, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have htotq_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hG_bound : Real.log z ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * selbergG D q := by
    have hlog_le : Real.log z ≤ Real.log ((D : ℝ) + 1) :=
      Real.log_le_log (by linarith) hz_lt_D1.le
    exact hlog_le.trans (selberg_G_lower hq)
  have hmain_le : Y / ((q : ℝ) * selbergG D q) ≤ Y / ((Nat.totient q : ℝ) * Real.log z) := by
    have hden : (Nat.totient q : ℝ) * Real.log z ≤ (q : ℝ) * selbergG D q := by
      have h1 := mul_le_mul_of_nonneg_left hG_bound htotq_pos.le
      have h2 : (Nat.totient q : ℝ) * (((q : ℝ) / (Nat.totient q : ℝ)) * selbergG D q) =
          (q : ℝ) * selbergG D q := by
        field_simp [htotq_pos.ne']
      linarith
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos htotq_pos hlogz_pos) hden
  have herr_le : z ^ 2 ≤ Y / ((Nat.totient q : ℝ) * Real.log z) := by
    rw [le_div_iff₀ (mul_pos htotq_pos hlogz_pos)]
    have hlog_le_z2 : Real.log z ≤ z ^ 2 := by
      have h1 : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith)
      nlinarith
    have htot_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have h1 : (Nat.totient q : ℝ) * Real.log z ≤ (q : ℝ) * z ^ 2 :=
      mul_le_mul htot_le_q hlog_le_z2 hlogz_pos.le hq_pos.le
    have h2 : z ^ 2 * ((Nat.totient q : ℝ) * Real.log z) ≤ z ^ 2 * ((q : ℝ) * z ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
    have h3 : z ^ 2 * ((q : ℝ) * z ^ 2) = (q : ℝ) * z ^ (4 : ℕ) := by ring
    have h4 : (q : ℝ) * z ^ (4 : ℕ) ≤ Y := by
      rwa [le_div_iff₀ hq_pos, mul_comm] at hz4
    linarith
  exact (hsieve_le.trans hsplit).trans (by linarith)

end FouvryRadziwillDiv
