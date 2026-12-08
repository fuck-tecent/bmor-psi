import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSquaresHalfPrimesV2.Sieve1

namespace PrimeSquareEnergy

open Real Finset BigOperators
open scoped Classical

noncomputable def hFun (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((4 * (q : ℝ) - 3) / (((q : ℝ) - 1) * ((q : ℝ) - 3)))

noncomputable def muSign (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

lemma prime_ge_five_of_coprime_six {q : ℕ} (hq : Nat.Prime q) (hcop : Nat.Coprime q 6) : 5 ≤ q := by
  have h2 : q ≠ 2 := by
    intro h; subst h; exact absurd hcop (by decide)
  have h3 : q ≠ 3 := by
    intro h; subst h; exact absurd hcop (by decide)
  have hge2 := hq.two_le
  have h4 : q ≠ 4 := by intro h; subst h; exact absurd hq (by decide)
  omega

lemma rho_pos_of_coprime_six {d : ℕ} (hcop : Nat.Coprime d 6) : 0 < rho d := by
  refine Finset.prod_pos fun q hq => ?_
  have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hq5 : 5 ≤ q := prime_ge_five_of_coprime_six hqp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hq).2.1)
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  exact div_pos (by linarith) (by positivity)

lemma hFun_pos_of_coprime_six {d : ℕ} (hcop : Nat.Coprime d 6) : 0 < hFun d := by
  refine Finset.prod_pos fun q hq => ?_
  have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hq5 : 5 ≤ q := prime_ge_five_of_coprime_six hqp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hq).2.1)
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hnum : 0 < 4 * (q : ℝ) - 3 := by linarith
  have hden : 0 < ((q : ℝ) - 1) * ((q : ℝ) - 3) := by nlinarith
  exact div_pos hnum hden

lemma rho_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    rho (m * n) = rho m * rho n := by
  dsimp [rho]
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have hp_p := (Nat.mem_primeFactors.mp hpm).1
  have hdvd : p ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.mem_primeFactors.mp hpm).2.1 (Nat.mem_primeFactors.mp hpn).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp_p.ne_one (Nat.eq_one_of_dvd_one hdvd)

lemma hFun_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    hFun (m * n) = hFun m * hFun n := by
  dsimp [hFun]
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have hp_p := (Nat.mem_primeFactors.mp hpm).1
  have hdvd : p ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.mem_primeFactors.mp hpm).2.1 (Nat.mem_primeFactors.mp hpn).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp_p.ne_one (Nat.eq_one_of_dvd_one hdvd)

lemma muSign_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    muSign (m * n) = muSign m * muSign n := by
  dsimp [muSign]
  rw [Nat.primeFactors_mul hm hn, Finset.card_union_of_disjoint, pow_add]
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have hp_p := (Nat.mem_primeFactors.mp hpm).1
  have hdvd : p ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.mem_primeFactors.mp hpm).2.1 (Nat.mem_primeFactors.mp hpn).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp_p.ne_one (Nat.eq_one_of_dvd_one hdvd)

lemma rho_lcm_eq {d1 d2 : ℕ} (h1 : Squarefree d1) (h2 : Squarefree d2)
    (hc1 : Nat.Coprime d1 6) (_hc2 : Nat.Coprime d2 6) :
    rho (Nat.lcm d1 d2) = rho d1 * rho d2 / rho (Nat.gcd d1 d2) := by
  let g := Nat.gcd d1 d2
  let a1 := d1 / g
  let a2 := d2 / g
  have hg_dvd1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hg_dvd2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  have hd1_eq : d1 = g * a1 := (Nat.mul_div_cancel' hg_dvd1).symm
  have hd2_eq : d2 = g * a2 := (Nat.mul_div_cancel' hg_dvd2).symm
  have hg0 : g ≠ 0 := by intro h; rw [h, zero_mul] at hd1_eq; exact h1.ne_zero hd1_eq
  have ha10 : a1 ≠ 0 := by intro h; rw [h, mul_zero] at hd1_eq; exact h1.ne_zero hd1_eq
  have ha20 : a2 ≠ 0 := by intro h; rw [h, mul_zero] at hd2_eq; exact h2.ne_zero hd2_eq
  have hcop_ga1 : Nat.Coprime g a1 := (Nat.squarefree_mul_iff.mp (hd1_eq ▸ h1)).1
  have hcop_ga2 : Nat.Coprime g a2 := (Nat.squarefree_mul_iff.mp (hd2_eq ▸ h2)).1
  have hcop_a12 : Nat.Coprime a1 a2 := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)
  have hlcm_eq : Nat.lcm d1 d2 = g * (a1 * a2) := by
    have h := Nat.gcd_mul_lcm d1 d2
    have h' : g * Nat.lcm d1 d2 = g * (g * (a1 * a2)) := by
      calc g * Nat.lcm d1 d2 = d1 * d2 := h
      _ = (g * a1) * (g * a2) := by rw [← hd1_eq, ← hd2_eq]
      _ = g * (g * (a1 * a2)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) h'
  have hcop_g_a12 : Nat.Coprime g (a1 * a2) := hcop_ga1.mul_right hcop_ga2
  rw [hlcm_eq, rho_mul_of_coprime hg0 (mul_ne_zero ha10 ha20) hcop_g_a12,
    rho_mul_of_coprime ha10 ha20 hcop_a12]
  have hr1 : rho d1 = rho g * rho a1 := by rw [hd1_eq, rho_mul_of_coprime hg0 ha10 hcop_ga1]
  have hr2 : rho d2 = rho g * rho a2 := by rw [hd2_eq, rho_mul_of_coprime hg0 ha20 hcop_ga2]
  have hrg_pos : 0 < rho g := rho_pos_of_coprime_six (hc1.coprime_dvd_left hg_dvd1)
  rw [hr1, hr2]
  change rho g * (rho a1 * rho a2) = rho g * rho a1 * (rho g * rho a2) / rho g
  field_simp [hrg_pos.ne']

lemma divisors_eq_powerset_prod_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.divisors = d.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) := by
  ext k
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hk_dvd, _⟩
    have hksq : Squarefree k := hd.squarefree_of_dvd hk_dvd
    refine ⟨k.primeFactors, Nat.primeFactors_mono hk_dvd hd.ne_zero, prod_primeFactors_of_squarefree hksq⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, hd.ne_zero⟩
    have hprod := prod_primeFactors_of_squarefree hd
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset T d.primeFactors (fun p => p) hT

lemma sum_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ)
    (hf : ∀ T ⊆ d.primeFactors, f (∏ p ∈ T, p) = ∏ p ∈ T, f p) :
    (∑ k ∈ d.divisors, f k) = ∏ p ∈ d.primeFactors, (1 + f p) := by
  rw [divisors_eq_powerset_prod_of_squarefree hd, Finset.sum_image]
  · calc
      (∑ T ∈ d.primeFactors.powerset, f (∏ p ∈ T, p))
          = ∑ T ∈ d.primeFactors.powerset, ∏ p ∈ T, f p :=
              Finset.sum_congr rfl fun T hT => hf T (Finset.mem_powerset.mp hT)
      _ = ∏ p ∈ d.primeFactors, (1 + f p) := (Finset.prod_one_add _).symm
  · intro T1 hT1 T2 hT2 heq
    have h1 := primeFactors_prod_prime_finset T1
      (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hT1 hp)).1)
    have h2 := primeFactors_prod_prime_finset T2
      (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hT2 hp)).1)
    dsimp only at heq
    rw [← h1, ← h2, heq]

lemma inv_rho_eq_sum_inv_hFun {g : ℕ} (hg : Squarefree g) (hcop : Nat.Coprime g 6) :
    1 / rho g = ∑ k ∈ g.divisors, 1 / hFun k := by
  have h1 : ∀ T ⊆ g.primeFactors,
      1 / hFun (∏ p ∈ T, p) = ∏ p ∈ T, (1 / hFun p) := by
    intro T hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hT hp)).1
    dsimp [hFun]
    rw [primeFactors_prod_prime_finset T hTp, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hTp p hp).primeFactors, Finset.prod_singleton, one_div]
  rw [sum_divisors_of_squarefree hg (fun k => 1 / hFun k) h1]
  dsimp [rho]
  rw [one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hq5 : 5 ≤ q := prime_ge_five_of_coprime_six hqp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hq).2.1)
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  dsimp [hFun]
  rw [hqp.primeFactors, Finset.prod_singleton]
  have hnum : (4 * (q : ℝ) - 3) ≠ 0 := by linarith
  have hden : ((q : ℝ) - 1) * ((q : ℝ) - 3) ≠ 0 := by nlinarith
  field_simp [hnum, hden]
  ring

lemma hFun_div_rho_eq_sum_hFun {d : ℕ} (hd : Squarefree d) (hcop : Nat.Coprime d 6) :
    hFun d / rho d = ∑ a ∈ d.divisors, hFun a := by
  have h1 : ∀ T ⊆ d.primeFactors,
      hFun (∏ p ∈ T, p) = ∏ p ∈ T, hFun p := by
    intro T hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hT hp)).1
    dsimp [hFun]
    rw [primeFactors_prod_prime_finset T hTp]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hTp p hp).primeFactors, Finset.prod_singleton]
  rw [sum_divisors_of_squarefree hd hFun h1]
  dsimp [hFun, rho]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hq5 : 5 ≤ q := prime_ge_five_of_coprime_six hqp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hq).2.1)
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  rw [hqp.primeFactors, Finset.prod_singleton]
  have hnum : (4 * (q : ℝ) - 3) ≠ 0 := by linarith
  have hden : ((q : ℝ) - 1) * ((q : ℝ) - 3) ≠ 0 := by nlinarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hlhs : ((4 * (q : ℝ) - 3) / (((q : ℝ) - 1) * ((q : ℝ) - 3))) / ((4 * (q : ℝ) - 3) / (q : ℝ) ^ 2) =
      (q : ℝ) ^ 2 / (((q : ℝ) - 1) * ((q : ℝ) - 3)) := by
    rw [div_div_div_eq, mul_comm (4 * (q : ℝ) - 3), mul_div_mul_right _ _ hnum]
  rw [hlhs, eq_comm, add_div' _ _ _ hden]
  congr 1; ring

lemma sum_muSign_divisors_of_squarefree {t : ℕ} (ht : Squarefree t) :
    (∑ u ∈ t.divisors, muSign u) = if t = 1 then 1 else 0 := by
  have h1 : ∀ T ⊆ t.primeFactors, muSign (∏ p ∈ T, p) = ∏ p ∈ T, muSign p := by
    intro T hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hT hp)).1
    dsimp [muSign]
    rw [primeFactors_prod_prime_finset T hTp]
    have hcongr : (∏ p ∈ T, (-1 : ℝ) ^ p.primeFactors.card) = ∏ _p ∈ T, (-1 : ℝ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(hTp p hp).primeFactors]; simp
    rw [hcongr, Finset.prod_const]
  rw [sum_divisors_of_squarefree ht muSign h1]
  by_cases ht1 : t = 1
  · simp [ht1]
  · simp only [ht1, ↓reduceIte]
    have hne : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have := ht.ne_zero; omega)
    rcases hne with ⟨p, hp⟩
    refine Finset.prod_eq_zero hp ?_
    have hqp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    dsimp [muSign]; rw [hqp.primeFactors]; norm_num

lemma selberg_sieve_upper_bound {a b H D : ℕ} (ha : 1 ≤ a) (hab : a < b) (hD : 1 ≤ D) :
    let P := P_ab a b
    let SD := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d P)
    let G := ∑ d ∈ SD, hFun d
    (((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun p : ℕ × ℕ =>
      ∀ d ∈ SD, 2 ≤ d → ¬ ((d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)))).card : ℝ) ≤
      (H : ℝ) ^ 2 / G + (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 := by
  intro P SD G
  have h6P : 6 ∣ P := ⟨a * b * (b ^ 4 - a ^ 4), by dsimp [P, P_ab]; ring⟩
  have hSD_cop6 : ∀ d ∈ SD, Nat.Coprime d 6 := fun d hd =>
    (Finset.mem_filter.mp hd).2.2.coprime_dvd_right h6P
  have h1_mem : 1 ∈ SD := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hD⟩, squarefree_one, Nat.coprime_one_left P⟩
  have hG_pos : 0 < G := by
    have h1_le : hFun 1 ≤ G := Finset.single_le_sum (fun d hd => (hFun_pos_of_coprime_six (hSD_cop6 d hd)).le) h1_mem
    have : hFun 1 = 1 := by simp [hFun]
    linarith
  let lam : ℕ → ℝ := fun d =>
    (muSign d / G) * (1 / rho d) * ∑ m ∈ SD.filter (fun m => d ∣ m), hFun m
  have hlam1 : lam 1 = 1 := by
    dsimp [lam]
    have hfilt : SD.filter (fun m => 1 ∣ m) = SD := by ext m; simp
    rw [hfilt]
    have hm1 : muSign 1 = 1 := by simp [muSign]
    have hr1 : rho 1 = 1 := by simp [rho]
    rw [hm1, hr1]; field_simp [hG_pos.ne']; rfl
  have hlam_abs : ∀ d ∈ SD, |lam d| ≤ 1 := by
    intro d hd
    have hdsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
    have hdc6 : Nat.Coprime d 6 := hSD_cop6 d hd
    have hdcP : Nat.Coprime d P := (Finset.mem_filter.mp hd).2.2
    have hsum_pos : 0 ≤ ∑ m ∈ SD.filter (fun m => d ∣ m), hFun m :=
      Finset.sum_nonneg fun m hm => (hFun_pos_of_coprime_six (hSD_cop6 m (Finset.mem_filter.mp hm).1)).le
    have hrho_pos : 0 < rho d := rho_pos_of_coprime_six hdc6
    have habs_mu : |muSign d| = 1 := by dsimp [muSign]; rw [abs_pow, abs_neg, abs_one, one_pow]
    dsimp [lam]
    rw [abs_mul, abs_mul, abs_div, habs_mu, abs_of_pos hG_pos, abs_of_pos (one_div_pos.mpr hrho_pos),
      abs_of_nonneg hsum_pos]
    rw [show 1 / G * (1 / rho d) * ∑ m ∈ SD.filter (fun m => d ∣ m), hFun m =
      ((1 / rho d) * ∑ m ∈ SD.filter (fun m => d ∣ m), hFun m) / G by ring]
    rw [div_le_one hG_pos]
    -- Rewrite inner sum via m = d * k
    let Kd := (Finset.Icc 1 (D / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k P ∧ Nat.Coprime d k)
    have hsum_m : (∑ m ∈ SD.filter (fun m => d ∣ m), hFun m) =
        hFun d * ∑ k ∈ Kd, hFun k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        have hm1 := Finset.mem_filter.mp hm
        have hmSD := Finset.mem_filter.mp hm1.1
        have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hm1.2).symm
        have hk_sq_cop := Nat.squarefree_mul_iff.mp (hm_eq ▸ hmSD.2.1)
        have hm_le : m ≤ D := (Finset.mem_Icc.mp hmSD.1).2
        have hd_pos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
        have hk_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hmSD.1).1; omega) hm1.2) hd_pos
        have hk_le : m / d ≤ D / d := Nat.div_le_div_right hm_le
        have hk_copP : Nat.Coprime (m / d) P := hmSD.2.2.coprime_dvd_left ⟨d, by rw [mul_comm]; exact hm_eq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_sq_cop.2.2, hk_copP, hk_sq_cop.1⟩
      · intro m1 hm1 m2 hm2 heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm1).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm2).2
        rw [← h1, ← h2, heq]
      · intro k hk
        have hk1 := Finset.mem_filter.mp hk
        have hdk_le : d * k ≤ D := by
          calc d * k ≤ d * (D / d) := Nat.mul_le_mul_left d (Finset.mem_Icc.mp hk1.1).2
          _ ≤ D := Nat.mul_div_le D d
        have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk1.1).1
        have hdk_sq : Squarefree (d * k) := (Nat.squarefree_mul hk1.2.2.2).mpr ⟨hdsq, hk1.2.1⟩
        have hdk_copP : Nat.Coprime (d * k) P := hdcP.mul_left hk1.2.2.1
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hk_pos, hdk_le⟩, hdk_sq, hdk_copP⟩, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k (by omega)⟩
      · intro m hm
        have hm1 := Finset.mem_filter.mp hm
        have hmSD := Finset.mem_filter.mp hm1.1
        have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hm1.2).symm
        have hk_sq_cop := Nat.squarefree_mul_iff.mp (hm_eq ▸ hmSD.2.1)
        conv_lhs => rw [hm_eq]
        exact hFun_mul_of_coprime hdsq.ne_zero hk_sq_cop.2.2.ne_zero hk_sq_cop.1
    rw [hsum_m, show (1 / rho d) * (hFun d * ∑ k ∈ Kd, hFun k) =
      (hFun d / rho d) * ∑ k ∈ Kd, hFun k by ring]
    rw [hFun_div_rho_eq_sum_hFun hdsq hdc6, Finset.sum_mul_sum]
    have hprod_sum : (∑ p ∈ d.divisors ×ˢ Kd, hFun p.1 * hFun p.2) =
        ∑ p ∈ d.divisors ×ˢ Kd, hFun (p.1 * p.2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 := Finset.mem_product.mp hp
      have ha_dvd : p.1 ∣ d := (Nat.mem_divisors.mp hp1.1).1
      have ha_ne : p.1 ≠ 0 := by intro h; rw [h, zero_dvd_iff] at ha_dvd; exact hdsq.ne_zero ha_dvd
      have hk1 := Finset.mem_filter.mp hp1.2
      have hcop_ak : Nat.Coprime p.1 p.2 := hk1.2.2.2.coprime_dvd_left ha_dvd
      exact (hFun_mul_of_coprime ha_ne hk1.2.1.ne_zero hcop_ak).symm
    rw [← Finset.sum_product', hprod_sum]
    have hinj_ak : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((d.divisors ×ˢ Kd : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      have hm1 := Finset.mem_product.mp hp1
      have hm2 := Finset.mem_product.mp hp2
      have ha1_dvd : p1.1 ∣ d := (Nat.mem_divisors.mp hm1.1).1
      have ha2_dvd : p2.1 ∣ d := (Nat.mem_divisors.mp hm2.1).1
      have hk1_cop : Nat.Coprime d p1.2 := (Finset.mem_filter.mp hm1.2).2.2.2
      have hk2_cop : Nat.Coprime d p2.2 := (Finset.mem_filter.mp hm2.2).2.2.2
      have hg1 : Nat.gcd d (p1.1 * p1.2) = p1.1 := Nat.dvd_antisymm
        ((hk1_cop.coprime_dvd_left (Nat.gcd_dvd_left d (p1.1 * p1.2))).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_right d (p1.1 * p1.2)))
        (Nat.dvd_gcd ha1_dvd (dvd_mul_right p1.1 p1.2))
      have hg2 : Nat.gcd d (p2.1 * p2.2) = p2.1 := Nat.dvd_antisymm
        ((hk2_cop.coprime_dvd_left (Nat.gcd_dvd_left d (p2.1 * p2.2))).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_right d (p2.1 * p2.2)))
        (Nat.dvd_gcd ha2_dvd (dvd_mul_right p2.1 p2.2))
      dsimp only at heq
      have hfst : p1.1 = p2.1 := by rw [← hg1, ← hg2, heq]
      have ha1_pos : 0 < p1.1 := Nat.pos_of_ne_zero (by intro h; rw [h, zero_dvd_iff] at ha1_dvd; exact hdsq.ne_zero ha1_dvd)
      have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left ha1_pos (hfst ▸ heq)
      exact Prod.ext hfst hsnd
    rw [← Finset.sum_image (f := hFun) hinj_ak]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => (hFun_pos_of_coprime_six (hSD_cop6 x hx)).le)
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    have hm := Finset.mem_product.mp hp
    have ha_dvd : p.1 ∣ d := (Nat.mem_divisors.mp hm.1).1
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
    have ha_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero (by intro h; rw [h, zero_dvd_iff] at ha_dvd; exact hdsq.ne_zero ha_dvd)
    have ha_le : p.1 ≤ d := Nat.le_of_dvd hd_pos ha_dvd
    have hk1 := Finset.mem_filter.mp hm.2
    have hk_pos : 1 ≤ p.2 := (Finset.mem_Icc.mp hk1.1).1
    have hk_le : p.2 ≤ D / d := (Finset.mem_Icc.mp hk1.1).2
    have hprod_le : p.1 * p.2 ≤ D := by
      calc p.1 * p.2 ≤ d * (D / d) := Nat.mul_le_mul ha_le hk_le
      _ ≤ D := Nat.mul_div_le D d
    have hsq_ak : Squarefree (p.1 * p.2) :=
      (Nat.squarefree_mul (hk1.2.2.2.coprime_dvd_left ha_dvd)).mpr ⟨hdsq.squarefree_of_dvd ha_dvd, hk1.2.1⟩
    have hcop_akP : Nat.Coprime (p.1 * p.2) P := (hdcP.coprime_dvd_left ha_dvd).mul_left hk1.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hk_pos, hprod_le⟩, hsq_ak, hcop_akP⟩
  -- Selberg quadratic form identity
  have hquad : (∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 * rho (Nat.lcm d1 d2)) = 1 / G := by
    have h1 : ∀ d1 ∈ SD, ∀ d2 ∈ SD,
        lam d1 * lam d2 * rho (Nat.lcm d1 d2) =
          ∑ k ∈ SD, if k ∣ d1 ∧ k ∣ d2 then (1 / hFun k) * (lam d1 * rho d1) * (lam d2 * rho d2) else 0 := by
      intro d1 hd1 d2 hd2
      have hsq1 := (Finset.mem_filter.mp hd1).2.1
      have hsq2 := (Finset.mem_filter.mp hd2).2.1
      rw [rho_lcm_eq hsq1 hsq2 (hSD_cop6 d1 hd1) (hSD_cop6 d2 hd2)]
      have hgsq : Squarefree (Nat.gcd d1 d2) := hsq1.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
      have hgc6 : Nat.Coprime (Nat.gcd d1 d2) 6 := (hSD_cop6 d1 hd1).coprime_dvd_left (Nat.gcd_dvd_left d1 d2)
      rw [show lam d1 * lam d2 * (rho d1 * rho d2 / rho (Nat.gcd d1 d2)) =
        (1 / rho (Nat.gcd d1 d2)) * ((lam d1 * rho d1) * (lam d2 * rho d2)) by ring]
      rw [inv_rho_eq_sum_inv_hFun hgsq hgc6, Finset.sum_mul]
      have hsub : (Nat.gcd d1 d2).divisors ⊆ SD := by
        intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        have hkd1 : k ∣ d1 := hkd.trans (Nat.gcd_dvd_left d1 d2)
        have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero hsq1.ne_zero
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; rw [h, zero_dvd_iff] at hkd1; exact hsq1.ne_zero hkd1)
        have hk_le : k ≤ D := (Nat.le_of_dvd hd1_pos hkd1).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
          hsq1.squarefree_of_dvd hkd1, (Finset.mem_filter.mp hd1).2.2.coprime_dvd_left hkd1⟩
      rw [← Finset.sum_filter]
      have hfilt_eq : SD.filter (fun k => k ∣ d1 ∧ k ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext k
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h12⟩; exact ⟨h12, hgsq.ne_zero⟩
        · rintro ⟨h12, _⟩; exact ⟨hsub (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h12.1 h12.2, hgsq.ne_zero⟩), h12⟩
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun k _ => by ring
    calc
      (∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 * rho (Nat.lcm d1 d2))
          = ∑ d1 ∈ SD, ∑ d2 ∈ SD, ∑ k ∈ SD,
              if k ∣ d1 ∧ k ∣ d2 then (1 / hFun k) * (lam d1 * rho d1) * (lam d2 * rho d2) else 0 :=
                Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2
      _ = ∑ k ∈ SD, (1 / hFun k) *
            (∑ d ∈ SD.filter (fun d => k ∣ d), lam d * rho d) ^ 2 := by
              conv_lhs =>
                arg 2; ext d1
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              rw [Finset.sum_filter (s := SD) (p := fun d => k ∣ d)]
              refine Finset.sum_congr rfl fun d1 _ => ?_
              by_cases hk1 : k ∣ d1
              · simp only [hk1, true_and, ↓reduceIte, Finset.mul_sum,
                  Finset.sum_filter (s := SD) (p := fun d => k ∣ d)]
                refine Finset.sum_congr rfl fun d2 _ => ?_
                split_ifs <;> ring
              · simp only [hk1, false_and, ↓reduceIte]
                exact Finset.sum_const_zero
      _ = ∑ k ∈ SD, (1 / hFun k) * (muSign k * hFun k / G) ^ 2 := by
              refine Finset.sum_congr rfl fun k hk => ?_
              congr 2
              -- Compute y_k = ∑_{d ∈ SD, k | d} lam d * rho d = muSign k * hFun k / G
              have hinner : (∑ d ∈ SD.filter (fun d => k ∣ d), lam d * rho d) =
                  (1 / G) * ∑ m ∈ SD.filter (fun m => k ∣ m), hFun m *
                    ∑ d ∈ SD.filter (fun d => k ∣ d ∧ d ∣ m), muSign d := by
                have hstep : ∀ d ∈ SD.filter (fun d => k ∣ d),
                    lam d * rho d = (1 / G) * ∑ m ∈ SD.filter (fun m => d ∣ m), muSign d * hFun m := by
                  intro d hd
                  have hrho_ne : rho d ≠ 0 := (rho_pos_of_coprime_six (hSD_cop6 d (Finset.mem_filter.mp hd).1)).ne'
                  dsimp [lam]
                  rw [← Finset.mul_sum]
                  field_simp [hrho_ne, hG_pos.ne']
                rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
                congr 1
                calc
                  (∑ d ∈ SD.filter (fun d => k ∣ d), ∑ m ∈ SD.filter (fun m => d ∣ m), muSign d * hFun m)
                      = ∑ d ∈ SD, ∑ m ∈ SD, if k ∣ d ∧ d ∣ m then muSign d * hFun m else 0 := by
                          rw [Finset.sum_filter]
                          refine Finset.sum_congr rfl fun d _ => ?_
                          by_cases hkd : k ∣ d
                          · simp [hkd, Finset.sum_filter]
                          · simp [hkd]
                  _ = ∑ m ∈ SD, ∑ d ∈ SD, if k ∣ d ∧ d ∣ m then muSign d * hFun m else 0 := Finset.sum_comm
                  _ = ∑ m ∈ SD.filter (fun m => k ∣ m), hFun m *
                        ∑ d ∈ SD.filter (fun d => k ∣ d ∧ d ∣ m), muSign d := by
                          rw [Finset.sum_filter (s := SD) (p := fun m => k ∣ m)]
                          refine Finset.sum_congr rfl fun m _ => ?_
                          by_cases hkm : k ∣ m
                          · simp only [hkm, ↓reduceIte, Finset.mul_sum,
                              Finset.sum_filter (s := SD) (p := fun d => k ∣ d ∧ d ∣ m)]
                            refine Finset.sum_congr rfl fun d _ => ?_
                            split_ifs <;> ring
                          · simp only [hkm, ↓reduceIte]
                            refine Finset.sum_eq_zero fun d _ => ?_
                            have hno : ¬ (k ∣ d ∧ d ∣ m) := fun ⟨h1, h2⟩ => hkm (h1.trans h2)
                            simp [hno]
              rw [hinner]
              have hmob : ∀ m ∈ SD.filter (fun m => k ∣ m),
                  (∑ d ∈ SD.filter (fun d => k ∣ d ∧ d ∣ m), muSign d) = if m = k then muSign k else 0 := by
                intro m hm
                have hmSD := (Finset.mem_filter.mp hm).1
                have hkm := (Finset.mem_filter.mp hm).2
                have hmsq : Squarefree m := (Finset.mem_filter.mp hmSD).2.1
                have hksq : Squarefree k := (Finset.mem_filter.mp hk).2.1
                let t := m / k
                have hm_eq : m = k * t := (Nat.mul_div_cancel' hkm).symm
                have hkt := Nat.squarefree_mul_iff.mp (hm_eq ▸ hmsq)
                have hsum_u : (∑ d ∈ SD.filter (fun d => k ∣ d ∧ d ∣ m), muSign d) =
                    muSign k * ∑ u ∈ t.divisors, muSign u := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun d _ => d / k) ?_ ?_ ?_ ?_
                  · intro d hd
                    have hkd := (Finset.mem_filter.mp hd).2.1
                    have hdm := (Finset.mem_filter.mp hd).2.2
                    refine Nat.mem_divisors.mpr ⟨?_, hkt.2.2.ne_zero⟩
                    rcases hdm with ⟨c, hc⟩
                    refine ⟨c, ?_⟩
                    have hmul : k * t = k * ((d / k) * c) := by
                      rw [← hm_eq, hc, ← mul_assoc, Nat.mul_div_cancel' hkd]
                    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hksq.ne_zero) hmul
                  · intro d1 hd1 d2 hd2 heq
                    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd1).2.1
                    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd2).2.1
                    rw [← h1, ← h2, heq]
                  · intro u hu
                    have hut : u ∣ t := (Nat.mem_divisors.mp hu).1
                    have hku_dvd : k * u ∣ m := hm_eq ▸ Nat.mul_dvd_mul_left k hut
                    have hm_pos : 0 < m := Nat.pos_of_ne_zero hmsq.ne_zero
                    have hku_pos : 1 ≤ k * u := Nat.pos_of_ne_zero (by
                      intro h; rw [h, zero_dvd_iff] at hku_dvd; exact hmsq.ne_zero hku_dvd)
                    have hku_le : k * u ≤ D := (Nat.le_of_dvd hm_pos hku_dvd).trans
                      (Finset.mem_Icc.mp (Finset.mem_filter.mp hmSD).1).2
                    have hku_SD : k * u ∈ SD := Finset.mem_filter.mpr
                      ⟨Finset.mem_Icc.mpr ⟨hku_pos, hku_le⟩,
                        hmsq.squarefree_of_dvd hku_dvd,
                        (Finset.mem_filter.mp hmSD).2.2.coprime_dvd_left hku_dvd⟩
                    refine ⟨k * u, Finset.mem_filter.mpr ⟨hku_SD, dvd_mul_right k u, hku_dvd⟩,
                      Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hksq.ne_zero)⟩
                  · intro d hd
                    have hkd := (Finset.mem_filter.mp hd).2.1
                    have hdsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1
                    have hd_eq : d = k * (d / k) := (Nat.mul_div_cancel' hkd).symm
                    have hku := Nat.squarefree_mul_iff.mp (hd_eq ▸ hdsq)
                    conv_lhs => rw [hd_eq]
                    exact muSign_mul_of_coprime hksq.ne_zero hku.2.2.ne_zero hku.1
                rw [hsum_u, sum_muSign_divisors_of_squarefree hkt.2.2]
                have hiff_t : t = 1 ↔ m = k := by
                  constructor
                  · intro ht1; rw [hm_eq, ht1, mul_one]
                  · intro hmk; dsimp [t]; rw [hmk, Nat.div_self (Nat.pos_of_ne_zero hksq.ne_zero)]
                by_cases hmk : m = k
                · simp [hmk, hiff_t.mpr hmk]
                · simp [hmk, show t ≠ 1 from fun ht1 => hmk (hiff_t.mp ht1)]
              have hsum_single :
                  (∑ m ∈ SD.filter (fun m => k ∣ m), hFun m *
                    ∑ d ∈ SD.filter (fun d => k ∣ d ∧ d ∣ m), muSign d) =
                    hFun k * muSign k := by
                calc
                  _ = ∑ m ∈ SD.filter (fun m => k ∣ m), if m = k then hFun m * muSign k else 0 := by
                        refine Finset.sum_congr rfl fun m hm => ?_
                        rw [hmob m hm]; split_ifs <;> ring
                  _ = hFun k * muSign k := by
                        rw [Finset.sum_ite_eq']
                        have hk_mem : k ∈ SD.filter (fun m => k ∣ m) :=
                          Finset.mem_filter.mpr ⟨hk, dvd_refl k⟩
                        simp [hk_mem]
              rw [hsum_single]; ring
      _ = ∑ k ∈ SD, hFun k / G ^ 2 := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hmu2 : (muSign k) ^ 2 = 1 := by
                dsimp [muSign]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
              have hhk_ne : hFun k ≠ 0 := (hFun_pos_of_coprime_six (hSD_cop6 k hk)).ne'
              have : (muSign k * hFun k / G) ^ 2 = (muSign k) ^ 2 * (hFun k) ^ 2 / G ^ 2 := by ring
              rw [this, hmu2]
              field_simp [hhk_ne, hG_pos.ne']
      _ = 1 / G := by
              rw [← Finset.sum_div]
              field_simp [hG_pos.ne']
              rfl
  -- Step 2: Apply nonnegativity of squared Selberg weight on [1, H]^2
  let Grid := Finset.Icc 1 H ×ˢ Finset.Icc 1 H
  let UnSieved := Grid.filter (fun p : ℕ × ℕ =>
    ∀ d ∈ SD, 2 ≤ d → ¬ ((d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)))
  have hpointwise : (UnSieved.card : ℝ) ≤
      ∑ p ∈ Grid, (∑ d ∈ SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)), lam d) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have h1 : (∑ _p ∈ UnSieved, (1 : ℝ)) ≤
        ∑ p ∈ UnSieved, (∑ d ∈ SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)), lam d) ^ 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hun := (Finset.mem_filter.mp hp).2
      have hfilt : SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdvd⟩
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          by_contra hne
          exact hun d hd (by omega) hdvd
        · rintro rfl; exact ⟨h1_mem, by simp⟩
      rw [hfilt, Finset.sum_singleton, hlam1]; norm_num
    refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => sq_nonneg _))
  -- Expand square and swap sums
  have hexpand :
      (∑ p ∈ Grid, (∑ d ∈ SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)), lam d) ^ 2) =
        ∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 *
          ((Grid.filter (fun p : ℕ × ℕ =>
            ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ) := by
    have hsq_eq : ∀ p ∈ Grid,
        (∑ d ∈ SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)), lam d) ^ 2 =
          ∑ d1 ∈ SD, ∑ d2 ∈ SD,
            if ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ) then lam d1 * lam d2 else 0 := by
      intro p _
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hprod_eq : (SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))) ×ˢ
            (SD.filter (fun d : ℕ => (d : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))) =
          (SD ×ˢ SD).filter (fun q : ℕ × ℕ => ((Nat.lcm q.1 q.2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ)) := by
        ext q
        simp only [Finset.mem_product, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (Int.ofNat_dvd_left.mp hd1) (Int.ofNat_dvd_left.mp hd2))
        · rintro ⟨⟨h1, h2⟩, hdl⟩
          have hd1 : (q.1 : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ) :=
            (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left q.1 q.2)).trans hdl
          have hd2 : (q.2 : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ) :=
            (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right q.1 q.2)).trans hdl
          exact ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
      rw [hprod_eq, Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split into main term (H^2 / G) and error term
  have herr_sum :
      (∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 *
        ((Grid.filter (fun p : ℕ × ℕ =>
          ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ)) -
      (H : ℝ) ^ 2 / G ≤
        (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 := by
    have hmain : (H : ℝ) ^ 2 / G =
        ∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 * ((H : ℝ) ^ 2 * rho (Nat.lcm d1 d2)) := by
      have : (∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 * ((H : ℝ) ^ 2 * rho (Nat.lcm d1 d2))) =
          (H : ℝ) ^ 2 * ∑ d1 ∈ SD, ∑ d2 ∈ SD, lam d1 * lam d2 * rho (Nat.lcm d1 d2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d2 _ => by ring
      rw [this, hquad]; ring
    rw [hmain, ← Finset.sum_sub_distrib]
    have hsub : ∀ d1 ∈ SD,
        (∑ d2 ∈ SD, lam d1 * lam d2 *
          ((Grid.filter (fun p : ℕ × ℕ =>
            ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ)) -
        (∑ d2 ∈ SD, lam d1 * lam d2 * ((H : ℝ) ^ 2 * rho (Nat.lcm d1 d2))) ≤
          (2 * (H : ℝ) + (D : ℝ) ^ 2) * (4 : ℝ) ^ d1.primeFactors.card *
            ∑ d2 ∈ SD, (4 : ℝ) ^ d2.primeFactors.card := by
      intro d1 hd1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun d2 hd2 => ?_
      have hsq1 := (Finset.mem_filter.mp hd1).2.1
      have hsq2 := (Finset.mem_filter.mp hd2).2.1
      have hcop1 := (Finset.mem_filter.mp hd1).2.2
      have hcop2 := (Finset.mem_filter.mp hd2).2.2
      have hlcm_sq : Squarefree (Nat.lcm d1 d2) := by
        -- lcm of two squarefree numbers is squarefree (divides d1 * (d2 / gcd d1 d2))
        let g := Nat.gcd d1 d2
        have hg_dvd2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
        have hd2_eq : d2 = g * (d2 / g) := (Nat.mul_div_cancel' hg_dvd2).symm
        have hg0 : g ≠ 0 := by intro h; rw [h, zero_mul] at hd2_eq; exact hsq2.ne_zero hd2_eq
        have hcop_d1 : Nat.Coprime d1 (d2 / g) := by
          have h1 : Nat.Coprime (d1 / g) (d2 / g) := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)
          have h2 : Nat.Coprime g (d2 / g) := (Nat.squarefree_mul_iff.mp (hd2_eq ▸ hsq2)).1
          have hd1_eq : d1 = g * (d1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 d2)).symm
          rw [hd1_eq]; exact h2.mul_left h1
        have hlcm_eq : Nat.lcm d1 d2 = d1 * (d2 / g) := by
          have h := Nat.gcd_mul_lcm d1 d2
          have h' : g * Nat.lcm d1 d2 = g * (d1 * (d2 / g)) := by
            calc g * Nat.lcm d1 d2 = d1 * d2 := h
            _ = d1 * (g * (d2 / g)) := by rw [← hd2_eq]
            _ = g * (d1 * (d2 / g)) := by ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) h'
        rw [hlcm_eq]
        exact (Nat.squarefree_mul hcop_d1).mpr ⟨hsq1, (Nat.squarefree_mul_iff.mp (hd2_eq ▸ hsq2)).2.2⟩
      have hlcm_cop : Nat.Coprime (Nat.lcm d1 d2) P :=
        (hcop1.mul_left hcop2).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
      have herr := card_Icc_F_error (H := H) ha hab hlcm_sq hlcm_cop
      have hlcm_le : (Nat.lcm d1 d2 : ℝ) ≤ (D : ℝ) ^ 2 := by
        have hnat : Nat.lcm d1 d2 ≤ D * D :=
          (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hsq1.ne_zero) (Nat.pos_of_ne_zero hsq2.ne_zero))
            (Nat.lcm_dvd_mul d1 d2)).trans
            (Nat.mul_le_mul (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).2)
        have hR : (Nat.lcm d1 d2 : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith [sq (D : ℝ)]
      have homega_le : (Nat.lcm d1 d2).primeFactors.card ≤
          d1.primeFactors.card + d2.primeFactors.card := by
        have hsub : (Nat.lcm d1 d2).primeFactors ⊆ d1.primeFactors ∪ d2.primeFactors := by
          rw [← Nat.primeFactors_mul hsq1.ne_zero hsq2.ne_zero]
          exact Nat.primeFactors_mono (Nat.lcm_dvd_mul d1 d2) (mul_ne_zero hsq1.ne_zero hsq2.ne_zero)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h4_le : (4 : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤
          (4 : ℝ) ^ d1.primeFactors.card * (4 : ℝ) ^ d2.primeFactors.card := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) homega_le
      have hlam_prod : |lam d1 * lam d2| ≤ 1 := by
        rw [abs_mul]
        calc |lam d1| * |lam d2| ≤ 1 * 1 := mul_le_mul (hlam_abs d1 hd1) (hlam_abs d2 hd2) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
      have hdiff_le :
          lam d1 * lam d2 * ((Grid.filter (fun p : ℕ × ℕ =>
            ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ) -
          lam d1 * lam d2 * ((H : ℝ) ^ 2 * rho (Nat.lcm d1 d2)) ≤
            |lam d1 * lam d2| *
              |(((Grid.filter (fun p : ℕ × ℕ =>
                ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ) -
                (H : ℝ) ^ 2 * rho (Nat.lcm d1 d2))| := by
        rw [← mul_sub, ← abs_mul]
        exact le_abs_self _
      calc
        _ ≤ 1 * ((2 * (H : ℝ) + (Nat.lcm d1 d2 : ℝ)) * (4 : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card) :=
              hdiff_le.trans (mul_le_mul hlam_prod herr (abs_nonneg _) zero_le_one)
        _ ≤ (2 * (H : ℝ) + (D : ℝ) ^ 2) *
              ((4 : ℝ) ^ d1.primeFactors.card * (4 : ℝ) ^ d2.primeFactors.card) := by
              rw [one_mul]
              exact mul_le_mul (by linarith) h4_le (by positivity) (by positivity)
        _ = (2 * (H : ℝ) + (D : ℝ) ^ 2) * (4 : ℝ) ^ d1.primeFactors.card *
              (4 : ℝ) ^ d2.primeFactors.card := by ring
    have h4_sum_le : (∑ d ∈ SD, (4 : ℝ) ^ d.primeFactors.card) ≤ (D : ℝ) ^ 2 := by
      have hterm : ∀ d ∈ SD, (4 : ℝ) ^ d.primeFactors.card ≤ (D : ℝ) := by
        intro d hd
        have hsq := (Finset.mem_filter.mp hd).2.1
        have hc6 := hSD_cop6 d hd
        have hprod : (4 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
          rw [← Finset.prod_const]
          have hd_eq : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
            rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hsq]
          rw [← hd_eq]
          refine real_prod_le_prod d.primeFactors (fun _ _ => by norm_num) (fun p hp => ?_)
          have hp5 := prime_ge_five_of_coprime_six (Nat.mem_primeFactors.mp hp).1
            (hc6.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1)
          exact_mod_cast (by omega : 4 ≤ p)
        exact hprod.trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
      calc
        (∑ d ∈ SD, (4 : ℝ) ^ d.primeFactors.card)
            ≤ ∑ _d ∈ SD, (D : ℝ) := Finset.sum_le_sum hterm
        _ = (SD.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (D : ℝ) := by
              have hcard : SD.card ≤ D := by
                calc SD.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = D := by simp
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg D)
        _ = (D : ℝ) ^ 2 := (sq _).symm
    calc
      (∑ d1 ∈ SD, ((∑ d2 ∈ SD, lam d1 * lam d2 *
          ((Grid.filter (fun p : ℕ × ℕ =>
            ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ F_ab a b (p.1 : ℤ) (p.2 : ℤ))).card : ℝ)) -
        (∑ d2 ∈ SD, lam d1 * lam d2 * ((H : ℝ) ^ 2 * rho (Nat.lcm d1 d2)))))
          ≤ ∑ d1 ∈ SD, (2 * (H : ℝ) + (D : ℝ) ^ 2) * (4 : ℝ) ^ d1.primeFactors.card *
              ∑ d2 ∈ SD, (4 : ℝ) ^ d2.primeFactors.card := Finset.sum_le_sum hsub
      _ = (2 * (H : ℝ) + (D : ℝ) ^ 2) * (∑ d ∈ SD, (4 : ℝ) ^ d.primeFactors.card) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ (2 * (H : ℝ) + (D : ℝ) ^ 2) * ((D : ℝ) ^ 2) ^ 2 := by
            gcongr
      _ = (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 := by ring
  linarith [hpointwise, hexpand, herr_sum]

/-! ### Part 4: Lower bound on the Selberg sum G(D; P) -/


end PrimeSquareEnergy
