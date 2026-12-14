import Mathlib

namespace FqtBezoutUnitsAndProgressionAvgAux

open scoped BigOperators Classical
open Polynomial Finset

/-! ### Part 1: Bezout uniqueness in K[X] -/

lemma bezout_unique_iff {K : Type} [Field K] (n : ℕ) (f P : Polynomial K)
    (hn : 1 ≤ n) (hf : f.Monic) (hfn : f.natDegree = n) (hP : P.natDegree < n) :
    IsCoprime P f ↔ ∃! z : Polynomial K × Polynomial K,
      z.1.natDegree < n ∧ z.2.natDegree < n ∧ P * z.1 - f * z.2 = 1 := by
  constructor
  · intro hcop
    have ⟨a, b, hab⟩ := hcop
    let u : Polynomial K := a % f
    let q : Polynomial K := a / f
    let v : Polynomial K := -(b + P * q)
    have hdiv : f * q + u = a := EuclideanDomain.div_add_mod a f
    have hu_deg : u.natDegree < n := by
      by_cases hu0 : u = 0
      · rw [hu0, natDegree_zero]; omega
      · have hlt : u.degree < f.degree := Polynomial.degree_mod_lt a hf.ne_zero
        have hnat : u.natDegree < f.natDegree := Polynomial.natDegree_lt_natDegree hu0 hlt
        omega
    have huv : P * u - f * v = 1 := by
      have hu_eq : u = a - f * q := eq_sub_of_add_eq' hdiv
      dsimp only [v]
      rw [hu_eq]
      calc
        P * (a - f * q) - f * -(b + P * q) = a * P + b * f := by ring
        _ = 1 := hab
    have hv_deg : v.natDegree < n := by
      by_cases hv0 : v = 0
      · rw [hv0, natDegree_zero]; omega
      · have hfv : f * v = P * u - 1 := by
          linear_combination -huv
        have hmul : (f * v).natDegree = f.natDegree + v.natDegree :=
          Polynomial.natDegree_mul hf.ne_zero hv0
        have hsub : (P * u - 1).natDegree ≤ max (P * u).natDegree (1 : Polynomial K).natDegree :=
          Polynomial.natDegree_sub_le (P * u) 1
        have hPu : (P * u).natDegree ≤ P.natDegree + u.natDegree :=
          Polynomial.natDegree_mul_le
        have h1 : (1 : Polynomial K).natDegree = 0 := Polynomial.natDegree_one
        rw [hfv] at hmul
        omega
    refine ⟨(u, v), ⟨hu_deg, hv_deg, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
    dsimp only at hu' hv' huv'
    have hdiff : P * (u' - u) = f * (v' - v) := by
      linear_combination huv' - huv
    have hdvd : f ∣ u' - u := hcop.symm.dvd_of_dvd_mul_left ⟨v' - v, hdiff⟩
    have hu_eq : u' = u := by
      by_contra hne
      have hsub_ne : u' - u ≠ 0 := sub_ne_zero.mpr hne
      have hle : f.natDegree ≤ (u' - u).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hmax : (u' - u).natDegree ≤ max u'.natDegree u.natDegree :=
        Polynomial.natDegree_sub_le u' u
      omega
    have hv_eq : v' = v := by
      have hfv : f * (v' - v) = 0 := by
        rw [← hdiff, hu_eq, sub_self, mul_zero]
      have : v' - v = 0 := (mul_eq_zero.mp hfv).resolve_left hf.ne_zero
      exact sub_eq_zero.mp this
    exact Prod.ext hu_eq hv_eq
  · rintro ⟨⟨u, v⟩, ⟨_, _, huv⟩, _⟩
    dsimp only at huv
    refine ⟨u, -v, ?_⟩
    linear_combination huv

/-! ### Part 2: Binomial identities -/

lemma choose_le_two_pow (m k : ℕ) : Nat.choose m k ≤ 2 ^ m := by
  by_cases hk : k ≤ m
  · have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc
      Nat.choose m k ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

lemma binom_part (D n r d k : ℕ) :
    2 ^ (2 * n) * Nat.choose (D + 3 * n + 1) (2 * n + 1) ≤ 2 ^ (D + 5 * n + 1) ∧
    ((Finset.range (d + 1)).sum fun j => Nat.choose (r + j) j) = Nat.choose (r + d + 1) (r + 1) ∧
    ((Finset.univ : Finset (Fin (r + k))).powerset.sum fun s => Nat.choose s.card k) =
      2 ^ r * Nat.choose (r + k) k := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      2 ^ (2 * n) * Nat.choose (D + 3 * n + 1) (2 * n + 1)
          ≤ 2 ^ (2 * n) * 2 ^ (D + 3 * n + 1) :=
            Nat.mul_le_mul_left _ (choose_le_two_pow _ _)
      _ = 2 ^ (2 * n + (D + 3 * n + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (D + 5 * n + 1) := by congr 1; omega
  · induction d with
    | zero =>
      simp [Nat.choose_self]
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : Nat.choose (r + d + 1) (r + 1) = Nat.choose (r + d + 1) d := by
        have := Nat.choose_symm_add (a := r + 1) (b := d)
        have heq : r + 1 + d = r + d + 1 := by omega
        rw [heq] at this
        exact this
      have h2 : Nat.choose (r + (d + 1) + 1) (r + 1) = Nat.choose (r + (d + 1) + 1) (d + 1) := by
        have := Nat.choose_symm_add (a := r + 1) (b := d + 1)
        have heq : r + 1 + (d + 1) = r + (d + 1) + 1 := by omega
        rw [heq] at this
        exact this
      rw [h1, h2]
      have h3 : r + (d + 1) = r + d + 1 := by omega
      rw [h3]
      exact (Nat.choose_succ_succ (r + d + 1) d).symm
  · let U : Finset (Fin (r + k)) := Finset.univ
    have hstep : ∀ s ∈ U.powerset,
        Nat.choose s.card k = ∑ t ∈ U.powersetCard k, if t ⊆ s then 1 else 0 := by
      intro s _
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (U.powersetCard k).filter (fun t => t ⊆ s) = s.powersetCard k := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, htcard⟩, hts⟩
          exact ⟨hts, htcard⟩
        · rintro ⟨hts, htcard⟩
          exact ⟨⟨Finset.subset_univ t, htcard⟩, hts⟩
      rw [hfilt, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ t ∈ U.powersetCard k,
        (∑ s ∈ U.powerset, if t ⊆ s then 1 else 0) = 2 ^ r := by
      intro t ht
      rw [Finset.sum_boole, Nat.cast_id]
      have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
      have hbij : (U.powerset.filter (fun s => t ⊆ s)).card = (U \ t).powerset.card := by
        refine Finset.card_bij (fun s _ => s \ t) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
          exact Finset.sdiff_subset_sdiff hs.1 subset_rfl
        · intro s₁ hs₁ s₂ hs₂ h
          simp only [Finset.mem_filter, Finset.mem_powerset] at hs₁ hs₂
          have h1 : s₁ = (s₁ \ t) ∪ t := (Finset.sdiff_union_of_subset hs₁.2).symm
          have h2 : s₂ = (s₂ \ t) ∪ t := (Finset.sdiff_union_of_subset hs₂.2).symm
          rw [h1, h2, h]
        · intro u hu
          simp only [Finset.mem_powerset] at hu
          refine ⟨u ∪ t, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.subset_univ _, Finset.subset_union_right⟩
          · have hdisj : Disjoint u t :=
              Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
            exact Finset.union_sdiff_cancel_right hdisj
      rw [hbij, Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ]
      simp only [U, Finset.card_univ, Fintype.card_fin, htcard]
      congr 1
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard]
    simp only [U, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-! ### Part 3: von Mangoldt sum over monic polynomials in F_q[X] -/

section Fqt

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def low (d : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)

noncomputable def mon (d : ℕ) : Finset (Polynomial F) :=
  (low (F := F) d).image (fun f => Polynomial.X ^ d + f)

noncomputable def sel (s : Finset (Polynomial F)) (p : Polynomial F → Prop) :
    Finset (Polynomial F) :=
  @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s

noncomputable def primes (f : Polynomial F) : Finset (Polynomial F) :=
  sel ((Finset.Icc 1 f.natDegree).biUnion (mon (F := F))) (fun P => Irreducible P ∧ P ∣ f)

noncomputable def Λ (f : Polynomial F) : ℝ :=
  (primes f).sum fun P =>
    @ite ℝ (∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) (Classical.propDecidable _) (P.natDegree : ℝ) 0

omit [Fintype F] [DecidableEq F] in
lemma mem_sel {s : Finset (Polynomial F)} {p : Polynomial F → Prop} {x : Polynomial F} :
    x ∈ sel s p ↔ x ∈ s ∧ p x := by
  simp [sel]

omit [Fintype F] [DecidableEq F] in
lemma polyOfVec_coeff {d : ℕ} (c : Fin d → F) (j : ℕ) :
    (Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · simp only [hj, dite_true]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, dite_false]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := fun h => hj (h ▸ b.isLt)
    simp [this]

lemma mem_low_iff {d : ℕ} {f : Polynomial F} :
    f ∈ low d ↔ ∀ j ≥ d, f.coeff j = 0 := by
  constructor
  · intro hf j hj
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    rw [polyOfVec_coeff]
    exact dite_eq_right_iff.mpr (fun h => by omega)
  · intro hf
    rw [low, Finset.mem_image]
    refine ⟨fun i => f.coeff i.val, Finset.mem_univ _, ?_⟩
    ext j
    rw [polyOfVec_coeff]
    by_cases hj : j < d
    · simp [hj]
    · simp only [hj, dite_false]
      exact (hf j (by omega)).symm

lemma mem_low_iff_degree_lt {d : ℕ} {f : Polynomial F} :
    f ∈ low d ↔ f.degree < (d : WithBot ℕ) := by
  rw [mem_low_iff]
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hf0]
      norm_cast
      by_contra h
      have hge : d ≤ f.natDegree := Nat.le_of_not_lt h
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0 (hf f.natDegree hge)
  · intro hlt j hj
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))

lemma card_low (d : ℕ) : (low (F := F) d).card = (Fintype.card F) ^ d := by
  rw [low, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    funext i
    have hc := congr_arg (fun p => p.coeff i.val) h
    simp only [polyOfVec_coeff, i.isLt, dite_true] at hc
    exact hc

lemma mem_mon_iff {d : ℕ} {f : Polynomial F} :
    f ∈ mon d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨r, hr, rfl⟩
    have hdeg : r.degree < (Polynomial.X ^ d : Polynomial F).degree := by
      rw [Polynomial.degree_X_pow]
      exact mem_low_iff_degree_lt.mp hr
    refine ⟨?_, ?_⟩
    · exact (Polynomial.monic_X_pow d).add_of_left hdeg
    · rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
  · rintro ⟨hm, hdeg⟩
    rw [mon, Finset.mem_image]
    refine ⟨f - Polynomial.X ^ d, ?_, by ring⟩
    rw [mem_low_iff]
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hjd : j = d
    · subst hjd
      simp [← hdeg, hm.coeff_natDegree]
    · simp only [hjd, ite_false, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma card_mon (d : ℕ) : (mon (F := F) d).card = (Fintype.card F) ^ d := by
  rw [mon, Finset.card_image_of_injective]
  · exact card_low d
  · intro a b h
    exact add_left_cancel h

omit [Fintype F] [DecidableEq F] in
lemma irreducible_natDegree_pos {P : Polynomial F} (hP : Irreducible P) : 1 ≤ P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  have hne : P ≠ 0 := hP.ne_zero
  have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    apply hne
    rw [hC, hc, map_zero]
  have hu : IsUnit P := by
    rw [hC]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hP.not_isUnit hu

lemma mem_primes_iff {f P : Polynomial F} (hf : f ≠ 0) :
    P ∈ primes f ↔ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  simp only [primes, mem_sel, Finset.mem_biUnion, Finset.mem_Icc, mem_mon_iff]
  constructor
  · rintro ⟨⟨d, ⟨_, _⟩, hPm, _⟩, hPi, hdvd⟩
    exact ⟨hPm, hPi, hdvd⟩
  · rintro ⟨hPm, hPi, hdvd⟩
    refine ⟨⟨P.natDegree, ⟨irreducible_natDegree_pos hPi, Polynomial.natDegree_le_of_dvd hdvd hf⟩,
      hPm, rfl⟩, hPi, hdvd⟩

omit [Fintype F] [DecidableEq F] in
lemma monic_eq_of_irreducible_dvd_pow {P Q : Polynomial F}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    {a : ℕ} (hdvd : Q ∣ P ^ a) : Q = P := by
  have hQp : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have hQP : Q ∣ P := hQp.dvd_of_dvd_pow hdvd
  rcases hQP with ⟨c, hc⟩
  have hcu : IsUnit c := (hPi.isUnit_or_isUnit hc).resolve_left hQi.not_isUnit
  have hassoc : Associated Q P := ⟨hcu.unit, hc.symm⟩
  exact Polynomial.eq_of_monic_of_associated hQm hPm hassoc

lemma primes_pow {P : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P)
    {a : ℕ} (ha : 1 ≤ a) : primes (P ^ a) = {P} := by
  ext Q
  rw [mem_primes_iff (pow_ne_zero a hPm.ne_zero), Finset.mem_singleton]
  constructor
  · rintro ⟨hQm, hQi, hdvd⟩
    exact monic_eq_of_irreducible_dvd_pow hPm hPi hQm hQi hdvd
  · rintro rfl
    exact ⟨hPm, hPi, dvd_pow_self _ (by omega)⟩

lemma lambda_pow {P : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P)
    {a : ℕ} (ha : 1 ≤ a) : Λ (P ^ a) = (P.natDegree : ℝ) := by
  unfold Λ
  rw [primes_pow hPm hPi ha, Finset.sum_singleton]
  have h : ∃ b : ℕ, 1 ≤ b ∧ P ^ a = P ^ b := ⟨a, ha, rfl⟩
  simp [h]

lemma lambda_eq_zero_of_not_prime_pow {f : Polynomial F}
    (h : ¬ ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) :
    Λ f = 0 := by
  by_cases hf0 : f = 0
  · subst hf0
    unfold Λ
    apply Finset.sum_eq_zero
    intro P hP
    have hPm : P.Monic := by
      simp only [primes, mem_sel, Finset.mem_biUnion, mem_mon_iff] at hP
      rcases hP.1 with ⟨_, _, hPm, _⟩
      exact hPm
    have hno : ¬ ∃ a : ℕ, 1 ≤ a ∧ (0 : Polynomial F) = P ^ a := by
      rintro ⟨a, _, ha⟩
      exact pow_ne_zero a hPm.ne_zero ha.symm
    simp [hno]
  · unfold Λ
    apply Finset.sum_eq_zero
    intro P hP
    rw [mem_primes_iff hf0] at hP
    have hno : ¬ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a := fun ⟨a, ha, hfa⟩ =>
      h ⟨P, hP.1, hP.2.1, a, ha, hfa⟩
    simp [hno]

omit [Fintype F] [DecidableEq F] in
lemma exists_monic_irreducible_dvd {f : Polynomial F} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ P ∣ f := by
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨Q, hQi, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf.ne_zero
  let c : F := Q.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQi.ne_zero
  let P : Polynomial F := Polynomial.C c⁻¹ * Q
  have hCu : IsUnit (Polynomial.C c⁻¹ : Polynomial F) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  have hPm : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc]
  have hPi : Irreducible P := by
    have hassoc : Associated Q P := ⟨hCu.unit, by simp [P, mul_comm]⟩
    exact hassoc.irreducible hQi
  have hPdvd : P ∣ f := by
    rcases hQdvd with ⟨g, hg⟩
    refine ⟨Polynomial.C c * g, ?_⟩
    calc
      f = Q * g := hg
      _ = (Polynomial.C c⁻¹ * Q) * (Polynomial.C c * g) := by
        rw [← mul_assoc, mul_comm (Polynomial.C c⁻¹) Q, mul_assoc Q, ← map_mul,
          inv_mul_cancel₀ hc, map_one, mul_one]
  exact ⟨P, hPm, hPi, hPdvd⟩

noncomputable def vp (P f : Polynomial F) : ℕ :=
  Nat.findGreatest (fun a => P ^ a ∣ f) f.natDegree

omit [Fintype F] [DecidableEq F] in
lemma pow_dvd_iff_le_vp {P f : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P) (hf : f ≠ 0)
    (a : ℕ) : P ^ a ∣ f ↔ a ≤ vp P f := by
  have hPdeg : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
  constructor
  · intro hdvd
    have hle : a ≤ f.natDegree := by
      have := Polynomial.natDegree_le_of_dvd hdvd hf
      rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at this
      nlinarith
    exact Nat.le_findGreatest hle hdvd
  · intro hle
    have hmax : P ^ vp P f ∣ f :=
      Nat.findGreatest_spec (P := fun a => P ^ a ∣ f) (m := 0) (Nat.zero_le f.natDegree) (by simp)
    exact (pow_dvd_pow P hle).trans hmax

lemma vp_pos_of_mem_primes {P f : Polynomial F} (hf : f ≠ 0) (hP : P ∈ primes f) :
    1 ≤ vp P f := by
  rcases (mem_primes_iff hf).mp hP with ⟨hPm, hPi, hdvd⟩
  exact (pow_dvd_iff_le_vp hPm hPi hf 1).mp (by simpa using hdvd)

omit [Fintype F] [DecidableEq F] in
lemma vp_mul_self {P g : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P) (hg : g ≠ 0) :
    vp P (P * g) = vp P g + 1 := by
  have hPg : P * g ≠ 0 := mul_ne_zero hPm.ne_zero hg
  apply le_antisymm
  · by_contra hgt
    have hle : vp P g + 2 ≤ vp P (P * g) := by omega
    have hdvd : P ^ (vp P g + 2) ∣ P * g := (pow_dvd_iff_le_vp hPm hPi hPg _).mpr hle
    have hdvd' : P * P ^ (vp P g + 1) ∣ P * g := by
      rwa [pow_succ'] at hdvd
    have hg_dvd : P ^ (vp P g + 1) ∣ g := (mul_dvd_mul_iff_left hPm.ne_zero).mp hdvd'
    have := (pow_dvd_iff_le_vp hPm hPi hg _).mp hg_dvd
    omega
  · apply (pow_dvd_iff_le_vp hPm hPi hPg _).mp
    rw [pow_succ']
    exact mul_dvd_mul_left P ((pow_dvd_iff_le_vp hPm hPi hg _).mpr le_rfl)

omit [Fintype F] [DecidableEq F] in
lemma vp_mul_ne {P Q g : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hne : Q ≠ P) (hg : g ≠ 0) :
    vp Q (P * g) = vp Q g := by
  have hPg : P * g ≠ 0 := mul_ne_zero hPm.ne_zero hg
  have hQnotP : ¬ Q ∣ P := by
    intro h
    exact hne (monic_eq_of_irreducible_dvd_pow hPm hPi hQm hQi (a := 1) (by simpa using h))
  have hcop : ∀ a : ℕ, IsCoprime (Q ^ a) P := by
    intro a
    apply IsCoprime.pow_left
    exact (hQi.coprime_iff_not_dvd).mpr hQnotP
  apply le_antisymm
  · apply (pow_dvd_iff_le_vp hQm hQi hg _).mp
    have hdvd : Q ^ vp Q (P * g) ∣ P * g :=
      (pow_dvd_iff_le_vp hQm hQi hPg _).mpr le_rfl
    exact (hcop _).dvd_of_dvd_mul_left hdvd
  · apply (pow_dvd_iff_le_vp hQm hQi hPg _).mp
    exact dvd_mul_of_dvd_right ((pow_dvd_iff_le_vp hQm hQi hg _).mpr le_rfl) P

lemma sum_vp_mul_natDegree (n : ℕ) :
    ∀ f : Polynomial F, f.Monic → f.natDegree = n →
      (primes f).sum (fun P => vp P f * P.natDegree) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hfn
    by_cases hn0 : n = 0
    · subst hn0
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hfn
      subst hf1
      have hemp : primes (1 : Polynomial F) = ∅ := by
        ext P
        rw [mem_primes_iff one_ne_zero]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ hPi hdvd
        exact hPi.not_isUnit (isUnit_of_dvd_one hdvd)
      rw [hemp, Finset.sum_empty]
    · have hpos : 1 ≤ f.natDegree := by omega
      obtain ⟨P, hPm, hPi, g, hg⟩ := exists_monic_irreducible_dvd hf hpos
      have hgne : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hg
        exact hf.ne_zero hg
      have hgm : g.Monic := by
        have hlc := congr_arg Polynomial.leadingCoeff hg
        rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hdeg_add : f.natDegree = P.natDegree + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul hPm.ne_zero hgne]
      have hPdeg : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
      have hg_lt : g.natDegree < n := by omega
      have ihg := ih g.natDegree hg_lt g hgm rfl
      have hprimes_eq : primes f = insert P (primes g) := by
        ext Q
        rw [mem_primes_iff hf.ne_zero, Finset.mem_insert, mem_primes_iff hgne]
        constructor
        · rintro ⟨hQm, hQi, hQdvd⟩
          rw [hg] at hQdvd
          have hQp : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
          rcases hQp.dvd_or_dvd hQdvd with hQP | hQg
          · left
            exact monic_eq_of_irreducible_dvd_pow hPm hPi hQm hQi (a := 1) (by simpa using hQP)
          · right
            exact ⟨hQm, hQi, hQg⟩
        · rintro (rfl | ⟨hQm, hQi, hQg⟩)
          · exact ⟨hPm, hPi, ⟨g, hg⟩⟩
          · exact ⟨hQm, hQi, by rw [hg]; exact dvd_mul_of_dvd_right hQg P⟩
      have hrest : ∀ Q ∈ (primes g).erase P, vp Q f * Q.natDegree = vp Q g * Q.natDegree := by
        intro Q hQ
        have hQne : Q ≠ P := (Finset.mem_erase.mp hQ).1
        have hQg : Q ∈ primes g := (Finset.mem_erase.mp hQ).2
        rcases (mem_primes_iff hgne).mp hQg with ⟨hQm, hQi, _⟩
        rw [hg, vp_mul_ne hPm hPi hQm hQi hQne hgne]
      have hvpP : vp P f = vp P g + 1 := by
        rw [hg, vp_mul_self hPm hPi hgne]
      by_cases hPg : P ∈ primes g
      · have hpf : primes f = primes g := by
          rw [hprimes_eq, Finset.insert_eq_of_mem hPg]
        rw [hpf, ← Finset.add_sum_erase _ _ hPg, Finset.sum_congr rfl hrest, hvpP]
        have hsplit := Finset.add_sum_erase (primes g) (fun Q => vp Q g * Q.natDegree) hPg
        rw [← ihg, ← hsplit] at hdeg_add
        nlinarith
      · rw [hprimes_eq, Finset.sum_insert hPg]
        have herase : (primes g).erase P = primes g := Finset.erase_eq_of_notMem hPg
        rw [← herase, Finset.sum_congr rfl hrest, herase, ihg, hvpP]
        have hvp0 : vp P g = 0 := by
          by_contra hne0
          have hdvd1 : P ^ 1 ∣ g := (pow_dvd_iff_le_vp hPm hPi hgne 1).mpr (by omega)
          exact hPg ((mem_primes_iff hgne).mpr ⟨hPm, hPi, by simpa using hdvd1⟩)
        rw [hvp0]
        omega

lemma sum_lambda_monic_divisors {f : Polynomial F} (hf : f.Monic) :
    ((Finset.Icc 1 f.natDegree).sum fun k =>
      (sel (mon (F := F) k) (fun d => d ∣ f)).sum Λ) = (f.natDegree : ℝ) := by
  let divSet : Finset (Polynomial F) :=
    (Finset.Icc 1 f.natDegree).biUnion (fun k => sel (mon (F := F) k) (fun d => d ∣ f))
  have hdisj : ∀ k₁ ∈ Finset.Icc 1 f.natDegree, ∀ k₂ ∈ Finset.Icc 1 f.natDegree,
      k₁ ≠ k₂ → Disjoint (sel (mon (F := F) k₁) (fun d => d ∣ f))
        (sel (mon (F := F) k₂) (fun d => d ∣ f)) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [mem_sel, mem_mon_iff] at hd₁ hd₂
    exact hne (hd₁.1.2.symm.trans hd₂.1.2)
  rw [← Finset.sum_biUnion hdisj]
  let powSet : Finset (Polynomial F) :=
    (primes f).biUnion (fun P => (Finset.Icc 1 (vp P f)).image (fun a => P ^ a))
  have hsub : powSet ⊆ divSet := by
    intro d hd
    simp only [powSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hd
    rcases hd with ⟨P, hP, a, ⟨ha1, havp⟩, rfl⟩
    rcases (mem_primes_iff hf.ne_zero).mp hP with ⟨hPm, hPi, _⟩
    have hdvd : P ^ a ∣ f := (pow_dvd_iff_le_vp hPm hPi hf.ne_zero a).mpr havp
    have hdeg_pos : 1 ≤ (P ^ a).natDegree := by
      rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)]
      have := irreducible_natDegree_pos hPi
      nlinarith
    have hdeg_le : (P ^ a).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero
    simp only [divSet, Finset.mem_biUnion, Finset.mem_Icc, mem_sel, mem_mon_iff]
    exact ⟨(P ^ a).natDegree, ⟨hdeg_pos, hdeg_le⟩, ⟨hPm.pow a, rfl⟩, hdvd⟩
  have hzero : ∀ d ∈ divSet, d ∉ powSet → Λ d = 0 := by
    intro d hd hnot
    apply lambda_eq_zero_of_not_prime_pow
    rintro ⟨P, hPm, hPi, a, ha1, rfl⟩
    apply hnot
    simp only [divSet, Finset.mem_biUnion, mem_sel] at hd
    rcases hd with ⟨k, _, _, hdvd⟩
    have hPdvd : P ∣ f := (dvd_pow_self P (by omega)).trans hdvd
    have hPmem : P ∈ primes f := (mem_primes_iff hf.ne_zero).mpr ⟨hPm, hPi, hPdvd⟩
    have havp : a ≤ vp P f := (pow_dvd_iff_le_vp hPm hPi hf.ne_zero a).mp hdvd
    simp only [powSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    exact ⟨P, hPmem, a, ⟨ha1, havp⟩, rfl⟩
  rw [← Finset.sum_subset hsub hzero]
  have hdisjP : ∀ P₁ ∈ primes f, ∀ P₂ ∈ primes f, P₁ ≠ P₂ →
      Disjoint ((Finset.Icc 1 (vp P₁ f)).image (fun a => P₁ ^ a))
        ((Finset.Icc 1 (vp P₂ f)).image (fun a => P₂ ^ a)) := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rcases Finset.mem_image.mp hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨a₂, ha₂, hEq⟩
    rcases (mem_primes_iff hf.ne_zero).mp hP₁ with ⟨hP₁m, hP₁i, _⟩
    rcases (mem_primes_iff hf.ne_zero).mp hP₂ with ⟨hP₂m, hP₂i, _⟩
    have ha₁' : 1 ≤ a₁ := (Finset.mem_Icc.mp ha₁).1
    have hdvd : P₁ ∣ P₂ ^ a₂ := by
      rw [hEq]
      exact dvd_pow_self P₁ (by omega)
    exact hne (monic_eq_of_irreducible_dvd_pow hP₂m hP₂i hP₁m hP₁i hdvd)
  rw [Finset.sum_biUnion hdisjP]
  have hterm : ∀ P ∈ primes f,
      ((Finset.Icc 1 (vp P f)).image (fun a => P ^ a)).sum Λ =
        ((vp P f * P.natDegree : ℕ) : ℝ) := by
    intro P hP
    rcases (mem_primes_iff hf.ne_zero).mp hP with ⟨hPm, hPi, _⟩
    have hinj : Set.InjOn (fun a : ℕ => P ^ a) (Finset.Icc 1 (vp P f)) := by
      intro a₁ _ a₂ _ hEq
      have hdeg := congr_arg Polynomial.natDegree hEq
      simp only [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at hdeg
      have hPdeg := irreducible_natDegree_pos hPi
      nlinarith
    rw [Finset.sum_image hinj]
    have hval : ∀ a ∈ Finset.Icc 1 (vp P f), Λ (P ^ a) = (P.natDegree : ℝ) := by
      intro a ha
      exact lambda_pow hPm hPi (Finset.mem_Icc.mp ha).1
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Icc]
    have : vp P f + 1 - 1 = vp P f := by omega
    rw [this, nsmul_eq_mul, Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_vp_mul_natDegree f.natDegree f hf rfl]

lemma card_mon_multiples {k n : ℕ} (hkn : k ≤ n) {d : Polynomial F} (hd : d ∈ mon k) :
    (sel (mon (F := F) n) (fun f => d ∣ f)).card = (Fintype.card F) ^ (n - k) := by
  rcases mem_mon_iff.mp hd with ⟨hdm, hdk⟩
  rw [← card_mon (F := F) (n - k)]
  refine Finset.card_bij (fun f _ => f / d) ?_ ?_ ?_
  · intro f hf
    rw [mem_sel, mem_mon_iff] at hf
    rcases hf with ⟨⟨hfm, hfn⟩, ⟨g, hg⟩⟩
    have hdiv : f / d = g := by
      rw [hg, mul_div_cancel_left₀ g hdm.ne_zero]
    rw [hdiv, mem_mon_iff]
    have hgne : g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg; exact hfm.ne_zero hg
    refine ⟨?_, ?_⟩
    · have hlc := congr_arg Polynomial.leadingCoeff hg
      rw [hfm.leadingCoeff, Polynomial.leadingCoeff_mul, hdm.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    · have hdeg := congr_arg Polynomial.natDegree hg
      rw [hfn, Polynomial.natDegree_mul hdm.ne_zero hgne, hdk] at hdeg
      omega
  · intro f₁ hf₁ f₂ hf₂ hEq
    rw [mem_sel] at hf₁ hf₂
    rcases hf₁.2 with ⟨g₁, rfl⟩
    rcases hf₂.2 with ⟨g₂, rfl⟩
    rw [mul_div_cancel_left₀ g₁ hdm.ne_zero, mul_div_cancel_left₀ g₂ hdm.ne_zero] at hEq
    rw [hEq]
  · intro g hg
    rcases mem_mon_iff.mp hg with ⟨hgm, hgn⟩
    refine ⟨d * g, ?_, mul_div_cancel_left₀ g hdm.ne_zero⟩
    rw [mem_sel, mem_mon_iff]
    refine ⟨⟨hdm.mul hgm, ?_⟩, dvd_mul_right d g⟩
    rw [Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero, hdk, hgn]
    omega

lemma sum_weighted_lambda (n : ℕ) :
    ((Finset.Icc 1 n).sum fun k =>
      ((mon (F := F) k).sum Λ) * ((Fintype.card F : ℝ) ^ (n - k))) =
        (n : ℝ) * (Fintype.card F : ℝ) ^ n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hleft : (n : ℝ) * (Fintype.card F : ℝ) ^ n =
      (mon (F := F) n).sum (fun f => (f.natDegree : ℝ)) := by
    have hconst : ∀ f ∈ mon (F := F) n, (f.natDegree : ℝ) = (n : ℝ) := by
      intro f hf
      rw [(mem_mon_iff.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_mon, nsmul_eq_mul, Nat.cast_pow,
      mul_comm]
  rw [hleft]
  have hinner : ∀ f ∈ mon (F := F) n,
      (f.natDegree : ℝ) = (Finset.Icc 1 n).sum (fun k =>
        (sel (mon (F := F) k) (fun d => d ∣ f)).sum Λ) := by
    intro f hf
    have hfm : f.Monic := (mem_mon_iff.mp hf).1
    have hfn : f.natDegree = n := (mem_mon_iff.mp hf).2
    rw [← hfn]
    exact (sum_lambda_monic_divisors hfm).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hrewrite : ∀ f ∈ mon (F := F) n,
      (sel (mon (F := F) k) (fun d => d ∣ f)).sum Λ =
        (mon (F := F) k).sum (fun d => if d ∣ f then Λ d else 0) := by
    intro f _
    simp [sel, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hfilt : (mon (F := F) n).sum (fun f => if d ∣ f then Λ d else 0) =
      ((sel (mon (F := F) n) (fun f => d ∣ f)).card : ℝ) * Λ d := by
    rw [← Finset.sum_filter]
    have heq : (mon (F := F) n).filter (fun f => d ∣ f) =
        sel (mon (F := F) n) (fun f => d ∣ f) := by
      ext f; simp [sel]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt, card_mon_multiples hkn hd, Nat.cast_pow, mul_comm]

lemma sum_mon_lambda {n : ℕ} (hn : 1 ≤ n) :
    (mon (F := F) n).sum Λ = (Fintype.card F : ℝ) ^ n := by
  let q : ℝ := (Fintype.card F : ℝ)
  have h1 := sum_weighted_lambda (F := F) n
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one] at h1
  have h2 := sum_weighted_lambda (F := F) (n - 1)
  have hshift : ((Finset.Icc 1 (n - 1)).sum fun k =>
      ((mon (F := F) k).sum Λ) * q ^ (n - k)) =
      q * ((Finset.Icc 1 (n - 1)).sum fun k =>
        ((mon (F := F) k).sum Λ) * q ^ (n - 1 - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  change (mon (F := F) n).sum Λ + _ = (n : ℝ) * q ^ n at h1
  rw [hshift] at h1
  change ((Finset.Icc 1 (n - 1)).sum fun k => ((mon (F := F) k).sum Λ) * q ^ (n - 1 - k)) =
    ((n - 1 : ℕ) : ℝ) * q ^ (n - 1) at h2
  rw [h2] at h1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
  have hpow : q * q ^ (n - 1) = q ^ n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  rw [hcast] at h1
  have : (mon (F := F) n).sum Λ = (n : ℝ) * q ^ n - q * (((n : ℝ) - 1) * q ^ (n - 1)) := by
    linarith
  rw [this]
  calc
    (n : ℝ) * q ^ n - q * (((n : ℝ) - 1) * q ^ (n - 1))
        = (n : ℝ) * q ^ n - ((n : ℝ) - 1) * (q * q ^ (n - 1)) := by ring
    _ = (n : ℝ) * q ^ n - ((n : ℝ) - 1) * q ^ n := by rw [hpow]
    _ = q ^ n := by ring

lemma mod_mem_low {g : Polynomial F} (hg : g.Monic) (f : Polynomial F) :
    f % g ∈ low g.natDegree := by
  rw [mem_low_iff_degree_lt]
  rw [← Polynomial.degree_eq_natDegree hg.ne_zero]
  exact Polynomial.degree_mod_lt f hg.ne_zero

lemma dvd_sub_iff_mod_eq {g : Polynomial F} (hg : g.Monic) {f b : Polynomial F}
    (hb : b ∈ low g.natDegree) : g ∣ f - b ↔ f % g = b := by
  constructor
  · intro hdvd
    have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
    have hdvd2 : g ∣ f % g - b := by
      have : f % g - b = (f - b) - g * (f / g) := by linear_combination hdiv
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right g _)
    by_contra hne
    have hne' : f % g - b ≠ 0 := sub_ne_zero.mpr hne
    have hle : g.degree ≤ (f % g - b).degree := Polynomial.degree_le_of_dvd hdvd2 hne'
    have hlt1 : (f % g).degree < g.degree := Polynomial.degree_mod_lt f hg.ne_zero
    have hlt2 : b.degree < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero]
      exact mem_low_iff_degree_lt.mp hb
    have hlt : (f % g - b).degree < g.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hlt2)
    exact not_lt_of_ge hle hlt
  · intro heq
    have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
    refine ⟨f / g, ?_⟩
    rw [← heq]
    linear_combination -hdiv

omit [Fintype F] [DecidableEq F] in
lemma isCoprime_mod_iff {f g : Polynomial F} : IsCoprime (f % g) g ↔ IsCoprime f g := by
  have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * (f / g), ?_⟩
    calc
      a * f + (b - a * (f / g)) * g = a * (g * (f / g) + f % g) + (b - a * (f / g)) * g := by
        rw [hdiv]
      _ = a * (f % g) + b * g := by ring
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * (f / g), ?_⟩
    calc
      a * (f % g) + (b + a * (f / g)) * g = a * (g * (f / g) + f % g) + b * g := by ring
      _ = a * f + b * g := by rw [hdiv]
      _ = 1 := hab

lemma progression_avg {n : ℕ} (hn : 1 ≤ n) {g : Polynomial F} (hg : g.Monic) :
    let E := (sel (primes g) (fun P => P.natDegree ∣ n)).sum Polynomial.natDegree
    (mon (F := F) n).sum Λ = (Fintype.card F : ℝ) ^ n ∧
    ((sel (low (F := F) g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
      (sel (mon (F := F) n) (fun f => g ∣ f - b)).sum Λ) = (Fintype.card F : ℝ) ^ n - E ∧
    E ≤ g.natDegree := by
  intro E
  refine ⟨sum_mon_lambda hn, ?_, ?_⟩
  · -- Rewrite double sum as sum over coprime f ∈ mon n
    have hdouble :
        ((sel (low (F := F) g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
          (sel (mon (F := F) n) (fun f => g ∣ f - b)).sum Λ) =
        (sel (mon (F := F) n) (fun f => IsCoprime f g)).sum Λ := by
      have hfib : ∀ b ∈ sel (low (F := F) g.natDegree) (fun b => IsCoprime b g),
          sel (mon (F := F) n) (fun f => g ∣ f - b) =
            (sel (mon (F := F) n) (fun f => IsCoprime f g)).filter (fun f => f % g = b) := by
        intro b hb
        rw [mem_sel] at hb
        ext f
        simp only [mem_sel, Finset.mem_filter]
        constructor
        · rintro ⟨hf, hdvd⟩
          have hmod : f % g = b := (dvd_sub_iff_mod_eq hg hb.1).mp hdvd
          exact ⟨⟨hf, isCoprime_mod_iff.mp (hmod ▸ hb.2)⟩, hmod⟩
        · rintro ⟨⟨hf, _⟩, hmod⟩
          exact ⟨hf, (dvd_sub_iff_mod_eq hg hb.1).mpr hmod⟩
      rw [Finset.sum_congr rfl (fun b hb => congr_arg (fun s => s.sum Λ) (hfib b hb))]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_ite_eq]
      have hmem : f % g ∈ sel (low (F := F) g.natDegree) (fun b => IsCoprime b g) := by
        rw [mem_sel] at hf ⊢
        exact ⟨mod_mem_low hg f, isCoprime_mod_iff.mpr hf.2⟩
      simp [hmem]
    rw [hdouble]
    -- Split mon n into coprime and non-coprime
    have hsplit : (sel (mon (F := F) n) (fun f => IsCoprime f g)).sum Λ +
        (sel (mon (F := F) n) (fun f => ¬ IsCoprime f g)).sum Λ = (mon (F := F) n).sum Λ := by
      simp only [sel]
      convert Finset.sum_filter_add_sum_filter_not (mon (F := F) n) (fun f => IsCoprime f g) Λ
    -- Compute the non-coprime sum = E
    have hnoncop : (sel (mon (F := F) n) (fun f => ¬ IsCoprime f g)).sum Λ = (E : ℝ) := by
      let S := sel (primes g) (fun P => P.natDegree ∣ n)
      let T := S.image (fun P => P ^ (n / P.natDegree))
      have hTsub : T ⊆ sel (mon (F := F) n) (fun f => ¬ IsCoprime f g) := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨P, hP, rfl⟩
        rw [mem_sel] at hP
        rcases (mem_primes_iff hg.ne_zero).mp hP.1 with ⟨hPm, hPi, hPdvd⟩
        have hPdeg := irreducible_natDegree_pos hPi
        have ha1 : 1 ≤ n / P.natDegree := Nat.div_pos (Nat.le_of_dvd (by omega) hP.2) hPdeg
        rw [mem_sel, mem_mon_iff]
        refine ⟨⟨hPm.pow _, ?_⟩, ?_⟩
        · rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)]
          exact Nat.div_mul_cancel hP.2
        · rintro ⟨u, v, huv⟩
          have hP1 : P ∣ 1 := by
            rw [← huv]
            exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self P (by omega)) u)
              (dvd_mul_of_dvd_right hPdvd v)
          exact hPi.not_isUnit (isUnit_of_dvd_one hP1)
      have hTzero : ∀ f ∈ sel (mon (F := F) n) (fun f => ¬ IsCoprime f g), f ∉ T → Λ f = 0 := by
        intro f hf hnot
        apply lambda_eq_zero_of_not_prime_pow
        rintro ⟨P, hPm, hPi, a, ha1, rfl⟩
        apply hnot
        rw [mem_sel, mem_mon_iff] at hf
        have hdeg : a * P.natDegree = n := by
          have := hf.1.2
          rwa [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at this
        have hPdvdn : P.natDegree ∣ n := ⟨a, by linarith⟩
        have haeq : a = n / P.natDegree := by
          have hPdeg := irreducible_natDegree_pos hPi
          exact Nat.eq_div_of_mul_eq_left (by omega) hdeg
        have hPdvdg : P ∣ g := by
          by_contra hndvd
          have hPcop : IsCoprime P g := (hPi.coprime_iff_not_dvd).mpr hndvd
          exact hf.2 (hPcop.pow_left)
        rw [Finset.mem_image]
        refine ⟨P, ?_, by rw [haeq]⟩
        rw [mem_sel]
        exact ⟨(mem_primes_iff hg.ne_zero).mpr ⟨hPm, hPi, hPdvdg⟩, hPdvdn⟩
      rw [← Finset.sum_subset hTsub hTzero]
      have hinj : Set.InjOn (fun P : Polynomial F => P ^ (n / P.natDegree)) S := by
        intro P₁ hP₁ P₂ hP₂ hEq
        have hP₁' := mem_sel.mp (Finset.mem_coe.mp hP₁)
        have hP₂' := mem_sel.mp (Finset.mem_coe.mp hP₂)
        rcases (mem_primes_iff hg.ne_zero).mp hP₁'.1 with ⟨hP₁m, hP₁i, _⟩
        rcases (mem_primes_iff hg.ne_zero).mp hP₂'.1 with ⟨hP₂m, hP₂i, _⟩
        have ha₁ : 1 ≤ n / P₁.natDegree :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hP₁'.2) (irreducible_natDegree_pos hP₁i)
        dsimp only at hEq
        have hdvd : P₁ ∣ P₂ ^ (n / P₂.natDegree) := by
          rw [← hEq]
          exact dvd_pow_self P₁ (by omega)
        exact monic_eq_of_irreducible_dvd_pow hP₂m hP₂i hP₁m hP₁i hdvd
      rw [Finset.sum_image hinj]
      have hval : ∀ P ∈ S, Λ (P ^ (n / P.natDegree)) = (P.natDegree : ℝ) := by
        intro P hP
        rw [mem_sel] at hP
        rcases (mem_primes_iff hg.ne_zero).mp hP.1 with ⟨hPm, hPi, _⟩
        have ha1 : 1 ≤ n / P.natDegree :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hP.2) (irreducible_natDegree_pos hPi)
        exact lambda_pow hPm hPi ha1
      rw [Finset.sum_congr rfl hval, ← Nat.cast_sum]
    rw [sum_mon_lambda hn, hnoncop] at hsplit
    linarith
  · -- E ≤ g.natDegree
    have hsub : sel (primes g) (fun P => P.natDegree ∣ n) ⊆ primes g := by
      intro P hP
      exact (mem_sel.mp hP).1
    calc
      E ≤ (primes g).sum Polynomial.natDegree :=
        Finset.sum_le_sum_of_subset hsub
      _ ≤ (primes g).sum (fun P => vp P g * P.natDegree) := by
        apply Finset.sum_le_sum
        intro P hP
        have hvp := vp_pos_of_mem_primes hg.ne_zero hP
        exact Nat.le_mul_of_pos_left P.natDegree hvp
      _ = g.natDegree := sum_vp_mul_natDegree g.natDegree g hg rfl

end Fqt

end FqtBezoutUnitsAndProgressionAvgAux

theorem Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg : (
(∀ (K : Type) [Field K] (n : ℕ) (f P : Polynomial K),
  1 ≤ n → f.Monic → f.natDegree = n → P.natDegree < n →
  (IsCoprime P f ↔ ∃! z : Polynomial K × Polynomial K,
    z.1.natDegree < n ∧ z.2.natDegree < n ∧ P * z.1 - f * z.2 = 1)) ∧
(∀ D n r d k : ℕ,
  2 ^ (2*n) * Nat.choose (D + 3*n + 1) (2*n + 1) ≤ 2 ^ (D + 5*n + 1) ∧
  ((Finset.range (d+1)).sum fun j => Nat.choose (r+j) j) = Nat.choose (r+d+1) (r+1) ∧
  ((Finset.univ : Finset (Fin (r+k))).powerset.sum fun s => Nat.choose s.card k) =
    2 ^ r * Nat.choose (r+k) k) ∧
(∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let Λ := fun f : Polynomial F => (primes f).sum fun P =>
    @ite ℝ (∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) (Classical.propDecidable _) (P.natDegree : ℝ) 0
  ∀ n : ℕ, 1 ≤ n → ∀ g : Polynomial F, g.Monic →
    let E := (sel (primes g) (fun P => P.natDegree ∣ n)).sum Polynomial.natDegree
    (mon n).sum Λ = (q : ℝ) ^ n ∧
    ((sel (low g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
      (sel (mon n) (fun f => g ∣ f - b)).sum Λ) = (q : ℝ) ^ n - E ∧ E ≤ g.natDegree)
) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n f P hn hf hfn hP
    exact FqtBezoutUnitsAndProgressionAvgAux.bezout_unique_iff n f P hn hf hfn hP
  · intro D n r d k
    exact FqtBezoutUnitsAndProgressionAvgAux.binom_part D n r d k
  · intro F _ _ _
    dsimp only
    intro n hn g hg
    exact FqtBezoutUnitsAndProgressionAvgAux.progression_avg hn hg
