import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens

open Finset BigOperators Filter

namespace GuptaMurtyProof

/-! ### Part 1: Explicit 13-element set, Vandermonde elimination, and subgroup counting -/

private def basePrime : Fin 4 → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 13
  | 3 => 17

private lemma basePrime_prime (i : Fin 4) : (basePrime i).Prime := by
  fin_cases i <;> decide

private lemma basePrime_inj : Function.Injective basePrime := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [basePrime] at h ⊢

private lemma basePrime_le_17 (i : Fin 4) : basePrime i ≤ 17 := by
  fin_cases i <;> decide

private lemma prod_basePrime : ∏ i : Fin 4, basePrime i = 2210 := by
  decide

private def aVal (t : ℕ) : ℕ :=
  2 * 5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3)

private def S13 : Finset ℕ := (Finset.range 13).image aVal

private lemma S13_card_le : S13.card ≤ 13 := by
  calc S13.card ≤ (Finset.range 13).card := Finset.card_image_le
    _ = 13 := Finset.card_range 13

private lemma aVal_ge_two (t : ℕ) : 2 ≤ aVal t := by
  unfold aVal
  have h1 : 1 ≤ 5 ^ (2 * t) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 13 ^ (4 * t ^ 2) := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 17 ^ (8 * t ^ 3) := Nat.one_le_pow _ _ (by norm_num)
  have h12 : 1 ≤ 5 ^ (2 * t) * 13 ^ (4 * t ^ 2) := Nat.mul_le_mul h1 h2
  have h123 : 1 ≤ 5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3) := Nat.mul_le_mul h12 h3
  have : 2 * 1 ≤ 2 * (5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3)) := Nat.mul_le_mul_left 2 h123
  linarith

private lemma aVal_not_sq (t k : ℕ) : k ^ 2 ≠ aVal t := by
  intro h
  have ha_ne : aVal t ≠ 0 := by
    have := aVal_ge_two t
    omega
  have hfac_lhs : (k ^ 2).factorization 2 = 2 * k.factorization 2 := by
    rw [Nat.factorization_pow]
    simp
  have hfac_rhs : (aVal t).factorization 2 = 1 := by
    unfold aVal
    have hodd : ¬ (2 ∣ 5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3)) := by
      have h5 : Nat.Coprime 2 (5 ^ (2 * t)) := (by decide : Nat.Coprime 2 5).pow_right _
      have h13 : Nat.Coprime 2 (13 ^ (4 * t ^ 2)) := (by decide : Nat.Coprime 2 13).pow_right _
      have h17 : Nat.Coprime 2 (17 ^ (8 * t ^ 3)) := (by decide : Nat.Coprime 2 17).pow_right _
      have hall : Nat.Coprime 2 (5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3)) :=
        (h5.mul_right h13).mul_right h17
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hall
    have hmul : 2 * 5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3) =
        2 * (5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3)) := by ring
    rw [hmul, Nat.factorization_mul (by norm_num) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have h0 : (5 ^ (2 * t) * 13 ^ (4 * t ^ 2) * 17 ^ (8 * t ^ 3)).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hodd
    omega
  have heq : (k ^ 2).factorization 2 = (aVal t).factorization 2 := by rw [h]
  omega

private lemma two_not_sq_mod_p {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ¬ ∃ x : ZMod p, x ^ 2 = (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  rintro ⟨x, hx⟩
  have hsq : IsSquare (2 : ZMod p) := ⟨x, by rw [← sq, hx]⟩
  rw [ZMod.exists_sq_eq_two_iff hp2] at hsq
  omega

private lemma vandermonde_four_card_le {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ12 : 12 < ℓ)
    (α : Fin 4 → ZMod ℓ) (hα : α ≠ 0) :
    ((Finset.range 13).filter (fun t =>
      ∑ k : Fin 4, ((2 * t : ℕ) : ZMod ℓ) ^ (k : ℕ) * α k = 0)).card ≤ 3 := by
  have : Fact ℓ.Prime := ⟨hℓp⟩
  by_contra hgt
  push Not at hgt
  set B := (Finset.range 13).filter (fun t =>
      ∑ k : Fin 4, ((2 * t : ℕ) : ZMod ℓ) ^ (k : ℕ) * α k = 0)
  have h4 : 4 ≤ B.card := by omega
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq h4
  let e : T ≃ Fin 4 := Finset.equivFinOfCardEq hTcard
  let f : Fin 4 → ℕ := fun i => (e.symm i).1
  have hf_mem : ∀ i : Fin 4, f i ∈ B := fun i => hTB (e.symm i).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  let v : Fin 4 → ZMod ℓ := fun i => ((2 * f i : ℕ) : ZMod ℓ)
  let M : Matrix (Fin 4) (Fin 4) (ZMod ℓ) := Matrix.vandermonde v
  have hMα : M.mulVec α = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    exact (Finset.mem_filter.mp (hf_mem i)).2
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hfi : f i < 13 := Finset.mem_range.mp (Finset.mem_filter.mp (hf_mem i)).1
    have hfj : f j < 13 := Finset.mem_range.mp (Finset.mem_filter.mp (hf_mem j)).1
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      intro h2
      have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hcast : ((2 : ZMod ℓ) * (f i : ZMod ℓ)) = (2 : ZMod ℓ) * (f j : ZMod ℓ) := by
      simpa [v, Nat.cast_mul] using hij
    have hfeq_z : (f i : ZMod ℓ) = (f j : ZMod ℓ) := mul_left_cancel₀ h2ne hcast
    have hfeq_mod : f i % ℓ = f j % ℓ := by
      have hval := congrArg ZMod.val hfeq_z
      simpa [ZMod.val_natCast] using hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hfeq_mod
    exact hf_inj hfeq_mod
  have hdet_ne : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h => hij (hv_inj h.symm))
  have hα0 : α = 0 := by
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    have hinj := (Matrix.mulVec_injective_iff_isUnit).mpr hunit
    exact hinj (by rw [hMα, Matrix.mulVec_zero])
  exact hα hα0

private def baseUnits {p : ℕ} (hp : p.Prime) (hp17 : 17 < p) : Fin 4 → (ZMod p)ˣ :=
  fun i =>
    haveI : Fact p.Prime := ⟨hp⟩
    Units.mk0 ((basePrime i : ℕ) : ZMod p) (by
      intro h0
      have hdvd : p ∣ basePrime i := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hpos : 0 < basePrime i := (basePrime_prime i).pos
      have hle : p ≤ basePrime i := Nat.le_of_dvd hpos hdvd
      have h17 := basePrime_le_17 i
      omega)

private lemma exists_primitive_root_of_full_subgroup {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3) (hp17 : 17 < p)
    (hodd_gt12 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (p - 1) → 12 < ℓ)
    (hodd_card : ((p - 1).primeFactors.filter (· ≠ 2)).card ≤ 4)
    (hG : Subgroup.closure (Set.range (baseUnits hp hp17)) = ⊤) :
    ∃ t ∈ Finset.range 13, orderOf ((aVal t : ℕ) : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hp1_pos : 0 < p - 1 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hexp : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = x := by
    intro x
    have hx : x ∈ Subgroup.zpowers g := hg x
    rw [Subgroup.mem_zpowers_iff] at hx
    obtain ⟨m, rfl⟩ := hx
    have hord_pos : (0 : ℤ) < (orderOf g : ℤ) := by
      rw [hg_ord]; exact_mod_cast hp1_pos
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
    have hnonneg : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m hord_pos.ne'
    have hcast : ((m % (orderOf g : ℤ)).toNat : ℤ) = m % (orderOf g : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    rw [← zpow_natCast, hcast]
    have hdiv := Int.mul_ediv_add_emod m (orderOf g : ℤ)
    calc g ^ (m % (orderOf g : ℤ))
        = g ^ ((orderOf g : ℤ) * (m / (orderOf g : ℤ))) * g ^ (m % (orderOf g : ℤ)) := by
            rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
      _ = g ^ ((orderOf g : ℤ) * (m / (orderOf g : ℤ)) + m % (orderOf g : ℤ)) := by
            rw [← zpow_add]
      _ = g ^ m := by rw [hdiv]
  choose α hα using fun i : Fin 4 => hexp (baseUnits hp hp17 i)
  let m : ℕ → ℕ := fun t => ∑ k : Fin 4, (2 * t) ^ (k : ℕ) * α k
  have haVal_cast : ∀ t : ℕ, ((aVal t : ℕ) : ZMod p) = ((g ^ m t : (ZMod p)ˣ) : ZMod p) := by
    intro t
    have hm_expand : m t = α 0 + 2 * t * α 1 + 4 * t ^ 2 * α 2 + 8 * t ^ 3 * α 3 := by
      simp only [m, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [h3]
      ring
    have hu_eq : ∀ i : Fin 4, ((baseUnits hp hp17 i : (ZMod p)ˣ) : ZMod p) = ((basePrime i : ℕ) : ZMod p) := by
      intro i; rfl
    have hg_eq : g ^ m t = (baseUnits hp hp17 0) ^ 1 * (baseUnits hp hp17 1) ^ (2 * t) *
        (baseUnits hp hp17 2) ^ (4 * t ^ 2) * (baseUnits hp hp17 3) ^ (8 * t ^ 3) := by
      rw [hm_expand, ← hα 0, ← hα 1, ← hα 2, ← hα 3]
      simp only [← pow_mul, ← pow_add]
      congr 1; ring
    rw [hg_eq]
    push_cast [aVal, hu_eq, basePrime]
    ring
  have hα0_odd : α 0 % 2 = 1 := by
    by_contra hne
    have hev : 2 ∣ α 0 := by omega
    obtain ⟨r, hr⟩ := hev
    have h2 : (2 : ZMod p) = ((g ^ r : (ZMod p)ˣ) : ZMod p) ^ 2 := by
      have h0 : ((baseUnits hp hp17 0 : (ZMod p)ˣ) : ZMod p) = (2 : ZMod p) := rfl
      rw [← h0, ← hα 0, hr]
      push_cast
      rw [← pow_mul, mul_comm 2 r, pow_mul]
    exact two_not_sq_mod_p hp hp8 ⟨((g ^ r : (ZMod p)ˣ) : ZMod p), h2.symm⟩
  have hm_odd : ∀ t : ℕ, ¬ (2 ∣ m t) := by
    intro t hd
    have hm_expand : m t = α 0 + 2 * (t * α 1 + 2 * t ^ 2 * α 2 + 4 * t ^ 3 * α 3) := by
      simp only [m, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [h3]
      ring
    omega
  let oddP := (p - 1).primeFactors.filter (· ≠ 2)
  let bad : ℕ → Finset ℕ := fun ℓ => (Finset.range 13).filter (fun t => ℓ ∣ m t)
  have hbad_le : ∀ ℓ ∈ oddP, (bad ℓ).card ≤ 3 := by
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_filter.mp hℓ
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ_mem.1
    have hℓdvd : ℓ ∣ (p - 1) := Nat.dvd_of_mem_primeFactors hℓ_mem.1
    have hℓ12 : 12 < ℓ := hodd_gt12 ℓ hℓp hℓ_mem.2 hℓdvd
    let αZ : Fin 4 → ZMod ℓ := fun k => (α k : ZMod ℓ)
    have hαZ_ne : αZ ≠ 0 := by
      intro hzero
      have hdvd_all : ∀ k : Fin 4, ℓ ∣ α k := by
        intro k
        have hk : (α k : ZMod ℓ) = 0 := congrFun hzero k
        exact (ZMod.natCast_eq_zero_iff (α k) ℓ).mp hk
      let H : Subgroup (ZMod p)ˣ :=
        { carrier := {x | x ^ ((p - 1) / ℓ) = 1}
          mul_mem' := fun {a b} ha hb => by
            change (a * b) ^ ((p - 1) / ℓ) = 1
            change a ^ ((p - 1) / ℓ) = 1 at ha
            change b ^ ((p - 1) / ℓ) = 1 at hb
            rw [mul_pow, ha, hb, mul_one]
          one_mem' := by simp
          inv_mem' := fun {a} ha => by
            change a⁻¹ ^ ((p - 1) / ℓ) = 1
            change a ^ ((p - 1) / ℓ) = 1 at ha
            rw [inv_pow, ha, inv_one] }
      have hrange : Set.range (baseUnits hp hp17) ⊆ (H : Set (ZMod p)ˣ) := by
        rintro _ ⟨k, rfl⟩
        change (baseUnits hp hp17 k) ^ ((p - 1) / ℓ) = 1
        rw [← hα k, ← pow_mul]
        obtain ⟨c, hc⟩ := hdvd_all k
        have hmul : α k * ((p - 1) / ℓ) = (p - 1) * c := by
          calc α k * ((p - 1) / ℓ)
              = c * (ℓ * ((p - 1) / ℓ)) := by rw [hc]; ring
            _ = c * (p - 1) := by rw [Nat.mul_div_cancel' hℓdvd]
            _ = (p - 1) * c := mul_comm _ _
        rw [hmul, pow_mul, ← hg_ord, pow_orderOf_eq_one, one_pow]
      have htop : (⊤ : Subgroup (ZMod p)ˣ) ≤ H := by
        rw [← hG]
        exact (Subgroup.closure_le H).mpr hrange
      have hgH : g ^ ((p - 1) / ℓ) = 1 := htop (Subgroup.mem_top g)
      have hle_ord : orderOf g ≤ (p - 1) / ℓ :=
        orderOf_le_of_pow_eq_one (Nat.div_pos (Nat.le_of_dvd hp1_pos hℓdvd) hℓp.pos) hgH
      rw [hg_ord] at hle_ord
      have hlt : (p - 1) / ℓ < p - 1 := Nat.div_lt_self hp1_pos hℓp.one_lt
      omega
    have hsub : bad ℓ ⊆ (Finset.range 13).filter (fun t =>
        ∑ k : Fin 4, ((2 * t : ℕ) : ZMod ℓ) ^ (k : ℕ) * αZ k = 0) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htr, htd⟩
      refine Finset.mem_filter.mpr ⟨htr, ?_⟩
      have h0 : (m t : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (m t) ℓ).mpr htd
      simpa [m, αZ, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h0
    exact (Finset.card_le_card hsub).trans (vandermonde_four_card_le hℓp hℓ12 αZ hαZ_ne)
  have hunion_le : (oddP.biUnion bad).card ≤ 12 := by
    calc (oddP.biUnion bad).card
        ≤ ∑ ℓ ∈ oddP, (bad ℓ).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ ∈ oddP, 3 := Finset.sum_le_sum hbad_le
      _ = oddP.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 hodd_card
      _ = 12 := by norm_num
  have hdiff_pos : 0 < ((Finset.range 13) \ (oddP.biUnion bad)).card := by
    have hsub : oddP.biUnion bad ⊆ Finset.range 13 := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨ℓ, _, htb⟩
      exact (Finset.mem_filter.mp htb).1
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hdiff_pos
  rcases Finset.mem_sdiff.mp ht with ⟨ht13, htnbad⟩
  refine ⟨t, ht13, ?_⟩
  have hcop : Nat.Coprime (p - 1) (m t) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨ℓ, hℓp, hℓg⟩ := Nat.exists_prime_and_dvd hne
    have hℓ1 : ℓ ∣ (p - 1) := dvd_trans hℓg (Nat.gcd_dvd_left _ _)
    have hℓ2 : ℓ ∣ m t := dvd_trans hℓg (Nat.gcd_dvd_right _ _)
    by_cases h2 : ℓ = 2
    · subst h2; exact hm_odd t hℓ2
    · apply htnbad
      refine Finset.mem_biUnion.mpr ⟨ℓ, ?_, Finset.mem_filter.mpr ⟨ht13, hℓ2⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓ1, hp1_pos.ne'⟩, h2⟩
  rw [haVal_cast t, orderOf_units, orderOf_pow, hg_ord, hcop.gcd_eq_one, Nat.div_one]

private def posProd (d : Fin 4 → ℤ) : ℕ :=
  ∏ i : Fin 4, if 0 < d i then (basePrime i) ^ (d i).toNat else 1

private def negProd (d : Fin 4 → ℤ) : ℕ :=
  ∏ i : Fin 4, if d i < 0 then (basePrime i) ^ (-d i).toNat else 1

private def diffNat (d : Fin 4 → ℤ) : ℕ :=
  Int.natAbs ((posProd d : ℤ) - (negProd d : ℤ))

private lemma diffNat_pos {d : Fin 4 → ℤ} (hd : d ≠ 0) : 0 < diffNat d := by
  have hne : posProd d ≠ negProd d := by
    have hex : ∃ i : Fin 4, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    obtain ⟨i0, hi0⟩ := hex
    intro heq
    have hcop_other : ∀ j : Fin 4, j ≠ i0 → ∀ e : ℕ, ¬ (basePrime i0 ∣ basePrime j ^ e) := by
      intro j hji e hdvd
      have hd1 : basePrime i0 ∣ basePrime j := (basePrime_prime i0).dvd_of_dvd_pow hdvd
      have heqp : basePrime i0 = basePrime j :=
        ((Nat.prime_dvd_prime_iff_eq (basePrime_prime i0) (basePrime_prime j)).mp hd1)
      exact hji (basePrime_inj heqp).symm
    have hnot_dvd_prod : ∀ (f : Fin 4 → ℕ), (∀ j : Fin 4, ¬ (basePrime i0 ∣ f j)) →
        ¬ (basePrime i0 ∣ ∏ j : Fin 4, f j) := by
      intro f hf hdvd
      rw [Fin.prod_univ_four] at hdvd
      rcases (basePrime_prime i0).dvd_mul.mp hdvd with h012 | h3
      · rcases (basePrime_prime i0).dvd_mul.mp h012 with h01 | h2
        · rcases (basePrime_prime i0).dvd_mul.mp h01 with h0 | h1
          · exact hf 0 h0
          · exact hf 1 h1
        · exact hf 2 h2
      · exact hf 3 h3
    rcases lt_or_gt_of_ne hi0 with hlt | hgt
    · have hdvd_neg : basePrime i0 ∣ negProd d := by
        unfold negProd
        have hfac : basePrime i0 ∣ (if d i0 < 0 then basePrime i0 ^ (-d i0).toNat else 1) := by
          simp only [hlt, ↓reduceIte]
          exact dvd_pow_self (basePrime i0) (by omega : (-d i0).toNat ≠ 0)
        exact dvd_trans hfac (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0))
      rw [← heq] at hdvd_neg
      have hndvd_pos : ¬ (basePrime i0 ∣ posProd d) := by
        apply hnot_dvd_prod
        intro j hj
        by_cases hji : j = i0
        · subst hji
          have hnot : ¬ 0 < d j := by omega
          simp only [hnot, ↓reduceIte] at hj
          exact (basePrime_prime j).not_dvd_one hj
        · split_ifs at hj with hpos
          · exact hcop_other j hji _ hj
          · exact (basePrime_prime i0).not_dvd_one hj
      exact hndvd_pos hdvd_neg
    · have hdvd_pos : basePrime i0 ∣ posProd d := by
        unfold posProd
        have hfac : basePrime i0 ∣ (if 0 < d i0 then basePrime i0 ^ (d i0).toNat else 1) := by
          simp only [hgt, ↓reduceIte]
          exact dvd_pow_self (basePrime i0) (by omega : (d i0).toNat ≠ 0)
        exact dvd_trans hfac (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0))
      rw [heq] at hdvd_pos
      have hndvd_neg : ¬ (basePrime i0 ∣ negProd d) := by
        apply hnot_dvd_prod
        intro j hj
        by_cases hji : j = i0
        · subst hji
          have hnot : ¬ d j < 0 := by omega
          simp only [hnot, ↓reduceIte] at hj
          exact (basePrime_prime j).not_dvd_one hj
        · split_ifs at hj with hneg
          · exact hcop_other j hji _ hj
          · exact (basePrime_prime i0).not_dvd_one hj
      exact hndvd_neg hdvd_pos
  unfold diffNat
  have hz : (posProd d : ℤ) - (negProd d : ℤ) ≠ 0 := by omega
  exact Int.natAbs_pos.mpr hz

private lemma diffNat_primeFactors_card_le {K : ℕ} {d : Fin 4 → ℤ}
    (hd : d ≠ 0) (hbd : ∀ i : Fin 4, -(K : ℤ) < d i ∧ d i < (K : ℤ)) :
    (diffNat d).primeFactors.card ≤ 12 * K := by
  have hpos_le : posProd d ≤ 2210 ^ K := by
    calc posProd d
        ≤ ∏ i : Fin 4, (basePrime i) ^ K := by
          apply Finset.prod_le_prod
          intro i _
          split_ifs with hpos
          · exact Nat.pow_le_pow_right (basePrime_prime i).pos (by have := (hbd i).2; omega)
          · exact Nat.one_le_pow _ _ (basePrime_prime i).pos
      _ = (∏ i : Fin 4, basePrime i) ^ K := by rw [Finset.prod_pow]
      _ = 2210 ^ K := by rw [prod_basePrime]
  have hneg_le : negProd d ≤ 2210 ^ K := by
    calc negProd d
        ≤ ∏ i : Fin 4, (basePrime i) ^ K := by
          apply Finset.prod_le_prod
          intro i _
          split_ifs with hneg
          · exact Nat.pow_le_pow_right (basePrime_prime i).pos (by have := (hbd i).1; omega)
          · exact Nat.one_le_pow _ _ (basePrime_prime i).pos
      _ = (∏ i : Fin 4, basePrime i) ^ K := by rw [Finset.prod_pow]
      _ = 2210 ^ K := by rw [prod_basePrime]
  have hdiff_le : diffNat d ≤ 2210 ^ K := by
    unfold diffNat
    omega
  have h2pow : 2 ^ (diffNat d).primeFactors.card ≤ 2 ^ (12 * K) := by
    calc 2 ^ (diffNat d).primeFactors.card
        = ∏ _r ∈ (diffNat d).primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ (diffNat d).primeFactors, r := by
          apply Finset.prod_le_prod
          intro r hr
          exact (Nat.prime_of_mem_primeFactors hr).two_le
      _ ≤ diffNat d := Nat.le_of_dvd (diffNat_pos hd) (Nat.prod_primeFactors_dvd (diffNat d))
      _ ≤ 2210 ^ K := hdiff_le
      _ ≤ (2 ^ 12) ^ K := Nat.pow_le_pow_left (by norm_num) K
      _ = 2 ^ (12 * K) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow

private lemma small_subgroup_primes_card_le (K : ℕ) (hK : 1 ≤ K) (P : Finset ℕ)
    (hP : ∀ p ∈ P, ∃ (hp : p.Prime) (hp17 : 17 < p),
      Nat.card (Subgroup.closure (Set.range (baseUnits hp hp17))) < K ^ 4) :
    P.card ≤ 192 * K ^ 5 := by
  classical
  let Dbox : Finset ℤ := Finset.Ioo (-(K : ℤ)) (K : ℤ)
  let Tbox : Finset (Fin 4 → ℤ) :=
    (Fintype.piFinset (fun _ : Fin 4 => Dbox)).filter (· ≠ 0)
  have hDbox_card : Dbox.card ≤ 2 * K := by
    have : Dbox.card = (2 * K - 1 : ℕ) := by
      simp only [Dbox, Int.card_Ioo]
      omega
    omega
  have hTbox_card : Tbox.card ≤ 16 * K ^ 4 := by
    calc Tbox.card
        ≤ (Fintype.piFinset (fun _ : Fin 4 => Dbox)).card := Finset.card_filter_le _ _
      _ = Dbox.card ^ 4 := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2 * K) ^ 4 := Nat.pow_le_pow_left hDbox_card 4
      _ = 16 * K ^ 4 := by ring
  have hP_sub : P ⊆ Tbox.biUnion (fun d => (diffNat d).primeFactors) := by
    intro p hpP
    obtain ⟨hp, hp17, hcardG⟩ := hP p hpP
    have : Fact p.Prime := ⟨hp⟩
    let G := Subgroup.closure (Set.range (baseUnits hp hp17))
    let Ebox : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.range K)
    have hEcard : Ebox.card = K ^ 4 := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    let φ : (Fin 4 → ℕ) → G := fun e =>
      ⟨∏ i : Fin 4, (baseUnits hp hp17 i) ^ (e i),
        Subgroup.prod_mem G fun i _ =>
          Subgroup.pow_mem G (Subgroup.subset_closure ⟨i, rfl⟩) (e i)⟩
    have hGcard_fin : (Finset.univ : Finset G).card < Ebox.card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hEcard]
      exact hcardG
    obtain ⟨e1, he1, e2, he2, hne, hφeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hGcard_fin (fun x _ => Finset.mem_univ (φ x))
    let d : Fin 4 → ℤ := fun i => (e1 i : ℤ) - (e2 i : ℤ)
    have hd_ne : d ≠ 0 := by
      intro h0
      apply hne
      ext i
      have hi : (e1 i : ℤ) - (e2 i : ℤ) = 0 := congrFun h0 i
      omega
    have hd_mem : d ∈ Tbox := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hd_ne⟩
      have h1 : e1 i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp he1 i)
      have h2 : e2 i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp he2 i)
      dsimp only [d]
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hprod_eq_u : (∏ i : Fin 4, (baseUnits hp hp17 i) ^ (e1 i)) =
        ∏ i : Fin 4, (baseUnits hp hp17 i) ^ (e2 i) := congrArg Subtype.val hφeq
    have hzpow_one : (∏ i : Fin 4, (baseUnits hp hp17 i) ^ (d i)) = 1 := by
      have h1 : (∏ i : Fin 4, (baseUnits hp hp17 i) ^ (d i)) =
          (∏ i : Fin 4, (baseUnits hp hp17 i) ^ (e1 i : ℤ)) *
          (∏ i : Fin 4, (baseUnits hp hp17 i) ^ (e2 i : ℤ))⁻¹ := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_neg, ← zpow_add]
        rfl
      rw [h1]
      simp only [zpow_natCast, hprod_eq_u, mul_inv_cancel]
    have hpos_neg_u :
        (∏ i : Fin 4, if 0 < d i then (baseUnits hp hp17 i) ^ (d i).toNat else 1) =
        (∏ i : Fin 4, if d i < 0 then (baseUnits hp hp17 i) ^ (-d i).toNat else 1) := by
      apply mul_inv_eq_one.mp
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      trans (∏ i : Fin 4, (baseUnits hp hp17 i) ^ (d i))
      · refine Finset.prod_congr rfl fun i _ => ?_
        rcases lt_trichotomy (d i) 0 with hlt | hzero | hgt
        · have hnot : ¬ 0 < d i := by omega
          simp only [hnot, hlt, ↓reduceIte, ← zpow_natCast, ← zpow_neg]
          rw [one_mul, Int.toNat_of_nonneg (by omega), neg_neg]
        · rw [hzero]; simp
        · have hnot : ¬ d i < 0 := by omega
          simp only [hgt, hnot, ↓reduceIte, ← zpow_natCast]
          rw [inv_one, mul_one, Int.toNat_of_nonneg (by omega)]
      · exact hzpow_one
    have hpos_neg_zmod : ((posProd d : ℕ) : ZMod p) = ((negProd d : ℕ) : ZMod p) := by
      have hval := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hpos_neg_u
      have hcast_pos : ((∏ i : Fin 4, if 0 < d i then (baseUnits hp hp17 i) ^ (d i).toNat else 1 : (ZMod p)ˣ) : ZMod p) =
          ((posProd d : ℕ) : ZMod p) := by
        unfold posProd
        push_cast
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> rfl
      have hcast_neg : ((∏ i : Fin 4, if d i < 0 then (baseUnits hp hp17 i) ^ (-d i).toNat else 1 : (ZMod p)ˣ) : ZMod p) =
          ((negProd d : ℕ) : ZMod p) := by
        unfold negProd
        push_cast
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> rfl
      rw [← hcast_pos, ← hcast_neg, hval]
    have hdvd_diff : p ∣ diffNat d := by
      have hz0 : (((posProd d : ℤ) - (negProd d : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hpos_neg_zmod
      have hdvdZ : (p : ℤ) ∣ ((posProd d : ℤ) - (negProd d : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvdZ)
    exact Finset.mem_biUnion.mpr ⟨d, hd_mem,
      Nat.mem_primeFactors.mpr ⟨hp, hdvd_diff, (diffNat_pos hd_ne).ne'⟩⟩
  calc P.card
      ≤ (Tbox.biUnion (fun d => (diffNat d).primeFactors)).card := Finset.card_le_card hP_sub
    _ ≤ ∑ d ∈ Tbox, (diffNat d).primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Tbox, (12 * K) := by
        apply Finset.sum_le_sum
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdpi, hdne⟩
        exact diffNat_primeFactors_card_le hdne (fun i => Finset.mem_Ioo.mp (Fintype.mem_piFinset.mp hdpi i))
    _ = Tbox.card * (12 * K) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (16 * K ^ 4) * (12 * K) := Nat.mul_le_mul_right _ hTbox_card
    _ = 192 * K ^ 5 := by ring

private lemma full_subgroup_of_rough_large_card {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3) (hp17 : 17 < p)
    (hrough : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (p - 1) →
      (p - 1) / ℓ < Nat.card (Subgroup.closure (Set.range (baseUnits hp hp17)))) :
    Subgroup.closure (Set.range (baseUnits hp hp17)) = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  let G := Subgroup.closure (Set.range (baseUnits hp hp17))
  have hcard_all : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdvd : Nat.card G ∣ (p - 1) := by
    rw [← hcard_all]
    exact Subgroup.card_subgroup_dvd_card G
  have hposG : 0 < Nat.card G := Nat.card_pos
  have hle : Nat.card G ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have heq_card : Nat.card G = p - 1 := by
    by_contra hne
    have hlt : Nat.card G < p - 1 := lt_of_le_of_ne hle hne
    obtain ⟨m, hm⟩ := hdvd
    have hm_gt1 : 1 < m := by nlinarith
    obtain ⟨ℓ, hℓp, hℓm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hℓ_dvd : ℓ ∣ (p - 1) := by
      rw [hm]
      exact dvd_mul_of_dvd_right hℓm _
    have hG_le_div : Nat.card G ≤ (p - 1) / ℓ := by
      obtain ⟨r, hr⟩ := hℓm
      have h1 : p - 1 = ℓ * (Nat.card G * r) := by rw [hm, hr]; ring
      have hdiv : (p - 1) / ℓ = Nat.card G * r := by
        rw [h1, Nat.mul_div_cancel_left _ hℓp.pos]
      have hr_pos : 1 ≤ r := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp at hr; omega
        · omega
      nlinarith
    by_cases h2 : ℓ = 2
    · subst h2
      have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hg_ord : orderOf g = p - 1 := by
        rw [← hcard_u, ← Nat.card_eq_fintype_card]
        exact orderOf_eq_card_of_forall_mem_zpowers hg
      have h2_mem : baseUnits hp hp17 0 ∈ G := Subgroup.subset_closure ⟨0, rfl⟩
      have h2_pow : (baseUnits hp hp17 0) ^ (Nat.card G) = 1 := by
        classical
        have hsub : (⟨baseUnits hp hp17 0, h2_mem⟩ : G) ^ (Nat.card G) = 1 := by
          rw [Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        exact congrArg Subtype.val hsub
      have hdiv2 : Nat.card G ∣ (p - 1) / 2 := by
        obtain ⟨r, hr⟩ := hℓm
        have h1 : p - 1 = 2 * (Nat.card G * r) := by rw [hm, hr]; ring
        rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
        exact dvd_mul_right _ _
      have h2_half : (baseUnits hp hp17 0) ^ ((p - 1) / 2) = 1 := by
        obtain ⟨c, hc⟩ := hdiv2
        rw [hc, pow_mul, h2_pow, one_pow]
      have hx_z : baseUnits hp hp17 0 ∈ Subgroup.zpowers g := hg _
      rw [Subgroup.mem_zpowers_iff] at hx_z
      obtain ⟨k, hk⟩ := hx_z
      have hord_pos : (0 : ℤ) < (orderOf g : ℤ) := by rw [hg_ord]; omega
      let a : ℕ := (k % (orderOf g : ℤ)).toNat
      have ha_eq : g ^ a = baseUnits hp hp17 0 := by
        have hcast : (a : ℤ) = k % (orderOf g : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k hord_pos.ne')
        rw [← zpow_natCast, hcast]
        calc g ^ (k % (orderOf g : ℤ))
            = g ^ ((orderOf g : ℤ) * (k / (orderOf g : ℤ))) * g ^ (k % (orderOf g : ℤ)) := by
                rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
          _ = g ^ ((orderOf g : ℤ) * (k / (orderOf g : ℤ)) + k % (orderOf g : ℤ)) := by
                rw [← zpow_add]
          _ = g ^ k := by rw [Int.mul_ediv_add_emod]
          _ = baseUnits hp hp17 0 := hk
      have hg_pow : g ^ (a * ((p - 1) / 2)) = 1 := by
        rw [pow_mul, ha_eq, h2_half]
      have hdvd_ord : (p - 1) ∣ a * ((p - 1) / 2) := by
        have h1 := orderOf_dvd_of_pow_eq_one hg_pow
        rwa [hg_ord] at h1
      have h2_dvd_a : 2 ∣ a := by
        obtain ⟨c, hc⟩ := hdvd_ord
        have hp1_even : p - 1 = 2 * ((p - 1) / 2) := by omega
        have hmul : 2 * ((p - 1) / 2) * c = a * ((p - 1) / 2) := by
          rw [← hp1_even]; exact hc.symm
        have hpos_half : 0 < (p - 1) / 2 := by omega
        have ha_eq2c : a = 2 * c := by
          have := Nat.eq_of_mul_eq_mul_right hpos_half (by linarith : (2 * c) * ((p - 1) / 2) = a * ((p - 1) / 2))
          exact this.symm
        exact ⟨c, ha_eq2c⟩
      obtain ⟨r, hr⟩ := h2_dvd_a
      have hsq2 : (2 : ZMod p) = ((g ^ r : (ZMod p)ˣ) : ZMod p) ^ 2 := by
        have h0 : ((baseUnits hp hp17 0 : (ZMod p)ˣ) : ZMod p) = (2 : ZMod p) := rfl
        rw [← h0, ← ha_eq, hr]
        push_cast
        rw [← pow_mul, mul_comm 2 r, pow_mul]
      exact two_not_sq_mod_p hp hp8 ⟨((g ^ r : (ZMod p)ˣ) : ZMod p), hsq2.symm⟩
    · have hlt_G : (p - 1) / ℓ < Nat.card G := hrough ℓ hℓp h2 hℓ_dvd
      omega
  exact Subgroup.eq_top_of_card_eq G (by rw [hcard_all, heq_card])

/-! ### Part 2: Linear sieve helper bounds and fixed pre-sieve modulus -/

private noncomputable def bjsLyapBound : ℝ :=
  ∑' n : ℕ, BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq (1 / 74) n

private lemma tauPrimeBJS_mono_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    ∀ n : ℕ, BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq ε₁ n ≤
      BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq ε₂ n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have ih := tauPrimeBJS_mono_eps hε₁ hε (n + 1)
    have hc : ∀ m, 1 ≤ m → 0 ≤ BuchstabSwitching.constDecaySeq m :=
      fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num
    have hprev := BuchstabSwitching.tauPrimeBJS_nonneg hε₁ hc (n + 1)
    have hk2 : 0 ≤ BuchstabSwitching.kappa2 := by unfold BuchstabSwitching.kappa2; norm_num
    have hg2 : 0 ≤ BuchstabSwitching.gammaBJS 2 := by
      rw [BuchstabSwitching.gammaBJS_two]; exact (Real.exp_pos _).le
    have hcoeff_nn : 0 ≤ BuchstabSwitching.kappa2 + (BuchstabSwitching.gammaBJS 2 + BuchstabSwitching.kappa2) * ε₁ := by
      positivity
    have hc2_nn : 0 ≤ (BuchstabSwitching.constDecaySeq (n + 2)) ^ (n + 1) :=
      pow_nonneg (hc (n + 2) (by omega)) _
    rw [BuchstabSwitching.tauPrimeBJS, BuchstabSwitching.tauPrimeBJS]
    have h1 := mul_le_mul ih (by nlinarith : BuchstabSwitching.kappa2 + (BuchstabSwitching.gammaBJS 2 + BuchstabSwitching.kappa2) * ε₁ ≤
      BuchstabSwitching.kappa2 + (BuchstabSwitching.gammaBJS 2 + BuchstabSwitching.kappa2) * ε₂) hcoeff_nn (hprev.trans ih)
    nlinarith

private lemma bjsLyapBound_nonneg : 0 ≤ bjsLyapBound :=
  tsum_nonneg fun n => BuchstabSwitching.tauPrimeBJS_nonneg (by norm_num)
    (fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num) n

private lemma C2_bjs_le_lyap {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε ≤ bjsLyapBound := by
  have htop := BuchstabSwitching.tauPrimeBJS_summable (by norm_num) le_rfl BuchstabSwitching.validDecaySeq_const
  have hhc : ∀ m, 1 ≤ m → 0 ≤ BuchstabSwitching.constDecaySeq m :=
    fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num
  have hsum := BuchstabSwitching.tauBJS_even_summable hε0 hε BuchstabSwitching.validDecaySeq_const
  have hφ : Function.Injective (fun k : ℕ => 2 * (k + 1)) := fun a b h => by
    dsimp only at h; omega
  have h1 : BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε ≤
      ∑' k : ℕ, BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq (1 / 74) (2 * (k + 1)) :=
    hsum.tsum_le_tsum (fun k => (BuchstabSwitching.tauBJS_le_tauPrimeBJS hε0 hε hhc _).trans
      (tauPrimeBJS_mono_eps hε0.le hε _)) (htop.comp_injective hφ)
  have h2 : ∑' k : ℕ, BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq (1 / 74) (2 * (k + 1)) ≤
      bjsLyapBound := by
    refine le_of_tendsto (htop.comp_injective hφ).hasSum (Eventually.of_forall fun S => ?_)
    change ∑ b ∈ S, BuchstabSwitching.tauPrimeBJS BuchstabSwitching.constDecaySeq (1 / 74) (2 * (b + 1)) ≤ bjsLyapBound
    rw [← Finset.sum_image (fun _ _ _ _ h => hφ h)]
    exact htop.sum_le_tsum (S.image (fun k => 2 * (k + 1)))
      (fun n _ => BuchstabSwitching.tauPrimeBJS_nonneg (by norm_num) hhc n)
  exact h1.trans h2

private lemma exp_two_mul_h_bjs_le_one {s : ℝ} (hs : 0 ≤ s) :
    Real.exp 2 * BuchstabSwitching.h_bjs s ≤ 1 := by
  have hanti : BuchstabSwitching.h_bjs s ≤ Real.exp (-2) := by
    simpa [BuchstabSwitching.h_bjs_of_le_two (by norm_num : (0 : ℝ) ≤ 2)] using
      BuchstabSwitching.h_bjs_antitone hs
  calc Real.exp 2 * BuchstabSwitching.h_bjs s
      ≤ Real.exp 2 * Real.exp (-2) := mul_le_mul_of_nonneg_left hanti (Real.exp_pos 2).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma buchstabf_16_7_ge :
    Real.exp Real.eulerMascheroniConstant * (7 / 36 : ℝ) ≤
      BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (16 / 7 : ℝ) := by
  have huf2 : BjsBridge.u_f 2 = 0 := BjsBridge.u_f_le_two le_rfl
  have hint := BjsBridge.u_f_integral_eq (a := 2) (s := (16 / 7 : ℝ)) le_rfl (by norm_num)
  rw [huf2, sub_zero] at hint
  have hge_const : (2 / 9 : ℝ) ≤ BjsBridge.u_f (16 / 7 : ℝ) := by
    rw [hint]
    have hmono : ∫ _t in (2 : ℝ)..(16 / 7 : ℝ), (7 / 9 : ℝ) ≤
        ∫ t in (2 : ℝ)..(16 / 7 : ℝ), BjsBridge.u_F (t - 1) / (t - 1) := by
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 16 / 7)]
        refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) (fun t ht => by
          show t - 1 ≠ 0; linarith [ht.1])
        exact BjsBridge.u_F_continuousOn.comp (continuousOn_id.sub continuousOn_const)
          (fun t ht => by show (0 : ℝ) < t - 1; linarith [ht.1])
      · intro t ht
        have ht1_pos : 0 < t - 1 := by linarith [ht.1]
        have ht1_le3 : t - 1 ≤ 3 := by linarith [ht.2]
        rw [BjsBridge.u_F_on_zero_three ht1_pos ht1_le3]
        rw [div_le_div_iff₀ (by norm_num) ht1_pos]
        linarith [ht.2]
    have hconst : ∫ _t in (2 : ℝ)..(16 / 7 : ℝ), (7 / 9 : ℝ) = (2 / 9 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  rw [BjsBridge.buchstabf_cBuchstab_eq, BjsBridge.buchstabf_two_eq (by norm_num : (16 / 7 : ℝ) ≠ 0)]
  have hmul : (7 / 36 : ℝ) ≤ 2 * BjsBridge.u_f (16 / 7 : ℝ) / (16 / 7 : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le

private lemma exists_mertens_u0 {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, Real.exp 10.1 ≤ u₀ ∧
      ∀ (W₀ : ℕ) (z : ℝ), (∀ p : ℕ, p.Prime → (p : ℝ) < u₀ → p ∣ W₀) →
        BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
          ((Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)) (1 + ε) := by
  set δ : ℝ := Real.log (1 + ε)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  set C' : ℝ := ChenMertens.mertensC + 1
  have hC' : 0 < C' := by linarith [ChenMertens.mertensC_pos]
  set u₀ : ℝ := max (Real.exp 10.1) (max (4.0004 / δ) (Real.exp (4 * C' / δ)))
  have hu_exp : Real.exp 10.1 ≤ u₀ := le_max_left _ _
  have hu_div : 4.0004 / δ ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hu_log_exp : Real.exp (4 * C' / δ) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hu_pos : 0 < u₀ := lt_of_lt_of_le (Real.exp_pos 10.1) hu_exp
  have hu_gt2 : 2 < u₀ := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hlog_u₀_ge : 4 * C' / δ ≤ Real.log u₀ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hu_log_exp)
  have hlog_u₀_pos : 0 < Real.log u₀ := Real.log_pos (by linarith)
  set E_bd : ℝ := C' / Real.log u₀
  have h2u_le : 2.0002 / u₀ ≤ δ / 2 := by
    rw [div_le_iff₀ hu_pos]
    have h1 : (4.0004 / δ) * (δ / 2) = 2.0002 := by field_simp [hδ.ne']; ring
    nlinarith
  have hE_le : E_bd ≤ δ / 4 := by
    dsimp only [E_bd]; rw [div_le_iff₀ hlog_u₀_pos]
    have h1 : (4 * C' / δ) * (δ / 4) = C' := by field_simp [hδ.ne']
    nlinarith
  have hK_le : Real.exp (2.0002 / u₀ + E_bd + E_bd) ≤ 1 + ε :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
  have hK_ge1 : 1 ≤ Real.exp (2.0002 / u₀ + E_bd + E_bd) := Real.one_le_exp (by positivity)
  refine ⟨u₀, hu_exp, fun W₀ z hW_u0 => ?_⟩
  set P' := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)
  have hP'_prop : ∀ p ∈ P', p.Prime ∧ u₀ ≤ (p : ℝ) ∧ ¬ p ∣ W₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨_, hpp, hndvd⟩
    refine ⟨hpp, ?_, hndvd⟩
    by_contra hlt; push Not at hlt
    exact hndvd (hW_u0 p hpp hlt)
  have hE_mono : ∀ x : ℝ, u₀ ≤ x → C' / Real.log x ≤ E_bd := fun x hx =>
    div_le_div_of_nonneg_left hC'.le hlog_u₀_pos (Real.log_le_log hu_pos hx)
  have hfrom_raw := BuchstabSwitching.allLevelsMertensCondFrom_of_large_u
    ChenMertens.chen_mertensSumBounds hu_exp hE_mono hE_mono hK_ge1 (N := W₀) P' hP'_prop
  have hg_raw_le : ∀ p ∈ P', (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := fun p hp => by
    have hp2 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hp).2.1
    rw [div_le_one (by linarith)]; linarith
  have hfrom_eps := hfrom_raw.mono_K hg_raw_le hK_le
  have hfrom_chenG : BuchstabSwitching.AllLevelsMertensCondFrom ChenCore.chenG P' u₀ (1 + ε) := by
    intro w z₁ hw huw hwz
    have hVeq : ∀ x : ℝ,
        BuchstabSwitching.sieveV ChenCore.chenG (P'.filter (fun p : ℕ => (p : ℝ) < x)) =
        BuchstabSwitching.sieveV (fun p : ℕ => 1 / ((p : ℝ) - 1))
          (P'.filter (fun p : ℕ => (p : ℝ) < x)) := fun x =>
      Finset.prod_congr rfl fun p hp => by
        have hp2 : 2 < p := by
          have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p (Finset.filter_subset _ P' hp)).2.1
          exact_mod_cast this
        simp [ChenCore.chenG, hp2]
    rw [hVeq w, hVeq z₁]
    exact hfrom_eps hw huw hwz
  refine BjsBridge.allLevelsMertensCond_of_from_and_ge ?_ (fun p hp => (hP'_prop p hp).2.1) (by linarith) hfrom_chenG
  intro p hp
  have hp2 : 2 < p := by
    have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hp).2.1
    exact_mod_cast this
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  simp only [ChenCore.chenG, hp2, ↓reduceIte]
  rw [div_le_one (by linarith)]; linarith

private lemma eulerProd_ge_of_mertens {u₀ z ε : ℝ} {W₀ : ℕ}
    (hu1 : 1 < u₀) (huz : u₀ ≤ z) (hε : 0 < ε)
    (hW_u0 : ∀ p : ℕ, p.Prime → (p : ℝ) < u₀ → p ∣ W₀)
    (hCond : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
      ((Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)) (1 + ε)) :
    Real.log u₀ / ((1 + ε) * Real.log z) ≤
      BuchstabSwitching.eulerProd ChenCore.chenG
        ((Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)) := by
  set P' := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)
  have h1 := hCond hu1 huz
  have hemp : P'.filter (fun p : ℕ => (p : ℝ) < u₀) = ∅ := by
    ext p
    simp only [P', Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hmem hlt
    exact hmem.2.2 (hW_u0 p hmem.2.1 hlt)
  have hfull : P'.filter (fun p : ℕ => (p : ℝ) < z) = P' := by
    ext p
    simp only [P', Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, Nat.lt_ceil.mp h.1⟩
  rw [hemp, hfull, BuchstabSwitching.sieveV, Finset.prod_empty] at h1
  have hVeq : BuchstabSwitching.sieveV ChenCore.chenG P' =
      BuchstabSwitching.eulerProd ChenCore.chenG P' := rfl
  rw [hVeq] at h1
  have hlogu : 0 < Real.log u₀ := Real.log_pos hu1
  have hlogz : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le hu1 huz)
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left h1 hlogu.le
  have hsimp : Real.log u₀ * ((1 + ε) * (Real.log z / Real.log u₀) *
      BuchstabSwitching.eulerProd ChenCore.chenG P') =
      BuchstabSwitching.eulerProd ChenCore.chenG P' * ((1 + ε) * Real.log z) := by
    field_simp [hlogu.ne']
  linarith

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    (∏ q ∈ T, q).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
      have hq := hT q (Finset.mem_insert_self q s)
      have hs : ∀ r ∈ s, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
      have hs_ne : ∏ r ∈ s, r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr => (hs r hr).ne_zero
      rw [Finset.prod_insert hqs, Nat.primeFactors_mul hq.ne_zero hs_ne, hq.primeFactors, ih hs]
      ext x; simp [Finset.mem_insert]

private lemma exists_fixed_modulus_residue (u₀ : ℝ) :
    ∃ W₀ a₀ : ℕ, 0 < W₀ ∧ 8 ∣ W₀ ∧ Nat.Coprime a₀ W₀ ∧ a₀ % 8 = 3 ∧
      (∀ p : ℕ, p.Prime → (p : ℝ) < u₀ → p ∣ W₀) ∧
      (∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) < u₀ → a₀ % p = 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ W₀ → p = 2 ∨ (p : ℝ) < u₀) := by
  let Qodd : Finset ℕ := (Finset.range (Nat.ceil u₀)).filter (fun q => q.Prime ∧ 2 < q)
  let Wodd : ℕ := ∏ q ∈ Qodd, q
  have hWodd_pos : 0 < Wodd :=
    Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos
  have hcop8 : Nat.Coprime 8 Wodd := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hq2 : 2 < q := (Finset.mem_filter.mp hq).2.2
    have hcop2 : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd
      omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using hcop2.pow_left 3
  let crt := Nat.chineseRemainder hcop8 3 2
  let a₀ : ℕ := crt.val
  let W₀ : ℕ := 8 * Wodd
  have ha8 : a₀ % 8 = 3 := by
    have h := crt.property.1
    change a₀ % 8 = 3 % 8 at h
    simpa using h
  have haW : a₀ % Wodd = 2 % Wodd := crt.property.2
  have hq_mod : ∀ q ∈ Qodd, a₀ % q = 2 := by
    intro q hq
    have hq2 : 2 < q := (Finset.mem_filter.mp hq).2.2
    have hqdvd : q ∣ Wodd := Finset.dvd_prod_of_mem _ hq
    have hmod_eq : a₀ % q = 2 % q := by
      rw [← Nat.mod_mod_of_dvd a₀ hqdvd, haW, Nat.mod_mod_of_dvd 2 hqdvd]
    rw [hmod_eq, Nat.mod_eq_of_lt hq2]
  have hcop_a0 : Nat.Coprime a₀ W₀ := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, ha8]
      decide
    · refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      have hq2 : 2 < q := (Finset.mem_filter.mp hq).2.2
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hq_mod q hq]
      have hcop2 : Nat.Coprime q 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd
        omega)).symm
      exact hcop2.symm.gcd_eq_one
  refine ⟨W₀, a₀, by positivity, dvd_mul_right 8 Wodd, hcop_a0, ha8, ?_, ?_, ?_⟩
  · intro p hp hpu
    by_cases hp2 : p = 2
    · subst hp2
      exact dvd_trans (by decide : 2 ∣ 8) (dvd_mul_right 8 Wodd)
    · have hp_gt2 : 2 < p := by have := hp.two_le; omega
      have hp_mem : p ∈ Qodd :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hp, hp_gt2⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp_mem) 8
  · intro p hp hp2 hpu
    have hp_mem : p ∈ Qodd :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hp, hp2⟩
    exact hq_mod p hp_mem
  · intro p hp hpW
    rcases hp.dvd_mul.mp hpW with h8 | hWo
    · left
      have : p ∣ 2 ^ 3 := h8
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    · right
      have hmem : p ∈ Wodd.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hWo, hWodd_pos.ne'⟩
      have hpf : Wodd.primeFactors = Qodd :=
        primeFactors_prod_primes fun q hq => (Finset.mem_filter.mp hq).2.1
      rw [hpf] at hmem
      exact Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

/-! ### Part 3: Prime-power tail, GRH progression error, and remainder bound -/

private lemma sum_vonMangoldt_nonprime_le {N : ℕ} (hN : 3 ≤ N) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ Nat.Prime k),
      ArithmeticFunction.vonMangoldt k ≤
      6 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (3 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hN3)
    simpa [Real.log_exp] using this
  let S := (Finset.range (N + 1)).filter (fun k => ¬ Nat.Prime k ∧ IsPrimePow k)
  have hsum_eq :
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [S, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    · intro k hk hnot
      simp only [S, Finset.mem_filter] at hk hnot
      have hnotpp : ¬ IsPrimePow k := fun hpp => hnot ⟨hk.1, hk.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsum_eq]
  have hle_card :
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ (S.card : ℝ) * Real.log (N : ℝ) := by
    calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
        ≤ ∑ _k ∈ S, Real.log (N : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkN : k ≤ N := by
            simp only [S, Finset.mem_filter, Finset.mem_range] at hk; omega
          have hkpos : 0 < k := by
            simp only [S, Finset.mem_filter] at hk
            exact hk.2.2.pos
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hkN))
      _ = (S.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  let B : Finset (ℕ × ℕ) :=
    (Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 1))
  have hS_sub : S ⊆ B.image (fun pe => pe.1 ^ pe.2) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk_lt, hnotp, hpp⟩ := hk
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he_pos, rfl⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      simp at hnotp
      exact hnotp hp
    have hp2 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
    have hp_sq : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
    have h2e : 2 ^ e ≤ N := le_trans (Nat.pow_le_pow_left hp.two_le e) (by omega)
    have he_log : e ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2e
    exact Finset.mem_image.mpr ⟨(p, e),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨he2, by omega⟩⟩, rfl⟩
  have hScard_nat : S.card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N) := by
    calc S.card ≤ (B.image (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hS_sub
      _ ≤ B.card := Finset.card_image_le
      _ = (Nat.sqrt N + 1) * (Nat.log 2 N) := by
          simp only [B, Finset.card_product, Finset.card_range, Nat.card_Icc]
          congr 1
  have hsqrt_le : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)
    have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    push_cast; linarith
  have hlog2_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2_gt : (1 / 3 : ℝ) ≤ Real.log 2 := by
      have h2 : Real.exp (1 / 3 : ℝ) ≤ (2 : ℝ) := by
        have hcube : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt8 : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (2 : ℝ) ^ 3 := by
          rw [hcube]; linarith [Real.exp_one_lt_d9]
        nlinarith [sq_nonneg (Real.exp (1 / 3 : ℝ) - 2), Real.exp_pos (1 / 3 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h2
      simpa [Real.log_exp] using this
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hScard_real : (S.card : ℝ) ≤ 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hcast : (S.card : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := by
      exact_mod_cast hScard_nat
    calc (S.card : ℝ)
        ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := hcast
      _ ≤ (2 * Real.sqrt (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (by positivity) (by positivity)
      _ = 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  exact le_trans hle_card (by
    calc (S.card : ℝ) * Real.log (N : ℝ)
        ≤ (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hScard_real (by linarith)
      _ = 6 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring)

private def shiftedIndexSetGM (W₀ a₀ X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun m => X < 2 * m + 1 ∧ 2 * m + 1 ≤ 2 * X ∧ (2 * m + 1) % W₀ = a₀ % W₀)

private noncomputable def aWeightGM (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt (2 * m + 1)

private lemma sieveDivMass_grh_err {C : ℝ} (hC : 0 < C)
    (hGRH : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {W₀ a₀ X d : ℕ} (hW₀ : 0 < W₀) (h8W : 8 ∣ W₀) (hcop_a : Nat.Coprime a₀ W₀) (ha8 : a₀ % 8 = 3)
    (hX : 2 ≤ X) (hd : 0 < d) (hcop_Wd : Nat.Coprime W₀ d) :
    |BuchstabSwitching.sieveDivMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM d -
        (X : ℝ) / ((W₀ * d).totient : ℝ)| ≤
      2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by
  let crt := Nat.chineseRemainder hcop_Wd a₀ 1
  let b : ℕ := crt.val
  have hbW : b % W₀ = a₀ % W₀ := crt.property.1
  have hbd : b % d = 1 % d := crt.property.2
  have hcop_b : Nat.Coprime b (W₀ * d) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hbW, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_a.gcd_eq_one
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hbd, ← Nat.gcd_rec, Nat.gcd_comm]
      exact (Nat.coprime_one_left d).gcd_eq_one
  have hd_odd : Nat.Coprime 2 d := by
    have h2W : 2 ∣ W₀ := dvd_trans (by decide : 2 ∣ 8) h8W
    exact Nat.Coprime.coprime_dvd_left h2W hcop_Wd
  have hsum_eq :
      BuchstabSwitching.sieveDivMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM d =
        (∑ k ∈ (Finset.range (2 * X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k) := by
    unfold BuchstabSwitching.sieveDivMass aWeightGM
    let S2 := (Finset.range (2 * X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d))
    let S1 := (Finset.range (X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d))
    have hsub : S1 ⊆ S2 := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hr, hm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega), hm⟩
    have hdiff : (∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ S2 \ S1, ArithmeticFunction.vonMangoldt k := by
      have hs := Finset.sum_sdiff hsub (f := ArithmeticFunction.vonMangoldt)
      linarith
    rw [hdiff]
    refine Finset.sum_bij (fun m _ => 2 * m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
      rcases Finset.mem_filter.mp hmI with ⟨_, hgt, hle, hmodW⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have hcongW : (2 * m + 1) ≡ b [MOD W₀] := by
          change (2 * m + 1) % W₀ = b % W₀; rw [hmodW, hbW]
        have hcongd : (2 * m + 1) ≡ b [MOD d] := by
          change (2 * m + 1) % d = b % d
          obtain ⟨q, hq⟩ := hdm
          rw [hbd, hq, show 2 * (d * q) + 1 = d * (2 * q) + 1 by ring, Nat.mul_add_mod]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_Wd).mp ⟨hcongW, hcongd⟩
      · intro hS1
        have hr := Finset.mem_range.mp (Finset.mem_filter.mp hS1).1
        omega
    · intro m₁ _ m₂ _ heq; omega
    · intro k hk
      rcases Finset.mem_sdiff.mp hk with ⟨hk2, hk1⟩
      rcases Finset.mem_filter.mp hk2 with ⟨hr2, hmod⟩
      have hle2X : k ≤ 2 * X := by rw [Finset.mem_range] at hr2; omega
      have hgtX : X < k := by
        by_contra hle
        exact hk1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod⟩)
      have hboth : k ≡ b [MOD W₀] ∧ k ≡ b [MOD d] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop_Wd).mpr hmod
      have hkW : k % W₀ = a₀ % W₀ := hboth.1.trans hbW
      have hkd : k % d = 1 % d := hboth.2.trans hbd
      have hk8 : k % 8 = 3 := by
        rw [← Nat.mod_mod_of_dvd k h8W, hkW, Nat.mod_mod_of_dvd a₀ h8W, ha8]
      have hk_odd : k % 2 = 1 := by omega
      refine ⟨k / 2, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, by omega, by rwa [show 2 * (k / 2) + 1 = k by omega]⟩, ?_⟩
      have h2m_dvd : d ∣ 2 * (k / 2) := by
        have hdiv := Nat.div_add_mod k d
        by_cases hd1 : d = 1
        · subst hd1; exact one_dvd _
        · have h1m : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hkd, h1m] at hdiv
          exact ⟨k / d, by omega⟩
      exact hd_odd.symm.dvd_of_dvd_mul_left h2m_dvd
    · intro m _; rfl
  rw [hsum_eq]
  have hqpos : 0 < W₀ * d := Nat.mul_pos hW₀ hd
  have hE2 := hGRH (W₀ * d) b (2 * X) hqpos hcop_b (by omega)
  have hE1 := hGRH (W₀ * d) b X hqpos hcop_b hX
  have htri :
      |((∑ k ∈ (Finset.range (2 * X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / ((W₀ * d).totient : ℝ)| ≤
      C * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2 +
      C * Real.sqrt (X : ℝ) * (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ))) ^ 2 := by
    have hrew :
        ((∑ k ∈ (Finset.range (2 * X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / ((W₀ * d).totient : ℝ) =
        ((∑ k ∈ (Finset.range (2 * X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k) - ((2 * X : ℕ) : ℝ) / ((W₀ * d).totient : ℝ)) -
        ((∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % (W₀ * d) = b % (W₀ * d)),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / ((W₀ * d).totient : ℝ)) := by
      push_cast; ring
    rw [hrew]
    exact (abs_sub _ _).trans (add_le_add hE2 hE1)
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) X])
  have hlog_pos1 : 0 ≤ Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ ((W₀ * d : ℕ) : ℝ) := by exact_mod_cast hqpos
    have h2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hlog_le : Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ)) ≤
      Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have hnn : 0 ≤ (W₀ : ℝ) * (d : ℝ) * (X : ℝ) := by positivity
    push_cast
    linarith
  have hlog_eq : 2 * ((W₀ * d : ℕ) : ℝ) * ((2 * X : ℕ) : ℝ) = 4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ) := by
    push_cast; ring
  have hterm1 : C * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2 =
      C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by
    rw [hlog_eq]; push_cast; rfl
  have hterm2 : C * Real.sqrt (X : ℝ) * (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤
      C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by
    have hsq_le : (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ))) ^ 2 ≤
        (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_pos1 hlog_le 2
    have h1 := mul_le_mul hsqrt_le hsq_le (sq_nonneg _) (Real.sqrt_nonneg _)
    calc C * Real.sqrt (X : ℝ) * (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ))) ^ 2
        = C * (Real.sqrt (X : ℝ) * (Real.log (2 * ((W₀ * d : ℕ) : ℝ) * (X : ℝ))) ^ 2) := by ring
      _ ≤ C * (Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hC.le
      _ = C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by ring
  linarith

private lemma gProd_chenG_eq_inv_totient {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime ∧ 2 < q) :
    BuchstabSwitching.gProd ChenCore.chenG (∏ q ∈ T, q) = 1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
      simp [BuchstabSwitching.gProd]
  | insert q s hqs ih =>
      have hq := hT q (Finset.mem_insert_self q s)
      have hs : ∀ r ∈ s, r.Prime ∧ 2 < r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hrp := (hs r hr).1
        exact (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun hd =>
          hqs (((Nat.prime_dvd_prime_iff_eq hq.1 hrp).mp hd) ▸ hr)
      have hs_ne : ∏ r ∈ s, r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr => (hs r hr).1.ne_zero
      rw [Finset.prod_insert hqs, Nat.totient_mul hcop, Nat.totient_prime hq.1]
      unfold BuchstabSwitching.gProd
      rw [Nat.primeFactors_mul hq.1.ne_zero hs_ne, hq.1.primeFactors]
      have hnotmem : q ∉ (∏ r ∈ s, r).primeFactors := by
        intro hmem
        have hd := Nat.dvd_of_mem_primeFactors hmem
        exact (Nat.Prime.coprime_iff_not_dvd hq.1).mp hcop hd
      rw [Finset.union_comm, Finset.union_singleton, Finset.prod_insert hnotmem]
      have ih' : ∏ p ∈ (∏ r ∈ s, r).primeFactors, ChenCore.chenG p =
          1 / (((∏ r ∈ s, r).totient : ℕ) : ℝ) := ih hs
      rw [ih']
      simp only [ChenCore.chenG, hq.2, ↓reduceIte]
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub hq.1.one_le
      push_cast
      rw [hq1, one_div_mul_one_div]

private lemma riRemMinus_bound {C : ℝ} (hC : 0 < C)
    (hGRH : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {W₀ a₀ X : ℕ} (hW₀ : 0 < W₀) (h8W : 8 ∣ W₀) (hcop_a : Nat.Coprime a₀ W₀) (ha8 : a₀ % 8 = 3)
    (hX : 4 ≤ X) {z D : ℝ} (hzD : z ≤ D) (hD1 : 1 < D) (hDX : D ≤ (X : ℝ)) :
    let P' := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)
    BuchstabSwitching.riRemMinus (shiftedIndexSetGM W₀ a₀ X) aWeightGM
        (BuchstabSwitching.gProd ChenCore.chenG) ∅ P' D ≤
      D * (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) := by
  intro P'
  unfold BuchstabSwitching.riRemMinus
  rw [Finset.powerset_empty, Finset.sum_singleton]
  simp only [Finset.empty_union]
  set dom := P'.powerset.filter (BuchstabSwitching.DMinus D)
  have hcard_dom : (dom.card : ℝ) ≤ D := by
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ q ∈ T, q) (dom : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : ∀ q ∈ T₁, q.Prime := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).1 hq)).2.1
      have h2 : ∀ q ∈ T₂, q.Prime := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).1 hq)).2.1
      dsimp only at heq
      rw [← primeFactors_prod_primes h1, ← primeFactors_prod_primes h2, heq]
    have himg_sub : dom.image (fun T : Finset ℕ => ∏ q ∈ T, q) ⊆ Finset.Icc 1 (Nat.floor D) := by
      intro d hd
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hDM⟩
      have hTsub : T ⊆ P' := Finset.mem_powerset.mp hTpow
      have hpos : 1 ≤ ∏ q ∈ T, q :=
        Finset.one_le_prod fun q hq => (Finset.mem_filter.mp (hTsub hq)).2.1.one_le
      have hltD : ((∏ q ∈ T, q : ℕ) : ℝ) < D := by
        rw [Nat.cast_prod]
        exact BuchstabSwitching.DMinus_prod_lt D T hD1 hDM fun _ q hq =>
          lt_of_lt_of_le (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hTsub hq)).1)) hzD
      exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hltD.le⟩
    have hnat : dom.card ≤ Nat.floor D := by
      calc dom.card = (dom.image (fun T : Finset ℕ => ∏ q ∈ T, q)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (Nat.floor D)).card := Finset.card_le_card himg_sub
        _ = Nat.floor D := by simp
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by linarith))
  have hterm : ∀ T ∈ dom,
      |BuchstabSwitching.sieveRem (shiftedIndexSetGM W₀ a₀ X) aWeightGM
          (BuchstabSwitching.gProd ChenCore.chenG) (∏ q ∈ T, q)| ≤
        4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hDM⟩
    have hTsub : T ⊆ P' := Finset.mem_powerset.mp hTpow
    have hT_pr2 : ∀ q ∈ T, q.Prime ∧ 2 < q := by
      intro q hq
      have hqP := Finset.mem_filter.mp (hTsub hq)
      have hq2 : q ≠ 2 := by
        intro heq; subst heq
        exact hqP.2.2 (dvd_trans (by decide : 2 ∣ 8) h8W)
      exact ⟨hqP.2.1, by have := hqP.2.1.two_le; omega⟩
    let d : ℕ := ∏ q ∈ T, q
    have hd_pos : 0 < d := Finset.prod_pos fun q hq => (hT_pr2 q hq).1.pos
    have hcop_Wd : Nat.Coprime W₀ d := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP := Finset.mem_filter.mp (hTsub hq)
      exact ((Nat.Prime.coprime_iff_not_dvd hqP.2.1).mpr hqP.2.2).symm
    have hd_ltD : (d : ℝ) < D := by
      dsimp only [d]; rw [Nat.cast_prod]
      exact BuchstabSwitching.DMinus_prod_lt D T hD1 hDM fun _ q hq =>
        lt_of_lt_of_le (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hTsub hq)).1)) hzD
    have hd_leX : (d : ℝ) ≤ (X : ℝ) := hd_ltD.le.trans hDX
    have h1 := sieveDivMass_grh_err hC hGRH hW₀ h8W hcop_a ha8 (by omega : 2 ≤ X) hd_pos hcop_Wd
    have h0 := sieveDivMass_grh_err hC hGRH hW₀ h8W hcop_a ha8 (by omega : 2 ≤ X) (by norm_num : 0 < 1) (Nat.coprime_one_right W₀)
    have hmass_eq : BuchstabSwitching.sieveDivMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM 1 =
        BuchstabSwitching.sieveMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM := by
      unfold BuchstabSwitching.sieveDivMass BuchstabSwitching.sieveMass
      simp
    rw [hmass_eq, mul_one] at h0
    have hg_eq : BuchstabSwitching.gProd ChenCore.chenG d = 1 / (d.totient : ℝ) :=
      gProd_chenG_eq_inv_totient hT_pr2
    have htot_mul : ((W₀ * d).totient : ℝ) = (W₀.totient : ℝ) * (d.totient : ℝ) := by
      rw [Nat.totient_mul hcop_Wd]; push_cast; rfl
    have hdtot_ge1 : (1 : ℝ) ≤ (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hinv_le1 : 1 / (d.totient : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hdtot_ge1
    unfold BuchstabSwitching.sieveRem
    rw [hg_eq]
    have hsplit :
        BuchstabSwitching.sieveDivMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM d -
          (1 / (d.totient : ℝ)) * BuchstabSwitching.sieveMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM =
        (BuchstabSwitching.sieveDivMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM d -
          (X : ℝ) / ((W₀ * d).totient : ℝ)) -
        (1 / (d.totient : ℝ)) *
          (BuchstabSwitching.sieveMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM - (X : ℝ) / (W₀.totient : ℝ)) := by
      rw [htot_mul]; ring
    rw [hsplit]
    have h0_scaled :
        |(1 / (d.totient : ℝ)) *
          (BuchstabSwitching.sieveMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM - (X : ℝ) / (W₀.totient : ℝ))| ≤
        2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (1 : ℕ) * (X : ℝ))) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (d.totient : ℝ))]
      exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans
        (mul_le_of_le_one_left (by positivity) hinv_le1)
    have htri := (abs_sub _ _).trans (add_le_add h1 h0_scaled)
    have hlog_d : Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ)) ≤
        Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2) := by
      apply Real.log_le_log (by positivity)
      have hmul : 4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ) ≤ 4 * (W₀ : ℝ) * (X : ℝ) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd_leX (by positivity : 0 ≤ 4 * (W₀ : ℝ)))
          (by positivity)
      linarith [show 4 * (W₀ : ℝ) * (X : ℝ) * (X : ℝ) = 4 * (W₀ : ℝ) * (X : ℝ) ^ 2 by ring]
    have hlog_1 : Real.log (4 * (W₀ : ℝ) * (1 : ℕ) * (X : ℝ)) ≤
        Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2) := by
      apply Real.log_le_log (by positivity)
      have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have hmul : 4 * (W₀ : ℝ) * (1 : ℝ) * (X : ℝ) ≤ 4 * (W₀ : ℝ) * (X : ℝ) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1X (by positivity : 0 ≤ 4 * (W₀ : ℝ)))
          (by positivity)
      simp only [Nat.cast_one]
      linarith [show 4 * (W₀ : ℝ) * (X : ℝ) * (X : ℝ) = 4 * (W₀ : ℝ) * (X : ℝ) ^ 2 by ring]
    have hW1 : (1 : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast hW₀
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hX4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlog_d_nn : 0 ≤ Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ (W₀ : ℝ) * (d : ℝ) := one_le_mul_of_one_le_of_one_le hW1 hd1
      have h2 : (1 : ℝ) ≤ ((W₀ : ℝ) * (d : ℝ)) * (X : ℝ) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
      linarith
    have hlog_1_nn : 0 ≤ Real.log (4 * (W₀ : ℝ) * (1 : ℕ) * (X : ℝ)) := by
      apply Real.log_nonneg
      simp only [Nat.cast_one, mul_one]
      have h1 : (1 : ℝ) ≤ (W₀ : ℝ) * (X : ℝ) := one_le_mul_of_one_le_of_one_le hW1 (by linarith)
      linarith
    have hsq_d : (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 ≤
        (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hlog_d_nn hlog_d 2
    have hsq_1 : (Real.log (4 * (W₀ : ℝ) * (1 : ℕ) * (X : ℝ))) ^ 2 ≤
        (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hlog_1_nn hlog_1 2
    have hA : 2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 ≤
        2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_d (by positivity)
    have hB : 2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (1 : ℕ) * (X : ℝ))) ^ 2 ≤
        2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_1 (by positivity)
    calc |BuchstabSwitching.sieveDivMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM d -
            (X : ℝ) / ((W₀ * d).totient : ℝ) -
            1 / (d.totient : ℝ) *
              (BuchstabSwitching.sieveMass (shiftedIndexSetGM W₀ a₀ X) aWeightGM - (X : ℝ) / (W₀.totient : ℝ))|
        ≤ 2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 +
          2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (1 : ℕ) * (X : ℝ))) ^ 2 := htri
      _ ≤ 2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 +
          2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 := add_le_add hA hB
      _ = 4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 := by ring
  calc ∑ T ∈ dom,
        |BuchstabSwitching.sieveRem (shiftedIndexSetGM W₀ a₀ X) aWeightGM
          (BuchstabSwitching.gProd ChenCore.chenG) (∏ q ∈ T, q)|
      ≤ ∑ _T ∈ dom, (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (dom.card : ℝ) * (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_dom (by positivity)

/-! ### Part 4: Asymptotic comparison and main theorem from GRH -/

private lemma eventually_log_pow_le_rpow (A α : ℝ) (hα : 0 < α) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, A * (Real.log (X : ℝ)) ^ k ≤ (X : ℝ) ^ α := by
  by_cases hk : k = 0
  · subst hk
    have ht : Tendsto (fun x : ℝ => x ^ α) atTop atTop := tendsto_rpow_atTop hα
    have h1 := tendsto_natCast_atTop_atTop.eventually (ht.eventually_ge_atTop A)
    filter_upwards [h1] with X hX
    simpa using hX
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    have hlo : Real.log =o[atTop] (fun x : ℝ => x ^ (α / (k : ℝ))) :=
      isLittleO_log_rpow_atTop (div_pos hα hk_pos)
    set M : ℝ := max (|A|) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set c : ℝ := (1 / M) ^ ((1 : ℝ) / (k : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos one_pos hM_pos) _
    have hev := (hlo.bound hc_pos).and (eventually_ge_atTop (1 : ℝ))
    have hnat := tendsto_natCast_atTop_atTop.eventually hev
    filter_upwards [hnat] with X ⟨h1, hX1⟩
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hpow_nn : 0 ≤ (X : ℝ) ^ (α / (k : ℝ)) := Real.rpow_nonneg hXpos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hpow_nn] at h1
    have hpowk := pow_le_pow_left₀ hlog_nn h1 k
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (α / (k : ℝ))) k, ← Real.rpow_mul hXpos.le,
      div_mul_cancel₀ _ hk_pos.ne'] at hpowk
    have hck : c ^ k = 1 / M := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos one_pos hM_pos).le,
        one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    rw [hck] at hpowk
    have hA_le : A ≤ M := (le_abs_self A).trans (le_max_left _ _)
    calc A * (Real.log (X : ℝ)) ^ k
        ≤ M * (Real.log (X : ℝ)) ^ k := mul_le_mul_of_nonneg_right hA_le (pow_nonneg hlog_nn k)
      _ ≤ M * (1 / M * (X : ℝ) ^ α) := mul_le_mul_of_nonneg_left hpowk hM_pos.le
      _ = (X : ℝ) ^ α := by field_simp [hM_pos.ne']

private lemma sieveCount_le_goodPrimes_add_nonprime {W₀ a₀ X : ℕ} (hX : 4 ≤ X) (P' : Finset ℕ) :
    let GoodP : Finset ℕ := (Finset.Ioc X (2 * X)).filter (fun p =>
      p.Prime ∧ p % W₀ = a₀ % W₀ ∧ ∀ q ∈ P', ¬ (q ∣ (p - 1) / 2))
    BuchstabSwitching.sieveCount (shiftedIndexSetGM W₀ a₀ X) aWeightGM P' ≤
      (GoodP.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) +
        6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 := by
  intro GoodP
  classical
  unfold BuchstabSwitching.sieveCount
  let I := shiftedIndexSetGM W₀ a₀ X
  let Isift := I.filter (fun m => ∀ q ∈ P', ¬ (q ∣ m))
  have hsplit :
      ∑ m ∈ Isift, aWeightGM m =
        (∑ m ∈ Isift.filter (fun m => Nat.Prime (2 * m + 1)), aWeightGM m) +
        (∑ m ∈ Isift.filter (fun m => ¬ Nat.Prime (2 * m + 1)), aWeightGM m) :=
    (Finset.sum_filter_add_sum_filter_not Isift (fun m => Nat.Prime (2 * m + 1)) aWeightGM).symm
  rw [hsplit]
  have hprime_part :
      ∑ m ∈ Isift.filter (fun m => Nat.Prime (2 * m + 1)), aWeightGM m ≤
        (GoodP.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    have hinj : Set.InjOn (fun m => 2 * m + 1) ((Isift.filter (fun m => Nat.Prime (2 * m + 1))) : Set ℕ) :=
      fun m₁ _ m₂ _ h => by dsimp only at h; omega
    have himg : (Isift.filter (fun m => Nat.Prime (2 * m + 1))).image (fun m => 2 * m + 1) ⊆ GoodP := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_filter.mp hm with ⟨hmS, hpr⟩
      rcases Finset.mem_filter.mp hmS with ⟨hmI, hnd⟩
      rcases Finset.mem_filter.mp hmI with ⟨_, hgt, hle, hmod⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩, hpr, hmod, ?_⟩
      simpa [show (2 * m + 1 - 1) / 2 = m by omega] using hnd
    have hcard_le : (Isift.filter (fun m => Nat.Prime (2 * m + 1))).card ≤ GoodP.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have h2X_ge1 : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    calc ∑ m ∈ Isift.filter (fun m => Nat.Prime (2 * m + 1)), aWeightGM m
        ≤ ∑ _m ∈ Isift.filter (fun m => Nat.Prime (2 * m + 1)), Real.log ((2 * X : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          have hmI := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hle := (Finset.mem_filter.mp hmI).2.2.1
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by positivity) (by exact_mod_cast hle))
      _ = ((Isift.filter (fun m => Nat.Prime (2 * m + 1))).card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (GoodP.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.log_nonneg h2X_ge1)
  have hnonprime_part :
      ∑ m ∈ Isift.filter (fun m => ¬ Nat.Prime (2 * m + 1)), aWeightGM m ≤
        6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 := by
    let f := fun m : ℕ => 2 * m + 1
    have hsub : (Isift.filter (fun m => ¬ Nat.Prime (2 * m + 1))).image f ⊆
        (Finset.range (2 * X + 1)).filter (fun k => ¬ Nat.Prime k) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      rcases Finset.mem_filter.mp hm with ⟨hmS, hnp⟩
      have hmI := (Finset.mem_filter.mp hmS).1
      have hle := (Finset.mem_filter.mp hmI).2.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [f]; omega), hnp⟩
    have hinj : Set.InjOn f ((Isift.filter (fun m => ¬ Nat.Prime (2 * m + 1))) : Set ℕ) :=
      fun m₁ _ m₂ _ h => by dsimp only [f] at h; omega
    have hsum_img :
        ∑ m ∈ Isift.filter (fun m => ¬ Nat.Prime (2 * m + 1)), aWeightGM m =
        ∑ k ∈ (Isift.filter (fun m => ¬ Nat.Prime (2 * m + 1))).image f,
          ArithmeticFunction.vonMangoldt k := by
      rw [Finset.sum_image hinj]; rfl
    rw [hsum_img]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_nonprime_le (by omega))
  linarith

private lemma goodPrime_props {W₀ a₀ X : ℕ} {u₀ : ℝ}
    (h8W : 8 ∣ W₀) (ha8 : a₀ % 8 = 3)
    (hW_u0 : ∀ p : ℕ, p.Prime → (p : ℝ) < u₀ → p ∣ W₀)
    (ha_u0 : ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) < u₀ → a₀ % p = 2)
    (hW_only : ∀ p : ℕ, p.Prime → p ∣ W₀ → p = 2 ∨ (p : ℝ) < u₀)
    (hX100 : 100 ≤ X) {p : ℕ}
    (hp : p ∈ (Finset.Ioc X (2 * X)).filter (fun p =>
      p.Prime ∧ p % W₀ = a₀ % W₀ ∧
      ∀ q ∈ (Finset.range (Nat.ceil ((X : ℝ) ^ (21 / 100 : ℝ)))).filter (fun q => q.Prime ∧ ¬ q ∣ W₀),
        ¬ (q ∣ (p - 1) / 2))) :
    p.Prime ∧ 17 < p ∧ X < p ∧ p ≤ 2 * X ∧ p % 8 = 3 ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (p - 1) → (X : ℝ) ^ (21 / 100 : ℝ) ≤ (ℓ : ℝ)) ∧
      ((p - 1).primeFactors.filter (· ≠ 2)).card ≤ 4 := by
  set z : ℝ := (X : ℝ) ^ (21 / 100 : ℝ)
  set P' := (Finset.range (Nat.ceil z)).filter (fun q => q.Prime ∧ ¬ q ∣ W₀)
  rcases Finset.mem_filter.mp hp with ⟨hpI, hpp, hpW, hnd⟩
  rcases Finset.mem_Ioc.mp hpI with ⟨hgtX, hle2X⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hz1 : 1 < z := Real.one_lt_rpow hXgt1 (by norm_num)
  have hp17 : 17 < p := by omega
  have hp8 : p % 8 = 3 := by
    rw [← Nat.mod_mod_of_dvd p h8W, hpW, Nat.mod_mod_of_dvd a₀ h8W, ha8]
  have hodd_ge_z : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (p - 1) → z ≤ (ℓ : ℝ) := by
    intro ℓ hℓp hℓ2 hℓdvd
    by_contra hlt
    push Not at hlt
    have hℓ_gt2 : 2 < ℓ := by have := hℓp.two_le; omega
    by_cases hℓu : (ℓ : ℝ) < u₀
    · have hp_mod_ℓ : p % ℓ = 2 := by
        have hℓW : ℓ ∣ W₀ := hW_u0 ℓ hℓp hℓu
        rw [← Nat.mod_mod_of_dvd p hℓW, hpW, Nat.mod_mod_of_dvd a₀ hℓW, ha_u0 ℓ hℓp hℓ_gt2 hℓu]
      have hp1_mod : (p - 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd hℓdvd
      have hp_eq : p = (p - 1) + 1 := by omega
      have hp_mod1 : p % ℓ = 1 := by
        rw [hp_eq, Nat.add_mod, hp1_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hℓ_in_P' : ℓ ∈ P' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hℓp, ?_⟩
        intro hℓW
        rcases hW_only ℓ hℓp hℓW with h2 | hlt_u
        · exact hℓ2 h2
        · exact hℓu hlt_u
      have hℓ_half : ℓ ∣ (p - 1) / 2 := by
        have hcop2 : Nat.Coprime ℓ 2 := (Nat.Prime.coprime_iff_not_dvd hℓp).mpr fun hd =>
          hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_two).mp hd)
        have hev : 2 * ((p - 1) / 2) = p - 1 := by omega
        rw [← hev] at hℓdvd
        exact hcop2.dvd_of_dvd_mul_left hℓdvd
      exact hnd ℓ hℓ_in_P' hℓ_half
  have hcard4 : ((p - 1).primeFactors.filter (· ≠ 2)).card ≤ 4 := by
    by_contra hgt4
    push Not at hgt4
    set O := (p - 1).primeFactors.filter (· ≠ 2)
    have h5 : 5 ≤ O.card := by omega
    have hprod_dvd_p1 : ∏ ℓ ∈ O, ℓ ∣ (p - 1) :=
      dvd_trans (Finset.prod_dvd_prod_of_subset O (p - 1).primeFactors (fun ℓ => ℓ) (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd (p - 1))
    have hcop_O2 : Nat.Coprime (∏ ℓ ∈ O, ℓ) 2 := by
      refine Nat.Coprime.prod_left fun ℓ hℓ => ?_
      have hℓm := Finset.mem_filter.mp hℓ
      have hℓp := Nat.prime_of_mem_primeFactors hℓm.1
      exact (Nat.Prime.coprime_iff_not_dvd hℓp).mpr fun hd =>
        hℓm.2 ((Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_two).mp hd)
    have hprod_dvd_half : ∏ ℓ ∈ O, ℓ ∣ (p - 1) / 2 := by
      have hev : 2 * ((p - 1) / 2) = p - 1 := by omega
      rw [← hev] at hprod_dvd_p1
      exact hcop_O2.dvd_of_dvd_mul_left hprod_dvd_p1
    have hprod_le_X : ((∏ ℓ ∈ O, ℓ : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : ∏ ℓ ∈ O, ℓ ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hprod_dvd_half
      have h2 : (p - 1) / 2 ≤ X := by omega
      exact_mod_cast le_trans h1 h2
    have hz5_le : z ^ 5 ≤ ((∏ ℓ ∈ O, ℓ : ℕ) : ℝ) := by
      have hprod_ge : ∀ S : Finset ℕ, (∀ ℓ ∈ S, z ≤ (ℓ : ℝ)) →
          z ^ S.card ≤ ∏ ℓ ∈ S, (ℓ : ℝ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s has ih =>
            intro hle
            rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, pow_succ']
            have ha := hle a (Finset.mem_insert_self a s)
            have hs := ih fun ℓ hℓ => hle ℓ (Finset.mem_insert_of_mem hℓ)
            exact mul_le_mul ha hs (pow_nonneg (by linarith) _) (by linarith)
      calc z ^ 5 ≤ z ^ O.card := pow_le_pow_right₀ hz1.le h5
        _ ≤ ∏ ℓ ∈ O, (ℓ : ℝ) := hprod_ge O fun ℓ hℓ => by
            have hℓm := Finset.mem_filter.mp hℓ
            exact hodd_ge_z ℓ (Nat.prime_of_mem_primeFactors hℓm.1) hℓm.2
              (Nat.dvd_of_mem_primeFactors hℓm.1)
        _ = ((∏ ℓ ∈ O, ℓ : ℕ) : ℝ) := by rw [Nat.cast_prod]
    have hX_lt_z5 : (X : ℝ) < z ^ 5 := by
      dsimp only [z]
      rw [← Real.rpow_natCast ((X : ℝ) ^ (21 / 100 : ℝ)) 5, ← Real.rpow_mul hXpos.le]
      simpa using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (1 : ℝ) < 21 / 100 * 5)
    linarith
  exact ⟨hpp, hp17, hgtX, hle2X, hp8, hodd_ge_z, hcard4⟩

private lemma exists_primroot_in_dyadic {C ε u₀ c0 c1 : ℝ} {W₀ a₀ X : ℕ}
    (hC : 0 < C)
    (hGRH : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hc0 : c0 = Real.exp Real.eulerMascheroniConstant * (7 / 36 : ℝ))
    (hε0 : 0 < ε) (hε74 : ε ≤ 1 / 74) (hε_lyap : ε * bjsLyapBound ≤ c0 / 2)
    (hu1 : 1 < u₀)
    (hW₀ : 0 < W₀) (h8W : 8 ∣ W₀) (hcop_a : Nat.Coprime a₀ W₀) (ha8 : a₀ % 8 = 3)
    (hW_u0 : ∀ p : ℕ, p.Prime → (p : ℝ) < u₀ → p ∣ W₀)
    (ha_u0 : ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) < u₀ → a₀ % p = 2)
    (hW_only : ∀ p : ℕ, p.Prime → p ∣ W₀ → p = 2 ∨ (p : ℝ) < u₀)
    (hc1_eq : c1 = (c0 / 2) * (1 / (2 * (W₀.totient : ℝ))) * (Real.log u₀ / ((1 + ε) * (21 / 100 : ℝ))))
    (hMert : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
      ((Finset.range (Nat.ceil ((X : ℝ) ^ (21 / 100 : ℝ)))).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)) (1 + ε))
    (hX100 : 100 ≤ X)
    (hu_le_z : u₀ ≤ (X : ℝ) ^ (21 / 100 : ℝ))
    (h12_lt_z : 12 < (X : ℝ) ^ (21 / 100 : ℝ))
    (hmass_e : 2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ))) ^ 2 ≤
      (X : ℝ) / (2 * (W₀.totient : ℝ)))
    (hrem_e : (X : ℝ) ^ (48 / 100 : ℝ) *
      (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) ≤
      (c1 / 4) * (X : ℝ) / Real.log (X : ℝ))
    (hpp_e : 6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 ≤
      (c1 / 4) * (X : ℝ) / Real.log (X : ℝ))
    (hsmall_e : (192 : ℝ) * (3 * (X : ℝ) ^ (79 / 400 : ℝ)) ^ 5 <
      ((c1 / 2) * (X : ℝ) / Real.log (X : ℝ)) / Real.log ((2 * X : ℕ) : ℝ)) :
    ∃ a ∈ S13, ∃ p : ℕ, X < p ∧ Nat.Prime p ∧ orderOf (a : ZMod p) = p - 1 := by
  classical
  have hWtot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  set z : ℝ := (X : ℝ) ^ (21 / 100 : ℝ)
  set D : ℝ := (X : ℝ) ^ (48 / 100 : ℝ)
  have hz1 : 1 < z := lt_of_lt_of_le hu1 hu_le_z
  have hlogz : Real.log z = (21 / 100 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hlogD : Real.log D = (48 / 100 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hs_eq : Real.log D / Real.log z = (16 / 7 : ℝ) := by
    rw [hlogD, hlogz]
    field_simp [hlogX_pos.ne']
    norm_num
  have hDz2 : z ^ 2 ≤ D := by
    dsimp only [z, D]
    rw [← Real.rpow_natCast ((X : ℝ) ^ (21 / 100 : ℝ)) 2, ← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
  have hzD : z ≤ D := Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
  have hD1 : 1 < D := lt_of_lt_of_le hz1 hzD
  have hDX : D ≤ (X : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num : (48 / 100 : ℝ) ≤ 1)
  let I := shiftedIndexSetGM W₀ a₀ X
  let P' := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ ¬ p ∣ W₀)
  have ha_nn : ∀ m ∈ I, 0 ≤ aWeightGM m := fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hprime_P' : ∀ p ∈ (∅ : Finset ℕ) ∪ P', p.Prime := fun p hp => by
    simp only [Finset.empty_union] at hp
    exact (Finset.mem_filter.mp hp).2.1
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hpp := (Finset.mem_filter.mp hp).2.1
    have hnd := (Finset.mem_filter.mp hp).2.2
    have hp2 : 2 < p := by
      have hne2 : p ≠ 2 := fun h2 => hnd (h2 ▸ dvd_trans (by decide : 2 ∣ 8) h8W)
      have := hpp.two_le; omega
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  have hlb := BjsBridge.lower_explicit (I := I) (Q := ∅) (P' := P') (Finset.disjoint_empty_left P')
    aWeightGM ChenCore.chenG hz1 hDz2 hε0 hε74 ha_nn hprime_P'
    (by simp [BuchstabSwitching.eulerProd]) hP'_lt hg hMert
  dsimp only at hlb
  simp only [Finset.empty_union] at hlb
  rw [hs_eq] at hlb
  have hmass_err := sieveDivMass_grh_err hC hGRH hW₀ h8W hcop_a ha8 (by omega : 2 ≤ X)
    (by norm_num : 0 < 1) (Nat.coprime_one_right W₀)
  have hmass_eq : BuchstabSwitching.sieveDivMass I aWeightGM 1 =
      BuchstabSwitching.sieveMass I aWeightGM := by
    unfold BuchstabSwitching.sieveDivMass BuchstabSwitching.sieveMass; simp
  rw [hmass_eq, mul_one] at hmass_err
  have hmass_lb : (X : ℝ) / (2 * (W₀.totient : ℝ)) ≤ BuchstabSwitching.sieveMass I aWeightGM := by
    have h1 : |BuchstabSwitching.sieveMass I aWeightGM - (X : ℝ) / (W₀.totient : ℝ)| ≤
        (X : ℝ) / (2 * (W₀.totient : ℝ)) := by
      have hcast1 : 4 * (W₀ : ℝ) * ((1 : ℕ) : ℝ) * (X : ℝ) = 4 * (W₀ : ℝ) * (X : ℝ) := by simp
      rw [hcast1] at hmass_err
      exact hmass_err.trans hmass_e
    have h2 := neg_le_of_abs_le h1
    have h3 : (X : ℝ) / (W₀.totient : ℝ) - (X : ℝ) / (2 * (W₀.totient : ℝ)) =
        (X : ℝ) / (2 * (W₀.totient : ℝ)) := by ring
    linarith
  have hcoeff_lb : c0 / 2 ≤
      BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (16 / 7 : ℝ) -
        ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε *
          Real.exp 2 * BuchstabSwitching.h_bjs (16 / 7 : ℝ) := by
    have hf : c0 ≤ BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (16 / 7 : ℝ) :=
      hc0 ▸ buchstabf_16_7_ge
    have hC2 := C2_bjs_le_lyap hε0 hε74
    have hh := exp_two_mul_h_bjs_le_one (by norm_num : (0 : ℝ) ≤ 16 / 7)
    have hC2_nn : 0 ≤ BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε :=
      tsum_nonneg fun k => BuchstabSwitching.tauBJS_nonneg hε0.le
        (fun _ _ => by unfold BuchstabSwitching.constDecaySeq; norm_num) _
    have hprod_le : ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε *
        Real.exp 2 * BuchstabSwitching.h_bjs (16 / 7 : ℝ) ≤ c0 / 2 := by
      calc ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε *
            Real.exp 2 * BuchstabSwitching.h_bjs (16 / 7 : ℝ)
          = (ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε) *
              (Real.exp 2 * BuchstabSwitching.h_bjs (16 / 7 : ℝ)) := by ring
        _ ≤ (ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε) * 1 :=
            mul_le_mul_of_nonneg_left hh (mul_nonneg hε0.le hC2_nn)
        _ = ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε := mul_one _
        _ ≤ ε * bjsLyapBound := mul_le_mul_of_nonneg_left hC2 hε0.le
        _ ≤ c0 / 2 := hε_lyap
    linarith
  have hV_lb : Real.log u₀ / ((1 + ε) * Real.log z) ≤
      BuchstabSwitching.eulerProd ChenCore.chenG P' :=
    eulerProd_ge_of_mertens hu1 hu_le_z hε0 hW_u0 hMert
  have hc0_pos : 0 < c0 := by rw [hc0]; positivity
  have hlogu_pos : 0 < Real.log u₀ := Real.log_pos hu1
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz1
  have hmain_lb : c1 * (X : ℝ) / Real.log (X : ℝ) ≤
      (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (16 / 7 : ℝ) -
        ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε *
          Real.exp 2 * BuchstabSwitching.h_bjs (16 / 7 : ℝ)) *
        BuchstabSwitching.sieveMass I aWeightGM *
        BuchstabSwitching.eulerProd ChenCore.chenG P' := by
    have h1 := mul_le_mul hcoeff_lb hmass_lb (div_nonneg hXpos.le (by linarith only [hWtot_pos]))
      (by linarith only [hc0_pos, hcoeff_lb])
    have hV_nn : 0 ≤ Real.log u₀ / ((1 + ε) * Real.log z) :=
      div_nonneg hlogu_pos.le (mul_nonneg (by linarith only [hε0]) hlogz_pos.le)
    have h1_nn : 0 ≤ (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (16 / 7 : ℝ) -
        ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε *
          Real.exp 2 * BuchstabSwitching.h_bjs (16 / 7 : ℝ)) *
        BuchstabSwitching.sieveMass I aWeightGM :=
      le_trans (mul_nonneg (by linarith only [hc0_pos]) (div_nonneg hXpos.le (by linarith only [hWtot_pos]))) h1
    have h2 := mul_le_mul h1 hV_lb hV_nn h1_nn
    have heq : (c0 / 2) * ((X : ℝ) / (2 * (W₀.totient : ℝ))) * (Real.log u₀ / ((1 + ε) * Real.log z)) =
        c1 * (X : ℝ) / Real.log (X : ℝ) := by
      rw [hc1_eq, hlogz]
      field_simp [hlogX_pos.ne', hWtot_pos.ne', (show (0 : ℝ) < 1 + ε by linarith only [hε0]).ne']
    linarith only [h2, heq]
  have hrem_ub : BuchstabSwitching.riRemMinus I aWeightGM (BuchstabSwitching.gProd ChenCore.chenG) ∅ P' D ≤
      (c1 / 4) * (X : ℝ) / Real.log (X : ℝ) :=
    (riRemMinus_bound hC hGRH hW₀ h8W hcop_a ha8 (by omega) hzD hD1 hDX).trans hrem_e
  have h34 : (3 * c1 / 4) * (X : ℝ) / Real.log (X : ℝ) =
      c1 * (X : ℝ) / Real.log (X : ℝ) - (c1 / 4) * (X : ℝ) / Real.log (X : ℝ) := by ring
  have hsieve_lb : (3 * c1 / 4) * (X : ℝ) / Real.log (X : ℝ) ≤
      BuchstabSwitching.sieveCount I aWeightGM P' := by
    linarith only [hlb, hmain_lb, hrem_ub, h34]
  let GoodP : Finset ℕ := (Finset.Ioc X (2 * X)).filter (fun p =>
    p.Prime ∧ p % W₀ = a₀ % W₀ ∧ ∀ q ∈ P', ¬ (q ∣ (p - 1) / 2))
  have hsc_le := sieveCount_le_goodPrimes_add_nonprime (W₀ := W₀) (a₀ := a₀) (by omega : 4 ≤ X) P'
  have hlog2X_pos : 0 < Real.log ((2 * X : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith only [hXgt1])
  have h12_eq : (c1 / 2) * (X : ℝ) / Real.log (X : ℝ) =
      (3 * c1 / 4) * (X : ℝ) / Real.log (X : ℝ) - (c1 / 4) * (X : ℝ) / Real.log (X : ℝ) := by ring
  have hGoodP_lb :
      ((c1 / 2) * (X : ℝ) / Real.log (X : ℝ)) / Real.log ((2 * X : ℕ) : ℝ) ≤ (GoodP.card : ℝ) := by
    rw [div_le_iff₀ hlog2X_pos]
    linarith only [hsieve_lb, hsc_le, hpp_e, h12_eq]
  let K : ℕ := Nat.floor ((2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ)) + 1
  have hK_ge1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ 3 * (X : ℝ) ^ (79 / 400 : ℝ) := by
    have h1 : (Nat.floor ((2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ)) : ℝ) ≤
        (2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (79 / 400 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]; norm_num
    have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hX79 : (1 : ℝ) ≤ (X : ℝ) ^ (79 / 400 : ℝ) := Real.one_le_rpow hXgt1.le (by norm_num)
    dsimp only [K]; push_cast
    nlinarith only [h1, h2, h2q, hX79]
  have hK4_gt : 2 * (X : ℝ) ^ (79 / 100 : ℝ) < (K : ℝ) ^ 4 := by
    have hlt : (2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ) < (K : ℝ) := by
      dsimp only [K]; exact_mod_cast Nat.lt_floor_add_one ((2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ))
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    have hlhs : ((2 * (X : ℝ) ^ (79 / 100 : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 2 * (X : ℝ) ^ (79 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hlhs] at hpow
  let SmallG : Finset ℕ := GoodP.filter (fun p =>
    ∃ (hp : p.Prime) (hp17 : 17 < p),
      Nat.card (Subgroup.closure (Set.range (baseUnits hp hp17))) < K ^ 4)
  have hSmallG_card : (SmallG.card : ℝ) ≤ (192 : ℝ) * (3 * (X : ℝ) ^ (79 / 400 : ℝ)) ^ 5 := by
    have hnat : SmallG.card ≤ 192 * K ^ 5 :=
      small_subgroup_primes_card_le K hK_ge1 SmallG fun p hp => (Finset.mem_filter.mp hp).2
    have hreal : (SmallG.card : ℝ) ≤ (192 : ℝ) * (K : ℝ) ^ 5 := by exact_mod_cast hnat
    exact hreal.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK_le 5) (by norm_num))
  have hSmall_lt_Good : SmallG.card < GoodP.card := by
    have hlt : (SmallG.card : ℝ) < (GoodP.card : ℝ) :=
      lt_of_le_of_lt hSmallG_card (lt_of_lt_of_le hsmall_e hGoodP_lb)
    exact_mod_cast hlt
  have hex_good : ∃ p ∈ GoodP, p ∉ SmallG := by
    have hsub : SmallG ⊆ GoodP := Finset.filter_subset _ _
    have hpos : 0 < (GoodP \ SmallG).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact ⟨p, (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  obtain ⟨p, hpGood, hpNotSmall⟩ := hex_good
  obtain ⟨hpp, hp17, hgtX, hle2X, hp8, hodd_ge_z, hcard4⟩ :=
    goodPrime_props h8W ha8 hW_u0 ha_u0 hW_only hX100 hpGood
  have hK4_le_G : K ^ 4 ≤ Nat.card (Subgroup.closure (Set.range (baseUnits hpp hp17))) := by
    by_contra hlt; push Not at hlt
    exact hpNotSmall (Finset.mem_filter.mpr ⟨hpGood, hpp, hp17, hlt⟩)
  have hfull : Subgroup.closure (Set.range (baseUnits hpp hp17)) = ⊤ := by
    apply full_subgroup_of_rough_large_card hpp hp8 hp17
    intro ℓ hℓp hℓ2 hℓdvd
    have hℓ_ge_z : z ≤ (ℓ : ℝ) := hodd_ge_z ℓ hℓp hℓ2 hℓdvd
    have hdiv_lt : (((p - 1) / ℓ : ℕ) : ℝ) < (K : ℝ) ^ 4 := by
      have h1 : (((p - 1) / ℓ : ℕ) : ℝ) ≤ (p - 1 : ℝ) / (ℓ : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hℓp.pos)]
        have hcast : (((p - 1) / ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (p - 1) ℓ
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hpp.one_le
        linarith only [hcast, hsub]
      have h2 : (p - 1 : ℝ) / (ℓ : ℝ) ≤ (2 * (X : ℝ)) / z := by
        have hp1_le : (p : ℝ) - 1 ≤ 2 * (X : ℝ) := by
          have hp2X : (p : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hle2X
          linarith only [hp2X]
        exact div_le_div₀ (by positivity) hp1_le (by linarith only [hz1]) hℓ_ge_z
      have h3 : (2 * (X : ℝ)) / z = 2 * (X : ℝ) ^ (79 / 100 : ℝ) := by
        dsimp only [z]; rw [mul_div_assoc]; congr 1
        rw [div_eq_iff (Real.rpow_pos_of_pos hXpos _).ne', ← Real.rpow_add hXpos]; norm_num
      linarith only [h1, h2, h3, hK4_gt]
    have hdiv_nat : (p - 1) / ℓ < K ^ 4 := by exact_mod_cast hdiv_lt
    exact lt_of_lt_of_le hdiv_nat hK4_le_G
  have hodd_gt12 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (p - 1) → 12 < ℓ := fun ℓ hℓp hℓ2 hℓdvd => by
    have : (12 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le h12_lt_z (hodd_ge_z ℓ hℓp hℓ2 hℓdvd)
    exact_mod_cast this
  obtain ⟨t, ht13, hord⟩ :=
    exists_primitive_root_of_full_subgroup hpp hp8 hp17 hodd_gt12 hcard4 hfull
  exact ⟨aVal t, Finset.mem_image.mpr ⟨t, ht13, rfl⟩, p, hgtX, hpp, hord⟩

private lemma gupta_murty_of_grh
    (hGRH_ex : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ S : Finset ℕ, S.card ≤ 13 ∧ (∀ a ∈ S, a ≥ 2 ∧ ∀ k : ℕ, k ^ 2 ≠ a) ∧
      ∃ a ∈ S, ∀ N : ℕ, ∃ p : ℕ, p ≥ N ∧ Nat.Prime p ∧
        orderOf (a : ZMod p) = p - 1 := by
  classical
  obtain ⟨C, hC, hGRH⟩ := hGRH_ex
  -- Step 1: Fix sieve error ε and small-prime threshold u₀
  set c0 : ℝ := Real.exp Real.eulerMascheroniConstant * (7 / 36 : ℝ)
  have hc0 : 0 < c0 := by positivity
  set ε : ℝ := min (1 / 74 : ℝ) ((c0 / 2) / (bjsLyapBound + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith [bjsLyapBound_nonneg]))
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_lyap : ε * bjsLyapBound ≤ c0 / 2 := by
    have hb := bjsLyapBound_nonneg
    have h1 := mul_le_mul_of_nonneg_right (min_le_right _ _ : ε ≤ (c0 / 2) / (bjsLyapBound + 1)) hb
    have h2 : (c0 / 2) / (bjsLyapBound + 1) * bjsLyapBound ≤ c0 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    exact h1.trans h2
  obtain ⟨u₀, hu_exp, hMert⟩ := exists_mertens_u0 hε0
  have hu1 : 1 < u₀ := by
    have h1 : (1 : ℝ) < Real.exp 10.1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  obtain ⟨W₀, a₀, hW₀, h8W, hcop_a, ha8, hW_u0, ha_u0, hW_only⟩ := exists_fixed_modulus_residue u₀
  have hWtot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀
  have hlogu_pos : 0 < Real.log u₀ := Real.log_pos hu1
  -- Main-term coefficient c1 > 0 such that main term ≥ c1 * X / log X
  set c1 : ℝ := (c0 / 2) * (1 / (2 * (W₀.totient : ℝ))) * (Real.log u₀ / ((1 + ε) * (21 / 100 : ℝ)))
  have hc1 : 0 < c1 := by positivity
  -- Step 2: Asymptotic thresholds for large X
  have hev_mass : ∀ᶠ X : ℕ in atTop,
      2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ))) ^ 2 ≤
        (X : ℝ) / (2 * (W₀.totient : ℝ)) := by
    have h1 := eventually_log_pow_le_rpow (2 * C * Real.sqrt 2 * 4 * (2 * (W₀.totient : ℝ))) (1 / 2 : ℝ) (by norm_num) 2
    filter_upwards [h1, eventually_ge_atTop (max 16 (4 * W₀))] with X hbd hX
    have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hX
    have hXW : 4 * (W₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlog_le : Real.log (4 * (W₀ : ℝ) * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      have hle : 4 * (W₀ : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
      have hl := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at hl
    have hlog_nn : 0 ≤ Real.log (4 * (W₀ : ℝ) * (X : ℝ)) := by
      apply Real.log_nonneg
      have hW1 : (1 : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast hW₀
      have h1 : (1 : ℝ) ≤ (W₀ : ℝ) * (X : ℝ) := one_le_mul_of_one_le_of_one_le hW1 (by linarith)
      linarith
    have hsq : (Real.log (4 * (W₀ : ℝ) * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlog_le 2; linarith
    have hsqrt2 : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ)]
    have hmulX : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc 2 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ))) ^ 2 * (2 * (W₀.totient : ℝ))
        ≤ (2 * C * Real.sqrt 2 * 4 * (2 * (W₀.totient : ℝ)) * (Real.log (X : ℝ)) ^ 2) * (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hsqrt2]
          have hfac : 0 ≤ 2 * C * Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (W₀.totient : ℝ)) := by positivity
          have := mul_le_mul_of_nonneg_left hsq hfac
          linarith
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = (X : ℝ) := hmulX
  have hev_rem : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (48 / 100 : ℝ) *
        (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) ≤
        (c1 / 4) * (X : ℝ) / Real.log (X : ℝ) := by
    have h1 := eventually_log_pow_le_rpow (4 * C * Real.sqrt 2 * 9 * (4 / c1)) (2 / 100 : ℝ) (by norm_num) 3
    filter_upwards [h1, eventually_ge_atTop (max 16 (4 * W₀))] with X hbd hX
    have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hX
    have hXW : 4 * (W₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hlog_le : Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2) ≤ 3 * Real.log (X : ℝ) := by
      have hle : 4 * (W₀ : ℝ) * (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := by nlinarith [sq_nonneg (X : ℝ)]
      have hl := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at hl
    have hlog_nn : 0 ≤ Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2) := by
      apply Real.log_nonneg
      have hW1 : (1 : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast hW₀
      have h1 : (1 : ℝ) ≤ (W₀ : ℝ) * (X : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hW1 (by nlinarith)
      linarith
    have hsq : (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2 ≤ 9 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlog_le 2; linarith
    have hsqrt2 : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ)]
    have hpow_comb : (X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (2 / 100 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
    rw [le_div_iff₀ hlogX_pos]
    have hstep1 :
        (X : ℝ) ^ (48 / 100 : ℝ) * (4 * C * Real.sqrt (2 * (X : ℝ)) * (Real.log (4 * (W₀ : ℝ) * (X : ℝ) ^ 2)) ^ 2) * Real.log (X : ℝ) ≤
        (c1 / 4) * ((X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
          ((4 * C * Real.sqrt 2 * 9 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3)) := by
      rw [hsqrt2]
      have hfac : 0 ≤ (X : ℝ) ^ (48 / 100 : ℝ) * (4 * C * Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ)) * Real.log (X : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hsq hfac
      have heq : (c1 / 4) * ((X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
          ((4 * C * Real.sqrt 2 * 9 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3)) =
          (X : ℝ) ^ (48 / 100 : ℝ) * (4 * C * Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ)) * Real.log (X : ℝ) *
          (9 * (Real.log (X : ℝ)) ^ 2) := by
        field_simp [hc1.ne']
      linarith
    have hstep2 :
        (c1 / 4) * ((X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
          ((4 * C * Real.sqrt 2 * 9 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3)) ≤
        (c1 / 4) * (X : ℝ) := by
      calc (c1 / 4) * ((X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
              ((4 * C * Real.sqrt 2 * 9 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3))
          ≤ (c1 / 4) * ((X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (2 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (by positivity)
        _ = (c1 / 4) * (X : ℝ) := by rw [hpow_comb]
    exact hstep1.trans hstep2
  have hev_pp : ∀ᶠ X : ℕ in atTop,
      6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 ≤
        (c1 / 4) * (X : ℝ) / Real.log (X : ℝ) := by
    have h1 := eventually_log_pow_le_rpow (6 * Real.sqrt 2 * 4 * (4 / c1)) (1 / 2 : ℝ) (by norm_num) 3
    filter_upwards [h1, eventually_ge_atTop 16] with X hbd hX
    have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hlog_le : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hle : ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by push_cast; nlinarith
      have hl := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at hl
    have hlog_nn : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) := by
      apply Real.log_nonneg; push_cast; linarith
    have hsq : (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlog_le 2; linarith
    have hsqrt2 : Real.sqrt ((2 * X : ℕ) : ℝ) = Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast; rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ)]
    have hpow : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    rw [le_div_iff₀ hlogX_pos]
    have hstep1 :
        6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 * Real.log (X : ℝ) ≤
        (c1 / 4) * ((X : ℝ) ^ (1 / 2 : ℝ) * ((6 * Real.sqrt 2 * 4 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3)) := by
      rw [hsqrt2]
      have hfac : 0 ≤ 6 * Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hsq hfac
      have heq : (c1 / 4) * ((X : ℝ) ^ (1 / 2 : ℝ) * ((6 * Real.sqrt 2 * 4 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3)) =
          6 * Real.sqrt 2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) := by
        field_simp [hc1.ne']
      linarith
    have hstep2 :
        (c1 / 4) * ((X : ℝ) ^ (1 / 2 : ℝ) * ((6 * Real.sqrt 2 * 4 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3)) ≤
        (c1 / 4) * (X : ℝ) := by
      calc (c1 / 4) * ((X : ℝ) ^ (1 / 2 : ℝ) * ((6 * Real.sqrt 2 * 4 * (4 / c1)) * (Real.log (X : ℝ)) ^ 3))
          ≤ (c1 / 4) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (by positivity)
        _ = (c1 / 4) * (X : ℝ) := by rw [hpow]
    exact hstep1.trans hstep2
  have hev_small : ∀ᶠ X : ℕ in atTop,
      (192 : ℝ) * (3 * (X : ℝ) ^ (79 / 400 : ℝ)) ^ 5 <
        ((c1 / 2) * (X : ℝ) / Real.log (X : ℝ)) / Real.log ((2 * X : ℕ) : ℝ) := by
    have h1 := eventually_log_pow_le_rpow (192 * 243 * 2 * (4 / c1)) (5 / 400 : ℝ) (by norm_num) 2
    filter_upwards [h1, eventually_ge_atTop 16] with X hbd hX
    have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hlog2X_pos : 0 < Real.log ((2 * X : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
    have hlog2X_le : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hle : ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by push_cast; nlinarith
      have hl := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at hl
    have hpow5 : (3 * (X : ℝ) ^ (79 / 400 : ℝ)) ^ 5 = 243 * (X : ℝ) ^ (395 / 400 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (79 / 400 : ℝ)) 5, ← Real.rpow_mul hXpos.le]
      norm_num
    have hpow_add : (X : ℝ) ^ (395 / 400 : ℝ) * (X : ℝ) ^ (5 / 400 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    rw [lt_div_iff₀ hlog2X_pos, lt_div_iff₀ hlogX_pos]
    have hmul_log : Real.log ((2 * X : ℕ) : ℝ) * Real.log (X : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by
      nlinarith
    have hstep1 :
        192 * (3 * (X : ℝ) ^ (79 / 400 : ℝ)) ^ 5 * Real.log ((2 * X : ℕ) : ℝ) * Real.log (X : ℝ) ≤
        (c1 / 4) * ((X : ℝ) ^ (395 / 400 : ℝ) * ((192 * 243 * 2 * (4 / c1)) * (Real.log (X : ℝ)) ^ 2)) := by
      rw [hpow5]
      have hfac : 0 ≤ 192 * (243 * (X : ℝ) ^ (395 / 400 : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hmul_log hfac
      have heq : (c1 / 4) * ((X : ℝ) ^ (395 / 400 : ℝ) * ((192 * 243 * 2 * (4 / c1)) * (Real.log (X : ℝ)) ^ 2)) =
          192 * (243 * (X : ℝ) ^ (395 / 400 : ℝ)) * (2 * (Real.log (X : ℝ)) ^ 2) := by
        field_simp [hc1.ne']
      linarith
    have hstep2 :
        (c1 / 4) * ((X : ℝ) ^ (395 / 400 : ℝ) * ((192 * 243 * 2 * (4 / c1)) * (Real.log (X : ℝ)) ^ 2)) ≤
        (c1 / 4) * (X : ℝ) := by
      calc (c1 / 4) * ((X : ℝ) ^ (395 / 400 : ℝ) * ((192 * 243 * 2 * (4 / c1)) * (Real.log (X : ℝ)) ^ 2))
          ≤ (c1 / 4) * ((X : ℝ) ^ (395 / 400 : ℝ) * (X : ℝ) ^ (5 / 400 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (by positivity)
        _ = (c1 / 4) * (X : ℝ) := by rw [hpow_add]
    have hstrict : (c1 / 4) * (X : ℝ) < (c1 / 2) * (X : ℝ) := by nlinarith
    linarith
  have hev_z : ∀ᶠ X : ℕ in atTop, u₀ ≤ (X : ℝ) ^ (21 / 100 : ℝ) ∧ 12 < (X : ℝ) ^ (21 / 100 : ℝ) := by
    have ht : Tendsto (fun x : ℝ => x ^ (21 / 100 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h1 := tendsto_natCast_atTop_atTop.eventually (ht.eventually_ge_atTop (max u₀ 13))
    filter_upwards [h1] with X hX
    exact ⟨le_trans (le_max_left _ _) hX, lt_of_lt_of_le (by norm_num : (12 : ℝ) < 13) (le_trans (le_max_right _ _) hX)⟩
  have hev_all := hev_mass.and (hev_rem.and (hev_pp.and (hev_small.and (hev_z.and (eventually_ge_atTop 100)))))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨X₀, hX₀⟩ := hev_all
  -- Step 3: For every N, construct a prime p ≥ N with some a ∈ S13 a primitive root mod p
  have hex_for_N : ∀ N : ℕ, ∃ a ∈ S13, ∃ p : ℕ, p ≥ N ∧ Nat.Prime p ∧ orderOf (a : ZMod p) = p - 1 := by
    intro N
    let X : ℕ := max N X₀
    obtain ⟨hmass_e, hrem_e, hpp_e, hsmall_e, ⟨hu_le_z, h12_lt_z⟩, hX100⟩ := hX₀ X (le_max_right N X₀)
    obtain ⟨a, haS, p, hgtX, hpp, hord⟩ :=
      exists_primroot_in_dyadic hC hGRH rfl hε0 hε74 hε_lyap hu1 hW₀ h8W hcop_a ha8
        hW_u0 ha_u0 hW_only rfl (hMert W₀ ((X : ℝ) ^ (21 / 100 : ℝ)) hW_u0)
        hX100 hu_le_z h12_lt_z hmass_e hrem_e hpp_e hsmall_e
    have hNX : N ≤ X := le_max_left N X₀
    exact ⟨a, haS, p, by omega, hpp, hord⟩
  -- Step 5: Finite pigeonhole over S13
  refine ⟨S13, S13_card_le, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨aVal_ge_two t, aVal_not_sq t⟩
  · by_contra hnone
    push Not at hnone
    choose bound hbound using hnone
    let f : ℕ → ℕ := fun a => if h : a ∈ S13 then bound a h else 0
    let Nmax : ℕ := (S13.sup f) + 1
    obtain ⟨a, haS, p, hpN, hpp, hord⟩ := hex_for_N Nmax
    have hle_sup : bound a haS ≤ S13.sup f := by
      have h1 : f a ≤ S13.sup f := Finset.le_sup haS
      simpa [f, haS] using h1
    exact hbound a haS p (by omega) hpp hord

end GuptaMurtyProof

theorem Conjectures.Goldbach.GuptaMurty1984ArtinPrimitiveRootFiniteSet : (letI := Classical.propDecidable;
∃ S : Finset ℕ, S.card ≤ 13 ∧ (∀ a ∈ S, a ≥ 2 ∧ ∀ k : ℕ, k ^ 2 ≠ a) ∧
  ∃ a ∈ S, ∀ N : ℕ, ∃ p : ℕ, p ≥ N ∧ Nat.Prime p ∧
    orderOf (a : ZMod p) = p - 1) :=
  GuptaMurtyProof.gupta_murty_of_grh (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
