import Mathlib
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

open Finset

namespace Conjectures.Goldbach.Burgess1962LeastPrimitiveRootQuarterAux

open scoped Classical

section chars

variable {p : ℕ} [Fact p.Prime]

noncomputable def T (K : Subgroup (ZMod p)ˣ) (χ : DirichletCharacter ℂ p) : ℂ :=
  ∑ a : K, χ ((((a : (ZMod p)ˣ) : ZMod p))⁻¹)

lemma sum_T_mul (K : Subgroup (ZMod p)ˣ) (b : ZMod p) :
    ∑ χ : DirichletCharacter ℂ p, T K χ * χ b =
      (p.totient : ℂ) * (if ∃ a ∈ K, ((a : (ZMod p)ˣ) : ZMod p) = b then 1 else 0) := by
  unfold T
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ a : K, ∑ χ : DirichletCharacter ℂ p, χ ((((a : (ZMod p)ˣ) : ZMod p))⁻¹) * χ b =
      if ((a : (ZMod p)ˣ) : ZMod p) = b then (p.totient : ℂ) else 0 := by
    intro a
    exact DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := p)
      (a := ((a : (ZMod p)ˣ) : ZMod p)) (Units.isUnit _) b
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  split_ifs with h
  · obtain ⟨a, ha, hab⟩ := h
    rw [mul_one, Finset.sum_eq_single (⟨a, ha⟩ : K)]
    · simp [hab]
    · intro c _ hc
      rw [ite_eq_right_iff]
      intro h'
      exfalso
      apply hc
      apply Subtype.ext
      apply Units.ext
      show ((c : (ZMod p)ˣ) : ZMod p) = (a : ZMod p)
      rw [h', ← hab]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [mul_zero]
    apply Finset.sum_eq_zero
    intro c _
    rw [ite_eq_right_iff]
    intro h'
    exact absurd ⟨(c : (ZMod p)ˣ), c.2, h'⟩ h

lemma T_eq (K : Subgroup (ZMod p)ˣ) (χ : DirichletCharacter ℂ p) :
    T K χ = 0 ∨ T K χ = (Nat.card K : ℂ) := by
  by_cases h : ∀ a : K, χ ((a : (ZMod p)ˣ) : ZMod p) = 1
  · right
    unfold T
    have h2 : ∀ a : K, χ ((((a : (ZMod p)ˣ) : ZMod p))⁻¹) = 1 := by
      intro a
      have h1 := h a⁻¹
      rw [← h1]
      congr 1
      rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
    rw [Finset.sum_congr rfl (fun a _ => h2 a)]
    simp [Nat.card_eq_fintype_card]
  · left
    obtain ⟨a₀, ha₀⟩ := not_forall.mp h
    unfold T
    have hre : ∑ a : K, χ ((((a : (ZMod p)ˣ) : ZMod p))⁻¹) =
        ∑ a : K, χ (((((a₀⁻¹ * a : K) : (ZMod p)ˣ) : ZMod p))⁻¹) :=
      (Fintype.sum_equiv (Equiv.mulLeft a₀⁻¹) _ _ (fun a => rfl)).symm
    have hfac : ∀ a : K, χ (((((a₀⁻¹ * a : K) : (ZMod p)ˣ) : ZMod p))⁻¹) =
        χ ((a₀ : (ZMod p)ˣ) : ZMod p) * χ ((((a : (ZMod p)ˣ) : ZMod p))⁻¹) := by
      intro a
      rw [← map_mul]
      congr 1
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        mul_inv, inv_inv]
    rw [Finset.sum_congr rfl (fun a _ => hfac a), ← Finset.mul_sum] at hre
    have h0 : (1 - χ ((a₀ : (ZMod p)ˣ) : ZMod p)) *
        ∑ a : K, χ ((((a : (ZMod p)ˣ) : ZMod p))⁻¹) = 0 := by
      rw [sub_mul, one_mul, ← hre, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm ha₀
    · exact h1

lemma sum_norm_T (K : Subgroup (ZMod p)ˣ) :
    ∑ χ : DirichletCharacter ℂ p, ‖T K χ‖ = (p.totient : ℝ) := by
  have h1 : ∀ χ : DirichletCharacter ℂ p, ‖T K χ‖ = (T K χ).re := by
    intro χ
    rcases T_eq K χ with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun χ _ => h1 χ), ← Complex.re_sum]
  have h2 := sum_T_mul K (1 : ZMod p)
  have h3 : ∑ χ : DirichletCharacter ℂ p, T K χ = (p.totient : ℂ) := by
    have h4 : ∀ χ : DirichletCharacter ℂ p, T K χ * χ 1 = T K χ := by
      intro χ
      simp
    rw [Finset.sum_congr rfl (fun χ _ => h4 χ)] at h2
    rw [h2]
    simp
  rw [h3]
  simp

lemma count_subgroup (K : Subgroup (ZMod p)ˣ) (X : ℕ) (hX : X < p) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod p)‖ ≤ E) :
    |(p.totient : ℝ) * (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ∃ a ∈ K, ((a : (ZMod p)ˣ) : ZMod p) = (n : ZMod p))).card : ℝ)
        - (Nat.card K : ℝ) * X| ≤ (p.totient : ℝ) * E := by
  have hp : p.Prime := Fact.out
  set S : DirichletCharacter ℂ p → ℂ := fun χ => ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod p) with hS
  have key : ((p.totient : ℂ) * (((Finset.Icc 1 X).filter (fun n : ℕ =>
      ∃ a ∈ K, ((a : (ZMod p)ˣ) : ZMod p) = (n : ZMod p))).card : ℂ)) =
      ∑ χ : DirichletCharacter ℂ p, T K χ * S χ := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    simp only [hS, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [sum_T_mul K (n : ZMod p)]
  have hS1 : S 1 = (X : ℂ) := by
    simp only [hS]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ))]
    · simp
    · intro n hn
      rw [Finset.mem_Icc] at hn
      apply MulChar.one_apply
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hT1 : T K 1 = (Nat.card K : ℂ) := by
    unfold T
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ))]
    · simp [Nat.card_eq_fintype_card]
    · intro a _
      apply MulChar.one_apply
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero (Units.ne_zero _))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ p)),
    hS1, hT1] at key
  have hreal : (((p.totient : ℝ) * (((Finset.Icc 1 X).filter (fun n : ℕ =>
      ∃ a ∈ K, ((a : (ZMod p)ˣ) : ZMod p) = (n : ZMod p))).card : ℝ)
      - (Nat.card K : ℝ) * X : ℝ) : ℂ) =
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), T K χ * S χ := by
    push_cast
    rw [key]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal]
  calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), T K χ * S χ‖
      ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), ‖T K χ * S χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), ‖T K χ‖ * E := by
        apply Finset.sum_le_sum
        intro χ hχ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hE χ (Finset.ne_of_mem_erase hχ)) (norm_nonneg _)
    _ ≤ ∑ χ : DirichletCharacter ℂ p, ‖T K χ‖ * E := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ _
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => norm_nonneg _)
        · exact hE0
    _ = (p.totient : ℝ) * E := by rw [← Finset.sum_mul, sum_norm_T]

noncomputable def Kl (p : ℕ) [Fact p.Prime] (l : ℕ) : Subgroup (ZMod p)ˣ :=
  (powMonoidHom ((p - 1) / l)).ker

lemma mem_Kl (l : ℕ) (u : (ZMod p)ˣ) : u ∈ Kl p l ↔ u ^ ((p - 1) / l) = 1 := by
  simp [Kl, MonoidHom.mem_ker]

noncomputable def KS (p : ℕ) [Fact p.Prime] (S : Finset ℕ) : Subgroup (ZMod p)ˣ :=
  ⨅ l ∈ S, Kl p l

lemma mem_KS (S : Finset ℕ) (u : (ZMod p)ˣ) :
    u ∈ KS p S ↔ ∀ l ∈ S, u ^ ((p - 1) / l) = 1 := by
  simp [KS, Subgroup.mem_iInf, mem_Kl]

lemma incl_excl (PF : Finset ℕ) (u : (ZMod p)ˣ) :
    ∑ S ∈ PF.powerset, (-1 : ℝ) ^ S.card * (if u ∈ KS p S then 1 else 0) =
      if ∀ l ∈ PF, u ^ ((p - 1) / l) ≠ 1 then 1 else 0 := by
  have h1 : ∀ S : Finset ℕ, (if u ∈ KS p S then (1:ℝ) else 0) =
      ∏ l ∈ S, (if u ^ ((p - 1) / l) = 1 then (1:ℝ) else 0) := by
    intro S
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    simp [mem_KS]
  have h2 : ∏ l ∈ PF, ((-(if u ^ ((p - 1) / l) = 1 then (1:ℝ) else 0)) + 1) =
      ∑ S ∈ PF.powerset, (∏ l ∈ S, -(if u ^ ((p - 1) / l) = 1 then (1:ℝ) else 0)) *
        ∏ l ∈ PF \ S, (1:ℝ) := Finset.prod_add _ _ _
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at h2
  simp_rw [h1]
  rw [← h2]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro l hl
    simp [h l hl]
  · simp only [not_forall, not_not, exists_prop] at h
    obtain ⟨l, hl, hl1⟩ := h
    exact Finset.prod_eq_zero hl (by simp [hl1])

lemma le_totient_mul (m : ℕ) : m ≤ m.totient * 2 ^ m.primeFactors.card := by
  have h1 := Nat.totient_mul_prod_primeFactors m
  have h2 : ∏ q ∈ m.primeFactors, q ≤ 2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro q hq
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega
  have h3 : 0 < ∏ q ∈ m.primeFactors, (q - 1) := Finset.prod_pos (fun q hq => by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega)
  have h4 : m * ∏ q ∈ m.primeFactors, (q - 1) ≤
      (m.totient * 2 ^ m.primeFactors.card) * ∏ q ∈ m.primeFactors, (q - 1) := by
    calc m * ∏ q ∈ m.primeFactors, (q - 1) = m.totient * ∏ q ∈ m.primeFactors, q := h1.symm
      _ ≤ m.totient * (2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h4 h3

lemma cond_of_orderOf (n : ℕ) (u : (ZMod p)ˣ) (hu : (u : ZMod p) = (n : ZMod p))
    (ho : orderOf u = p - 1) (hp2 : 2 ≤ p) :
    ∀ d ∈ Finset.Icc 1 (p - 2), (n ^ d) % p ≠ 1 := by
  intro d hd h
  rw [Finset.mem_Icc] at hd
  have h1 : u ^ d = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu, Units.val_one]
    have h2 : ((n ^ d % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]
    rw [ZMod.natCast_mod] at h2
    simpa using h2
  have h3 := orderOf_dvd_of_pow_eq_one h1
  rw [ho] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

lemma exists_gen (X : ℕ) (hX : X < p) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod p)‖ ≤ E)
    (hbig : (4:ℝ) ^ (p - 1).primeFactors.card * E < X) :
    ∃ n ∈ Finset.Icc 1 X, ∃ u : (ZMod p)ˣ, (u : ZMod p) = (n : ZMod p) ∧ orderOf u = p - 1 := by
  by_contra hcon0
  have hcon : ∀ n ∈ Finset.Icc 1 X, ∀ u : (ZMod p)ˣ, (u : ZMod p) = (n : ZMod p) →
      orderOf u ≠ p - 1 := fun n hn u hu ho => hcon0 ⟨n, hn, u, hu, ho⟩
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  set PF := (p - 1).primeFactors with hPF
  set c : Finset ℕ → ℝ := fun S => (((Finset.Icc 1 X).filter (fun n : ℕ =>
      ∃ a ∈ KS p S, ((a : (ZMod p)ˣ) : ZMod p) = (n : ZMod p))).card : ℝ) with hc
  have hsum0 : ∑ S ∈ PF.powerset, (-1:ℝ) ^ S.card * c S = 0 := by
    have h1 : ∀ S, c S = ∑ n ∈ Finset.Icc 1 X,
        (if ∃ a ∈ KS p S, ((a : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) then (1:ℝ) else 0) := by
      intro S
      exact (Finset.sum_boole _ _).symm
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hcop : Nat.Coprime n p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    have hun : ((ZMod.unitOfCoprime n hcop : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) :=
      ZMod.coe_unitOfCoprime n hcop
    have h2 : ∀ S : Finset ℕ, (∃ a ∈ KS p S, ((a : (ZMod p)ˣ) : ZMod p) = (n : ZMod p)) ↔
        ZMod.unitOfCoprime n hcop ∈ KS p S := by
      intro S
      constructor
      · rintro ⟨a, ha, hab⟩
        have : a = ZMod.unitOfCoprime n hcop := Units.ext (hab.trans hun.symm)
        rwa [← this]
      · intro h
        exact ⟨_, h, hun⟩
    simp_rw [h2]
    rw [incl_excl PF (ZMod.unitOfCoprime n hcop), ite_eq_right_iff]
    intro hall
    exfalso
    have ho : orderOf (ZMod.unitOfCoprime n hcop) = p - 1 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (ZMod.units_pow_card_sub_one_eq_one p _)
      intro q hq hqd
      exact hall q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)
    exact hcon n (Finset.mem_Icc.mpr hn) _ hun ho
  have hmain : (((p - 1).totient : ℕ) : ℝ) ≤
      ∑ S ∈ PF.powerset, (-1:ℝ) ^ S.card * (Nat.card (KS p S) : ℝ) := by
    have h1 : ∀ S : Finset ℕ, (Nat.card (KS p S) : ℝ) =
        ∑ u : (ZMod p)ˣ, (if u ∈ KS p S then (1:ℝ) else 0) := by
      intro S
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [incl_excl PF]
    rw [Finset.sum_boole]
    have h2 : (Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = p - 1)).card =
        (p - 1).totient := by
      apply IsCyclic.card_orderOf_eq_totient
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [← h2]
    norm_cast
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro l hl
    have hlp := Nat.prime_of_mem_primeFactors hl
    have hld := Nat.dvd_of_mem_primeFactors hl
    apply pow_ne_one_of_lt_orderOf
    · exact (Nat.div_pos (Nat.le_of_dvd (by omega) hld) hlp.pos).ne'
    · rw [hu]
      exact Nat.div_lt_self (by omega) hlp.one_lt
  have hper : ∀ S ∈ PF.powerset, (-1:ℝ) ^ S.card * (Nat.card (KS p S) : ℝ) * X
      - (p.totient : ℝ) * E ≤ (p.totient : ℝ) * ((-1:ℝ) ^ S.card * c S) := by
    intro S _
    have h := abs_le.mp (count_subgroup (KS p S) X hX E hE0 hE)
    have h' : -((p.totient : ℝ) * E) ≤ (p.totient : ℝ) * c S - (Nat.card (KS p S) : ℝ) * X ∧
        (p.totient : ℝ) * c S - (Nat.card (KS p S) : ℝ) * X ≤ (p.totient : ℝ) * E := h
    rcases neg_one_pow_eq_or ℝ S.card with h1 | h1 <;> rw [h1] <;> linarith [h'.1, h'.2]
  have htot : ∑ S ∈ PF.powerset, (p.totient : ℝ) * ((-1:ℝ) ^ S.card * c S) = 0 := by
    rw [← Finset.mul_sum, hsum0, mul_zero]
  have hge := Finset.sum_le_sum hper
  rw [htot, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powerset, ← Finset.sum_mul,
    nsmul_eq_mul] at hge
  have hφ : (p.totient : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.totient_prime hp]
  have hP : (0:ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this
  have hw : ((p - 1 : ℕ) : ℝ) ≤ (((p - 1).totient : ℕ) : ℝ) * (2:ℝ) ^ PF.card := by
    exact_mod_cast le_totient_mul (p - 1)
  have h4 : (4:ℝ) ^ PF.card = (2:ℝ) ^ PF.card * (2:ℝ) ^ PF.card := by
    rw [← mul_pow]
    norm_num
  rw [h4] at hbig
  rw [hφ] at hge
  push_cast at hge
  have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hw0 : (0:ℝ) < (2:ℝ) ^ PF.card := by positivity
  have ha0 : (0:ℝ) ≤ (((p - 1).totient : ℕ) : ℝ) := Nat.cast_nonneg _
  have s1 : (((p - 1).totient : ℕ) : ℝ) * X ≤ (2:ℝ) ^ PF.card * (((p - 1 : ℕ) : ℝ) * E) := by
    have := mul_le_mul_of_nonneg_right hmain hX0
    linarith
  have s2 : ((p - 1 : ℕ) : ℝ) * X ≤ (((p - 1).totient : ℕ) : ℝ) * (2:ℝ) ^ PF.card * X :=
    mul_le_mul_of_nonneg_right hw hX0
  have s3 : (((p - 1).totient : ℕ) : ℝ) * (2:ℝ) ^ PF.card * X ≤
      (2:ℝ) ^ PF.card * ((2:ℝ) ^ PF.card * (((p - 1 : ℕ) : ℝ) * E)) := by
    have := mul_le_mul_of_nonneg_left s1 hw0.le
    linarith
  have s4 : ((p - 1 : ℕ) : ℝ) * ((2:ℝ) ^ PF.card * (2:ℝ) ^ PF.card * E) <
      ((p - 1 : ℕ) : ℝ) * X := mul_lt_mul_of_pos_left hbig hP
  linarith

end chars

lemma pow_omega_le (b : ℝ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → b ^ m.primeFactors.card ≤ C * (m : ℝ) ^ δ := by
  obtain ⟨T, hT⟩ := exists_nat_ge (b ^ (1 / δ))
  refine ⟨b ^ T, by positivity, ?_⟩
  intro m hm
  have hb0 : (0:ℝ) ≤ b := by linarith
  have hterm : ∀ q ∈ m.primeFactors, b ≤ (if q < T then b else 1) * (q : ℝ) ^ δ := by
    intro q hq
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have hq1 : (1:ℝ) ≤ (q:ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ.le
    split_ifs with h
    · nlinarith
    · rw [one_mul]
      have hTq : (T:ℝ) ≤ q := by exact_mod_cast (not_lt.mp h)
      calc b = (b ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hb0, one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
        _ ≤ (q:ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (hT.trans hTq) hδ.le
  calc b ^ m.primeFactors.card = ∏ q ∈ m.primeFactors, b := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ m.primeFactors, ((if q < T then b else 1) * (q : ℝ) ^ δ) :=
        Finset.prod_le_prod₀ (fun q _ => hb0) hterm
    _ = (∏ q ∈ m.primeFactors, (if q < T then b else 1)) * ∏ q ∈ m.primeFactors, (q : ℝ) ^ δ :=
        Finset.prod_mul_distrib
    _ ≤ b ^ T * (m : ℝ) ^ δ := by
        apply mul_le_mul
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          apply pow_le_pow_right₀ hb
          calc (m.primeFactors.filter (fun q => q < T)).card ≤ (Finset.range T).card :=
                Finset.card_le_card (by
                  intro q hq
                  simp only [Finset.mem_filter] at hq
                  exact Finset.mem_range.mpr hq.2)
            _ = T := Finset.card_range T
        · rw [Real.finsetProd_rpow _ _ (fun q _ => by positivity)]
          apply Real.rpow_le_rpow (by positivity) _ hδ.le
          have h1 : ∏ q ∈ m.primeFactors, q ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
          have h2 : ((∏ q ∈ m.primeFactors, q : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_prod] at h2
          exact h2
        · exact Finset.prod_nonneg (fun q _ => by positivity)
        · positivity

theorem main
    (hBurg : ∀ (r : ℕ) (ε : ℝ), 1 ≤ r → 0 < ε → ∃ C_B : ℝ, 0 < C_B ∧ ∀ (q : ℕ) [NeZero q],
      Nat.Prime q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (M N : ℕ), 1 ≤ N →
      ‖Finset.sum (Finset.Icc (M + 1) (M + N)) (fun n => χ (n : ZMod q))‖ ≤
        C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C_pr : ℝ, 0 < C_pr ∧
        ∀ p : ℕ, 2 ≤ p → p.Prime →
          ∃ g : ℕ,
            1 ≤ g ∧ g < p ∧
            (g : ℝ) ≤ C_pr * ((p : ℝ) ^ ((1 : ℝ) / 4 + ε)) ∧
            (∀ d ∈ Finset.Icc 1 (p - 2), (g ^ d) % p ≠ 1) := by
  intro ε hε
  obtain ⟨r0, hr0⟩ := exists_nat_ge (1 / ε)
  set r : ℕ := r0 + 1 with hr
  have hr1 : 1 ≤ r := by omega
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hr0' : (0:ℝ) < r := by linarith
  have hrε : 1 / (r:ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (r:ℝ) := by
      rw [hr]
      push_cast
      linarith
    rw [div_le_iff₀ hr0']
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  obtain ⟨CB, hCB, hB⟩ := hBurg r (ε / (4 * r)) hr1 (by positivity)
  obtain ⟨CD, hCD, hD⟩ := pow_omega_le ((4:ℝ) ^ (r:ℝ))
    (Real.one_le_rpow (by norm_num) (by linarith)) (ε / 4) (by linarith)
  set A : ℝ := CD * CB ^ (r:ℝ) with hA
  have hCBr : 0 < CB ^ (r:ℝ) := Real.rpow_pos_of_pos hCB _
  have hA0 : 0 < A := by positivity
  refine ⟨A + 2, by linarith, ?_⟩
  intro p hp2 hp
  have hfact : Fact p.Prime := ⟨hp⟩
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < p := by linarith
  have hpe : (1:ℝ) ≤ (p:ℝ) ^ ((1:ℝ) / 4 + ε) := Real.one_le_rpow (by linarith) (by linarith)
  set Y : ℝ := (A + 2) * (p:ℝ) ^ ((1:ℝ) / 4 + ε) with hY
  by_cases hcase : (p:ℝ) - 1 ≤ Y
  · obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have ho : orderOf u = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hval := ZMod.val_lt (u : ZMod p)
    refine ⟨(u : ZMod p).val, ?_, hval, ?_,
      cond_of_orderOf _ u (ZMod.natCast_zmod_val _).symm ho hp2⟩
    · have h0 : (u : ZMod p).val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero]
        exact u.ne_zero
      omega
    · have h1 : (u : ZMod p).val ≤ p - 1 := by omega
      have h2 : (((u : ZMod p).val : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      linarith
  · have hcase' : Y < (p:ℝ) - 1 := not_le.mp hcase
    set X : ℕ := ⌊Y⌋₊ with hXdef
    have hY2 : 2 ≤ Y := by nlinarith
    have hXle : (X:ℝ) ≤ Y := Nat.floor_le (by linarith)
    have hXgt : Y - 1 < X := Nat.sub_one_lt_floor Y
    have hX1 : 1 ≤ X := by
      have h1 : (0:ℝ) < X := by linarith
      have h2 : 0 < X := by exact_mod_cast h1
      omega
    have hXp : X < p := by
      have h1 : (X:ℝ) < p := by linarith
      exact_mod_cast h1
    have hXpos : (0:ℝ) < X := by exact_mod_cast hX1
    set θ : ℝ := ((r:ℝ) + 1) / (4 * (r:ℝ) ^ 2) + ε / (4 * r) with hθ
    set E : ℝ := CB * (X:ℝ) ^ (1 - 1 / (r:ℝ)) * (p:ℝ) ^ θ with hE
    have hE0 : 0 ≤ E := by positivity
    have hEb : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod p)‖ ≤ E := by
      intro χ hχ
      have h := hB p hp χ hχ 0 X hX1
      rw [zero_add, zero_add] at h
      exact h
    have hbig : (4:ℝ) ^ (p - 1).primeFactors.card * E < X := by
      set w : ℕ := (p - 1).primeFactors.card with hw
      set B : ℝ := (4:ℝ) ^ w * CB * (p:ℝ) ^ θ with hBdef
      have hB0 : 0 < B := by positivity
      have h4 : ((4:ℝ) ^ w) ^ (r:ℝ) ≤ CD * (p:ℝ) ^ (ε / 4) := by
        have e1 : ((4:ℝ) ^ w) ^ (r:ℝ) = ((4:ℝ) ^ (r:ℝ)) ^ w := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [e1]
        have h := hD (p - 1) (by omega)
        refine h.trans ?_
        have h5 : ((p - 1 : ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast Nat.sub_le p 1
        have h6 : ((p - 1 : ℕ) : ℝ) ^ (ε / 4) ≤ (p:ℝ) ^ (ε / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h5 (by linarith)
        exact mul_le_mul_of_nonneg_left h6 hCD.le
      have hθr : θ * r ≤ 1 / 4 + ε / 2 := by
        have e : θ * r = 1 / 4 + (1 / (r:ℝ)) / 4 + ε / 4 := by
          rw [hθ]
          field_simp
        rw [e]
        linarith
      have hBr : B ^ (r:ℝ) < X := by
        have e2 : B ^ (r:ℝ) = ((4:ℝ) ^ w) ^ (r:ℝ) * CB ^ (r:ℝ) * (p:ℝ) ^ (θ * r) := by
          rw [hBdef, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hCB.le, ← Real.rpow_mul hp0.le]
        have h5 : (p:ℝ) ^ (θ * r) ≤ (p:ℝ) ^ (1 / 4 + ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hθr
        have h6 : (p:ℝ) ^ (ε / 4) * (p:ℝ) ^ (1 / 4 + ε / 2) ≤ (p:ℝ) ^ ((1:ℝ) / 4 + ε) := by
          rw [← Real.rpow_add hp0]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h7 : (0:ℝ) ≤ ((4:ℝ) ^ w) ^ (r:ℝ) := by positivity
        have h8 : (0:ℝ) < (p:ℝ) ^ (θ * r) := Real.rpow_pos_of_pos hp0 _
        have h9 : (0:ℝ) < (p:ℝ) ^ (ε / 4) := Real.rpow_pos_of_pos hp0 _
        calc B ^ (r:ℝ) = ((4:ℝ) ^ w) ^ (r:ℝ) * CB ^ (r:ℝ) * (p:ℝ) ^ (θ * r) := e2
          _ ≤ (CD * (p:ℝ) ^ (ε / 4)) * CB ^ (r:ℝ) * (p:ℝ) ^ (1 / 4 + ε / 2) := by
              apply mul_le_mul _ h5 h8.le (by positivity)
              exact mul_le_mul_of_nonneg_right h4 hCBr.le
          _ = A * ((p:ℝ) ^ (ε / 4) * (p:ℝ) ^ (1 / 4 + ε / 2)) := by
              rw [hA]
              ring
          _ ≤ A * (p:ℝ) ^ ((1:ℝ) / 4 + ε) := mul_le_mul_of_nonneg_left h6 hA0.le
          _ < Y - 1 := by
              rw [hY]
              nlinarith
          _ < X := hXgt
      have hBlt : B < (X:ℝ) ^ (1 / (r:ℝ)) := by
        have h := Real.rpow_lt_rpow (Real.rpow_nonneg hB0.le _) hBr
          (show (0:ℝ) < 1 / (r:ℝ) by positivity)
        rwa [← Real.rpow_mul hB0.le, mul_one_div_cancel hr0'.ne', Real.rpow_one] at h
      have hsplit : (X:ℝ) ^ (1 / (r:ℝ)) * (X:ℝ) ^ (1 - 1 / (r:ℝ)) = X := by
        rw [← Real.rpow_add hXpos]
        simp
      calc (4:ℝ) ^ w * E = B * (X:ℝ) ^ (1 - 1 / (r:ℝ)) := by
            rw [hE, hBdef]
            ring
        _ < (X:ℝ) ^ (1 / (r:ℝ)) * (X:ℝ) ^ (1 - 1 / (r:ℝ)) :=
            mul_lt_mul_of_pos_right hBlt (Real.rpow_pos_of_pos hXpos _)
        _ = X := hsplit
    obtain ⟨n, hn, u, hu, ho⟩ := exists_gen X hXp E hE0 hEb hbig
    rw [Finset.mem_Icc] at hn
    refine ⟨n, hn.1, lt_of_le_of_lt hn.2 hXp, ?_, cond_of_orderOf n u hu ho hp2⟩
    calc (n:ℝ) ≤ X := by exact_mod_cast hn.2
      _ ≤ Y := hXle

end Conjectures.Goldbach.Burgess1962LeastPrimitiveRootQuarterAux

theorem Conjectures.Goldbach.Burgess1962LeastPrimitiveRootQuarter : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C_pr : ℝ, 0 < C_pr ∧
    ∀ p : ℕ, 2 ≤ p → p.Prime →
      ∃ g : ℕ,
        1 ≤ g ∧ g < p ∧
        (g : ℝ) ≤ C_pr * ((p : ℝ) ^ ((1 : ℝ) / 4 + ε)) ∧
        (∀ d ∈ Finset.Icc 1 (p - 2), (g ^ d) % p ≠ 1)) := by
  exact Conjectures.Goldbach.Burgess1962LeastPrimitiveRootQuarterAux.main
    Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.2.1
