import Mathlib

namespace ShiftTwoCharGap

open Finset

private def IsChar (m : ℕ) (χ : ℕ → ℂ) : Prop :=
  χ 1 = 1 ∧ (∀ x, Nat.Coprime x m → χ x ≠ 0) ∧
  (∀ x y, Nat.Coprime x m → Nat.Coprime y m → χ (x * y) = χ x * χ y) ∧
  (∀ x y, Nat.Coprime x m → Nat.ModEq m x y → χ x = χ y)

private def RSet (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun x => Nat.Coprime (x * (x + 2)) m)

private noncomputable def avg (m : ℕ) (χ : ℕ → ℂ) : ℂ :=
  (∑ x ∈ RSet m, χ (x + 2) / χ x) / (RSet m).card

private def kChar (d x : ℕ) : ℂ :=
  if x % d = 1 then (1 : ℂ) else -1

private def EqOnCop (m : ℕ) (χ f : ℕ → ℂ) : Prop :=
  ∀ x, Nat.Coprime x m → χ x = f x

/-! ### Basic character properties -/

private lemma isChar_pow {m : ℕ} {χ : ℕ → ℂ} (hχ : IsChar m χ) {x : ℕ} (hx : Nat.Coprime x m) :
    ∀ n : ℕ, χ (x ^ n) = (χ x) ^ n
  | 0 => by simp [hχ.1]
  | n + 1 => by
      rw [pow_succ, pow_succ, hχ.2.2.1 (x ^ n) x (hx.pow_left n) hx, isChar_pow hχ hx n]

private lemma isChar_norm_eq_one {m : ℕ} (hm : 1 ≤ m) {χ : ℕ → ℂ} (hχ : IsChar m χ)
    {x : ℕ} (hx : Nat.Coprime x m) : ‖χ x‖ = 1 := by
  have htot : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hmod : x ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hx
  have h1 : χ (x ^ m.totient) = 1 := by
    rw [hχ.2.2.2 (x ^ m.totient) 1 (hx.pow_left _) hmod, hχ.1]
  rw [isChar_pow hχ hx m.totient] at h1
  have hnorm : ‖χ x‖ ^ m.totient = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hnn : 0 ≤ ‖χ x‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ x‖ ^ m.totient < 1 ^ m.totient := pow_lt_pow_left₀ hlt hnn (by omega)
    simp at this
    linarith
  · have : 1 ^ m.totient < ‖χ x‖ ^ m.totient := pow_lt_pow_left₀ hgt zero_le_one (by omega)
    simp at this
    linarith

private lemma coprime_of_modEq {m x y : ℕ} (hx : Nat.Coprime x m) (hmod : x ≡ y [MOD m]) :
    Nat.Coprime y m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ← hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hx

private lemma zmod4_unit_cases (v : ZMod 4) (hv : IsUnit v) : v = 1 ∨ v = 3 := by
  have hc : Nat.Coprime v.val 4 := (ZMod.isUnit_iff_coprime v.val 4).mp (by simpa using hv)
  have hlt : v.val < 4 := ZMod.val_lt v
  have hne : v.val % 2 ≠ 0 := fun h0 => by
    have h1 : 2 ∣ Nat.gcd v.val 4 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
    rw [hc.gcd_eq_one] at h1; omega
  have h13 : v.val = 1 ∨ v.val = 3 := by omega
  rcases h13 with h1 | h3
  · left; rw [← ZMod.natCast_zmod_val v, h1]; rfl
  · right; rw [← ZMod.natCast_zmod_val v, h3]; rfl

/-! ### Lift to `(ZMod m)ˣ →* ℂ` and subgroup character orthogonality -/

private noncomputable def toUnitsHom {m : ℕ} [NeZero m] {χ : ℕ → ℂ} (hχ : IsChar m χ) :
    (ZMod m)ˣ →* ℂ where
  toFun u := χ (u : ZMod m).val
  map_one' := by
    have h1 : ((1 : (ZMod m)ˣ) : ZMod m).val ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    have hcop : Nat.Coprime ((1 : (ZMod m)ˣ) : ZMod m).val m := ZMod.val_coe_unit_coprime 1
    rw [hχ.2.2.2 _ 1 hcop h1, hχ.1]
  map_mul' u v := by
    have hu : Nat.Coprime (u : ZMod m).val m := ZMod.val_coe_unit_coprime u
    have hv : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
    have huv : Nat.Coprime ((u * v : (ZMod m)ˣ) : ZMod m).val m := ZMod.val_coe_unit_coprime (u * v)
    have hmod : ((u * v : (ZMod m)ˣ) : ZMod m).val ≡ (u : ZMod m).val * (v : ZMod m).val [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    rw [hχ.2.2.2 _ _ huv hmod, hχ.2.2.1 _ _ hu hv]

private lemma toUnitsHom_eq_of_nat {m : ℕ} [NeZero m] {χ : ℕ → ℂ} (hχ : IsChar m χ)
    {x : ℕ} {u : (ZMod m)ˣ} (hx : (u : ZMod m) = (x : ZMod m)) :
    toUnitsHom hχ u = χ x := by
  have hu : Nat.Coprime (u : ZMod m).val m := ZMod.val_coe_unit_coprime u
  have hmod : (u : ZMod m).val ≡ x [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hx]
  exact hχ.2.2.2 _ _ hu hmod

private lemma sum_subgroup_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (f : G →* ℂ)
    (hne : ∃ h ∈ H, f h ≠ 1) :
    (∑ u ∈ Finset.univ.filter (· ∈ H), f u) = 0 := by
  rcases hne with ⟨h, hh, hfh⟩
  have hmul : f h * (∑ u ∈ Finset.univ.filter (· ∈ H), f u) =
      ∑ u ∈ Finset.univ.filter (· ∈ H), f u := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => h * u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact H.mul_mem hh hu
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨h⁻¹ * u, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact H.mul_mem (H.inv_mem hh) hu
    · intro u _
      exact (map_mul f h u).symm
  have hsub : (f h - 1) * (∑ u ∈ Finset.univ.filter (· ∈ H), f u) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hfh)

private lemma sum_subgroup_eq_card_of_eq_one {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (f : G →* ℂ)
    (hone : ∀ h ∈ H, f h = 1) :
    (∑ u ∈ Finset.univ.filter (· ∈ H), f u) = ((Finset.univ.filter (· ∈ H)).card : ℂ) := by
  calc (∑ u ∈ Finset.univ.filter (· ∈ H), f u)
      = ∑ _u ∈ Finset.univ.filter (· ∈ H), (1 : ℂ) := by
        refine Finset.sum_congr rfl (fun u hu => hone u (Finset.mem_filter.mp hu).2)
    _ = ((Finset.univ.filter (· ∈ H)).card : ℂ) := by simp

/-! ### CRT factorization of `RSet` and `avg` -/

private lemma rset_card_mul {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    (RSet (m₁ * m₂)).card = (RSet m₁).card * (RSet m₂).card := by
  classical
  have h1 : (RSet m₁).card * (RSet m₂).card = (RSet m₁ ×ˢ RSet m₂).card :=
    (Finset.card_product _ _).symm
  rw [h1]
  refine Finset.card_bij (fun x _ => (x % m₁, x % m₂)) ?_ ?_ ?_
  · intro x hx
    simp only [RSet, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
    rcases hx with ⟨hxlt, hcx⟩
    have hm1 : 0 < m₁ := by
      by_contra h0; push Not at h0; have : m₁ = 0 := by omega
      rw [this, zero_mul] at hxlt; omega
    have hm2 : 0 < m₂ := by
      by_contra h0; push Not at h0; have : m₂ = 0 := by omega
      rw [this, mul_zero] at hxlt; omega
    have hcx1 : Nat.Coprime (x * (x + 2)) m₁ := (Nat.coprime_mul_iff_right.mp hcx).1
    have hcx2 : Nat.Coprime (x * (x + 2)) m₂ := (Nat.coprime_mul_iff_right.mp hcx).2
    have hmod1 : x * (x + 2) ≡ (x % m₁) * (x % m₁ + 2) [MOD m₁] :=
      (Nat.mod_modEq x m₁).symm.mul ((Nat.mod_modEq x m₁).symm.add_right 2)
    have hmod2 : x * (x + 2) ≡ (x % m₂) * (x % m₂ + 2) [MOD m₂] :=
      (Nat.mod_modEq x m₂).symm.mul ((Nat.mod_modEq x m₂).symm.add_right 2)
    exact ⟨⟨Nat.mod_lt x hm1, coprime_of_modEq hcx1 hmod1⟩,
           ⟨Nat.mod_lt x hm2, coprime_of_modEq hcx2 hmod2⟩⟩
  · intro x hx y hy heq
    simp only [RSet, Finset.mem_filter, Finset.mem_range] at hx hy
    have h1 : x ≡ y [MOD m₁] := congrArg Prod.fst heq
    have h2 : x ≡ y [MOD m₂] := congrArg Prod.snd heq
    have h12 : x ≡ y [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h12
    exact h12
  · intro p hp
    simp only [RSet, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hp1lt, hpc1⟩, ⟨hp2lt, hpc2⟩⟩
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨x % (m₁ * m₂), ?_, ?_⟩
    · simp only [RSet, Finset.mem_filter, Finset.mem_range]
      have hm12 : 0 < m₁ * m₂ := Nat.mul_pos (by omega) (by omega)
      refine ⟨Nat.mod_lt x hm12, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
      · have hm : p.1 ≡ x % (m₁ * m₂) [MOD m₁] :=
          hx1.symm.trans ((Nat.mod_modEq x (m₁ * m₂)).symm.of_dvd (dvd_mul_right m₁ m₂))
        have hmul : p.1 * (p.1 + 2) ≡ (x % (m₁ * m₂)) * (x % (m₁ * m₂) + 2) [MOD m₁] :=
          hm.mul (hm.add_right 2)
        exact coprime_of_modEq hpc1 hmul
      · have hm : p.2 ≡ x % (m₁ * m₂) [MOD m₂] :=
          hx2.symm.trans ((Nat.mod_modEq x (m₁ * m₂)).symm.of_dvd (dvd_mul_left m₂ m₁))
        have hmul : p.2 * (p.2 + 2) ≡ (x % (m₁ * m₂)) * (x % (m₁ * m₂) + 2) [MOD m₂] :=
          hm.mul (hm.add_right 2)
        exact coprime_of_modEq hpc2 hmul
    · apply Prod.ext
      · have hmod : x % (m₁ * m₂) ≡ p.1 [MOD m₁] :=
          ((Nat.mod_modEq x (m₁ * m₂)).of_dvd (dvd_mul_right m₁ m₂)).trans hx1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hp1lt] at hmod
        exact hmod
      · have hmod : x % (m₁ * m₂) ≡ p.2 [MOD m₂] :=
          ((Nat.mod_modEq x (m₁ * m₂)).of_dvd (dvd_mul_left m₂ m₁)).trans hx2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hp2lt] at hmod
        exact hmod

/-- Split a character `χ` mod `m₁ * m₂` (`m₁ ⟂ m₂`) into `χ₁` mod `m₁` and `χ₂` mod `m₂`. -/
private lemma isChar_crt_split {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    {χ : ℕ → ℂ} (hχ : IsChar (m₁ * m₂) χ) :
    ∃ χ₁ χ₂ : ℕ → ℂ, IsChar m₁ χ₁ ∧ IsChar m₂ χ₂ ∧
      (∀ x, Nat.Coprime x (m₁ * m₂) → χ x = χ₁ x * χ₂ x) ∧
      avg (m₁ * m₂) χ = avg m₁ χ₁ * avg m₂ χ₂ := by
  classical
  let lift1 (x : ℕ) : ℕ := (Nat.chineseRemainder hcop x 1).1
  let lift2 (x : ℕ) : ℕ := (Nat.chineseRemainder hcop 1 x).1
  let χ₁ (x : ℕ) : ℂ := χ (lift1 x)
  let χ₂ (x : ℕ) : ℂ := χ (lift2 x)
  have hlift1_mod1 : ∀ x, lift1 x ≡ x [MOD m₁] := fun x => (Nat.chineseRemainder hcop x 1).2.1
  have hlift1_mod2 : ∀ x, lift1 x ≡ 1 [MOD m₂] := fun x => (Nat.chineseRemainder hcop x 1).2.2
  have hlift2_mod1 : ∀ x, lift2 x ≡ 1 [MOD m₁] := fun x => (Nat.chineseRemainder hcop 1 x).2.1
  have hlift2_mod2 : ∀ x, lift2 x ≡ x [MOD m₂] := fun x => (Nat.chineseRemainder hcop 1 x).2.2
  have hlift1_cop : ∀ x, Nat.Coprime x m₁ → Nat.Coprime (lift1 x) (m₁ * m₂) := by
    intro x hx
    exact Nat.coprime_mul_iff_right.mpr
      ⟨coprime_of_modEq hx (hlift1_mod1 x).symm,
       coprime_of_modEq (Nat.coprime_one_left m₂) (hlift1_mod2 x).symm⟩
  have hlift2_cop : ∀ x, Nat.Coprime x m₂ → Nat.Coprime (lift2 x) (m₁ * m₂) := by
    intro x hx
    exact Nat.coprime_mul_iff_right.mpr
      ⟨coprime_of_modEq (Nat.coprime_one_left m₁) (hlift2_mod1 x).symm,
       coprime_of_modEq hx (hlift2_mod2 x).symm⟩
  have hχ₁ : IsChar m₁ χ₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hmod : lift1 1 ≡ 1 [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hlift1_mod1 1, hlift1_mod2 1⟩
      rw [show χ₁ 1 = χ (lift1 1) from rfl,
          hχ.2.2.2 _ 1 (hlift1_cop 1 (Nat.coprime_one_left m₁)) hmod, hχ.1]
    · intro x hx; exact hχ.2.1 _ (hlift1_cop x hx)
    · intro x y hx hy
      have hmod : lift1 (x * y) ≡ lift1 x * lift1 y [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(hlift1_mod1 (x * y)).trans ((hlift1_mod1 x).symm.mul (hlift1_mod1 y).symm),
           (hlift1_mod2 (x * y)).trans (by simpa using (hlift1_mod2 x).symm.mul (hlift1_mod2 y).symm)⟩
      dsimp only [χ₁]
      rw [hχ.2.2.2 _ _ (hlift1_cop (x * y) (hx.mul_left hy)) hmod,
          hχ.2.2.1 _ _ (hlift1_cop x hx) (hlift1_cop y hy)]
    · intro x y hx hmod
      have hmod12 : lift1 x ≡ lift1 y [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(hlift1_mod1 x).trans (hmod.trans (hlift1_mod1 y).symm),
           (hlift1_mod2 x).trans (hlift1_mod2 y).symm⟩
      exact hχ.2.2.2 _ _ (hlift1_cop x hx) hmod12
  have hχ₂ : IsChar m₂ χ₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hmod : lift2 1 ≡ 1 [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hlift2_mod1 1, hlift2_mod2 1⟩
      rw [show χ₂ 1 = χ (lift2 1) from rfl,
          hχ.2.2.2 _ 1 (hlift2_cop 1 (Nat.coprime_one_left m₂)) hmod, hχ.1]
    · intro x hx; exact hχ.2.1 _ (hlift2_cop x hx)
    · intro x y hx hy
      have hmod : lift2 (x * y) ≡ lift2 x * lift2 y [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(hlift2_mod1 (x * y)).trans (by simpa using (hlift2_mod1 x).symm.mul (hlift2_mod1 y).symm),
           (hlift2_mod2 (x * y)).trans ((hlift2_mod2 x).symm.mul (hlift2_mod2 y).symm)⟩
      dsimp only [χ₂]
      rw [hχ.2.2.2 _ _ (hlift2_cop (x * y) (hx.mul_left hy)) hmod,
          hχ.2.2.1 _ _ (hlift2_cop x hx) (hlift2_cop y hy)]
    · intro x y hx hmod
      have hmod12 : lift2 x ≡ lift2 y [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(hlift2_mod1 x).trans (hlift2_mod1 y).symm,
           (hlift2_mod2 x).trans (hmod.trans (hlift2_mod2 y).symm)⟩
      exact hχ.2.2.2 _ _ (hlift2_cop x hx) hmod12
  have hprod : ∀ x, Nat.Coprime x (m₁ * m₂) → χ x = χ₁ x * χ₂ x := by
    intro x hx
    have hx1 : Nat.Coprime x m₁ := (Nat.coprime_mul_iff_right.mp hx).1
    have hx2 : Nat.Coprime x m₂ := (Nat.coprime_mul_iff_right.mp hx).2
    have hmod : x ≡ lift1 x * lift2 x [MOD m₁ * m₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨by simpa using (hlift1_mod1 x).symm.mul (hlift2_mod1 x).symm,
         by simpa using (hlift1_mod2 x).symm.mul (hlift2_mod2 x).symm⟩
    dsimp only [χ₁, χ₂]
    rw [hχ.2.2.2 _ _ hx hmod, hχ.2.2.1 _ _ (hlift1_cop x hx1) (hlift2_cop x hx2)]
  have hsum : (∑ x ∈ RSet (m₁ * m₂), χ (x + 2) / χ x) =
      (∑ x ∈ RSet m₁, χ₁ (x + 2) / χ₁ x) * (∑ y ∈ RSet m₂, χ₂ (y + 2) / χ₂ y) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (x % m₁, x % m₂)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [RSet, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
      rcases hx with ⟨hxlt, hcx⟩
      have hm1 : 0 < m₁ := by
        by_contra h0; push Not at h0; have : m₁ = 0 := by omega
        rw [this, zero_mul] at hxlt; omega
      have hm2 : 0 < m₂ := by
        by_contra h0; push Not at h0; have : m₂ = 0 := by omega
        rw [this, mul_zero] at hxlt; omega
      have hmod1 : x * (x + 2) ≡ (x % m₁) * (x % m₁ + 2) [MOD m₁] :=
        (Nat.mod_modEq x m₁).symm.mul ((Nat.mod_modEq x m₁).symm.add_right 2)
      have hmod2 : x * (x + 2) ≡ (x % m₂) * (x % m₂ + 2) [MOD m₂] :=
        (Nat.mod_modEq x m₂).symm.mul ((Nat.mod_modEq x m₂).symm.add_right 2)
      exact ⟨⟨Nat.mod_lt x hm1, coprime_of_modEq (Nat.coprime_mul_iff_right.mp hcx).1 hmod1⟩,
             ⟨Nat.mod_lt x hm2, coprime_of_modEq (Nat.coprime_mul_iff_right.mp hcx).2 hmod2⟩⟩
    · intro x hx y hy heq
      simp only [RSet, Finset.mem_filter, Finset.mem_range] at hx hy
      have h12 : x ≡ y [MOD m₁ * m₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h12
      exact h12
    · intro p hp
      simp only [RSet, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hp1lt, hpc1⟩, ⟨hp2lt, hpc2⟩⟩
      obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop p.1 p.2
      refine ⟨x % (m₁ * m₂), ?_, ?_⟩
      · simp only [RSet, Finset.mem_filter, Finset.mem_range]
        have hm12 : 0 < m₁ * m₂ := Nat.mul_pos (by omega) (by omega)
        refine ⟨Nat.mod_lt x hm12, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
        · have hm : p.1 ≡ x % (m₁ * m₂) [MOD m₁] :=
            hx1.symm.trans ((Nat.mod_modEq x (m₁ * m₂)).symm.of_dvd (dvd_mul_right m₁ m₂))
          exact coprime_of_modEq hpc1 (hm.mul (hm.add_right 2))
        · have hm : p.2 ≡ x % (m₁ * m₂) [MOD m₂] :=
            hx2.symm.trans ((Nat.mod_modEq x (m₁ * m₂)).symm.of_dvd (dvd_mul_left m₂ m₁))
          exact coprime_of_modEq hpc2 (hm.mul (hm.add_right 2))
      · apply Prod.ext
        · have hmod : x % (m₁ * m₂) ≡ p.1 [MOD m₁] :=
            ((Nat.mod_modEq x (m₁ * m₂)).of_dvd (dvd_mul_right m₁ m₂)).trans hx1
          rw [Nat.ModEq, Nat.mod_eq_of_lt hp1lt] at hmod; exact hmod
        · have hmod : x % (m₁ * m₂) ≡ p.2 [MOD m₂] :=
            ((Nat.mod_modEq x (m₁ * m₂)).of_dvd (dvd_mul_left m₂ m₁)).trans hx2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hp2lt] at hmod; exact hmod
    · intro x hx
      have hcx : Nat.Coprime (x * (x + 2)) (m₁ * m₂) := (Finset.mem_filter.mp hx).2
      have hx0 : Nat.Coprime x (m₁ * m₂) := (Nat.coprime_mul_iff_left.mp hcx).1
      have hx2 : Nat.Coprime (x + 2) (m₁ * m₂) := (Nat.coprime_mul_iff_left.mp hcx).2
      rw [hprod x hx0, hprod (x + 2) hx2]
      have hx0_1 : Nat.Coprime x m₁ := (Nat.coprime_mul_iff_right.mp hx0).1
      have hx0_2 : Nat.Coprime x m₂ := (Nat.coprime_mul_iff_right.mp hx0).2
      have hx2_1 : Nat.Coprime (x + 2) m₁ := (Nat.coprime_mul_iff_right.mp hx2).1
      have hx2_2 : Nat.Coprime (x + 2) m₂ := (Nat.coprime_mul_iff_right.mp hx2).2
      have h1a : χ₁ x = χ₁ (x % m₁) := hχ₁.2.2.2 x (x % m₁) hx0_1 (Nat.mod_modEq x m₁).symm
      have h1b : χ₁ (x + 2) = χ₁ (x % m₁ + 2) :=
        hχ₁.2.2.2 (x + 2) (x % m₁ + 2) hx2_1 ((Nat.mod_modEq x m₁).symm.add_right 2)
      have h2a : χ₂ x = χ₂ (x % m₂) := hχ₂.2.2.2 x (x % m₂) hx0_2 (Nat.mod_modEq x m₂).symm
      have h2b : χ₂ (x + 2) = χ₂ (x % m₂ + 2) :=
        hχ₂.2.2.2 (x + 2) (x % m₂ + 2) hx2_2 ((Nat.mod_modEq x m₂).symm.add_right 2)
      dsimp only
      rw [h1a, h1b, h2a, h2b]
      ring
  refine ⟨χ₁, χ₂, hχ₁, hχ₂, hprod, ?_⟩
  unfold avg
  rw [hsum, rset_card_mul hcop, Nat.cast_mul]
  ring

/-! ### Local factor at an odd prime power `p ^ e` (`p` odd prime, `e ≥ 1`) -/

private lemma odd_prime_pow_eval {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {χ : ℕ → ℂ} (hχ : IsChar (p ^ e) χ) :
    (RSet (p ^ e)).Nonempty ∧
    (EqOnCop (p ^ e) χ (fun _ => 1) → avg (p ^ e) χ = 1) ∧
    (¬ EqOnCop (p ^ e) χ (fun _ => 1) →
      (p = 3 ∧ EqOnCop (p ^ e) χ (kChar 3) ∧ avg (p ^ e) χ = -1) ∨
      ‖avg (p ^ e) χ‖ ≤ 1 / 3) := by
  classical
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod (p ^ e))ˣ →* ℂ := toUnitsHom hχ
  let redRing : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let redUnit : (ZMod (p ^ e))ˣ →* (ZMod p)ˣ := Units.map redRing
  let H : Subgroup (ZMod (p ^ e))ˣ := redUnit.ker
  have h2_unit : IsUnit (2 : ZMod (p ^ e)) := by
    change IsUnit ((2 : ℕ) : ZMod (p ^ e))
    rw [ZMod.isUnit_iff_coprime]
    have hcop2p : Nat.Coprime 2 p := ((hp.coprime_iff_not_dvd).mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact hp2 this)).symm
    exact hcop2p.pow_right e
  let u2 : (ZMod (p ^ e))ˣ := h2_unit.unit
  have hred_unit_iff : ∀ z : ZMod (p ^ e), IsUnit z ↔ redRing z ≠ 0 := by
    intro z
    rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hc hd
      have h1 : p ∣ Nat.gcd z.val (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
      rw [hc.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    · intro hnd
      exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right e
  have hred_surj : Function.Surjective redUnit := by
    intro w
    have hu : IsUnit ((w : ZMod p).val : ZMod (p ^ e)) := by
      rw [hred_unit_iff]
      simp only [redRing, map_natCast, ZMod.natCast_zmod_val]
      exact w.ne_zero
    refine ⟨hu.unit, ?_⟩
    ext
    simp [redUnit, redRing]
  have hcard_all : Fintype.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hcard_H : (Finset.univ.filter (· ∈ H)).card = p ^ (e - 1) := by
    have hquot := Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective redUnit hred_surj).toEquiv
    have hlag := Subgroup.card_mul_index H
    rw [Subgroup.index_eq_card] at hlag
    simp only [Nat.card_eq_fintype_card] at hlag
    change Fintype.card H * Fintype.card ((ZMod (p ^ e))ˣ ⧸ redUnit.ker) = Fintype.card (ZMod (p ^ e))ˣ at hlag
    rw [hquot, ZMod.card_units_eq_totient, Nat.totient_prime hp, hcard_all] at hlag
    have hfilt : (Finset.univ.filter (· ∈ H)).card = Fintype.card H := by
      rw [Fintype.card_subtype]
    rw [hfilt]
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    exact Nat.eq_of_mul_eq_mul_right hp1 (by linarith)
  -- Bijection between `RSet (p^e)` and `{u : (ZMod (p^e))ˣ | u ∉ H}`
  have hbij_card_and_sum :
      (RSet (p ^ e)).card = (Finset.univ.filter (· ∉ H)).card ∧
      (∑ x ∈ RSet (p ^ e), χ (x + 2) / χ x) = ∑ u ∈ Finset.univ.filter (· ∉ H), f u := by
    have hbij : ∀ x ∈ RSet (p ^ e), ∃ u : (ZMod (p ^ e))ˣ,
        (u : ZMod (p ^ e)) * (x : ZMod (p ^ e)) = ((x + 2 : ℕ) : ZMod (p ^ e)) ∧
        u ∉ H ∧ χ (x + 2) / χ x = f u := by
      intro x hx
      have hcx : Nat.Coprime (x * (x + 2)) (p ^ e) := (Finset.mem_filter.mp hx).2
      have hcx1 : Nat.Coprime x (p ^ e) := (Nat.coprime_mul_iff_left.mp hcx).1
      have hcx2 : Nat.Coprime (x + 2) (p ^ e) := (Nat.coprime_mul_iff_left.mp hcx).2
      have hu1 : IsUnit (x : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime x (p ^ e)).mpr hcx1
      have hu2 : IsUnit ((x + 2 : ℕ) : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime (x + 2) (p ^ e)).mpr hcx2
      let u : (ZMod (p ^ e))ˣ := hu2.unit * hu1.unit⁻¹
      have hmul : (u : ZMod (p ^ e)) * (x : ZMod (p ^ e)) = ((x + 2 : ℕ) : ZMod (p ^ e)) := by
        rw [← hu1.unit_spec, ← Units.val_mul]
        simp [u]
      have hu_not_H : u ∉ H := by
        intro hmem
        have h1 : redUnit u = 1 := hmem
        have h2 : redRing (u : ZMod (p ^ e)) = 1 := congrArg Units.val h1
        have h3 := congrArg redRing hmul
        rw [map_mul, h2, one_mul, Nat.cast_add, map_add, Nat.cast_ofNat, map_ofNat] at h3
        have h2zero : (2 : ZMod p) = 0 := by linear_combination -h3
        have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
        have := hp.two_le; omega
      have hfeq : χ (x + 2) / χ x = f u := by
        have hf1 : f hu1.unit = χ x := toUnitsHom_eq_of_nat hχ hu1.unit_spec
        have hf2 : f hu2.unit = χ (x + 2) := toUnitsHom_eq_of_nat hχ hu2.unit_spec
        have hfmul : f u * f hu1.unit = f hu2.unit := by
          rw [← map_mul]; simp [u]
        rw [hf1, hf2] at hfmul
        have hne0 : χ x ≠ 0 := hχ.2.1 x hcx1
        exact (div_eq_iff hne0).mpr hfmul.symm
      exact ⟨u, hmul, hu_not_H, hfeq⟩
    let φ (x : ℕ) : (ZMod (p ^ e))ˣ :=
      if hx : x ∈ RSet (p ^ e) then (hbij x hx).choose else 1
    have hφ_mem : ∀ x ∈ RSet (p ^ e), φ x ∈ Finset.univ.filter (· ∉ H) := by
      intro x hx
      simp only [φ, hx, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hbij x hx).choose_spec.2.1
    have hφ_eq : ∀ x ∈ RSet (p ^ e),
        (φ x : ZMod (p ^ e)) * (x : ZMod (p ^ e)) = (x : ZMod (p ^ e)) + 2 := by
      intro x hx
      simpa [φ, hx, Nat.cast_add, Nat.cast_ofNat] using (hbij x hx).choose_spec.1
    have hφ_inj : ∀ x ∈ RSet (p ^ e), ∀ y ∈ RSet (p ^ e), φ x = φ y → x = y := by
      intro x hx y hy heq
      have h1 := hφ_eq x hx
      have h2 := hφ_eq y hy
      rw [heq] at h1
      have hu_not_H : φ y ∉ H := (Finset.mem_filter.mp (hφ_mem y hy)).2
      have hsub_unit : IsUnit ((φ y : ZMod (p ^ e)) - 1) := by
        rw [hred_unit_iff, map_sub, map_one, sub_ne_zero]
        intro h1eq
        apply hu_not_H
        change redUnit (φ y) = 1
        ext; exact h1eq
      have hdiff : ((φ y : ZMod (p ^ e)) - 1) * ((x : ZMod (p ^ e)) - (y : ZMod (p ^ e))) = 0 := by
        linear_combination h1 - h2
      have hxy : (x : ZMod (p ^ e)) = (y : ZMod (p ^ e)) := by
        rcases hsub_unit with ⟨w, hw⟩
        have h0 : (w : ZMod (p ^ e)) * ((x : ZMod (p ^ e)) - (y : ZMod (p ^ e))) = 0 := by
          rwa [hw]
        have := congrArg (fun t => ((w⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * t) h0
        simp only [mul_zero, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this
        exact sub_eq_zero.mp this
      have hmod : x ≡ y [MOD p ^ e] := (ZMod.natCast_eq_natCast_iff x y (p ^ e)).mp hxy
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at hmod
      exact hmod
    have hφ_surj : ∀ u ∈ Finset.univ.filter (· ∉ H), ∃ x ∈ RSet (p ^ e), φ x = u := by
      intro u hu
      have hu_not_H : u ∉ H := (Finset.mem_filter.mp hu).2
      have hsub_unit : IsUnit ((u : ZMod (p ^ e)) - 1) := by
        rw [hred_unit_iff, map_sub, map_one, sub_ne_zero]
        intro h1eq
        apply hu_not_H
        change redUnit u = 1
        ext; exact h1eq
      let z : ZMod (p ^ e) := (u2 : ZMod (p ^ e)) * (hsub_unit.unit⁻¹ : (ZMod (p ^ e))ˣ)
      have hz_unit : IsUnit z := (u2 * hsub_unit.unit⁻¹).isUnit
      have hz2_eq : z + 2 = (u : ZMod (p ^ e)) * z := by
        have h1 : ((u : ZMod (p ^ e)) - 1) * z = 2 := by
          calc ((u : ZMod (p ^ e)) - 1) * z
              = (hsub_unit.unit : ZMod (p ^ e)) * ((u2 : ZMod (p ^ e)) * ((hsub_unit.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) := by
                  rw [hsub_unit.unit_spec]
            _ = (u2 : ZMod (p ^ e)) * ((hsub_unit.unit * hsub_unit.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) := by
                  rw [Units.val_mul]; ring
            _ = 2 := by simp [u2]
        linear_combination -h1
      have hz2_unit : IsUnit (z + 2) := by
        rw [hz2_eq]
        exact u.isUnit.mul hz_unit
      let x : ℕ := z.val
      have hx_mem : x ∈ RSet (p ^ e) := by
        simp only [RSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt z, Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩⟩
        · exact (ZMod.isUnit_iff_coprime x (p ^ e)).mp (by simpa [x] using hz_unit)
        · exact (ZMod.isUnit_iff_coprime (x + 2) (p ^ e)).mp (by
            rw [Nat.cast_add, Nat.cast_ofNat]; simpa [x] using hz2_unit)
      refine ⟨x, hx_mem, ?_⟩
      have h1 := hφ_eq x hx_mem
      have h2 : (u : ZMod (p ^ e)) * (x : ZMod (p ^ e)) = (x : ZMod (p ^ e)) + 2 := by
        simpa [x] using hz2_eq.symm
      have hdiff : ((φ x : ZMod (p ^ e)) - (u : ZMod (p ^ e))) * (x : ZMod (p ^ e)) = 0 := by
        linear_combination h1 - h2
      rcases hz_unit with ⟨w, hw⟩
      have h0 : ((φ x : ZMod (p ^ e)) - (u : ZMod (p ^ e))) * (w : ZMod (p ^ e)) = 0 := by
        simpa [x, hw] using hdiff
      have := congrArg (fun t => t * ((w⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) h0
      simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
      exact Units.ext (sub_eq_zero.mp this)
    refine ⟨Finset.card_bij (fun x _ => φ x) hφ_mem hφ_inj (fun u hu => let ⟨x, hx, h⟩ := hφ_surj u hu; ⟨x, hx, h⟩),
            Finset.sum_bij (fun x _ => φ x) hφ_mem hφ_inj (fun u hu => let ⟨x, hx, h⟩ := hφ_surj u hu; ⟨x, hx, h⟩) (fun x hx => ?_)⟩
    simp only [φ, hx, ↓reduceDIte]
    exact (hbij x hx).choose_spec.2.2
  have hcard_compl : (Finset.univ.filter (· ∉ H)).card = p ^ (e - 1) * (p - 2) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (p ^ e))ˣ)) (p := (· ∈ H))
    rw [Finset.card_univ, hcard_all, hcard_H] at hadd
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hmul : p ^ (e - 1) + p ^ (e - 1) * (p - 2) = p ^ (e - 1) * (p - 1) := by
      have : 1 + (p - 2) = p - 1 := by omega
      calc p ^ (e - 1) + p ^ (e - 1) * (p - 2)
          = p ^ (e - 1) * (1 + (p - 2)) := by ring
        _ = p ^ (e - 1) * (p - 1) := by rw [this]
    omega
  have hR_card : (RSet (p ^ e)).card = p ^ (e - 1) * (p - 2) :=
    hbij_card_and_sum.1.trans hcard_compl
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hR_pos : 0 < (RSet (p ^ e)).card := by
    rw [hR_card]; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  have hsum_split : (∑ u ∈ Finset.univ.filter (· ∉ H), f u) =
      (∑ u ∈ Finset.univ, f u) - (∑ u ∈ Finset.univ.filter (· ∈ H), f u) := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (p ^ e))ˣ) (· ∈ H) f
    linear_combination htot
  refine ⟨Finset.card_pos.mp hR_pos, ?_, ?_⟩
  · -- Case `χ = 1`
    intro heq1
    have hf1 : ∀ u : (ZMod (p ^ e))ˣ, f u = 1 := fun u => heq1 _ (ZMod.val_coe_unit_coprime u)
    unfold avg
    rw [hbij_card_and_sum.2, hsum_split]
    have hs1 : (∑ u : (ZMod (p ^ e))ˣ, f u) = ((p ^ (e - 1) * (p - 1) : ℕ) : ℂ) := by
      simp [hf1, hcard_all]
    have hs2 : (∑ u ∈ Finset.univ.filter (· ∈ H), f u) = ((p ^ (e - 1) : ℕ) : ℂ) := by
      rw [sum_subgroup_eq_card_of_eq_one H f (fun h _ => hf1 h), hcard_H]
    rw [hs1, hs2, hR_card]
    have hne : ((p ^ (e - 1) * (p - 2) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.mul_pos (pow_pos hp.pos _) (by omega : 0 < p - 2)))
    have hnum : ((p ^ (e - 1) * (p - 1) : ℕ) : ℂ) - ((p ^ (e - 1) : ℕ) : ℂ) =
        ((p ^ (e - 1) * (p - 2) : ℕ) : ℂ) := by
      have hnat : p ^ (e - 1) * (p - 2) + p ^ (e - 1) = p ^ (e - 1) * (p - 1) := by
        have : (p - 2) + 1 = p - 1 := by omega
        calc p ^ (e - 1) * (p - 2) + p ^ (e - 1) = p ^ (e - 1) * ((p - 2) + 1) := by ring
          _ = p ^ (e - 1) * (p - 1) := by rw [this]
      have hcast : ((p ^ (e - 1) * (p - 2) : ℕ) : ℂ) + ((p ^ (e - 1) : ℕ) : ℂ) =
          ((p ^ (e - 1) * (p - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
      linear_combination -hcast
    rw [hnum, div_self hne]
  · -- Case `χ ≠ 1`
    intro hne1
    have hf_ne1 : ∃ u : (ZMod (p ^ e))ˣ, f u ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne1
      intro x hx
      have hu : IsUnit (x : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime x (p ^ e)).mpr hx
      rw [← toUnitsHom_eq_of_nat hχ hu.unit_spec]
      exact hall hu.unit
    have hs1 : (∑ u : (ZMod (p ^ e))ˣ, f u) = 0 := by
      have := sum_subgroup_eq_zero_of_ne_one (⊤ : Subgroup (ZMod (p ^ e))ˣ) f
        (by rcases hf_ne1 with ⟨u, hu⟩; exact ⟨u, trivial, hu⟩)
      simpa using this
    by_cases hH : ∀ h ∈ H, f h = 1
    · -- `f` factors through `(ZMod p)ˣ`
      have hs2 : (∑ u ∈ Finset.univ.filter (· ∈ H), f u) = ((p ^ (e - 1) : ℕ) : ℂ) := by
        rw [sum_subgroup_eq_card_of_eq_one H f hH, hcard_H]
      have havg_eq : avg (p ^ e) χ = -((1 : ℂ) / ((p - 2 : ℕ) : ℂ)) := by
        unfold avg
        rw [hbij_card_and_sum.2, hsum_split, hs1, hs2, hR_card, zero_sub]
        have hpe1 : ((p ^ (e - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero (e - 1) hp.ne_zero)
        have hp2ne : ((p - 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : p - 2 ≠ 0)
        rw [Nat.cast_mul]
        field_simp [hpe1, hp2ne]
      by_cases hp_eq3 : p = 3
      · left
        refine ⟨hp_eq3, ?_, ?_⟩
        · -- `χ = kChar 3` on units mod `3^e`
          intro x hx
          have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by
            have h3d : 3 ∣ p ^ e := by rw [hp_eq3]; exact dvd_pow_self 3 (by omega)
            have hc : Nat.Coprime x 3 := hx.coprime_dvd_right h3d
            have hne : x % 3 ≠ 0 := fun h0 => by
              have h1 : 3 ∣ Nat.gcd x 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
              rw [hc.gcd_eq_one] at h1; omega
            omega
          have hux : IsUnit (x : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime x (p ^ e)).mpr hx
          rcases hx3 with hx1 | hx2
          · -- `x ≡ 1 mod 3` ⇒ `hux.unit ∈ H`
            have hmem : hux.unit ∈ H := by
              change redUnit hux.unit = 1
              ext
              simp only [redUnit, redRing, Units.coe_map, MonoidHom.coe_ofClass, hux.unit_spec,
                map_natCast, Units.val_one]
              subst hp_eq3
              exact (ZMod.natCast_eq_natCast_iff x 1 3).mpr (by simpa [Nat.ModEq] using hx1)
            rw [← toUnitsHom_eq_of_nat hχ hux.unit_spec, hH hux.unit hmem]
            simp [kChar, hx1]
          · -- `x ≡ 2 mod 3`, so `f (hux.unit) = -1` (since `f` is nontrivial on `(ZMod 3)ˣ`)
            rcases hf_ne1 with ⟨u₀, hu₀⟩
            have hu₀_not_H : u₀ ∉ H := fun hmem => hu₀ (hH u₀ hmem)
            have hsame : redUnit hux.unit = redUnit u₀ := by
              have h1 : (redUnit hux.unit : ZMod p) = (2 : ZMod p) := by
                simp only [redUnit, redRing, Units.coe_map, MonoidHom.coe_ofClass, hux.unit_spec, map_natCast]
                subst hp_eq3
                exact (ZMod.natCast_eq_natCast_iff x 2 3).mpr (by simpa [Nat.ModEq] using hx2)
              have h2 : (redUnit u₀ : ZMod p) ≠ 1 := fun heq => hu₀_not_H (Units.ext heq)
              have h2' : (redUnit u₀ : ZMod p) ≠ 0 := (redUnit u₀).ne_zero
              have hval : (redUnit u₀ : ZMod p).val = 2 := by
                have hlt : (redUnit u₀ : ZMod p).val < p := ZMod.val_lt _
                have hne0 : (redUnit u₀ : ZMod p).val ≠ 0 := fun h0 => h2' (by
                  rw [← ZMod.natCast_zmod_val (redUnit u₀ : ZMod p), h0]; simp)
                have hne1 : (redUnit u₀ : ZMod p).val ≠ 1 := fun h1' => h2 (by
                  rw [← ZMod.natCast_zmod_val (redUnit u₀ : ZMod p), h1']; simp)
                omega
              ext
              rw [h1, ← ZMod.natCast_zmod_val (redUnit u₀ : ZMod p), hval]
              simp
            have hquo : hux.unit * u₀⁻¹ ∈ H := by
              change redUnit (hux.unit * u₀⁻¹) = 1
              rw [map_mul, map_inv, hsame, mul_inv_cancel]
            have hfx_eq : f hux.unit = f u₀ := by
              have hq := hH (hux.unit * u₀⁻¹) hquo
              rw [map_mul, map_inv] at hq
              have hfne : f u₀ ≠ 0 := hχ.2.1 _ (ZMod.val_coe_unit_coprime u₀)
              calc f hux.unit = (f hux.unit * (f u₀)⁻¹) * f u₀ := by field_simp [hfne]
                _ = 1 * f u₀ := by rw [hq]
                _ = f u₀ := one_mul _
            have hsq : (f u₀) ^ 2 = 1 := by
              have hu₀sq : u₀ ^ 2 ∈ H := by
                change redUnit (u₀ ^ 2) = 1
                rw [map_pow]
                have : (redUnit u₀ : ZMod p) = (2 : ZMod p) := by
                  rw [← hsame]
                  simp only [redUnit, redRing, Units.coe_map, MonoidHom.coe_ofClass, hux.unit_spec, map_natCast]
                  subst hp_eq3
                  exact (ZMod.natCast_eq_natCast_iff x 2 3).mpr (by simpa [Nat.ModEq] using hx2)
                ext
                simp only [Units.val_pow_eq_pow_val, this, Units.val_one]
                subst hp_eq3
                have h41 : ((4 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) :=
                  (ZMod.natCast_eq_natCast_iff 4 1 3).mpr rfl
                calc (2 : ZMod 3) ^ 2 = ((4 : ℕ) : ZMod 3) := by norm_num
                  _ = 1 := by simpa using h41
              rw [← map_pow, hH (u₀ ^ 2) hu₀sq]
            have hfu₀ : f u₀ = -1 := by
              rcases sq_eq_one_iff.mp hsq with h1 | hm1
              · exact (hu₀ h1).elim
              · exact hm1
            rw [← toUnitsHom_eq_of_nat hχ hux.unit_spec, hfx_eq, hfu₀]
            simp [kChar, hx2]
        · rw [havg_eq, hp_eq3]; norm_num
      · right
        have hp5 : 5 ≤ p := by
          have := hp.two_le
          by_contra hlt; push Not at hlt
          have : p = 4 := by omega
          rw [this] at hp; exact absurd hp (by decide)
        rw [havg_eq, norm_neg, norm_div, norm_one, Complex.norm_natCast]
        have h3le : (3 : ℝ) ≤ ((p - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ p - 2)
        exact one_div_le_one_div_of_le (by norm_num) h3le
    · -- `f` nontrivial on `H` ⇒ `avg = 0`
      push Not at hH
      have hs2 : (∑ u ∈ Finset.univ.filter (· ∈ H), f u) = 0 :=
        sum_subgroup_eq_zero_of_ne_one H f hH
      right
      unfold avg
      rw [hbij_card_and_sum.2, hsum_split, hs1, hs2, sub_self, zero_div, norm_zero]
      norm_num

/-! ### Local factor at a power of 2: `2 ^ e` (`e ≥ 1`) -/

private lemma two_pow_eval {e : ℕ} (he : 1 ≤ e) {χ : ℕ → ℂ} (hχ : IsChar (2 ^ e) χ) :
    (RSet (2 ^ e)).Nonempty ∧
    (EqOnCop (2 ^ e) χ (fun _ => 1) → avg (2 ^ e) χ = 1) ∧
    (¬ EqOnCop (2 ^ e) χ (fun _ => 1) →
      (2 ≤ e ∧ EqOnCop (2 ^ e) χ (kChar 4) ∧ avg (2 ^ e) χ = -1) ∨
      avg (2 ^ e) χ = 0) := by
  classical
  have h2e_pos : 0 < 2 ^ e := pow_pos (by norm_num) e
  have h1_mem : 1 ∈ RSet (2 ^ e) := by
    simp only [RSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : 2 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he); omega, ?_⟩
    exact (by norm_num : Nat.Coprime (1 * (1 + 2)) 2).pow_right e
  have hR_nonempty : (RSet (2 ^ e)).Nonempty := ⟨1, h1_mem⟩
  rcases Nat.eq_or_lt_of_le he with rfl | he2_lt
  · -- `e = 1`, `m = 2`: `RSet 2 = {1}`, every char is trivial
    have heq1 : EqOnCop (2 ^ 1) χ (fun _ => 1) := by
      intro x hx
      have hodd : x % 2 = 1 := by
        have hne : x % 2 ≠ 0 := fun h0 => by
          have h1 : 2 ∣ Nat.gcd x 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
          rw [show Nat.gcd x 2 = 1 from by simpa using hx.gcd_eq_one] at h1; omega
        omega
      have hmod : x ≡ 1 [MOD 2 ^ 1] := by simpa [Nat.ModEq] using hodd
      rw [hχ.2.2.2 x 1 hx hmod, hχ.1]
    refine ⟨hR_nonempty, ?_, fun hne => (hne heq1).elim⟩
    intro _
    have hR2 : RSet (2 ^ 1) = {1} := by
      ext x; simp only [RSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hc⟩
        have : x = 0 ∨ x = 1 := by omega
        rcases this with rfl | rfl
        · simp at hc
        · rfl
      · rintro rfl; exact ⟨by norm_num, by norm_num⟩
    unfold avg
    rw [hR2, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
    have h3 : χ 3 = 1 := heq1 3 (by norm_num)
    rw [h3, hχ.1, div_one]
  · -- `e ≥ 2`
    have he2 : 2 ≤ e := by omega
    have : NeZero (2 ^ e) := ⟨by omega⟩
    let f : (ZMod (2 ^ e))ˣ →* ℂ := toUnitsHom hχ
    let redRing : ZMod (2 ^ e) →+* ZMod 4 := ZMod.castHom (pow_dvd_pow 2 he2) (ZMod 4)
    let redUnit : (ZMod (2 ^ e))ˣ →* (ZMod 4)ˣ := Units.map redRing
    let H : Subgroup (ZMod (2 ^ e))ˣ := redUnit.ker
    have hred_surj : Function.Surjective redUnit := by
      intro w
      have hw : (w : ZMod 4).val = 1 ∨ (w : ZMod 4).val = 3 := by
        have hc : Nat.Coprime (w : ZMod 4).val 4 := ZMod.val_coe_unit_coprime w
        have hlt := ZMod.val_lt (w : ZMod 4)
        have hne : (w : ZMod 4).val % 2 ≠ 0 := fun h0 => by
          have h1 : 2 ∣ Nat.gcd (w : ZMod 4).val 4 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
          rw [hc.gcd_eq_one] at h1; omega
        omega
      have hu : IsUnit ((w : ZMod 4).val : ZMod (2 ^ e)) := by
        rw [ZMod.isUnit_iff_coprime]
        rcases hw with h1 | h3
        · rw [h1]; exact Nat.coprime_one_left _
        · rw [h3]; exact (by norm_num : Nat.Coprime 3 2).pow_right e
      refine ⟨hu.unit, ?_⟩
      ext
      simp [redUnit, redRing]
    have hcard_all : Fintype.card (ZMod (2 ^ e))ˣ = 2 ^ (e - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    have hcard_H : (Finset.univ.filter (· ∈ H)).card = 2 ^ (e - 2) := by
      have hquot := Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective redUnit hred_surj).toEquiv
      have hlag := Subgroup.card_mul_index H
      rw [Subgroup.index_eq_card] at hlag
      simp only [Nat.card_eq_fintype_card] at hlag
      change Fintype.card H * Fintype.card ((ZMod (2 ^ e))ˣ ⧸ redUnit.ker) = Fintype.card (ZMod (2 ^ e))ˣ at hlag
      rw [hquot, ZMod.card_units_eq_totient, hcard_all, show Nat.totient 4 = 2 by decide] at hlag
      have hfilt : (Finset.univ.filter (· ∈ H)).card = Fintype.card H := by
        rw [Fintype.card_subtype]
      rw [hfilt]
      have hpow : 2 ^ (e - 2) * 2 = 2 ^ (e - 1) := by
        rw [← pow_succ]; congr 1; omega
      omega
    -- Bijection `RSet (2^e) ≃ (ZMod (2^e))ˣ`, and 2-to-1 map `y ↦ 1 + 2*y` onto `Hᶜ`
    have hR_eq : RSet (2 ^ e) = (Finset.range (2 ^ e)).filter (fun x => Nat.Coprime x (2 ^ e)) := by
      ext x
      simp only [RSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hc⟩; exact ⟨hlt, (Nat.coprime_mul_iff_left.mp hc).1⟩
      · rintro ⟨hlt, hc⟩
        refine ⟨hlt, Nat.coprime_mul_iff_left.mpr ⟨hc, ?_⟩⟩
        have hodd : Nat.Coprime x 2 := hc.coprime_dvd_right (dvd_pow_self 2 (by omega))
        have hodd2 : Nat.Coprime (x + 2) 2 := by
          have : x ≡ x + 2 [MOD 2] := by simp [Nat.ModEq]
          exact coprime_of_modEq hodd this
        exact hodd2.pow_right e
    have hR_card : (RSet (2 ^ e)).card = 2 ^ (e - 1) := by
      rw [hR_eq, ← hcard_all]
      refine Finset.card_bij (fun x hx =>
        ((ZMod.isUnit_iff_coprime x (2 ^ e)).mpr (Finset.mem_filter.mp hx).2).unit) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy heq
        have hval : (x : ZMod (2 ^ e)) = (y : ZMod (2 ^ e)) := by
          have := congrArg Units.val heq
          simpa [IsUnit.unit_spec] using this
        have hmod := (ZMod.natCast_eq_natCast_iff x y (2 ^ e)).mp hval
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at hmod
        exact hmod
      · intro u _
        refine ⟨(u : ZMod (2 ^ e)).val, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
        · ext; simp
    -- Rewrite sum as `∑ y : (ZMod (2^e))ˣ, f (1 + 2 * y)`
    have h12_unit : ∀ y : (ZMod (2 ^ e))ˣ, IsUnit (1 + 2 * (y : ZMod (2 ^ e))) := by
      intro y
      rw [← ZMod.natCast_zmod_val (1 + 2 * (y : ZMod (2 ^ e))), ZMod.isUnit_iff_coprime]
      have hodd : ((1 + 2 * (y : ZMod (2 ^ e))).val) % 2 = 1 := by
        have hmod : (((1 + 2 * (y : ZMod (2 ^ e))).val : ℕ) : ZMod 2) = (1 : ZMod 2) := by
          have h1 := congrArg (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2))
            (ZMod.natCast_zmod_val (1 + 2 * (y : ZMod (2 ^ e))))
          rw [map_natCast] at h1
          rw [h1, map_add, map_one, map_mul, map_ofNat]
          have h20 : (2 : ZMod 2) = 0 := rfl
          rw [h20, zero_mul, add_zero]
        have h1 := (ZMod.natCast_eq_natCast_iff ((1 + 2 * (y : ZMod (2 ^ e))).val) 1 2).mp (by simpa using hmod)
        simpa [Nat.ModEq] using h1
      have hcop2 : Nat.Coprime (1 + 2 * (y : ZMod (2 ^ e))).val 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact hcop2.pow_right e
    let gMap (y : (ZMod (2 ^ e))ˣ) : (ZMod (2 ^ e))ˣ := (h12_unit y).unit
    have hgMap_not_H : ∀ y : (ZMod (2 ^ e))ˣ, gMap y ∉ H := by
      intro y hmem
      have h1 : redRing (gMap y : ZMod (2 ^ e)) = 1 := congrArg Units.val hmem
      simp only [gMap, IsUnit.unit_spec, map_add, map_one, map_mul, map_ofNat] at h1
      have hy_odd : redRing (y : ZMod (2 ^ e)) = 1 ∨ redRing (y : ZMod (2 ^ e)) = 3 :=
        zmod4_unit_cases _ (redUnit y).isUnit
      rcases hy_odd with hy1 | hy3
      · rw [hy1] at h1; exact absurd h1 (by decide)
      · rw [hy3] at h1; exact absurd h1 (by decide)
    have hsum_eq_g : (∑ x ∈ RSet (2 ^ e), χ (x + 2) / χ x) =
        ∑ y : (ZMod (2 ^ e))ˣ, f (gMap y) := by
      rw [hR_eq]
      refine Finset.sum_bij (fun x hx =>
        (((ZMod.isUnit_iff_coprime x (2 ^ e)).mpr (Finset.mem_filter.mp hx).2).unit)⁻¹)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x hx y hy heq
        have heq' := inv_injective heq
        have hval : (x : ZMod (2 ^ e)) = (y : ZMod (2 ^ e)) := by
          have := congrArg Units.val heq'
          simpa [IsUnit.unit_spec] using this
        have hmod := (ZMod.natCast_eq_natCast_iff x y (2 ^ e)).mp hval
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at hmod
        exact hmod
      · intro y _
        let u := y⁻¹
        refine ⟨(u : ZMod (2 ^ e)).val, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
        · have hu : (((ZMod.isUnit_iff_coprime (u : ZMod (2 ^ e)).val (2 ^ e)).mpr
            (ZMod.val_coe_unit_coprime u)).unit) = u := by ext; simp
          rw [hu]; simp [u]
      · intro x hx
        have hcx : Nat.Coprime x (2 ^ e) := (Finset.mem_filter.mp hx).2
        let ux : (ZMod (2 ^ e))ˣ := ((ZMod.isUnit_iff_coprime x (2 ^ e)).mpr hcx).unit
        have hmul_val : ((gMap ux⁻¹ * ux : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) = ((x + 2 : ℕ) : ZMod (2 ^ e)) := by
          calc ((gMap ux⁻¹ * ux : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e))
              = (1 + 2 * ((ux⁻¹ : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e))) * (ux : ZMod (2 ^ e)) := by
                  rw [Units.val_mul]; rfl
            _ = (ux : ZMod (2 ^ e)) + 2 * (((ux⁻¹ * ux : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e))) := by
                  rw [Units.val_mul]; ring
            _ = (x : ZMod (2 ^ e)) + 2 := by
                  rw [inv_mul_cancel, Units.val_one, mul_one,
                    show (ux : ZMod (2 ^ e)) = (x : ZMod (2 ^ e)) from IsUnit.unit_spec _]
            _ = ((x + 2 : ℕ) : ZMod (2 ^ e)) := by push_cast; rfl
        have h1 : f ux = χ x := toUnitsHom_eq_of_nat hχ (IsUnit.unit_spec _)
        have h2 : f (gMap ux⁻¹ * ux) = χ (x + 2) := toUnitsHom_eq_of_nat hχ hmul_val
        rw [map_mul] at h2
        exact (div_eq_iff (hχ.2.1 x hcx)).mpr (by rw [← h1, ← h2])
    -- Every `u ∈ Hᶜ` has exactly 2 preimages under `gMap`
    have hfib2 : ∀ u ∈ Finset.univ.filter (· ∉ H),
        (Finset.univ.filter (fun y : (ZMod (2 ^ e))ˣ => gMap y = u)).card = 2 := by
      intro u hu
      have hu_not_H : u ∉ H := (Finset.mem_filter.mp hu).2
      have hu3 : (u : ZMod (2 ^ e)).val % 4 = 3 := by
        have hred : redRing (u : ZMod (2 ^ e)) = ((u : ZMod (2 ^ e)).val : ZMod 4) := by
          calc redRing (u : ZMod (2 ^ e))
              = redRing (((u : ZMod (2 ^ e)).val : ℕ) : ZMod (2 ^ e)) := by rw [ZMod.natCast_zmod_val]
            _ = ((u : ZMod (2 ^ e)).val : ZMod 4) := map_natCast redRing _
        have hu_u : IsUnit (redRing (u : ZMod (2 ^ e))) := (redUnit u).isUnit
        have hne1 : redRing (u : ZMod (2 ^ e)) ≠ 1 := fun h1 => hu_not_H (Units.ext h1)
        have h3 : redRing (u : ZMod (2 ^ e)) = 3 :=
          (zmod4_unit_cases _ hu_u).resolve_left hne1
        rw [hred] at h3
        have hmod := (ZMod.natCast_eq_natCast_iff ((u : ZMod (2 ^ e)).val) 3 4).mp (by simpa using h3)
        simpa [Nat.ModEq] using hmod
      let k₀ : ℕ := ((u : ZMod (2 ^ e)).val - 1) / 2
      have hk₀_odd : k₀ % 2 = 1 := by omega
      have hk₀_unit : IsUnit (k₀ : ZMod (2 ^ e)) := by
        rw [ZMod.isUnit_iff_coprime]
        have : Nat.Coprime k₀ 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
        exact this.pow_right e
      have hk₁_unit : IsUnit ((k₀ + 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) := by
        rw [ZMod.isUnit_iff_coprime]
        have h2dvd : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega)
        have : Nat.Coprime (k₀ + 2 ^ (e - 1)) 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          omega
        exact this.pow_right e
      let y₀ : (ZMod (2 ^ e))ˣ := hk₀_unit.unit
      let y₁ : (ZMod (2 ^ e))ˣ := hk₁_unit.unit
      have hne_y : y₀ ≠ y₁ := by
        intro heq
        have hv : (k₀ : ZMod (2 ^ e)) = ((k₀ + 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) := by
          have := congrArg Units.val heq; simpa [y₀, y₁, IsUnit.unit_spec] using this
        have h0 : ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
          rw [Nat.cast_add] at hv
          linear_combination -hv
        have hdvd : 2 ^ e ∣ 2 ^ (e - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have hle : 2 ^ e ≤ 2 ^ (e - 1) := Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd
        have hlt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hg0 : gMap y₀ = u := by
        ext
        simp only [gMap, y₀, IsUnit.unit_spec]
        have hnat : 1 + 2 * k₀ = (u : ZMod (2 ^ e)).val := by omega
        calc (1 + 2 * (k₀ : ZMod (2 ^ e))) = ((1 + 2 * k₀ : ℕ) : ZMod (2 ^ e)) := by push_cast; rfl
          _ = ((u : ZMod (2 ^ e)).val : ZMod (2 ^ e)) := by rw [hnat]
          _ = (u : ZMod (2 ^ e)) := ZMod.natCast_zmod_val _
      have hg1 : gMap y₁ = u := by
        ext
        simp only [gMap, y₁, IsUnit.unit_spec]
        have h2pow : (2 : ZMod (2 ^ e)) * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
          have : 2 * 2 ^ (e - 1) = 2 ^ e := by rw [← pow_succ']; congr 1; omega
          calc (2 : ZMod (2 ^ e)) * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
              = ((2 * 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) := by push_cast; rfl
            _ = ((2 ^ e : ℕ) : ZMod (2 ^ e)) := by rw [this]
            _ = 0 := ZMod.natCast_self _
        have hnat : 1 + 2 * k₀ = (u : ZMod (2 ^ e)).val := by omega
        calc (1 + 2 * ((k₀ + 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)))
            = (1 + 2 * (k₀ : ZMod (2 ^ e))) + 2 * ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) := by push_cast; ring
          _ = ((1 + 2 * k₀ : ℕ) : ZMod (2 ^ e)) := by rw [h2pow, add_zero]; push_cast; rfl
          _ = (u : ZMod (2 ^ e)) := by rw [hnat, ZMod.natCast_zmod_val]
      have hset_eq : Finset.univ.filter (fun y : (ZMod (2 ^ e))ˣ => gMap y = u) = {y₀, y₁} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hgy
          have hdiff : (2 : ZMod (2 ^ e)) * ((y : ZMod (2 ^ e)) - (y₀ : ZMod (2 ^ e))) = 0 := by
            have h1 : (gMap y : ZMod (2 ^ e)) = (gMap y₀ : ZMod (2 ^ e)) := by rw [hgy, hg0]
            simp only [gMap, IsUnit.unit_spec] at h1
            linear_combination h1
          have hmod_nat : 2 * (y : ZMod (2 ^ e)).val ≡ 2 * (y₀ : ZMod (2 ^ e)).val [MOD 2 ^ e] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            exact sub_eq_zero.mp (by linear_combination hdiff)
          have hmod_half : (y : ZMod (2 ^ e)).val ≡ (y₀ : ZMod (2 ^ e)).val [MOD 2 ^ (e - 1)] := by
            generalize (y : ZMod (2 ^ e)).val = a at hmod_nat ⊢
            generalize (y₀ : ZMod (2 ^ e)).val = b at hmod_nat ⊢
            have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
            rw [hpow] at hmod_nat
            exact Nat.ModEq.mul_left_cancel' (by norm_num : (2 : ℕ) ≠ 0) hmod_nat
          have hy_lt : (y : ZMod (2 ^ e)).val < 2 ^ e := ZMod.val_lt _
          have hk0_lt : k₀ < 2 ^ (e - 1) := by
            have hult : (u : ZMod (2 ^ e)).val < 2 ^ e := ZMod.val_lt _
            have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
            omega
          have hy0_val : (y₀ : ZMod (2 ^ e)).val = k₀ := by
            have h1 : (y₀ : ZMod (2 ^ e)) = (k₀ : ZMod (2 ^ e)) := hk₀_unit.unit_spec
            rw [h1, ZMod.val_natCast_of_lt (by have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : e - 1 < e); omega)]
          rw [hy0_val] at hmod_half
          have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
          have hcases : (y : ZMod (2 ^ e)).val = k₀ ∨ (y : ZMod (2 ^ e)).val = k₀ + 2 ^ (e - 1) := by
            have h1 : (y : ZMod (2 ^ e)).val % 2 ^ (e - 1) = k₀ := by
              rw [Nat.ModEq, Nat.mod_eq_of_lt hk0_lt] at hmod_half; exact hmod_half
            have hdiv := Nat.div_add_mod (y : ZMod (2 ^ e)).val (2 ^ (e - 1))
            have hq_lt : (y : ZMod (2 ^ e)).val / 2 ^ (e - 1) < 2 := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _)]
              exact lt_of_lt_of_eq hy_lt hpow
            have hq : (y : ZMod (2 ^ e)).val / 2 ^ (e - 1) = 0 ∨ (y : ZMod (2 ^ e)).val / 2 ^ (e - 1) = 1 := by
              generalize (y : ZMod (2 ^ e)).val / 2 ^ (e - 1) = qval at hq_lt ⊢
              omega
            rcases hq with hq0 | hq1
            · left; rw [← hdiv, hq0, h1]; ring
            · right; rw [← hdiv, hq1, h1]; ring
          rcases hcases with hc0 | hc1
          · left; ext; rw [← ZMod.natCast_zmod_val (y : ZMod (2 ^ e)), hc0]; exact hk₀_unit.unit_spec.symm
          · right; ext; rw [← ZMod.natCast_zmod_val (y : ZMod (2 ^ e)), hc1]; exact hk₁_unit.unit_spec.symm
        · rintro (rfl | rfl)
          · exact hg0
          · exact hg1
      rw [hset_eq, Finset.card_pair hne_y]
    have hred_neg1 : redUnit (-1) = -1 := by
      ext; simp [redUnit, redRing]
    -- Hence `∑ y, f (gMap y) = 2 * f (-1) * ∑ h ∈ H, f h`
    have hsum_two : (∑ y : (ZMod (2 ^ e))ˣ, f (gMap y)) =
        2 * f (-1) * (∑ u ∈ Finset.univ.filter (· ∈ H), f u) := by
      have h1 : (∑ y : (ZMod (2 ^ e))ˣ, f (gMap y)) =
          ∑ u ∈ Finset.univ.filter (· ∉ H), ∑ _y ∈ Finset.univ.filter (fun y => gMap y = u), f u := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := gMap) (t := Finset.univ.filter (· ∉ H))
          (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgMap_not_H y⟩)]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun y hy => ?_))
        rw [(Finset.mem_filter.mp hy).2]
      have h2 : (∑ u ∈ Finset.univ.filter (· ∉ H), ∑ _y ∈ Finset.univ.filter (fun y => gMap y = u), f u) =
          2 * (∑ u ∈ Finset.univ.filter (· ∉ H), f u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [Finset.sum_const, hfib2 u hu, nsmul_eq_mul]; norm_cast
      have h3 : (∑ u ∈ Finset.univ.filter (· ∉ H), f u) =
          f (-1) * (∑ u ∈ Finset.univ.filter (· ∈ H), f u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => (-1 : (ZMod (2 ^ e))ˣ) * u) ?_ ?_ ?_ ?_
        · intro u hu
          have hu_not_H : u ∉ H := (Finset.mem_filter.mp hu).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change redUnit ((-1) * u) = 1
          rw [map_mul, hred_neg1]
          have hred_ne1 : redUnit u ≠ 1 := hu_not_H
          have hred_m1 : redUnit u = -1 := by
            have hu_u := (redUnit u).isUnit
            have h1' : (redUnit u : ZMod 4) ≠ 1 := fun h => hred_ne1 (Units.ext h)
            ext
            rw [(zmod4_unit_cases _ hu_u).resolve_left h1']
            exact (by decide : (3 : ZMod 4) = -1)
          rw [hred_m1]; simp
        · intro u₁ _ u₂ _ heq; exact mul_left_cancel heq
        · intro u hu
          have huH : u ∈ H := (Finset.mem_filter.mp hu).2
          refine ⟨(-1) * u, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          have h1 : redUnit ((-1) * u) = 1 := hmem
          rw [map_mul, hred_neg1, show redUnit u = 1 from huH, mul_one] at h1
          have h1' : (-1 : ZMod 4) = 1 := congrArg Units.val h1
          revert h1'; decide
        · intro u _
          rw [map_mul]
          have hsq : f (-1) * f (-1) = 1 := by rw [← map_mul]; simp
          calc f u = (f (-1) * f (-1)) * f u := by rw [hsq, one_mul]
            _ = f (-1) * (f (-1) * f u) := by ring
      rw [h1, h2, h3]; ring
    refine ⟨hR_nonempty, ?_, ?_⟩
    · intro heq1
      have hf1 : ∀ u : (ZMod (2 ^ e))ˣ, f u = 1 := fun u => heq1 _ (ZMod.val_coe_unit_coprime u)
      unfold avg
      rw [hsum_eq_g, hsum_two, hf1 (-1), sum_subgroup_eq_card_of_eq_one H f (fun h _ => hf1 h),
          hcard_H, hR_card, mul_one]
      have hpow : (2 : ℂ) * ((2 ^ (e - 2) : ℕ) : ℂ) = ((2 ^ (e - 1) : ℕ) : ℂ) := by
        have hnat : 2 * 2 ^ (e - 2) = 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
        exact_mod_cast hnat
      rw [hpow, div_self (by exact_mod_cast (pow_ne_zero (e - 1) (by norm_num : (2 : ℕ) ≠ 0)))]
    · intro hne1
      by_cases hH : ∀ h ∈ H, f h = 1
      · left
        have hf_ne1 : ∃ u : (ZMod (2 ^ e))ˣ, f u ≠ 1 := by
          by_contra hall; push Not at hall; apply hne1
          intro x hx
          have hu := (ZMod.isUnit_iff_coprime x (2 ^ e)).mpr hx
          rw [← toUnitsHom_eq_of_nat hχ hu.unit_spec]; exact hall hu.unit
        have hfm1 : f (-1) = -1 := by
          have hsq : (f (-1)) ^ 2 = 1 := by rw [← map_pow]; simp
          rcases sq_eq_one_iff.mp hsq with h1 | hm1
          · exfalso
            rcases hf_ne1 with ⟨u₀, hu₀⟩
            by_cases huH : u₀ ∈ H
            · exact hu₀ (hH u₀ huH)
            · have hquo : (-1) * u₀ ∈ H := by
                change redUnit ((-1) * u₀) = 1
                rw [map_mul, hred_neg1]
                have hred_m1 : redUnit u₀ = -1 := by
                  have hu_u := (redUnit u₀).isUnit
                  have h1' : (redUnit u₀ : ZMod 4) ≠ 1 := fun h => huH (Units.ext h)
                  ext
                  rw [(zmod4_unit_cases _ hu_u).resolve_left h1']
                  exact (by decide : (3 : ZMod 4) = -1)
                rw [hred_m1]; simp
              have hval := hH ((-1) * u₀) hquo
              rw [map_mul, h1, one_mul] at hval
              exact hu₀ hval
          · exact hm1
        refine ⟨he2, ?_, ?_⟩
        · intro x hx
          have hux : IsUnit (x : ZMod (2 ^ e)) := (ZMod.isUnit_iff_coprime x (2 ^ e)).mpr hx
          have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by
            have h4 : 4 ∣ 2 ^ e := pow_dvd_pow 2 he2
            have hc := hx.coprime_dvd_right h4
            have hne : x % 2 ≠ 0 := fun h0 => by
              have h1 : 2 ∣ Nat.gcd x 4 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
              rw [hc.gcd_eq_one] at h1; omega
            omega
          rcases hx4 with hx1 | hx3
          · have hmem : hux.unit ∈ H := by
              change redUnit hux.unit = 1
              ext
              simp only [redUnit, redRing, Units.coe_map, MonoidHom.coe_ofClass, hux.unit_spec,
                map_natCast, Units.val_one]
              exact (ZMod.natCast_eq_natCast_iff x 1 4).mpr (by simpa [Nat.ModEq] using hx1)
            rw [← toUnitsHom_eq_of_nat hχ hux.unit_spec, hH hux.unit hmem]
            simp [kChar, hx1]
          · have hmem : (-1) * hux.unit ∈ H := by
              change redUnit ((-1) * hux.unit) = 1
              ext
              simp only [redUnit, redRing, map_mul, map_neg, map_one, Units.val_mul,
                Units.val_neg, Units.val_one, Units.coe_map, MonoidHom.coe_ofClass, hux.unit_spec, map_natCast]
              have hx3' : (x : ZMod 4) = (3 : ZMod 4) :=
                (ZMod.natCast_eq_natCast_iff x 3 4).mpr (by simpa [Nat.ModEq] using hx3)
              rw [hx3']
              exact (by decide : -(1 : ZMod 4) * 3 = 1)
            have hq := hH ((-1) * hux.unit) hmem
            rw [map_mul, hfm1] at hq
            have hfx : f hux.unit = -1 := by linear_combination -hq
            rw [← toUnitsHom_eq_of_nat hχ hux.unit_spec, hfx]
            simp [kChar, hx3]
        · unfold avg
          rw [hsum_eq_g, hsum_two, hfm1, sum_subgroup_eq_card_of_eq_one H f hH, hcard_H, hR_card]
          have hpow : (2 : ℂ) * ((2 ^ (e - 2) : ℕ) : ℂ) = ((2 ^ (e - 1) : ℕ) : ℂ) := by
            have hnat : 2 * 2 ^ (e - 2) = 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
            exact_mod_cast hnat
          have hne : ((2 ^ (e - 1) : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (pow_ne_zero (e - 1) (by norm_num : (2 : ℕ) ≠ 0))
          calc 2 * (-1 : ℂ) * ((2 ^ (e - 2) : ℕ) : ℂ) / ((2 ^ (e - 1) : ℕ) : ℂ)
              = -(2 * ((2 ^ (e - 2) : ℕ) : ℂ)) / ((2 ^ (e - 1) : ℕ) : ℂ) := by ring
            _ = -((2 ^ (e - 1) : ℕ) : ℂ) / ((2 ^ (e - 1) : ℕ) : ℂ) := by rw [hpow]
            _ = -1 := by rw [neg_div, div_self hne]
      · right
        push Not at hH
        unfold avg
        rw [hsum_eq_g, hsum_two, sum_subgroup_eq_zero_of_ne_one H f hH, mul_zero, zero_div]

/-! ### Global classification by strong induction on `m` -/

private lemma avg_norm_le_one {m : ℕ} (hm : 2 ≤ m) {χ : ℕ → ℂ} (hχ : IsChar m χ)
    (hR : (RSet m).Nonempty) : ‖avg m χ‖ ≤ 1 := by
  unfold avg
  rw [norm_div, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < ((RSet m).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hR
  rw [div_le_one hcard_pos]
  calc ‖∑ x ∈ RSet m, χ (x + 2) / χ x‖
      ≤ ∑ x ∈ RSet m, ‖χ (x + 2) / χ x‖ := norm_sum_le _ _
    _ = ∑ _x ∈ RSet m, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hcx := (Finset.mem_filter.mp hx).2
        rw [norm_div, isChar_norm_eq_one (by omega) hχ (Nat.coprime_mul_iff_left.mp hcx).2,
            isChar_norm_eq_one (by omega) hχ (Nat.coprime_mul_iff_left.mp hcx).1, div_one]
    _ = ((RSet m).card : ℝ) := by simp

private lemma global_classification :
    ∀ m : ℕ, 2 ≤ m → ∀ χ : ℕ → ℂ, IsChar m χ →
      let a := 3 ∣ m ∧ EqOnCop m χ (kChar 3)
      let b := 4 ∣ m ∧ EqOnCop m χ (kChar 4)
      let c := EqOnCop m χ (fun _ => 1) ∨ (12 ∣ m ∧ EqOnCop m χ (fun x => kChar 3 x * kChar 4 x))
      (RSet m).Nonempty ∧
      (c → avg m χ = 1) ∧
      (a ∨ b → avg m χ = -1) ∧
      (¬ c → ¬ a → ¬ b → ‖avg m χ‖ ≤ 1 / 3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm χ hχ
    let p := m.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    let e := m.factorization p
    have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpm
    let q := p ^ e
    have hqm : q ∣ m := Nat.ordProj_dvd m p
    let m' := m / q
    have hmul : q * m' = m := Nat.mul_div_cancel' hqm
    have hcop : Nat.Coprime q m' := by
      have hnd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
      exact ((hp.coprime_iff_not_dvd.mpr hnd).pow_left e)
    have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    -- Helper for prime power `q = p ^ e`
    have hprime_pow : ∀ ψ : ℕ → ℂ, IsChar q ψ →
        (RSet q).Nonempty ∧
        (EqOnCop q ψ (fun _ => 1) → avg q ψ = 1) ∧
        (¬ EqOnCop q ψ (fun _ => 1) →
          (p = 3 ∧ EqOnCop q ψ (kChar 3) ∧ avg q ψ = -1) ∨
          (p = 2 ∧ 2 ≤ e ∧ EqOnCop q ψ (kChar 4) ∧ avg q ψ = -1) ∨
          ‖avg q ψ‖ ≤ 1 / 3) := by
      intro ψ hψ
      by_cases hp2 : p = 2
      · have hq2' : q = 2 ^ e := by simp only [q, hp2]
        have hψ2 : IsChar (2 ^ e) ψ := by rwa [← hq2']
        obtain ⟨hR, h1, h2⟩ := two_pow_eval he hψ2
        rw [hq2']
        refine ⟨hR, h1, fun hne => ?_⟩
        rcases h2 hne with ⟨he2, heqk, havg⟩ | h0
        · exact Or.inr (Or.inl ⟨hp2, he2, heqk, havg⟩)
        · exact Or.inr (Or.inr (by rw [h0, norm_zero]; norm_num))
      · obtain ⟨hR, h1, h2⟩ := odd_prime_pow_eval hp hp2 he hψ
        refine ⟨hR, h1, fun hne => ?_⟩
        rcases h2 hne with h3 | hle
        · exact Or.inl h3
        · exact Or.inr (Or.inr hle)
    -- Split `m' = 1` vs `2 ≤ m'`
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega) : 1 ≤ m') with hm'1 | hm'2
    · -- `m = q = p ^ e`
      have hmq : m = q := by
        have hm'eq : m' = 1 := hm'1.symm
        rw [← hmul, hm'eq, mul_one]
      have hχq : IsChar q χ := by rwa [← hmq]
      obtain ⟨hR, h1, h2⟩ := hprime_pow χ hχq
      rw [hmq]
      have h12not : ¬ 12 ∣ q := by
        intro h12
        have h2d : 2 ∣ p ^ e := dvd_trans (by norm_num : 2 ∣ 12) h12
        have h3d : 3 ∣ p ^ e := dvd_trans (by norm_num : 3 ∣ 12) h12
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2d) |>.symm
        have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.Prime.dvd_of_dvd_pow (by decide) h3d) |>.symm
        omega
      refine ⟨hR, ?_, ?_, ?_⟩
      · rintro (hc1 | ⟨h12, _⟩)
        · exact h1 hc1
        · exact (h12not h12).elim
      · rintro (⟨h3d, heq3⟩ | ⟨h4d, heq4⟩)
        · have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.Prime.dvd_of_dvd_pow (by decide) h3d)).symm
          have hne1 : ¬ EqOnCop q χ (fun _ => 1) := by
            intro htriv
            have h2cop : Nat.Coprime 2 q := by
              rw [show q = 3 ^ e by simp only [q, hp3]]
              exact (by norm_num : Nat.Coprime 2 3).pow_right e
            have h2a := htriv 2 h2cop
            have h2b := heq3 2 h2cop
            simp [kChar] at h2b
            rw [h2a] at h2b; norm_num at h2b
          rcases h2 hne1 with ⟨_, _, havg⟩ | ⟨hp2, _, _, _⟩ | hle
          · exact havg
          · omega
          · exfalso
            -- Actually `h3` must hold since `χ = kChar 3`! Wait: check `h2` at `p = 3`
            have havg_eq : avg q χ = -1 := by
              -- Direct calculation from `odd_prime_pow_eval`? No: `h2` says `avg = -1` OR `‖avg‖ ≤ 1/3`;
              -- at `p = 3`, `kChar 3` is constant on `H` so `avg = -1` directly!
              unfold avg
              have hval : ∀ x ∈ RSet q, χ (x + 2) / χ x = -1 := by
                intro x hx
                have hcx := (Finset.mem_filter.mp hx).2
                have hx0 := (Nat.coprime_mul_iff_left.mp hcx).1
                have hx2 := (Nat.coprime_mul_iff_left.mp hcx).2
                rw [heq3 x hx0, heq3 (x + 2) hx2]
                have hx3 : x % 3 = 2 := by
                  have hc0 : Nat.Coprime x 3 := hx0.coprime_dvd_right h3d
                  have hc2 : Nat.Coprime (x + 2) 3 := hx2.coprime_dvd_right h3d
                  have hne0 : x % 3 ≠ 0 := fun h0 => by
                    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
                    rw [hc0.gcd_eq_one] at this; omega
                  have hne1 : x % 3 ≠ 1 := fun h1 => by
                    have : 3 ∣ x + 2 := by omega
                    have := Nat.dvd_gcd this dvd_rfl
                    rw [hc2.gcd_eq_one] at this; omega
                  omega
                have hx23 : (x + 2) % 3 = 1 := by omega
                simp [kChar, hx3, hx23]
              rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_div]
              have hne : ((RSet q).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
              rw [div_self hne]
            rw [havg_eq, norm_neg, norm_one] at hle; norm_num at hle
        · have havg_eq : avg q χ = -1 := by
            unfold avg
            have hval : ∀ x ∈ RSet q, χ (x + 2) / χ x = -1 := by
              intro x hx
              have hcx := (Finset.mem_filter.mp hx).2
              have hx0 := (Nat.coprime_mul_iff_left.mp hcx).1
              have hx2 := (Nat.coprime_mul_iff_left.mp hcx).2
              rw [heq4 x hx0, heq4 (x + 2) hx2]
              have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by
                have hc0 : Nat.Coprime x 4 := hx0.coprime_dvd_right h4d
                have hne : x % 2 ≠ 0 := fun h0 => by
                  have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num : 2 ∣ 4)
                  rw [hc0.gcd_eq_one] at this; omega
                omega
              rcases hx4 with h1' | h3'
              · have : (x + 2) % 4 = 3 := by omega
                simp [kChar, h1', this]
              · have : (x + 2) % 4 = 1 := by omega
                simp [kChar, h3', this]
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_div]
            have hne : ((RSet q).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
            rw [div_self hne]
          exact havg_eq
      · intro hnc hna hnb
        have hne1 : ¬ EqOnCop q χ (fun _ => 1) := fun h => hnc (Or.inl h)
        rcases h2 hne1 with ⟨hp3, heq3, _⟩ | ⟨hp2, he2, heq4, _⟩ | hle
        · exact (hna ⟨by rw [show q = 3 ^ e by simp only [q, hp3]]; exact dvd_pow_self 3 (by omega), heq3⟩).elim
        · exact (hnb ⟨by rw [show q = 2 ^ e by simp only [q, hp2]]; exact pow_dvd_pow 2 he2, heq4⟩).elim
        · exact hle
    · -- `2 ≤ m'` and `m' < m`: apply CRT split + IH
      have hm'lt : m' < m := by
        have : 1 * m' < q * m' := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) (by omega)
        linarith
      have hχ_mul : IsChar (q * m') χ := by rwa [hmul]
      obtain ⟨χ₁, χ₂, hχ₁, hχ₂, hprod, havg_mul⟩ := isChar_crt_split hcop hχ_mul
      rw [hmul] at hprod havg_mul
      obtain ⟨hR1, h1_triv, h1_nontriv⟩ := hprime_pow χ₁ hχ₁
      obtain ⟨hR2, h2_c, h2_ab, h2_le⟩ := ih m' hm'lt (by omega) χ₂ hχ₂
      have hR_m : (RSet m).Nonempty := by
        rw [← Finset.card_pos, ← hmul, rset_card_mul hcop]
        exact Nat.mul_pos (Finset.card_pos.mpr hR1) (Finset.card_pos.mpr hR2)
      -- Helpers for lifting equalities back from `(χ₁, χ₂)`
      have h_avg_one_of_eq : ∀ f : ℕ → ℂ, IsChar m f → EqOnCop m χ f → avg m χ = avg m f := by
        intro f _ heqf
        unfold avg
        congr 1
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hcx := (Finset.mem_filter.mp hx).2
        rw [heqf _ (Nat.coprime_mul_iff_left.mp hcx).1, heqf _ (Nat.coprime_mul_iff_left.mp hcx).2]
      have h_avg_k3 : 3 ∣ m → EqOnCop m χ (kChar 3) → avg m χ = -1 := by
        intro h3d heq3
        unfold avg
        have hval : ∀ x ∈ RSet m, χ (x + 2) / χ x = -1 := by
          intro x hx
          have hcx := (Finset.mem_filter.mp hx).2
          have hx0 := (Nat.coprime_mul_iff_left.mp hcx).1
          have hx2 := (Nat.coprime_mul_iff_left.mp hcx).2
          rw [heq3 x hx0, heq3 (x + 2) hx2]
          have hx3 : x % 3 = 2 := by
            have hc0 : Nat.Coprime x 3 := hx0.coprime_dvd_right h3d
            have hc2 : Nat.Coprime (x + 2) 3 := hx2.coprime_dvd_right h3d
            have hne0 : x % 3 ≠ 0 := fun h0 => by
              have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
              rw [hc0.gcd_eq_one] at this; omega
            have hne1 : x % 3 ≠ 1 := fun h1 => by
              have : 3 ∣ x + 2 := by omega
              have := Nat.dvd_gcd this dvd_rfl
              rw [hc2.gcd_eq_one] at this; omega
            omega
          have hx23 : (x + 2) % 3 = 1 := by omega
          simp [kChar, hx3, hx23]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_div]
        have hne : ((RSet m).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR_m).ne'
        rw [div_self hne]
      have h_avg_k4 : 4 ∣ m → EqOnCop m χ (kChar 4) → avg m χ = -1 := by
        intro h4d heq4
        unfold avg
        have hval : ∀ x ∈ RSet m, χ (x + 2) / χ x = -1 := by
          intro x hx
          have hcx := (Finset.mem_filter.mp hx).2
          have hx0 := (Nat.coprime_mul_iff_left.mp hcx).1
          have hx2 := (Nat.coprime_mul_iff_left.mp hcx).2
          rw [heq4 x hx0, heq4 (x + 2) hx2]
          have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by
            have hc0 : Nat.Coprime x 4 := hx0.coprime_dvd_right h4d
            have hne : x % 2 ≠ 0 := fun h0 => by
              have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num : 2 ∣ 4)
              rw [hc0.gcd_eq_one] at this; omega
            omega
          rcases hx4 with h1' | h3'
          · have : (x + 2) % 4 = 3 := by omega
            simp [kChar, h1', this]
          · have : (x + 2) % 4 = 1 := by omega
            simp [kChar, h3', this]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_div]
        have hne : ((RSet m).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR_m).ne'
        rw [div_self hne]
      have h_avg_k12 : 12 ∣ m → EqOnCop m χ (fun x => kChar 3 x * kChar 4 x) → avg m χ = 1 := by
        intro h12 heq12
        have h3d : 3 ∣ m := dvd_trans (by norm_num : 3 ∣ 12) h12
        have h4d : 4 ∣ m := dvd_trans (by norm_num : 4 ∣ 12) h12
        unfold avg
        have hval : ∀ x ∈ RSet m, χ (x + 2) / χ x = 1 := by
          intro x hx
          have hcx := (Finset.mem_filter.mp hx).2
          have hx0 := (Nat.coprime_mul_iff_left.mp hcx).1
          have hx2 := (Nat.coprime_mul_iff_left.mp hcx).2
          rw [heq12 x hx0, heq12 (x + 2) hx2]
          have hx3 : x % 3 = 2 := by
            have hc0 : Nat.Coprime x 3 := hx0.coprime_dvd_right h3d
            have hc2 : Nat.Coprime (x + 2) 3 := hx2.coprime_dvd_right h3d
            have hne0 : x % 3 ≠ 0 := fun h0 => by
              have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
              rw [hc0.gcd_eq_one] at this; omega
            have hne1 : x % 3 ≠ 1 := fun h1 => by
              have : 3 ∣ x + 2 := by omega
              have := Nat.dvd_gcd this dvd_rfl
              rw [hc2.gcd_eq_one] at this; omega
            omega
          have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by
            have hc0 : Nat.Coprime x 4 := hx0.coprime_dvd_right h4d
            have hne : x % 2 ≠ 0 := fun h0 => by
              have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num : 2 ∣ 4)
              rw [hc0.gcd_eq_one] at this; omega
            omega
          have hx23 : (x + 2) % 3 = 1 := by omega
          rcases hx4 with h1' | h3'
          · have : (x + 2) % 4 = 3 := by omega
            simp [kChar, hx3, hx23, h1', this]
          · have : (x + 2) % 4 = 1 := by omega
            simp [kChar, hx3, hx23, h3', this]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hne : ((RSet m).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR_m).ne'
        rw [div_self hne]
      refine ⟨hR_m, ?_, ?_, ?_⟩
      · rintro (hc1 | ⟨h12, heq12⟩)
        · unfold avg
          have hval : ∀ x ∈ RSet m, χ (x + 2) / χ x = 1 := by
            intro x hx
            have hcx := (Finset.mem_filter.mp hx).2
            rw [hc1 _ (Nat.coprime_mul_iff_left.mp hcx).2, hc1 _ (Nat.coprime_mul_iff_left.mp hcx).1, div_one]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hne : ((RSet m).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR_m).ne'
          rw [div_self hne]
        · exact h_avg_k12 h12 heq12
      · rintro (⟨h3d, heq3⟩ | ⟨h4d, heq4⟩)
        · exact h_avg_k3 h3d heq3
        · exact h_avg_k4 h4d heq4
      · intro hnc hna hnb
        have hnorm1 : ‖avg q χ₁‖ ≤ 1 := avg_norm_le_one hq2 hχ₁ hR1
        have hnorm2 : ‖avg m' χ₂‖ ≤ 1 := avg_norm_le_one (by omega) hχ₂ hR2
        -- Check whether `χ₁` or `χ₂` gives `‖avg‖ ≤ 1/3`
        by_cases hle1 : ‖avg q χ₁‖ ≤ 1 / 3
        · rw [havg_mul, norm_mul]
          calc ‖avg q χ₁‖ * ‖avg m' χ₂‖ ≤ (1 / 3) * 1 := mul_le_mul hle1 hnorm2 (norm_nonneg _) (by norm_num)
            _ = 1 / 3 := mul_one _
        · by_cases hle2 : ‖avg m' χ₂‖ ≤ 1 / 3
          · rw [havg_mul, norm_mul]
            calc ‖avg q χ₁‖ * ‖avg m' χ₂‖ ≤ 1 * (1 / 3) := mul_le_mul hnorm1 hle2 (norm_nonneg _) zero_le_one
              _ = 1 / 3 := one_mul _
          · -- Neither is `≤ 1/3`, so both must be in `{1, kChar 3, kChar 4, kChar 3 * kChar 4}`!
            exfalso
            have h1_cases : EqOnCop q χ₁ (fun _ => 1) ∨
                (p = 3 ∧ EqOnCop q χ₁ (kChar 3)) ∨
                (p = 2 ∧ 2 ≤ e ∧ EqOnCop q χ₁ (kChar 4)) := by
              by_cases ht1 : EqOnCop q χ₁ (fun _ => 1)
              · exact Or.inl ht1
              · rcases h1_nontriv ht1 with ⟨hp3, hk3, _⟩ | ⟨hp2, he2, hk4, _⟩ | hbad
                · exact Or.inr (Or.inl ⟨hp3, hk3⟩)
                · exact Or.inr (Or.inr ⟨hp2, he2, hk4⟩)
                · exact (hle1 hbad).elim
            have h2_cases : EqOnCop m' χ₂ (fun _ => 1) ∨
                (12 ∣ m' ∧ EqOnCop m' χ₂ (fun x => kChar 3 x * kChar 4 x)) ∨
                (3 ∣ m' ∧ EqOnCop m' χ₂ (kChar 3)) ∨
                (4 ∣ m' ∧ EqOnCop m' χ₂ (kChar 4)) := by
              by_contra hnone
              push Not at hnone
              rcases hnone with ⟨hn1, hn12, hn3, hn4⟩
              have hbad := h2_le (fun h => h.elim hn1 (fun ⟨h12, heq⟩ => hn12 h12 heq))
                (fun ⟨h3, heq⟩ => hn3 h3 heq) (fun ⟨h4, heq⟩ => hn4 h4 heq)
              exact hle2 hbad
            have hcop_x : ∀ x, Nat.Coprime x m → Nat.Coprime x q ∧ Nat.Coprime x m' := fun x hx =>
              Nat.coprime_mul_iff_right.mp (by rwa [hmul])
            rcases h1_cases with h1_1 | ⟨hp3, h1_3⟩ | ⟨hp2, he2, h1_4⟩
            · rcases h2_cases with h2_1 | ⟨h12, h2_12⟩ | ⟨h3, h2_3⟩ | ⟨h4, h2_4⟩
              · exact hnc (Or.inl fun x hx => by
                  rw [hprod x hx, h1_1 x (hcop_x x hx).1, h2_1 x (hcop_x x hx).2, mul_one])
              · exact hnc (Or.inr ⟨dvd_trans h12 (by rw [← hmul]; exact dvd_mul_left m' q), fun x hx => by
                  rw [hprod x hx, h1_1 x (hcop_x x hx).1, h2_12 x (hcop_x x hx).2, one_mul]⟩)
              · exact hna ⟨dvd_trans h3 (by rw [← hmul]; exact dvd_mul_left m' q), fun x hx => by
                  rw [hprod x hx, h1_1 x (hcop_x x hx).1, h2_3 x (hcop_x x hx).2, one_mul]⟩
              · exact hnb ⟨dvd_trans h4 (by rw [← hmul]; exact dvd_mul_left m' q), fun x hx => by
                  rw [hprod x hx, h1_1 x (hcop_x x hx).1, h2_4 x (hcop_x x hx).2, one_mul]⟩
            · have h3q : 3 ∣ q := by rw [show q = 3 ^ e by simp only [q, hp3]]; exact dvd_pow_self 3 (by omega)
              have h3m : 3 ∣ m := dvd_trans h3q hqm
              have h3notm' : ¬ 3 ∣ m' := fun h3m' => by
                have := Nat.dvd_gcd h3q h3m'
                rw [hcop.gcd_eq_one] at this; omega
              rcases h2_cases with h2_1 | ⟨h12, _⟩ | ⟨h3m', _⟩ | ⟨h4m', h2_4⟩
              · exact hna ⟨h3m, fun x hx => by
                  rw [hprod x hx, h1_3 x (hcop_x x hx).1, h2_1 x (hcop_x x hx).2, mul_one]⟩
              · exact h3notm' (dvd_trans (by norm_num : 3 ∣ 12) h12)
              · exact h3notm' h3m'
              · have h12m : 12 ∣ m := by
                  have h4m : 4 ∣ m := dvd_trans h4m' (by rw [← hmul]; exact dvd_mul_left m' q)
                  exact (by norm_num : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3m h4m
                exact hnc (Or.inr ⟨h12m, fun x hx => by
                  rw [hprod x hx, h1_3 x (hcop_x x hx).1, h2_4 x (hcop_x x hx).2]⟩)
            · have h4q : 4 ∣ q := by rw [show q = 2 ^ e by simp only [q, hp2]]; exact pow_dvd_pow 2 he2
              have h4m : 4 ∣ m := dvd_trans h4q hqm
              have h4notm' : ¬ 4 ∣ m' := fun h4m' => by
                have := Nat.dvd_gcd h4q h4m'
                rw [hcop.gcd_eq_one] at this; omega
              rcases h2_cases with h2_1 | ⟨h12, _⟩ | ⟨h3m', h2_3⟩ | ⟨h4m', _⟩
              · exact hnb ⟨h4m, fun x hx => by
                  rw [hprod x hx, h1_4 x (hcop_x x hx).1, h2_1 x (hcop_x x hx).2, mul_one]⟩
              · exact h4notm' (dvd_trans (by norm_num : 4 ∣ 12) h12)
              · have h12m : 12 ∣ m := by
                  have h3m : 3 ∣ m := dvd_trans h3m' (by rw [← hmul]; exact dvd_mul_left m' q)
                  exact (by norm_num : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3m h4m
                exact hnc (Or.inr ⟨h12m, fun x hx => by
                  rw [hprod x hx, h1_4 x (hcop_x x hx).1, h2_3 x (hcop_x x hx).2, mul_comm]⟩)
              · exact h4notm' h4m'

/-! ### Orientation characterization: `(∀ x ∈ RSet m, χ x = -1 ∧ χ (x + 2) = 1) ↔ a` -/

private lemma exists_rset_mod_four_one {m : ℕ} (hm : 2 ≤ m) (h4 : 4 ∣ m) :
    ∃ x ∈ RSet m, x % 4 = 1 := by
  -- Factor `m = 2^e * m'` with `m'` odd, pick `x ≡ 1 mod 2^e` and `x ∈ RSet m'` (or `1` if `m' = 1`)
  let e := m.factorization 2
  have he2 : 2 ≤ e := by
    have h2 : (2 : ℕ) ^ 2 ∣ m := by simpa using h4
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2
    exact this
  let q := 2 ^ e
  let m' := m / q
  have hqm : q ∣ m := Nat.ordProj_dvd m 2
  have hmul : q * m' = m := Nat.mul_div_cancel' hqm
  have hcop : Nat.Coprime q m' :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).pow_left e
  rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega) : 1 ≤ m') with hm'1 | hm'2
  · have hmq : m = q := by
      have hm'eq : m' = 1 := hm'1.symm
      rw [← hmul, hm'eq, mul_one]
    refine ⟨1, ?_, by norm_num⟩
    simp only [RSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [hmq]; exact (by norm_num : Nat.Coprime (1 * (1 + 2)) 2).pow_right e
  · have htriv : IsChar m' (fun _ => 1) :=
      ⟨rfl, fun _ _ => one_ne_zero, fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ => rfl⟩
    obtain ⟨y, hy⟩ := (global_classification m' (by omega) _ htriv).1
    obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder hcop 1 y
    let x := z % m
    have hx_lt : x < m := Nat.mod_lt z (by omega)
    have hxq : x ≡ 1 [MOD q] := ((Nat.mod_modEq z m).of_dvd hqm).trans hz1
    have hxm' : x ≡ y [MOD m'] :=
      ((Nat.mod_modEq z m).of_dvd (by rw [← hmul]; exact dvd_mul_left m' q)).trans hz2
    refine ⟨x, ?_, ?_⟩
    · simp only [RSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨hx_lt, ?_⟩
      rw [← hmul, Nat.coprime_mul_iff_right]
      refine ⟨?_, ?_⟩
      · have h1 : 1 * (1 + 2) ≡ x * (x + 2) [MOD q] := hxq.symm.mul (hxq.symm.add_right 2)
        exact coprime_of_modEq ((by norm_num : Nat.Coprime (1 * (1 + 2)) 2).pow_right e) h1
      · have h2 : y * (y + 2) ≡ x * (x + 2) [MOD m'] := hxm'.symm.mul (hxm'.symm.add_right 2)
        exact coprime_of_modEq (Finset.mem_filter.mp hy).2 h2
    · have h4q : 4 ∣ q := pow_dvd_pow 2 he2
      simpa [Nat.ModEq] using hxq.of_dvd h4q

private lemma orientation_iff {m : ℕ} (hm : 2 ≤ m) {χ : ℕ → ℂ} (hχ : IsChar m χ) :
    (∀ x ∈ RSet m, χ x = -1 ∧ χ (x + 2) = 1) ↔ (3 ∣ m ∧ EqOnCop m χ (kChar 3)) := by
  constructor
  · intro hall
    -- Step 1: `3 ∣ m`, otherwise `1 ∈ RSet m` gives `χ 1 = -1`, contradicting `χ 1 = 1`
    have h3m : 3 ∣ m := by
      by_contra hnd
      have h1mem : 1 ∈ RSet m := by
        simp only [RSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        simpa using (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnd
      have h1 := (hall 1 h1mem).1
      rw [hχ.1] at h1
      norm_num at h1
    -- Step 2: `avg m χ = -1`
    obtain ⟨hR, hc_avg, _, hle⟩ := global_classification m hm χ hχ
    have havg_m1 : avg m χ = -1 := by
      unfold avg
      have hval : ∀ x ∈ RSet m, χ (x + 2) / χ x = -1 := by
        intro x hx; rw [(hall x hx).1, (hall x hx).2]; norm_num
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_div]
      have hne : ((RSet m).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
      rw [div_self hne]
    -- Step 3: `a ∨ b` must hold (since `avg = -1 ≠ 1` and `‖avg‖ = 1 > 1/3`)
    have hnc : ¬ (EqOnCop m χ (fun _ => 1) ∨ (12 ∣ m ∧ EqOnCop m χ (fun x => kChar 3 x * kChar 4 x))) := by
      intro hc
      have h1 := hc_avg hc
      rw [havg_m1] at h1; norm_num at h1
    by_cases ha : 3 ∣ m ∧ EqOnCop m χ (kChar 3)
    · exact ha
    · exfalso
      have hb : 4 ∣ m ∧ EqOnCop m χ (kChar 4) := by
        by_contra hnb
        have hbad := hle hnc ha hnb
        rw [havg_m1, norm_neg, norm_one] at hbad; norm_num at hbad
      obtain ⟨x, hxR, hx4⟩ := exists_rset_mod_four_one hm hb.1
      have hcx : Nat.Coprime x m := (Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp hxR).2).1
      have h1 := (hall x hxR).1
      have h2 := hb.2 x hcx
      simp [kChar, hx4] at h2
      rw [h2] at h1; norm_num at h1
  · rintro ⟨h3m, heq3⟩ x hx
    have hcx := (Finset.mem_filter.mp hx).2
    have hx0 := (Nat.coprime_mul_iff_left.mp hcx).1
    have hx2 := (Nat.coprime_mul_iff_left.mp hcx).2
    have hx3 : x % 3 = 2 := by
      have hc0 : Nat.Coprime x 3 := hx0.coprime_dvd_right h3m
      have hc2 : Nat.Coprime (x + 2) 3 := hx2.coprime_dvd_right h3m
      have hne0 : x % 3 ≠ 0 := fun h0 => by
        have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
        rw [hc0.gcd_eq_one] at this; omega
      have hne1 : x % 3 ≠ 1 := fun h1 => by
        have : 3 ∣ x + 2 := by omega
        have := Nat.dvd_gcd this dvd_rfl
        rw [hc2.gcd_eq_one] at this; omega
      omega
    have hx23 : (x + 2) % 3 = 1 := by omega
    rw [heq3 x hx0, heq3 (x + 2) hx2]
    simp [kChar, hx3, hx23]

/-! ### Sharpness witness at `m = 5` -/

private def χ5 (x : ℕ) : ℂ :=
  if x % 5 = 1 ∨ x % 5 = 4 then 1 else -1

private lemma witness_mod5 :
    IsChar 5 χ5 ∧ ¬ EqOnCop 5 χ5 (fun _ => 1) ∧ ‖avg 5 χ5‖ = 1 / 3 := by
  have hchar : IsChar 5 χ5 := by
    refine ⟨by norm_num [χ5], ?_, ?_, ?_⟩
    · intro x _; unfold χ5; split_ifs <;> norm_num
    · intro x y hx hy
      have hx5 : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by
        have hne : x % 5 ≠ 0 := fun h0 => by
          have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
          rw [hx.gcd_eq_one] at this; omega
        omega
      have hy5 : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by
        have hne : y % 5 ≠ 0 := fun h0 => by
          have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
          rw [hy.gcd_eq_one] at this; omega
        omega
      unfold χ5
      rcases hx5 with h | h | h | h <;> rcases hy5 with k | k | k | k <;>
        simp [Nat.mul_mod, h, k]
    · intro x y _ hmod
      have h5 : x % 5 = y % 5 := hmod
      simp [χ5, h5]
  have hne1 : ¬ EqOnCop 5 χ5 (fun _ => 1) := by
    intro h
    have h2 := h 2 (by norm_num)
    simp [χ5] at h2
    norm_num at h2
  have hR5 : RSet 5 = {1, 2, 4} := by
    ext x
    simp only [RSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hc⟩
      interval_cases x
      · norm_num at hc
      · left; rfl
      · right; left; rfl
      · norm_num at hc
      · right; right; rfl
    · rintro (rfl | rfl | rfl) <;> norm_num
  have havg5 : avg 5 χ5 = -(1 / 3 : ℂ) := by
    unfold avg
    rw [hR5]
    simp [χ5]
    norm_num
  refine ⟨hchar, hne1, ?_⟩
  rw [havg5, norm_neg, norm_div, norm_one]
  norm_num

end ShiftTwoCharGap

theorem Conjectures.TwinPrimes.ShiftTwoCharacterOrientationGap : (by
  classical
  exact
    let char := fun (m : ℕ) (χ : ℕ → ℂ) =>
     χ 1=1 ∧ (∀ x, Nat.Coprime x m → χ x ≠ 0) ∧
     (∀ x y, Nat.Coprime x m → Nat.Coprime y m → χ (x*y)=χ x*χ y) ∧
     (∀ x y, Nat.Coprime x m → Nat.ModEq m x y → χ x=χ y)
    let R := fun m : ℕ => (Finset.range m).filter fun x => Nat.Coprime (x*(x+2)) m
    let avg := fun (m : ℕ) (χ : ℕ → ℂ) => (∑ x ∈ R m, χ (x+2)/χ x)/(R m).card
    let k := fun d x : ℕ => if x % d = 1 then (1:ℂ) else -1
    let eq := fun (m : ℕ) (χ f : ℕ → ℂ) => ∀ x, Nat.Coprime x m → χ x=f x
    (∀ (m : ℕ) (χ : ℕ → ℂ), 2 ≤ m → char m χ →
     let a := 3 ∣ m ∧ eq m χ (k 3)
     let b := 4 ∣ m ∧ eq m χ (k 4)
     let c := eq m χ (fun _ => 1) ∨ (12 ∣ m ∧ eq m χ (fun x => k 3 x*k 4 x))
     (c → avg m χ=1) ∧ (a ∨ b → avg m χ= -1) ∧ (¬c → ¬a → ¬b → ‖avg m χ‖ ≤ 1/3) ∧
     ((∀ x ∈ R m, χ x= -1 ∧ χ (x+2)=1) ↔ a)) ∧
    ∃ χ, char 5 χ ∧ ¬eq 5 χ (fun _ => 1) ∧ ‖avg 5 χ‖ = 1/3) := by
  refine ⟨fun m χ hm hχ => ?_, ShiftTwoCharGap.χ5, ShiftTwoCharGap.witness_mod5⟩
  obtain ⟨_, hc, hab, hle⟩ := ShiftTwoCharGap.global_classification m hm χ hχ
  exact ⟨hc, hab, hle, ShiftTwoCharGap.orientation_iff hm hχ⟩
