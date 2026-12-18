import Conjectures.MathEncyclopedia.BerkovichOuterOrder.Lifting
import Conjectures.MathEncyclopedia.BerkovichOuterOrder.GorensteinOdd

/-!
# Two-Groups: Section 6 (`large`, `invert`, `order-eight`, `invertcase`, `split-two`)

Original formalization of Section 6 of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (`arXiv:2611.29482`).
-/

namespace BerkovichOuterOrder

open scoped BigOperators

section Section6

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-! ### Lemma 6.2 (`invert`) -/

/-- Lemma 6.2: If `t` inverts a normal subgroup `B` and induces the identity on `P / B`,
    then `conj t * γ` is a noninner involution for every noninner `γ ∈ D_B(P)`. -/
lemma invert_aut {P : Type} [Group P] [Finite P]
    (B : Subgroup P) [B.Normal] (t : P)
    (ht_inv : ∀ b ∈ B, t * b * t⁻¹ = b⁻¹)
    (ht_quot : ∀ g : P, g⁻¹ * (t * g * t⁻¹) ∈ B)
    (γ : MulAut P)
    (hγ_fix : ∀ b ∈ B, γ b = b)
    (hγ_quot : ∀ g : P, g⁻¹ * γ g ∈ B)
    (hγ_out : γ ∉ (MulAut.conj (G := P)).range) :
    let β : MulAut P := MulAut.conj t * γ
    β ∉ (MulAut.conj (G := P)).range ∧ orderOf β = 2 := by
  intro β
  have hβ_out : β ∉ (MulAut.conj (G := P)).range := by
    rintro ⟨w, hw⟩
    apply hγ_out
    refine ⟨t⁻¹ * w, ?_⟩
    rw [map_mul, map_inv]
    change (MulAut.conj t)⁻¹ * MulAut.conj w = γ
    rw [hw]; simp [β]
  have hβ_sq : β ^ 2 = 1 := by
    rw [sq]
    ext g
    change β (β g) = g
    have hbg : g⁻¹ * β g ∈ B := by
      have h1 : β g = t * γ g * t⁻¹ := rfl
      have h2 : g⁻¹ * (t * γ g * t⁻¹) =
          (g⁻¹ * (t * g * t⁻¹)) * (t * (g⁻¹ * γ g) * t⁻¹) := by group
      rw [h1, h2]
      exact B.mul_mem (ht_quot g) (‹B.Normal›.conj_mem _ (hγ_quot g) t)
    have hβ_inv_B : ∀ b ∈ B, β b = b⁻¹ := fun b hb => by
      change t * γ b * t⁻¹ = b⁻¹
      rw [hγ_fix b hb, ht_inv b hb]
    have hg_eq : β g = g * (g⁻¹ * β g) := by group
    conv_lhs => rw [hg_eq]
    rw [map_mul, hβ_inv_B _ hbg]
    group
  have hβ_ne1 : β ≠ 1 := fun h1 => hβ_out (h1 ▸ ⟨1, map_one _⟩)
  have hβ_ord : orderOf β = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hβ_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hβ_ne1
    · exact h2
  exact ⟨hβ_out, hβ_ord⟩

/-! ### Lemma 6.3 (`order-eight`) -/

/-- Lemma 6.3: Every nonabelian group of order 8 has a noninner involution. -/
lemma order_eight {P : Type} [Group P] [Finite P]
    (hcard : Nat.card P = 8) (hnc : ¬ ∀ a b : P, a * b = b * a) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP2 : IsPGroup 2 P := IsPGroup.of_card (by rw [hcard]; exact show 8 = 2 ^ 3 by norm_num)
  -- P has an element of order 4 (cannot be all squares = 1, nor cyclic of order 8).
  have hex4 : ∃ b : P, orderOf b = 4 := by
    have hnot_exp2 : ∃ b : P, b ^ 2 ≠ 1 := by
      by_contra hall; push Not at hall
      apply hnc; intro a b
      have h1 : ∀ x : P, x⁻¹ = x := fun x =>
        mul_left_cancel (a := x) (by rw [mul_inv_cancel, ← sq, hall x])
      calc a * b = (a * b)⁻¹ := (h1 _).symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [h1 b, h1 a]
    obtain ⟨b, hb2⟩ := hnot_exp2
    have hdvd : orderOf b ∣ 8 := hcard ▸ orderOf_dvd_natCard b
    have h1 : orderOf b ≠ 1 := fun h => hb2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have h2 : orderOf b ≠ 2 := fun h => hb2 (pow_eq_one_of_orderOf_eq h)
    have h8 : orderOf b ≠ 8 := fun h => by
      apply hnc
      have htop : Subgroup.zpowers b = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by
          rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard, Nat.card_zpowers, h])
      intro x y
      obtain ⟨i, hi⟩ : x ∈ Subgroup.zpowers b := htop ▸ Subgroup.mem_top x
      obtain ⟨j, hj⟩ : y ∈ Subgroup.zpowers b := htop ▸ Subgroup.mem_top y
      have hi' : b ^ i = x := hi; have hj' : b ^ j = y := hj
      rw [← hi', ← hj', ← zpow_add, add_comm, zpow_add]
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by
      have : 0 < orderOf b := orderOf_pos b; nlinarith
    have hk_le : k ≤ 8 := by
      have : 0 < orderOf b := orderOf_pos b; nlinarith
    have h4 : orderOf b = 4 := by
      interval_cases k <;> omega
    exact ⟨b, h4⟩
  obtain ⟨b, hb_ord⟩ := hex4
  let B : Subgroup P := Subgroup.zpowers b
  have hB_card : Nat.card B = 4 := by rw [Nat.card_zpowers, hb_ord]
  have hB_lt : B < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have : Nat.card B = Nat.card P := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    omega
  have hB_max : ∀ K : Subgroup P, B < K → K = ⊤ := by
    intro K hBK
    obtain ⟨m, hm⟩ := (hP2.to_subgroup K).exists_card_eq
    have hlt1 : Nat.card B < Nat.card K := by
      classical
      letI : Fintype P := Fintype.ofFinite P
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hBK)
    have hle2 : Nat.card K ≤ Nat.card P := by
      classical
      letI : Fintype P := Fintype.ofFinite P
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hm3 : m = 3 := by
      rw [hm, hB_card] at hlt1; rw [hm, hcard] at hle2
      have : 2 < m := by
        by_contra h; have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      have : m < 4 := by
        by_contra h; have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      omega
    exact subgroup_eq_of_le_of_card_ge le_top (by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard, hm, hm3]; norm_num)
  obtain ⟨hB_norm, φ, hφ_ker, hφ_surj⟩ := exists_hom_zmod_ker_eq_of_maximal hP2 hB_lt hB_max
  have : B.Normal := hB_norm
  have hB_ab : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; change b ^ i * b ^ j = b ^ j * b ^ i
    rw [← zpow_add, add_comm, zpow_add]
  obtain ⟨t, ht_phi⟩ := hφ_surj (Multiplicative.ofAdd (1 : ZMod 2))
  have ht_notB : t ∉ B := fun htB => by
    have h1 := (hφ_ker t).mpr htB
    rw [ht_phi] at h1
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h1
    exact one_ne_zero this
  have hP_cov : ∀ g : P, g ∈ B ∨ t⁻¹ * g ∈ B := by
    intro g
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φ g)) with h0 | h1
    · left; rw [← hφ_ker]; exact (congrArg Multiplicative.ofAdd h0 : φ g = 1)
    · right; rw [← hφ_ker, map_mul, map_inv, ht_phi]
      have hfg : φ g = Multiplicative.ofAdd (1 : ZMod 2) := congrArg Multiplicative.ofAdd h1
      rw [hfg, inv_mul_cancel]
  have hmul_notB : ∀ x y : P, x ∉ B → y ∉ B → x * y ∈ B := by
    intro x y hx hy
    have h1 : φ x = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φ x)) with h0 | h1
      · exact absurd ((hφ_ker x).mp (congrArg Multiplicative.ofAdd h0)) hx
      · exact congrArg Multiplicative.ofAdd h1
    have h2 : φ y = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φ y)) with h0 | h1
      · exact absurd ((hφ_ker y).mp (congrArg Multiplicative.ofAdd h0)) hy
      · exact congrArg Multiplicative.ofAdd h1
    rw [← hφ_ker, map_mul, h1, h2]
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    exact congrArg Multiplicative.ofAdd zmod2_one_add_one
  have ht_inv_b : t * b * t⁻¹ = b⁻¹ := by
    have hmem : t * b * t⁻¹ ∈ B := hB_norm.conj_mem b (Subgroup.mem_zpowers b) t
    rcases hmem with ⟨k, hk⟩
    have hk' : b ^ k = t * b * t⁻¹ := hk
    have hb4 : b ^ (4 : ℤ) = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; exact pow_eq_one_of_orderOf_eq hb_ord
    have hdiv := Int.mul_ediv_add_emod k 4
    have hk_mod : b ^ k = b ^ (k % 4) := by
      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hb4, one_zpow, one_mul]
    have hmod_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have htb_ne1 : t * b * t⁻¹ ≠ 1 := fun h => by
      have hb1 : b = 1 := by calc b = t⁻¹ * (t * b * t⁻¹) * t := by group
        _ = 1 := by rw [h]; group
      rw [hb1, orderOf_one] at hb_ord; norm_num at hb_ord
    have htb_sq_ne1 : (t * b * t⁻¹) ^ 2 ≠ 1 := fun h => by
      have h1 : b ^ 2 = 1 := by
        have hc := conj_pow_eq t⁻¹ b 2
        simp only [inv_inv] at hc
        rw [h] at hc
        calc b ^ 2 = t⁻¹ * (t * b ^ 2 * t⁻¹) * t := by group
          _ = 1 := by rw [← hc]; group
      have hdvd : 4 ∣ 2 := hb_ord ▸ orderOf_dvd_of_pow_eq_one h1
      omega
    rcases hmod_cases with h0 | h1 | h2 | h3
    · exfalso; rw [← hk', hk_mod, h0, zpow_zero] at htb_ne1; exact htb_ne1 rfl
    · exfalso
      have hcomm_tb : t * b = b * t := by
        have htb : t * b * t⁻¹ = b := by rw [← hk', hk_mod, h1, zpow_one]
        calc t * b = (t * b * t⁻¹) * t := by group
          _ = b * t := by rw [htb]
      have hcomm_tB : ∀ x ∈ B, t * x = x * t := by
        rintro _ ⟨i, rfl⟩; exact (Commute.zpow_right hcomm_tb i).eq
      apply hnc; intro x y
      rcases hP_cov x with hxB | htxB <;> rcases hP_cov y with hyB | htyB
      · exact hB_ab x hxB y hyB
      · have hy : y = t * (t⁻¹ * y) := by group
        rw [hy, ← mul_assoc, ← hcomm_tB x hxB, mul_assoc, hB_ab x hxB _ htyB, ← mul_assoc]
      · have hx : x = t * (t⁻¹ * x) := by group
        rw [hx, mul_assoc, hB_ab _ htxB y hyB, ← mul_assoc, hcomm_tB y hyB, mul_assoc]
      · have hx : x = t * (t⁻¹ * x) := by group
        have hy : y = t * (t⁻¹ * y) := by group
        rw [hx, hy]
        calc t * (t⁻¹ * x) * (t * (t⁻¹ * y))
            = t * ((t⁻¹ * x) * t) * (t⁻¹ * y) := by group
          _ = t * (t * (t⁻¹ * x)) * (t⁻¹ * y) := by rw [← hcomm_tB _ htxB]
          _ = t * t * ((t⁻¹ * x) * (t⁻¹ * y)) := by group
          _ = t * t * ((t⁻¹ * y) * (t⁻¹ * x)) := by rw [hB_ab _ htxB _ htyB]
          _ = t * (t * (t⁻¹ * y)) * (t⁻¹ * x) := by group
          _ = t * ((t⁻¹ * y) * t) * (t⁻¹ * x) := by rw [hcomm_tB _ htyB]
          _ = t * (t⁻¹ * y) * (t * (t⁻¹ * x)) := by group
    · exfalso
      apply htb_sq_ne1
      rw [← hk', hk_mod, h2, ← zpow_natCast, ← zpow_mul, show (2 : ℤ) * ((2 : ℕ) : ℤ) = 4 by norm_num, hb4]
    · rw [← hk', hk_mod, h3]
      calc b ^ (3 : ℤ) = b ^ (4 : ℤ) * b⁻¹ := by rw [show (3 : ℤ) = 4 + (-1) by norm_num, zpow_add, zpow_neg_one]
        _ = b⁻¹ := by rw [hb4, one_mul]
  have ht_inv_B : ∀ x ∈ B, t * x * t⁻¹ = x⁻¹ := by
    rintro _ ⟨i, rfl⟩
    change t * b ^ i * t⁻¹ = (b ^ i)⁻¹
    have h1 := conj_zpow_eq t⁻¹ b i
    simp only [inv_inv] at h1
    rw [← h1, ht_inv_b, inv_zpow]
  have hnotB_inv_b : ∀ g : P, g ∉ B → g⁻¹ * b * g = b⁻¹ := by
    intro g hg
    have htg : t⁻¹ * g ∈ B := (hP_cov g).resolve_left hg
    have hg_eq : g = t * (t⁻¹ * g) := by group
    have ht_inv_b' : t⁻¹ * b * t = b⁻¹ := by
      have h1 : t * (t⁻¹ * b * t) * t⁻¹ = b := by group
      have hmem : t⁻¹ * b * t ∈ B := by
        have := hB_norm.conj_mem b (Subgroup.mem_zpowers b) t⁻¹; simpa [mul_assoc] using this
      have h2 := ht_inv_B _ hmem
      have h3 : (t⁻¹ * b * t)⁻¹ = b := by
        calc (t⁻¹ * b * t)⁻¹ = t * (t⁻¹ * b * t) * t⁻¹ := h2.symm
          _ = b := h1
      calc t⁻¹ * b * t = ((t⁻¹ * b * t)⁻¹)⁻¹ := (inv_inv _).symm
        _ = b⁻¹ := by rw [h3]
    calc g⁻¹ * b * g = (t * (t⁻¹ * g))⁻¹ * b * (t * (t⁻¹ * g)) := by rw [← hg_eq]
      _ = (t⁻¹ * g)⁻¹ * (t⁻¹ * b * t) * (t⁻¹ * g) := by group
      _ = (t⁻¹ * g)⁻¹ * b⁻¹ * (t⁻¹ * g) := by rw [ht_inv_b']
      _ = (t⁻¹ * g)⁻¹ * ((t⁻¹ * g) * b⁻¹) := by rw [mul_assoc, hB_ab _ (B.inv_mem (Subgroup.mem_zpowers b)) _ htg]
      _ = b⁻¹ := by group
  have ht_quot : ∀ g : P, g⁻¹ * (t * g * t⁻¹) ∈ B := by
    intro g; rw [← hφ_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (φ t) (φ g)]; group
  classical
  let γFun : P → P := fun g => if g ∈ B then g else g * b
  have hγ_mul : ∀ g₁ g₂ : P, γFun (g₁ * g₂) = γFun g₁ * γFun g₂ := by
    intro g₁ g₂
    dsimp only [γFun]
    by_cases h1 : g₁ ∈ B <;> by_cases h2 : g₂ ∈ B
    · simp only [h1, h2, B.mul_mem h1 h2, ↓reduceIte]
    · have h12 : g₁ * g₂ ∉ B := fun h => h2 (by
        have hg2 : g₂ = g₁⁻¹ * (g₁ * g₂) := by group
        rw [hg2]; exact B.mul_mem (B.inv_mem h1) h)
      simp only [h1, h2, h12, ↓reduceIte, mul_assoc]
    · have h12 : g₁ * g₂ ∉ B := fun h => h1 (by
        have hg1 : g₁ = (g₁ * g₂) * g₂⁻¹ := by group
        rw [hg1]; exact B.mul_mem h (B.inv_mem h2))
      simp only [h1, h2, h12, ↓reduceIte]
      rw [mul_assoc, hB_ab g₂ h2 b (Subgroup.mem_zpowers b), ← mul_assoc]
    · have h12 : g₁ * g₂ ∈ B := hmul_notB g₁ g₂ h1 h2
      simp only [h1, h2, h12, ↓reduceIte]
      calc g₁ * g₂ = g₁ * g₂ * (b⁻¹ * b) := by group
        _ = g₁ * g₂ * ((g₂⁻¹ * b * g₂) * b) := by rw [hnotB_inv_b g₂ h2]
        _ = g₁ * b * (g₂ * b) := by group
  have hγ_inj : Function.Injective γFun := by
    intro g₁ g₂ h
    have hmem : ∀ g : P, γFun g ∈ B ↔ g ∈ B := fun g => by
      dsimp only [γFun]; split_ifs with hg
      · exact ⟨fun _ => hg, fun _ => hg⟩
      · exact ⟨fun hgb => absurd (by
          have hg_eq' : g = (g * b) * b⁻¹ := by group
          rw [hg_eq']
          exact B.mul_mem hgb (B.inv_mem (Subgroup.mem_zpowers b))) hg, fun h => absurd h hg⟩
    by_cases h1 : g₁ ∈ B
    · have h2 : g₂ ∈ B := (hmem g₂).mp (h ▸ (hmem g₁).mpr h1)
      simpa [γFun, h1, h2] using h
    · have h2 : g₂ ∉ B := fun h2' => h1 ((hmem g₁).mp (h.symm ▸ (hmem g₂).mpr h2'))
      simp only [γFun, h1, h2, ↓reduceIte] at h
      exact mul_right_cancel h
  let γHom : P →* P :=
    { toFun := γFun
      map_one' := by simp [γFun, B.one_mem]
      map_mul' := hγ_mul }
  let γ : MulAut P := MulEquiv.ofBijective γHom ⟨hγ_inj, Finite.injective_iff_surjective.mp hγ_inj⟩
  have hγ_fix : ∀ x ∈ B, γ x = x := fun x hx => by change (if x ∈ B then x else x * b) = x; simp [hx]
  have hγ_quot : ∀ g : P, g⁻¹ * γ g ∈ B := fun g => by
    change g⁻¹ * (if g ∈ B then g else g * b) ∈ B
    split_ifs
    · simp [B.one_mem]
    · simp only [inv_mul_cancel_left]; exact Subgroup.mem_zpowers b
  have hγ_out : γ ∉ (MulAut.conj (G := P)).range := by
    rintro ⟨w, hw⟩
    have hw_fix_b : w * b * w⁻¹ = b := by
      have := congrArg (fun f : MulAut P => f b) hw
      simpa [hγ_fix b (Subgroup.mem_zpowers b)] using this
    have hwB : w ∈ B := by
      by_contra hw_not
      have h1 := hnotB_inv_b w hw_not
      have h2 : w⁻¹ * b * w = b := by
        calc w⁻¹ * b * w = w⁻¹ * (w * b * w⁻¹) * w := by rw [hw_fix_b]
          _ = b := by group
      rw [h1] at h2
      have hsq : b ^ 2 = 1 := by
        calc b ^ 2 = b * b := sq b
          _ = b⁻¹ * b := by rw [h2]
          _ = 1 := inv_mul_cancel b
      have hdvd : 4 ∣ 2 := hb_ord ▸ orderOf_dvd_of_pow_eq_one hsq
      omega
    obtain ⟨k, hk⟩ := hwB
    have hwk : b ^ k = w := hk
    have hγt : w * t * w⁻¹ = t * b := by
      have := congrArg (fun f : MulAut P => f t) hw
      have hgt : γ t = t * b := by change (if t ∈ B then t else t * b) = t * b; simp [ht_notB]
      simpa [hgt] using this
    have ht_inv_w : t⁻¹ * w * t = w⁻¹ := by
      have h1 : t * (t⁻¹ * w * t) * t⁻¹ = w := by group
      have hmem : t⁻¹ * w * t ∈ B := by
        have := hB_norm.conj_mem w (hk ▸ Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩) t⁻¹
        simpa [mul_assoc] using this
      have h2 := ht_inv_B _ hmem
      have h3 : (t⁻¹ * w * t)⁻¹ = w := by calc (t⁻¹ * w * t)⁻¹ = t * (t⁻¹ * w * t) * t⁻¹ := h2.symm
        _ = w := h1
      calc t⁻¹ * w * t = ((t⁻¹ * w * t)⁻¹)⁻¹ := (inv_inv _).symm
        _ = w⁻¹ := by rw [h3]
    have hb_eq : b = b ^ (-(2 * k)) := by
      have h1 : t * b = t * (w⁻¹ * w⁻¹) := by
        calc t * b = w * t * w⁻¹ := hγt.symm
          _ = t * (t⁻¹ * w * t) * w⁻¹ := by group
          _ = t * (w⁻¹ * w⁻¹) := by rw [ht_inv_w, mul_assoc]
      have h2 : b = w⁻¹ * w⁻¹ := mul_left_cancel h1
      calc b = w⁻¹ * w⁻¹ := h2
        _ = (b ^ k)⁻¹ * (b ^ k)⁻¹ := by rw [hwk]
        _ = b ^ (-k) * b ^ (-k) := by rw [zpow_neg]
        _ = b ^ (-k + -k) := (zpow_add b (-k) (-k)).symm
        _ = b ^ (-(2 * k)) := by congr 1; ring
    have hpow1 : b ^ (2 * k + 1) = 1 := by
      calc b ^ (2 * k + 1) = b ^ (2 * k) * b := by rw [zpow_add, zpow_one]
        _ = b ^ (2 * k) * b ^ (-(2 * k)) := congrArg (b ^ (2 * k) * ·) hb_eq
        _ = b ^ (2 * k + -(2 * k)) := (zpow_add b _ _).symm
        _ = 1 := by rw [add_neg_cancel, zpow_zero]
    have hdvd : (4 : ℤ) ∣ 2 * k + 1 := by
      have := orderOf_dvd_of_zpow_eq_one' hpow1
      rwa [hb_ord] at this
    omega
  exact ⟨MulAut.conj t * γ, invert_aut B t ht_inv_B ht_quot γ hγ_fix hγ_quot hγ_out⟩

/-! ### Proposition 6.1 (`large`) -/

instance MaxElemAbelian.instYNormal {p : ℕ} {P : Type} [Group P] (S : MaxElemAbelian p P) :
    S.Y.Normal := S.Y_normal

lemma MaxElemAbelian.toE_eq_zero_iff {p : ℕ} {P : Type} [Group P] (S : MaxElemAbelian p P) (e : S.E) :
    S.toE e = 0 ↔ e = 1 :=
  ⟨fun h => by rw [← S.ofE_toE e, h, S.ofE_zero], fun h => by rw [h, S.toE_one]⟩

/-- The quotient representation of `Q = P / Y` on `EMod S` (well-defined since `Y ≤ D = C_P(E)`). -/
noncomputable def MaxElemAbelian.quotYRep {p : ℕ} {P : Type} [Group P] [Fact p.Prime]
    (S : MaxElemAbelian p P) : RightRep p (P ⧸ S.Y) (EMod S) where
  act q := S.conjRep.act ((qOut S.Y q : P) : P ⧸ S.E)
  act_one := by
    ext x
    have h1 : qOut S.Y 1 ∈ S.Y := (QuotientGroup.eq_one_iff _).mp (qOut_mk S.Y 1)
    rw [S.conjRep_act_mk]
    apply congrArg S.toE; ext
    have hc := h1.1 (S.ofE x).1 (S.ofE x).2
    calc (qOut S.Y 1)⁻¹ * (S.ofE x).1 * qOut S.Y 1 = (qOut S.Y 1)⁻¹ * (qOut S.Y 1 * (S.ofE x).1) := by
          rw [mul_assoc, hc]
      _ = (S.ofE x).1 := by group
  act_mul q₁ q₂ := by
    ext x
    change S.conjRep.act ((qOut S.Y (q₁ * q₂) : P) : P ⧸ S.E) x =
      S.conjRep.act ((qOut S.Y q₂ : P) : P ⧸ S.E) (S.conjRep.act ((qOut S.Y q₁ : P) : P ⧸ S.E) x)
    rw [← S.conjRep.act_mul_apply, ← QuotientGroup.mk_mul, S.conjRep_act_mk, S.conjRep_act_mk]
    have hY : (qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂) ∈ S.Y := by
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.mk_mul, qOut_mk, qOut_mk, qOut_mk]
    have hrel : qOut S.Y (q₁ * q₂) = (qOut S.Y q₁ * qOut S.Y q₂) *
        ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂)) := by group
    apply congrArg S.toE; ext
    conv_lhs => rw [hrel]
    have hconjE : (qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * (S.ofE x).1 * (qOut S.Y q₁ * qOut S.Y q₂) ∈ S.E := by
      have := S.hnorm.conj_mem (S.ofE x).1 (S.ofE x).2 (qOut S.Y q₁ * qOut S.Y q₂)⁻¹
      simpa [mul_assoc] using this
    have hc := hY.1 _ hconjE
    calc ((qOut S.Y q₁ * qOut S.Y q₂) * ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂)))⁻¹ *
            (S.ofE x).1 *
            ((qOut S.Y q₁ * qOut S.Y q₂) * ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂)))
        = ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂))⁻¹ *
            ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * (S.ofE x).1 * (qOut S.Y q₁ * qOut S.Y q₂)) *
            ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂)) := by group
      _ = ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂))⁻¹ *
            (((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * qOut S.Y (q₁ * q₂)) *
              ((qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * (S.ofE x).1 * (qOut S.Y q₁ * qOut S.Y q₂))) := by
            rw [mul_assoc, hc]
      _ = (qOut S.Y q₁ * qOut S.Y q₂)⁻¹ * (S.ofE x).1 * (qOut S.Y q₁ * qOut S.Y q₂) := by group

lemma MaxElemAbelian.quotYRep_act_mk {p : ℕ} {P : Type} [Group P] [Fact p.Prime]
    (S : MaxElemAbelian p P) (g : P) (x : EMod S) :
    S.quotYRep.act (g : P ⧸ S.Y) x = S.conjRep.act (g : P ⧸ S.E) x := by
  change S.conjRep.act ((qOut S.Y (g : P ⧸ S.Y) : P) : P ⧸ S.E) x = S.conjRep.act (g : P ⧸ S.E) x
  rw [S.conjRep_act_mk, S.conjRep_act_mk]
  have hY : g⁻¹ * qOut S.Y (g : P ⧸ S.Y) ∈ S.Y := by
    apply QuotientGroup.eq.mp; rw [qOut_mk]
  have hrel : qOut S.Y (g : P ⧸ S.Y) = g * (g⁻¹ * qOut S.Y (g : P ⧸ S.Y)) := by group
  apply congrArg S.toE; ext
  conv_lhs => rw [hrel]
  have hconjE : g⁻¹ * (S.ofE x).1 * g ∈ S.E := by
    have := S.hnorm.conj_mem (S.ofE x).1 (S.ofE x).2 g⁻¹; simpa [mul_assoc] using this
  have hc := hY.1 _ hconjE
  calc (g * (g⁻¹ * qOut S.Y (g : P ⧸ S.Y)))⁻¹ * (S.ofE x).1 * (g * (g⁻¹ * qOut S.Y (g : P ⧸ S.Y)))
      = (g⁻¹ * qOut S.Y (g : P ⧸ S.Y))⁻¹ * (g⁻¹ * (S.ofE x).1 * g) * (g⁻¹ * qOut S.Y (g : P ⧸ S.Y)) := by group
    _ = (g⁻¹ * qOut S.Y (g : P ⧸ S.Y))⁻¹ * ((g⁻¹ * qOut S.Y (g : P ⧸ S.Y)) * (g⁻¹ * (S.ofE x).1 * g)) := by
          rw [mul_assoc, hc]
    _ = g⁻¹ * (S.ofE x).1 * g := by group

set_option maxHeartbeats 800000 in
/-- Proposition 6.1 (`large`): For `p = 2`, saturated `E` and `b_G(E) > 0`, we have
    `Z = V` of order 2, `D = Y`, `E` is free over `𝔽_2[P/Y]` of rank 1, and `Y / E ≅ C_2 × C_2`
    with lifts `y, t ∈ Y` satisfying `y^2 = t^2 = [y, t] ≠ 1`. -/
lemma MaxElemAbelian.prop_large {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hb_pos : 0 < bVal S.conjRep) :
    S.Z = S.V ∧
    Module.finrank (ZMod 2) S.conjRep.fixed = 1 ∧
    S.D = S.Y ∧
    hVal S.quotYRep = 0 ∧
    (∃ y t : P, y ∈ S.Y ∧ t ∈ S.Y ∧ y ∉ S.E ∧ t ∉ S.E ∧ y⁻¹ * t ∉ S.E ∧
      y ^ 2 ≠ 1 ∧ y ^ 2 = t ^ 2 ∧ y⁻¹ * t⁻¹ * y * t = y ^ 2 ∧
      (∀ g ∈ S.Y, g ∈ S.E ∨ y⁻¹ * g ∈ S.E ∨ t⁻¹ * g ∈ S.E ∨ (y * t)⁻¹ * g ∈ S.E)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  have hQ_p : IsPGroup 2 (P ⧸ S.Y) := hP.to_quotient S.Y
  let T : Subgroup (P ⧸ S.E) := S.Y.map (QuotientGroup.mk' S.E)
  have hT_norm : T.Normal := map_normal_of_surjective (QuotientGroup.mk' S.E) QuotientGroup.mk_surjective S.Y
  let πQ : (P ⧸ S.E) →* (P ⧸ S.Y) := QuotientGroup.map S.E S.Y (MonoidHom.id P) S.E_le_Y
  have hπQ_surj : Function.Surjective πQ := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨(g : P ⧸ S.E), rfl⟩
  have hπQ_ker : πQ.ker = T := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · intro hq
      have hgY : g ∈ S.Y := (QuotientGroup.eq_one_iff g).mp hq
      exact ⟨g, hgY, rfl⟩
    · rintro ⟨y, hyY, hyq⟩
      have hye : y⁻¹ * g ∈ S.E := QuotientGroup.eq.mp hyq
      have hgY : g ∈ S.Y := by
        have : g = y * (y⁻¹ * g) := by group
        rw [this]; exact S.Y.mul_mem hyY (S.E_le_Y hye)
      exact (QuotientGroup.eq_one_iff g).mpr hgY
  have hρQ_fixed : S.quotYRep.fixed = S.conjRep.fixed := by
    ext x; constructor
    · intro hx q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← S.quotYRep_act_mk]; exact hx (g : P ⧸ S.Y)
    · intro hx q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [S.quotYRep_act_mk]; exact hx (g : P ⧸ S.E)
  -- Set A = Z(Y) as a subgroup of P.
  let A : Subgroup P :=
    { carrier := {a : P | a ∈ S.Y ∧ ∀ y ∈ S.Y, a * y = y * a}
      one_mem' := ⟨S.Y.one_mem, fun y _ => by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨S.Y.mul_mem ha.1 hb.1, fun y hy => by
        rw [mul_assoc, hb.2 y hy, ← mul_assoc, ha.2 y hy, mul_assoc]⟩
      inv_mem' := fun {a} ha => ⟨S.Y.inv_mem ha.1, fun y hy => by
        calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * y) * a⁻¹ := by rw [← ha.2 y hy]
          _ = y * a⁻¹ := by group⟩ }
  have hEZ_le_A : S.E ⊔ S.Z ≤ A := sup_le
    (fun e he => ⟨S.E_le_Y he, fun y hy => hy.1 e he⟩)
    (fun z hz => ⟨S.Z_le_Y hz, fun y _ => (Subgroup.mem_center_iff.mp hz y).symm⟩)
  have hA_le_Y : A ≤ S.Y := fun _ ha => ha.1
  have hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb => ha.2 b hb.1
  -- Step 1: 2 ^ (hVal quotYRep) * Nat.card (E ⊔ Z) = Nat.card A!
  have hν_card : 2 ^ hVal S.quotYRep * Nat.card (S.E ⊔ S.Z : Subgroup P) = Nat.card A := by
    -- Inject Der quotYRep into Der conjRep as derivations vanishing on T.
    let infl : Der S.quotYRep →ₗ[ZMod 2] Der S.conjRep :=
      { toFun := fun d => ⟨fun q => d.1 (πQ q), fun q₁ q₂ => by
          obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
          change d.1 ((g₁ * g₂ : P) : P ⧸ S.Y) = S.conjRep.act (g₂ : P ⧸ S.E) (d.1 (g₁ : P ⧸ S.Y)) + d.1 (g₂ : P ⧸ S.Y)
          rw [QuotientGroup.mk_mul, d.2, S.quotYRep_act_mk]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinfl_inj : Function.Injective infl := fun d₁ d₂ h => Subtype.ext (funext fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrFun (congrArg Subtype.val h) (g : P ⧸ S.E))
    -- Image of infl under stabAutEquivDer.symm corresponds exactly to {conj a | a ∈ A}!
    let fA : A →* (stabAut S.E) :=
      { toFun := fun a => ⟨MulAut.conj a.1, (S.conj_mem_stabAut_iff a.1).mpr a.2.1⟩
        map_one' := by ext g; simp
        map_mul' := fun a b => by ext g; simp [map_mul] }
    have hfA_ker : fA.ker = S.Z.subgroupOf A := by
      ext ⟨a, ha⟩; constructor
      · intro h
        have hc : MulAut.conj a = 1 := congrArg Subtype.val h
        change a ∈ Subgroup.center P
        rw [Subgroup.mem_center_iff]; intro g
        have := congrArg (fun f : MulAut P => f g) hc
        change a * g * a⁻¹ = g at this
        calc g * a = (a * g * a⁻¹) * a := by rw [this]
          _ = a * g := by group
      · intro haZ
        have haZ' : a ∈ Subgroup.center P := haZ
        apply Subtype.ext; ext g
        change a * g * a⁻¹ = g
        rw [← Subgroup.mem_center_iff.mp haZ' g]; group
    have hcard_range_fA : Nat.card fA.range * Nat.card S.Z = Nat.card A := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup fA.ker
      have h2 : Nat.card (A ⧸ fA.ker) = Nat.card fA.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange fA).toEquiv
      have h3 : Nat.card fA.ker = Nat.card S.Z := by
        rw [hfA_ker]
        exact Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun z => ⟨⟨z.1, hEZ_le_A (Subgroup.mem_sup_right z.2)⟩, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h2, h3] at h1; exact h1.symm
    -- Show Der quotYRep ≃ fA.range via stabAutEquivDer.symm ∘ infl!
    have himg : ∀ d : Der S.quotYRep, S.stabAutEquivDer.symm (infl d) ∈ fA.range := by
      intro d
      obtain ⟨w, hw⟩ := hsat (S.stabAutEquivDer.symm (infl d)).2
      have hwY : w ∈ S.Y := (S.conj_mem_stabAut_iff w).mp (hw ▸ (S.stabAutEquivDer.symm (infl d)).2)
      have hwA : w ∈ A := by
        refine ⟨hwY, fun y hyY => ?_⟩
        have h1 : S.stabAutEquivDer (S.stabAutEquivDer.symm (infl d)) = infl d :=
          S.stabAutEquivDer.apply_symm_apply _
        have h2 := congrFun (congrArg Subtype.val h1) (y : P ⧸ S.E)
        have hπy : πQ (y : P ⧸ S.E) = 1 := (QuotientGroup.eq_one_iff y).mpr hyY
        have hinfl0 : (infl d).1 (y : P ⧸ S.E) = 0 := by
          change d.1 (πQ (y : P ⧸ S.E)) = 0; rw [hπy, der_one _ d.2]
        rw [hinfl0] at h2
        -- Unpack stabAutEquivDer on (y : P ⧸ S.E)
        have hrep : (qOut S.E (y : P ⧸ S.E))⁻¹ * (S.stabAutEquivDer.symm (infl d)).1 (qOut S.E (y : P ⧸ S.E)) =
            y⁻¹ * (MulAut.conj w) y := by
          have he : (qOut S.E (y : P ⧸ S.E))⁻¹ * y ∈ S.E := QuotientGroup.eq.mp (qOut_mk S.E _)
          have hy_eq : y = qOut S.E (y : P ⧸ S.E) * ((qOut S.E (y : P ⧸ S.E))⁻¹ * y) := by group
          have hαy : (S.stabAutEquivDer.symm (infl d)).1 y =
              (S.stabAutEquivDer.symm (infl d)).1 (qOut S.E (y : P ⧸ S.E)) * ((qOut S.E (y : P ⧸ S.E))⁻¹ * y) := by
            conv_lhs => rw [hy_eq]
            rw [map_mul, (S.stabAutEquivDer.symm (infl d)).2.1 _ he]
          have hα_eq : (S.stabAutEquivDer.symm (infl d)).1 = MulAut.conj w := hw.symm
          rw [← hα_eq, hαy]
          have hc := S.hcomm _ ((S.stabAutEquivDer.symm (infl d)).2.2 (qOut S.E (y : P ⧸ S.E))) _ he
          calc (qOut S.E (y : P ⧸ S.E))⁻¹ * (S.stabAutEquivDer.symm (infl d)).1 (qOut S.E (y : P ⧸ S.E))
              = ((qOut S.E (y : P ⧸ S.E))⁻¹ * y)⁻¹ *
                  (((qOut S.E (y : P ⧸ S.E))⁻¹ * (S.stabAutEquivDer.symm (infl d)).1 (qOut S.E (y : P ⧸ S.E))) *
                    ((qOut S.E (y : P ⧸ S.E))⁻¹ * y)) := by rw [hc]; group
            _ = y⁻¹ * ((S.stabAutEquivDer.symm (infl d)).1 (qOut S.E (y : P ⧸ S.E)) *
                  ((qOut S.E (y : P ⧸ S.E))⁻¹ * y)) := by group
        have hzero : S.toE ⟨y⁻¹ * (MulAut.conj w) y, by
            rw [← hrep]; exact (S.stabAutEquivDer.symm (infl d)).2.2 _⟩ = 0 := by
          convert h2 using 1; apply congrArg S.toE; exact Subtype.ext hrep.symm
        have hwy1 : y⁻¹ * (w * y * w⁻¹) = 1 :=
          congrArg Subtype.val ((S.toE_eq_zero_iff _).mp hzero)
        calc w * y = (y * (y⁻¹ * (w * y * w⁻¹))) * w := by group
          _ = y * w := by rw [hwy1, mul_one]
      exact ⟨⟨w, hwA⟩, Subtype.ext hw⟩
    have hcard_derQ : Nat.card (Der S.quotYRep) = Nat.card fA.range := by
      let ψ : Der S.quotYRep → fA.range := fun d => ⟨S.stabAutEquivDer.symm (infl d), himg d⟩
      have hψ_inj : Function.Injective ψ := fun d₁ d₂ h =>
        hinfl_inj (S.stabAutEquivDer.symm.injective (congrArg Subtype.val h))
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨α, ⟨⟨a, haA⟩, ha_eq⟩⟩
        let dG : Der S.conjRep := S.stabAutEquivDer α
        have hdG_T : ∀ q ∈ T, dG.1 q = 0 := by
          rintro _ ⟨y, hyY, rfl⟩
          change S.toE ⟨(qOut S.E (y : P ⧸ S.E))⁻¹ * α.1 (qOut S.E (y : P ⧸ S.E)), _⟩ = 0
          have hα_conj : α.1 = MulAut.conj a := (congrArg Subtype.val ha_eq).symm
          have he : (qOut S.E (y : P ⧸ S.E))⁻¹ * y ∈ S.E := QuotientGroup.eq.mp (qOut_mk S.E _)
          have hqY : qOut S.E (y : P ⧸ S.E) ∈ S.Y := by
            have : qOut S.E (y : P ⧸ S.E) = y * ((qOut S.E (y : P ⧸ S.E))⁻¹ * y)⁻¹ := by group
            rw [this]; exact S.Y.mul_mem hyY (S.E_le_Y (S.E.inv_mem he))
          have h1 : (qOut S.E (y : P ⧸ S.E))⁻¹ * α.1 (qOut S.E (y : P ⧸ S.E)) = 1 := by
            rw [hα_conj]; change (qOut S.E (y : P ⧸ S.E))⁻¹ * (a * qOut S.E (y : P ⧸ S.E) * a⁻¹) = 1
            rw [haA.2 _ hqY]; group
          rw [show (⟨(qOut S.E (y : P ⧸ S.E))⁻¹ * α.1 (qOut S.E (y : P ⧸ S.E)), α.2.2 _⟩ : S.E) = 1 from
            Subtype.ext h1, S.toE_one]
        have hdG_const : ∀ q₁ q₂ : P ⧸ S.E, πQ q₁ = πQ q₂ → dG.1 q₁ = dG.1 q₂ := by
          intro q₁ q₂ hq
          have ht : q₁⁻¹ * q₂ ∈ T := hπQ_ker ▸ (by change πQ (q₁⁻¹ * q₂) = 1; rw [map_mul, map_inv, hq, inv_mul_cancel])
          have h2 : q₂ = q₁ * (q₁⁻¹ * q₂) := by group
          conv_rhs => rw [h2, dG.2, hdG_T _ ht, add_zero]
          rcases ht with ⟨y, hyY, hyq⟩
          rw [← hyq]
          change dG.1 q₁ = S.conjRep.act (y : P ⧸ S.E) (dG.1 q₁)
          rw [S.conjRep_act_mk]
          symm
          apply congrArg S.toE; ext
          have hc := hyY.1 (S.ofE (dG.1 q₁)).1 (S.ofE (dG.1 q₁)).2
          calc y⁻¹ * (S.ofE (dG.1 q₁)).1 * y = y⁻¹ * (y * (S.ofE (dG.1 q₁)).1) := by rw [mul_assoc, hc]
            _ = (S.ofE (dG.1 q₁)).1 := by group
        let dQ : Der S.quotYRep :=
          { val := fun q => dG.1 ((qOut S.Y q : P) : P ⧸ S.E)
            property := fun q₁ q₂ => by
              have h12 : πQ (((qOut S.Y (q₁ * q₂) : P) : P ⧸ S.E)) =
                  πQ ((((qOut S.Y q₁ : P) : P ⧸ S.E)) * (((qOut S.Y q₂ : P) : P ⧸ S.E))) := by
                rw [map_mul]
                change ((qOut S.Y (q₁ * q₂) : P) : P ⧸ S.Y) =
                  ((qOut S.Y q₁ : P) : P ⧸ S.Y) * ((qOut S.Y q₂ : P) : P ⧸ S.Y)
                rw [qOut_mk, qOut_mk, qOut_mk]
              dsimp only
              rw [hdG_const _ _ h12, dG.2]; rfl }
        refine ⟨dQ, Subtype.ext ?_⟩
        have hinfl_eq : infl dQ = dG := Subtype.ext (funext fun q => by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          apply hdG_const
          change ((qOut S.Y (g : P ⧸ S.Y) : P) : P ⧸ S.Y) = (g : P ⧸ S.Y); exact qOut_mk S.Y _)
        change S.stabAutEquivDer.symm (infl dQ) = α
        rw [hinfl_eq, S.stabAutEquivDer.symm_apply_apply]
      exact Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
    -- Now assemble cardinalities: |Der quotYRep| * |V| = 2^(hVal quotYRep) * |E| and |E ⊔ Z| * |V| = |E| * |Z|.
    have hcard_derQ_pow : Nat.card (Der S.quotYRep) = 2 ^ Module.finrank (ZMod 2) (Der S.quotYRep) := by
      letI : Fintype (Der S.quotYRep) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    have hcard_E : Nat.card S.E = 2 ^ Module.finrank (ZMod 2) (EMod S) := by
      letI : Fintype (EMod S) := Fintype.ofFinite _
      have heq : Nat.card S.E = Nat.card (EMod S) :=
        Nat.card_congr { toFun := S.toE, invFun := S.ofE, left_inv := S.ofE_toE, right_inv := S.toE_ofE }
      rw [heq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    have hcard_V : Nat.card S.V = 2 ^ Module.finrank (ZMod 2) S.quotYRep.fixed := by
      rw [hρQ_fixed]; exact S.card_V_eq_pow
    have hfin_le := finrank_sub_fixed_le_der S.quotYRep
    have hder_V : Nat.card (Der S.quotYRep) * Nat.card S.V = 2 ^ hVal S.quotYRep * Nat.card S.E := by
      rw [hcard_derQ_pow, hcard_V, hcard_E, ← pow_add, ← pow_add]
      congr 1; unfold hVal; omega
    -- |E ⊔ Z| * |V| = |E| * |Z|
    have hZ_norm_EZ : (S.Z.subgroupOf (S.E ⊔ S.Z)).Normal := ⟨fun x hx g => by
      change g.1 * x.1 * g.1⁻¹ ∈ S.Z
      have hxz : x.1 ∈ S.Z := hx
      have : g.1 * x.1 * g.1⁻¹ = x.1 := by rw [Subgroup.mem_center_iff.mp hxz g.1]; group
      rw [this]; exact hxz⟩
    have hEZ_V : Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V = Nat.card S.E * Nat.card S.Z := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (S.Z.subgroupOf (S.E ⊔ S.Z))
      have h2 : Nat.card (S.Z.subgroupOf (S.E ⊔ S.Z)) = Nat.card S.Z :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun z => ⟨⟨z.1, Subgroup.mem_sup_right z.2⟩, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have h3 : Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.V =
          Nat.card S.E := by
        let g : S.E →* ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) :=
          (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_left)
        have hg_surj : Function.Surjective g := by
          intro q
          obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rcases (mem_sup_normal S.E S.Z).mp hx with ⟨e, he, z, hz, rfl⟩
          refine ⟨⟨e, he⟩, ?_⟩
          exact QuotientGroup.eq.mpr (by change e⁻¹ * (e * z) ∈ S.Z; simpa using hz)
        have hg_ker : g.ker = S.V.subgroupOf S.E := by
          ext ⟨e, he⟩
          rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
          change QuotientGroup.mk (s := S.Z.subgroupOf (S.E ⊔ S.Z)) ⟨e, Subgroup.mem_sup_left he⟩ = 1 ↔ e ∈ S.V
          rw [QuotientGroup.eq_one_iff]
          exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
        have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
        have h5 : Nat.card (S.E ⧸ g.ker) =
            Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) :=
          Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective g hg_surj).toEquiv)
        have h6 : Nat.card g.ker = Nat.card S.V := by
          rw [hg_ker]
          exact Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun v => ⟨⟨v.1, v.2.2⟩, v.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h5, h6] at h4; exact h4.symm
      calc Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V
          = Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.Z * Nat.card S.V := by
              rw [h1, h2]
        _ = (Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.V) * Nat.card S.Z := by ring
        _ = Nat.card S.E * Nat.card S.Z := by rw [h3]
    have hVpos : 0 < Nat.card S.V := Nat.card_pos
    have hmulV : (2 ^ hVal S.quotYRep * Nat.card (S.E ⊔ S.Z : Subgroup P)) * Nat.card S.V =
        Nat.card A * Nat.card S.V := by
      calc (2 ^ hVal S.quotYRep * Nat.card (S.E ⊔ S.Z : Subgroup P)) * Nat.card S.V
          = 2 ^ hVal S.quotYRep * (Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V) := by ring
        _ = (2 ^ hVal S.quotYRep * Nat.card S.E) * Nat.card S.Z := by rw [hEZ_V]; ring
        _ = (Nat.card (Der S.quotYRep) * Nat.card S.V) * Nat.card S.Z := by rw [← hder_V]
        _ = (Nat.card fA.range * Nat.card S.Z) * Nat.card S.V := by rw [hcard_derQ]; ring
        _ = Nat.card A * Nat.card S.V := by rw [hcard_range_fA]
    exact mul_right_cancel₀ hVpos.ne' hmulV
  -- Step 2: Squaring on A gives ν := hVal quotYRep < z := finrank fixed!
  rcases S.prop_power_basic with ⟨hYcomm, hYpow, hYord⟩
  let sqA : A →* S.Z :=
    { toFun := fun a => ⟨a.1 ^ 2, hYpow a.1 a.2.1⟩
      map_one' := Subtype.ext (one_pow 2)
      map_mul' := fun a b => Subtype.ext (Commute.mul_pow (hA_ab a.1 a.2 b.1 b.2) 2) }
  let sqZ : S.Z →* S.Z :=
    { toFun := fun z => ⟨z.1 ^ 2, S.Z.pow_mem z.2 2⟩
      map_one' := Subtype.ext (one_pow 2)
      map_mul' := fun a b => Subtype.ext (Commute.mul_pow (Subgroup.mem_center_iff.mp a.2 b.1).symm 2) }
  have hsqZ_ker : Nat.card sqZ.ker = Nat.card S.V := by
    have hker_iff : ∀ z : S.Z, z ∈ sqZ.ker ↔ z.1 ∈ S.V := fun z => by
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change z.1 ^ 2 = 1 ↔ z.1 ∈ S.Z ∧ z.1 ∈ S.E
      refine ⟨fun h => ⟨z.2, hYord z.1 (S.Z_le_Y z.2) h⟩,
        fun h => S.hexp z.1 h.2⟩
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, (hker_iff x.1).mp x.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.1⟩, (hker_iff ⟨v.1, v.2.1⟩).mpr v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsqZ_norm : sqZ.range.Normal := ⟨fun x hx g => by
    have h1 : g * x * g⁻¹ = x := Subtype.ext (by
      change g.1 * x.1 * g.1⁻¹ = x.1
      rw [Subgroup.mem_center_iff.mp x.2 g.1]; group)
    rw [h1]; exact hx⟩
  have hsqZ_idx : Nat.card (S.Z ⧸ sqZ.range) = Nat.card S.V := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqZ.range
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqZ.ker
    have h3 : Nat.card (S.Z ⧸ sqZ.ker) = Nat.card sqZ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqZ).toEquiv
    rw [h3, hsqZ_ker] at h2
    have hpos : 0 < Nat.card sqZ.range := Nat.card_pos
    exact mul_right_cancel₀ hpos.ne' (by rw [← h1, h2, mul_comm])
  have hsqA_ker : sqA.ker = S.E.subgroupOf A := by
    ext ⟨a, ha⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
    change a ^ 2 = 1 ↔ a ∈ S.E
    exact ⟨hYord a ha.1, S.hexp a⟩
  have hsqA_EZ : ∀ a : A, sqA a ∈ sqZ.range ↔ a.1 ∈ (S.E ⊔ S.Z : Subgroup P) := by
    intro ⟨a, ha⟩; constructor
    · rintro ⟨⟨z, hz⟩, hza⟩
      have h1 : z ^ 2 = a ^ 2 := congrArg Subtype.val hza
      have h2 : (a * z⁻¹) ^ 2 = 1 := by
        rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (S.Z.inv_mem hz) a) 2, inv_pow, ← h1, mul_inv_cancel]
      have hae : a * z⁻¹ ∈ S.E := hYord _ (S.Y.mul_mem ha.1 (S.Z_le_Y (S.Z.inv_mem hz))) h2
      change a ∈ S.E ⊔ S.Z
      have : a = (a * z⁻¹) * z := by group
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hae) (Subgroup.mem_sup_right hz)
    · intro haEZ
      rcases (mem_sup_normal S.E S.Z).mp haEZ with ⟨e, he, z, hz, rfl⟩
      refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
      change z ^ 2 = (e * z) ^ 2
      rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hz e) 2, S.hexp e he, one_mul]
  let φsq : A →* (S.Z ⧸ sqZ.range) := (QuotientGroup.mk' sqZ.range).comp sqA
  have hφsq_ker : φsq.ker = (S.E ⊔ S.Z : Subgroup P).subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change QuotientGroup.mk (s := sqZ.range) (sqA a) = 1 ↔ a.1 ∈ (S.E ⊔ S.Z : Subgroup P)
    rw [QuotientGroup.eq_one_iff]
    exact hsqA_EZ a
  have hφsq_card : Nat.card φsq.range = 2 ^ hVal S.quotYRep := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φsq.ker
    have h2 : Nat.card (A ⧸ φsq.ker) = Nat.card φsq.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φsq).toEquiv
    have h3 : Nat.card φsq.ker = Nat.card (S.E ⊔ S.Z : Subgroup P) := by
      rw [hφsq_ker]
      exact Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hEZ_le_A x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2, h3, ← hν_card] at h1
    have hpos : 0 < Nat.card (S.E ⊔ S.Z : Subgroup P) := Nat.card_pos
    exact (mul_right_cancel₀ hpos.ne' h1).symm
  have hν_le_z : hVal S.quotYRep ≤ Module.finrank (ZMod 2) S.conjRep.fixed := by
    have hle : Nat.card φsq.range ≤ Nat.card (S.Z ⧸ sqZ.range) := by
      letI : Fintype (S.Z ⧸ sqZ.range) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hφsq_card, hsqZ_idx, S.card_V_eq_pow] at hle
    by_contra hgt
    have : 2 ^ (Module.finrank (ZMod 2) S.conjRep.fixed) < 2 ^ hVal S.quotYRep :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hν_lt_z : hVal S.quotYRep < Module.finrank (ZMod 2) S.conjRep.fixed := by
    by_contra hge
    have heq : hVal S.quotYRep = Module.finrank (ZMod 2) S.conjRep.fixed := by omega
    have htop : φsq.range = ⊤ := subgroup_eq_of_le_of_card_ge le_top (by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hsqZ_idx, S.card_V_eq_pow, hφsq_card, heq])
    -- Then sqA is surjective on Z / Z^2, hence sqA is surjective onto Z (by Burnside/Frattini or induction on |Z|):
    -- Actually even easier: |A / E| = |A / (E ⊔ Z)| * |(E ⊔ Z) / E| = 2^ν * |Z / V| = |V| * |Z / V| = |Z|!
    -- So |sqA.range| = |A / ker sqA| = |A / E| = |Z|, hence sqA.range = ⊤!
    have hsqA_top : sqA.range = ⊤ := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqA.ker
      have h2 : Nat.card (A ⧸ sqA.ker) = Nat.card sqA.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange sqA).toEquiv
      have h3 : Nat.card sqA.ker = Nat.card S.E := by
        rw [hsqA_ker]
        exact Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun e => ⟨⟨e.1, hEZ_le_A (Subgroup.mem_sup_left e.2)⟩, e.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h2, h3] at h1
      -- |A| = 2^z * |E ⊔ Z| = |V| * |E ⊔ Z| = |E| * |Z|!
      have hEZ_V : Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V = Nat.card S.E * Nat.card S.Z := by
        have : (S.Z.subgroupOf (S.E ⊔ S.Z)).Normal := ⟨fun x hx g => by
          change g.1 * x.1 * g.1⁻¹ ∈ S.Z
          have hxz : x.1 ∈ S.Z := hx
          have : g.1 * x.1 * g.1⁻¹ = x.1 := by rw [Subgroup.mem_center_iff.mp hxz g.1]; group
          rw [this]; exact hxz⟩
        have ha := Subgroup.card_eq_card_quotient_mul_card_subgroup (S.Z.subgroupOf (S.E ⊔ S.Z))
        have hb : Nat.card (S.Z.subgroupOf (S.E ⊔ S.Z)) = Nat.card S.Z :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun z => ⟨⟨z.1, Subgroup.mem_sup_right z.2⟩, z.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        let g : S.E →* ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) :=
          (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_left)
        have hg_surj : Function.Surjective g := by
          intro q; obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rcases (mem_sup_normal S.E S.Z).mp hx with ⟨e, he, z, hz, rfl⟩
          refine ⟨⟨e, he⟩, QuotientGroup.eq.mpr (by change e⁻¹ * (e * z) ∈ S.Z; simpa using hz)⟩
        have hg_ker : g.ker = S.V.subgroupOf S.E := by
          ext ⟨e, he⟩
          rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
          change QuotientGroup.mk (s := S.Z.subgroupOf (S.E ⊔ S.Z)) ⟨e, Subgroup.mem_sup_left he⟩ = 1 ↔ e ∈ S.V
          rw [QuotientGroup.eq_one_iff]
          exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
        have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
        have hd : Nat.card (S.E ⧸ g.ker) =
            Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg_surj).toEquiv
        have hf : Nat.card g.ker = Nat.card S.V := by
          rw [hg_ker]
          exact Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun v => ⟨⟨v.1, v.2.2⟩, v.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hd, hf] at hc
        calc Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V
            = Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.Z * Nat.card S.V := by
                rw [ha, hb]
          _ = (Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.Z.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.V) * Nat.card S.Z := by ring
          _ = Nat.card S.E * Nat.card S.Z := by rw [← hc]
      have hA_eq : Nat.card A = Nat.card S.Z * Nat.card S.E := by
        rw [← hν_card, heq, ← S.card_V_eq_pow, mul_comm, hEZ_V, mul_comm]
      rw [hA_eq] at h1
      have hEpos : 0 < Nat.card S.E := Nat.card_pos
      have hsq_card : Nat.card sqA.range = Nat.card S.Z := (mul_right_cancel₀ hEpos.ne' h1).symm
      exact subgroup_eq_of_le_of_card_ge le_top (by
        rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hsq_card])
    -- Hence Y = A, so Y is abelian, contradicting b_G(E) > 0 via pow_hom_on_Y!
    have hY_ab : ∀ x ∈ S.Y, ∀ y ∈ S.Y, x * y = y * x := by
      have hY_eq_A : ∀ y ∈ S.Y, y ∈ A := by
        intro y hy
        obtain ⟨c, hc⟩ : ⟨y ^ 2, hYpow y hy⟩ ∈ sqA.range := hsqA_top ▸ Subgroup.mem_top _
        have hc2 : c.1 ^ 2 = y ^ 2 := congrArg Subtype.val hc
        have hsq1 : (y * c.1⁻¹) ^ 2 = 1 := by
          have hcy : Commute y c.1⁻¹ := (c.2.2 y hy |> fun h => by
            calc y * c.1⁻¹ = c.1⁻¹ * (c.1 * y) * c.1⁻¹ := by group
              _ = c.1⁻¹ * (y * c.1) * c.1⁻¹ := by rw [← h]
              _ = c.1⁻¹ * y := by group)
          rw [hcy.mul_pow, inv_pow, hc2, mul_inv_cancel]
        have hycE : y * c.1⁻¹ ∈ S.E := hYord _ (S.Y.mul_mem hy (S.Y.inv_mem c.2.1)) hsq1
        have : y = (y * c.1⁻¹) * c.1 := by group
        rw [this]; exact A.mul_mem (hEZ_le_A (Subgroup.mem_sup_left hycE)) c.2
      intro x hx y hy; exact hA_ab x (hY_eq_A x hx) y (hY_eq_A y hy)
    obtain ⟨_, _, _, hsat_imp⟩ := S.pow_hom_on_Y (Or.inr hY_ab)
    have hble := (hsat_imp hsat).1
    omega
  -- Step 3: Apply restriction_bound to ⊥ ≤ Q and T ≤ G to force z = 1 and ν = 0!
  let n := Module.finrank (ZMod 2) (EMod S)
  let z := Module.finrank (ZMod 2) S.conjRep.fixed
  let h := hVal S.conjRep
  let ν := hVal S.quotYRep
  have hbound1 : (Nat.card (P ⧸ S.Y) : ℤ) * ((z : ℤ) - (ν : ℤ)) ≤ (n : ℤ) := by
    have hbd := restriction_bound hQ_p S.quotYRep ⊥
    have hcardBot : Nat.card ((P ⧸ S.Y) ⧸ (⊥ : Subgroup (P ⧸ S.Y))) = Nat.card (P ⧸ S.Y) :=
      Nat.card_congr (QuotientGroup.quotientBot (G := P ⧸ S.Y)).toEquiv
    have hbBot : bVal (S.quotYRep.restrict ⊥) = -(n : ℤ) := by
      have hsub : Subsingleton (Der (S.quotYRep.restrict ⊥)) :=
        ⟨fun a b => Subtype.ext (funext fun x => by
          have hx : x = 1 := Subtype.ext x.2
          rw [hx]; exact (der_one _ a.2).trans (der_one _ b.2).symm)⟩
      have h0 : Module.finrank (ZMod 2) (Der (S.quotYRep.restrict ⊥)) = 0 :=
        @Module.finrank_zero_of_subsingleton (ZMod 2) _ _ _ _ _ hsub
      simp [bVal, h0, n]
    have hbQ : bVal S.quotYRep = (ν : ℤ) - (z : ℤ) := by
      have hcoe := hVal_coe S.quotYRep
      rw [hρQ_fixed] at hcoe
      dsimp only [ν, z]; linarith
    rw [hbBot, hcardBot, hbQ] at hbd; linarith
  have hT_triv : S.conjRep.restrict T = RightRep.trivial 2 T (EMod S) := by
    have hact : ∀ t : T, (S.conjRep.restrict T).act t = LinearMap.id := by
      rintro ⟨_, ⟨y, hyY, rfl⟩⟩; ext x
      change S.conjRep.act (y : P ⧸ S.E) x = x
      rw [S.conjRep_act_mk]; apply congrArg S.toE; ext
      have hc := hyY.1 (S.ofE x).1 (S.ofE x).2
      calc y⁻¹ * (S.ofE x).1 * y = y⁻¹ * (y * (S.ofE x).1) := by rw [mul_assoc, hc]
        _ = (S.ofE x).1 := by group
    cases h0 : S.conjRep.restrict T with
    | mk act h1 hm =>
      simp only [RightRep.trivial]
      congr 1; funext t
      have := hact t; rw [h0] at this; exact this
  have hbound2 : ((dRank 2 T : ℤ) - 1) * (n : ℤ) ≤ (Nat.card (P ⧸ S.Y) : ℤ) * ((h : ℤ) - (z : ℤ)) := by
    have hbd := restriction_bound hG_p S.conjRep T
    have hbT : bVal (S.conjRep.restrict T) = ((dRank 2 T : ℤ) - 1) * (n : ℤ) := by
      rw [hT_triv]; exact bVal_trivial
    have hcardQT : Nat.card ((P ⧸ S.E) ⧸ T) = Nat.card (P ⧸ S.Y) := by
      rw [← hπQ_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πQ hπQ_surj).toEquiv
    have hbG : bVal S.conjRep = (h : ℤ) - (z : ℤ) := by
      have := finrank_sub_fixed_le_der S.conjRep
      have hle : Module.finrank (ZMod 2) S.conjRep.fixed ≤ Module.finrank (ZMod 2) (EMod S) :=
        Submodule.finrank_le _
      simp only [bVal, h, hVal, z]; omega
    rw [hbT, hcardQT, hbG] at hbd; exact hbd
  -- h ≤ dRank 2 T because T surjects onto Y / (E ⊔ Z) which is elementary abelian of order 2^h!
  have hh_le_dT : h ≤ dRank 2 T := by
    have hEZ_norm_Y : ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y).Normal :=
      ⟨fun x hx y => by
        change y.1 * x.1 * y.1⁻¹ ∈ S.E ⊔ S.Z
        rcases (mem_sup_normal S.E S.Z).mp hx with ⟨e, he, z, hz, hx_eq⟩
        have hx1 : x.1 = e * z := hx_eq
        rw [hx1]
        have h1 : y.1 * (e * z) * y.1⁻¹ = (y.1 * e * y.1⁻¹) * z := by
          calc y.1 * (e * z) * y.1⁻¹ = y.1 * e * (z * y.1⁻¹) := by group
            _ = y.1 * e * (y.1⁻¹ * z) := by rw [Subgroup.mem_center_iff.mp hz y.1⁻¹]
            _ = (y.1 * e * y.1⁻¹) * z := by group
        rw [h1]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (S.hnorm.conj_mem e he y.1))
          (Subgroup.mem_sup_right hz)⟩
    let QY := S.Y ⧸ (S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y
    have hQY_card : Nat.card QY = 2 ^ h := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y)
      have h2 : Nat.card ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) = Nat.card (S.E ⊔ S.Z : Subgroup P) :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, sup_le S.E_le_Y S.Z_le_Y x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hsat_c := S.isSaturated_iff_card.mp hsat
      rw [h2, ← hsat_c] at h1
      have hpos : 0 < Nat.card (S.E ⊔ S.Z : Subgroup P) := Nat.card_pos
      exact (mul_right_cancel₀ hpos.ne' h1).symm
    have hQY_ab : ∀ a b : QY, a * b = b * a := by
      intro a b
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      change (x * y)⁻¹ * (y * x) ∈ S.E ⊔ S.Z
      have hc := hYcomm y hy x hx
      have heq : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y * x := by group
      rw [heq]; exact Subgroup.mem_sup_left hc.2
    have hQY_exp : ∀ a : QY, a ^ 2 = 1 := by
      intro a; obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective a
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change x ^ 2 ∈ S.E ⊔ S.Z; exact Subgroup.mem_sup_right (hYpow x hx)
    -- Construct surjection T →* QY via lift from Y →* QY (whose kernel contains E)!
    let fY : S.Y →* T :=
      { toFun := fun y => ⟨(y.1 : P ⧸ S.E), ⟨y.1, y.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hfY_surj : Function.Surjective fY := by
      rintro ⟨_, ⟨y, hy, rfl⟩⟩; exact ⟨⟨y, hy⟩, rfl⟩
    let φTY : T →* QY :=
      { toFun := fun t => QuotientGroup.mk (Classical.choose (hfY_surj t))
        map_one' := by
          have h1 := Classical.choose_spec (hfY_surj 1)
          have hE : (Classical.choose (hfY_surj 1)).1 ∈ S.E :=
            (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val h1)
          exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left hE)
        map_mul' := fun t₁ t₂ => by
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
          have h12 := Classical.choose_spec (hfY_surj (t₁ * t₂))
          have h1 := Classical.choose_spec (hfY_surj t₁)
          have h2 := Classical.choose_spec (hfY_surj t₂)
          have hq : (((Classical.choose (hfY_surj (t₁ * t₂))).1 : P) : P ⧸ S.E) =
              (((Classical.choose (hfY_surj t₁) * Classical.choose (hfY_surj t₂)).1 : P) : P ⧸ S.E) := by
            change (fY _).1 = (fY _).1; rw [map_mul, h12, h1, h2]
          exact Subgroup.mem_sup_left (QuotientGroup.eq.mp hq) }
    have hφTY_surj : Function.Surjective φTY := by
      intro q; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨fY y, ?_⟩
      change QuotientGroup.mk (Classical.choose (hfY_surj (fY y))) = QuotientGroup.mk y
      rw [QuotientGroup.eq]
      have h1 := Classical.choose_spec (hfY_surj (fY y))
      exact Subgroup.mem_sup_left (QuotientGroup.eq.mp (congrArg Subtype.val h1))
    have hle_pow : Nat.card QY ≤ 2 ^ dRank 2 T :=
      dRank_ge_of_surj_elemAbelian φTY hφTY_surj hQY_ab hQY_exp
    rw [hQY_card] at hle_pow
    by_contra hgt
    have : 2 ^ dRank 2 T < 2 ^ h := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hz_ge1 : 1 ≤ z := by
    have hV_nt : Nontrivial S.V := by
      -- S.Z is nontrivial (else P = 1 contradicting bVal > 0), pick central order-2 element in V!
      have hP_nt : Nontrivial P := by
        by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
        have : S.Y = S.E ⊔ S.Z := by ext x; simp [Subsingleton.elim x 1]
        have hfree := (S.prop_free hP hsat this).1
        have hle := finrank_sub_fixed_le_der S.conjRep
        have hb0 : bVal S.conjRep ≤ 0 := by
          simp only [bVal, hVal] at hfree hle ⊢; omega
        omega
      obtain ⟨v, hvZ, hv_ord⟩ := exists_central_order_p hP
      have hvE : v ∈ S.E := S.mem_E_of_mem_center_pow_eq_one hvZ (pow_eq_one_of_orderOf_eq hv_ord)
      exact ⟨⟨v, hvZ, hvE⟩, 1, fun h => by
        have hv1 : v = 1 := congrArg Subtype.val h
        rw [hv1, orderOf_one] at hv_ord; norm_num at hv_ord⟩
    have hcardV := S.card_V_eq_pow
    have h1lt : 1 < Nat.card S.V := Finite.one_lt_card_iff_nontrivial.mpr hV_nt
    rw [hcardV] at h1lt
    by_contra h0; have : Module.finrank (ZMod 2) S.conjRep.fixed = 0 := by dsimp only [z] at h0; omega
    rw [this, pow_zero] at h1lt; omega
  have hh_gt_z : z < h := by
    have hcoe := hVal_coe S.conjRep
    have : (z : ℤ) < (h : ℤ) := by dsimp only [h, z]; linarith
    exact_mod_cast this
  have hQ_pos : (0 : ℤ) < (Nat.card (P ⧸ S.Y) : ℤ) := Nat.cast_pos.mpr Nat.card_pos
  have hcomb : ((h : ℤ) - 1) * (Nat.card (P ⧸ S.Y) : ℤ) * ((z : ℤ) - (ν : ℤ)) ≤
      (Nat.card (P ⧸ S.Y) : ℤ) * ((h : ℤ) - (z : ℤ)) := by
    have h1 : ((h : ℤ) - 1) * (Nat.card (P ⧸ S.Y) : ℤ) * ((z : ℤ) - (ν : ℤ)) ≤ ((h : ℤ) - 1) * (n : ℤ) := by
      have : (0 : ℤ) ≤ (h : ℤ) - 1 := by omega
      nlinarith
    have h2 : ((h : ℤ) - 1) * (n : ℤ) ≤ ((dRank 2 T : ℤ) - 1) * (n : ℤ) := by nlinarith
    linarith
  have hineq : ((h : ℤ) - 1) * ((z : ℤ) - (ν : ℤ)) ≤ (h : ℤ) - (z : ℤ) := by
    nlinarith
  have hz1 : z = 1 := by nlinarith
  have hν0 : ν = 0 := by omega
  -- Step 4: E is free over 𝔽_2[Q] of rank 1, hence faithful ⇒ D = Y!
  obtain ⟨eFree⟩ := (hVal_eq_zero_iff_free hQ_p S.quotYRep).mp hν0
  have hDY : S.D = S.Y := by
    apply le_antisymm _ (fun y hy => hy.1)
    intro d hd
    have hq1 : (d : P ⧸ S.Y) = 1 := by
      by_contra hne
      have hfix_nt : Nontrivial S.quotYRep.fixed := by
        rw [hρQ_fixed]
        have hV2 : Nat.card S.V = 2 ^ 1 := by
          rw [S.card_V_eq_pow]; exact congrArg (2 ^ ·) hz1
        have h1 : 1 < Nat.card S.V := by omega
        have : Nontrivial S.V := Finite.one_lt_card_iff_nontrivial.mp h1
        obtain ⟨v, hv⟩ := exists_ne (1 : S.V)
        exact ⟨⟨S.toE ⟨v.1, v.2.2⟩, (S.mem_fixed_conjRep_iff _).mpr v.2.1⟩, 0, fun h0 => by
          have : S.toE ⟨v.1, v.2.2⟩ = 0 := congrArg Subtype.val h0
          have hv1 : v.1 = 1 := congrArg Subtype.val ((S.toE_eq_zero_iff _).mp this)
          exact hv (Subtype.ext hv1)⟩
      obtain ⟨v0, hv0⟩ := exists_ne (0 : S.quotYRep.fixed)
      let f0 : (P ⧸ S.Y) → S.quotYRep.fixed := Pi.single (1 : P ⧸ S.Y) v0
      let x0 : EMod S := eFree.equiv.symm f0
      have hact_id : S.quotYRep.act (d : P ⧸ S.Y) x0 = x0 := by
        rw [S.quotYRep_act_mk, S.conjRep_act_mk]
        apply congrArg S.toE; ext
        have hc := hd (S.ofE x0).1 (S.ofE x0).2
        calc d⁻¹ * (S.ofE x0).1 * d = d⁻¹ * (d * (S.ofE x0).1) := by rw [mul_assoc, hc]
          _ = (S.ofE x0).1 := by group
      have hfree_eq : (freeRep 2 (P ⧸ S.Y) S.quotYRep.fixed).act (d : P ⧸ S.Y) f0 = f0 := by
        have := eFree.map_act (d : P ⧸ S.Y) x0
        rw [hact_id, eFree.equiv.apply_symm_apply] at this
        exact this.symm
      have heval := congrFun hfree_eq (d : P ⧸ S.Y)⁻¹
      change f0 ((d : P ⧸ S.Y) * (d : P ⧸ S.Y)⁻¹) = f0 (d : P ⧸ S.Y)⁻¹ at heval
      rw [mul_inv_cancel] at heval
      have hne_inv : (d : P ⧸ S.Y)⁻¹ ≠ 1 := fun h => hne (inv_eq_one.mp h)
      simp only [f0, Pi.single_eq_same, Pi.single_eq_of_ne hne_inv] at heval
      exact hv0 heval
    exact (QuotientGroup.eq_one_iff d).mp hq1
  -- Step 5: Z = V and h = 2, plus lifts y, t ∈ Y!
  have hV_card2 : Nat.card S.V = 2 := by
    rw [S.card_V_eq_pow, show Module.finrank (ZMod 2) S.conjRep.fixed = 1 from hz1]; norm_num
  have hV_nt : Nontrivial S.V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv_ne1⟩ := exists_ne (1 : S.V)
  have hv_uniq : ∀ w ∈ S.V, w = 1 ∨ w = v.1 := by
    intro w hw
    by_contra hboth; push Not at hboth
    have h3 : 3 ≤ Nat.card S.V := by
      let f : Fin 3 → S.V := fun i => match i with
        | ⟨0, _⟩ => 1 | ⟨1, _⟩ => v | ⟨2, _⟩ => ⟨w, hw⟩
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact absurd hij.symm hv_ne1
        · exact absurd (show w = 1 from congrArg Subtype.val hij.symm) hboth.1
        · exact absurd hij hv_ne1
        · exact absurd (show w = v.1 from congrArg Subtype.val hij.symm) hboth.2
        · exact absurd hij hboth.1
        · exact absurd (show w = v.1 from congrArg Subtype.val hij) hboth.2
      let : Fintype S.V := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective f hinj
    omega
  have hv_sq1 : v.1 ^ 2 = 1 := S.hexp v.1 v.2.2
  have hv_ne1' : v.1 ≠ 1 := fun h => hv_ne1 (Subtype.ext h)
  have hnot_sqZ : ∀ (x : P) (hx : x ∈ S.Y), x ∉ (S.E ⊔ S.Z : Subgroup P) → ⟨x ^ 2, hYpow x hx⟩ ∉ sqZ.range := by
    intro x hx hxEZ hsq
    rcases hsq with ⟨⟨c, hcZ⟩, hc2⟩
    have hc2' : c ^ 2 = x ^ 2 := congrArg Subtype.val hc2
    have h1 : (x * c⁻¹) ^ 2 = 1 := by
      rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (S.Z.inv_mem hcZ) x) 2, inv_pow, ← hc2', mul_inv_cancel]
    have hE : x * c⁻¹ ∈ S.E := hYord _ (S.Y.mul_mem hx (S.Z_le_Y (S.Z.inv_mem hcZ))) h1
    have : x = (x * c⁻¹) * c := by group
    exact hxEZ (this ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left hE) (Subgroup.mem_sup_right hcZ))
  -- Since h ≥ 2, there exist x, y ∈ Y independent mod E ⊔ Z!
  have hY_idx_ge4 : 4 ≤ Nat.card (S.Y ⧸ (S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y)
    have h2 : Nat.card ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) = Nat.card (S.E ⊔ S.Z : Subgroup P) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, sup_le S.E_le_Y S.Z_le_Y x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsat_c := S.isSaturated_iff_card.mp hsat
    rw [h2, ← hsat_c] at h1
    have hpos : 0 < Nat.card (S.E ⊔ S.Z : Subgroup P) := Nat.card_pos
    have hcard_q : Nat.card (S.Y ⧸ (S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) = 2 ^ h :=
      (mul_right_cancel₀ hpos.ne' h1).symm
    rw [hcard_q]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ h by omega))
  have hEZ_lt_Y : S.E ⊔ S.Z < S.Y := lt_of_le_of_ne (sup_le S.E_le_Y S.Z_le_Y) (fun heq => by
    have hsat_c := S.isSaturated_iff_card.mp hsat
    rw [heq] at hsat_c
    have hpos : 0 < Nat.card S.Y := Nat.card_pos
    have hpow1 : 2 ^ h = 1 := mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact hsat_c)
    have h4 : 4 ≤ 2 ^ h := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ h by omega))
    omega)
  obtain ⟨x0, hx0Y, hx0EZ⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hEZ_lt_Y)
  have hEZx_lt_Y : (S.E ⊔ S.Z) ⊔ Subgroup.zpowers x0 < S.Y := by
    apply lt_of_le_of_ne (sup_le (sup_le S.E_le_Y S.Z_le_Y) (Subgroup.zpowers_le.mpr hx0Y))
    intro heq
    -- Then |Y / (E ⊔ Z)| ≤ 2 (since x0^2 ∈ Z ≤ E ⊔ Z!), contradicting ≥ 4!
    have hcov2 : ∀ g ∈ S.Y, g ∈ S.E ⊔ S.Z ∨ x0⁻¹ * g ∈ S.E ⊔ S.Z := by
      intro g hg
      have hEZ_norm_Y' : ((S.E ⊔ S.Z : Subgroup P)).Normal := ⟨fun u hu k => by
        rcases (mem_sup_normal S.E S.Z).mp hu with ⟨e, he, z, hz, rfl⟩
        have h1 : k * (e * z) * k⁻¹ = (k * e * k⁻¹) * z := by
          calc k * (e * z) * k⁻¹ = k * e * (z * k⁻¹) := by group
            _ = k * e * (k⁻¹ * z) := by rw [Subgroup.mem_center_iff.mp hz k⁻¹]
            _ = (k * e * k⁻¹) * z := by group
        rw [h1]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (S.hnorm.conj_mem e he k))
          (Subgroup.mem_sup_right hz)⟩
      rcases (mem_sup_normal (S.E ⊔ S.Z) (Subgroup.zpowers x0)).mp (heq ▸ hg) with
        ⟨u, hu, _, ⟨k, rfl⟩, rfl⟩
      have hx0_sq : x0 ^ (2 : ℤ) ∈ S.E ⊔ S.Z := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        exact Subgroup.mem_sup_right (hYpow x0 hx0Y)
      have hdiv := Int.mul_ediv_add_emod k 2
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      dsimp only
      rcases hmod with h0 | h1
      · left; rw [← hdiv, h0, add_zero, zpow_mul]
        exact Subgroup.mul_mem _ hu (Subgroup.zpow_mem _ hx0_sq _)
      · right
        have hxk : x0 ^ k = x0 * (x0 ^ (2 : ℤ)) ^ (k / 2) := by
          calc x0 ^ k = x0 ^ (1 + 2 * (k / 2)) := by congr 1; omega
            _ = x0 ^ (1 : ℤ) * x0 ^ (2 * (k / 2)) := zpow_add x0 1 _
            _ = x0 * (x0 ^ (2 : ℤ)) ^ (k / 2) := by rw [zpow_one, zpow_mul]
        rw [hxk]
        have : x0⁻¹ * (u * (x0 * (x0 ^ (2 : ℤ)) ^ (k / 2))) = (x0⁻¹ * u * x0) * (x0 ^ (2 : ℤ)) ^ (k / 2) := by group
        rw [this]
        have hconj : x0⁻¹ * u * x0 ∈ S.E ⊔ S.Z := by
          have := hEZ_norm_Y'.conj_mem u hu x0⁻¹; simpa [mul_assoc] using this
        exact Subgroup.mul_mem _ hconj (Subgroup.zpow_mem _ hx0_sq _)
    have hcard_le2 : Nat.card (S.Y ⧸ (S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) ≤ 2 := by
      let f : (S.Y ⧸ (S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) → Bool := fun q =>
        decide ((qOut ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) q).1 ∈ S.E ⊔ S.Z)
      have hinj : Function.Injective f := by
        intro q₁ q₂ hf
        set y₁ := qOut ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) q₁
        set y₂ := qOut ((S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) q₂
        rw [← qOut_mk _ q₁, ← qOut_mk _ q₂, QuotientGroup.eq]
        change y₁.1⁻¹ * y₂.1 ∈ S.E ⊔ S.Z
        by_cases h1 : y₁.1 ∈ S.E ⊔ S.Z
        · have h2 : y₂.1 ∈ S.E ⊔ S.Z := by
            have : f q₂ = true := by rw [← hf]; exact decide_eq_true h1
            exact of_decide_eq_true this
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) h2
        · have h2 : y₂.1 ∉ S.E ⊔ S.Z := fun h2' => by
            have : f q₁ = true := by rw [hf]; exact decide_eq_true h2'
            exact h1 (of_decide_eq_true this)
          have hx1 : x0⁻¹ * y₁.1 ∈ S.E ⊔ S.Z := (hcov2 y₁.1 y₁.2).resolve_left h1
          have hx2 : x0⁻¹ * y₂.1 ∈ S.E ⊔ S.Z := (hcov2 y₂.1 y₂.2).resolve_left h2
          have : y₁.1⁻¹ * y₂.1 = (x0⁻¹ * y₁.1)⁻¹ * (x0⁻¹ * y₂.1) := by group
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx1) hx2
      letI : Fintype (S.Y ⧸ (S.E ⊔ S.Z : Subgroup P).subgroupOf S.Y) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_injective f hinj).trans (by simp)
    omega
  obtain ⟨y0, hy0Y, hy0_not⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hEZx_lt_Y)
  have hy0EZ : y0 ∉ S.E ⊔ S.Z := fun h => hy0_not (Subgroup.mem_sup_left h)
  have hx0y0EZ : x0 * y0 ∉ S.E ⊔ S.Z := fun h => hy0_not (by
    have : y0 = x0⁻¹ * (x0 * y0) := by group
    have hx0_in : x0⁻¹ ∈ (S.E ⊔ S.Z) ⊔ Subgroup.zpowers x0 :=
      Subgroup.mem_sup_right (Subgroup.inv_mem _ (Subgroup.mem_zpowers x0))
    rw [this]; exact Subgroup.mul_mem _ hx0_in (Subgroup.mem_sup_left h))
  have hZ_eq_V : S.Z = S.V := by
    by_contra hne
    have hV_lt_Z : S.V < S.Z := lt_of_le_of_ne (fun _ hv => hv.1) (Ne.symm hne)
    have hZ_ge4 : 4 ≤ Nat.card S.Z := by
      obtain ⟨k, hk⟩ := (hP.to_subgroup S.Z).exists_card_eq
      have hlt : Nat.card S.V < Nat.card S.Z := by
        let : Fintype P := Fintype.ofFinite P
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hV_lt_Z)
      rw [hV_card2] at hlt
      rw [hk] at hlt ⊢
      have : 2 ≤ k := by
        by_contra h; have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
    -- Then sqZ.range is nontrivial (since |Z : sqZ.range| = |V| = 2 and |Z| ≥ 4), so v ∈ sqZ.range!
    have hsqZ_nt : Nontrivial sqZ.range := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqZ.range
      rw [hsqZ_idx, hV_card2] at h1
      exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw_mem, hw_ord⟩ := exists_central_order_p (hP.to_subgroup S.Z |>.to_subgroup sqZ.range)
    have hw_in_V : w.1.1 ∈ S.V := ⟨w.1.2, hYord w.1.1 (S.Z_le_Y w.1.2) (by
      have h2 := pow_eq_one_of_orderOf_eq hw_ord
      exact congrArg (fun a : sqZ.range => a.1.1) h2)⟩
    have hw_eq_v : w.1.1 = v.1 := (hv_uniq _ hw_in_V).resolve_left (fun h1 => by
      have : w = 1 := Subtype.ext (Subtype.ext h1)
      rw [this, orderOf_one] at hw_ord; norm_num at hw_ord)
    have hv_in_sqZ : (⟨v.1, v.2.1⟩ : S.Z) ∈ sqZ.range := by
      have : (⟨v.1, v.2.1⟩ : S.Z) = w.1 := Subtype.ext hw_eq_v.symm
      rw [this]; exact w.2
    -- Since |Z / sqZ.range| = 2, x0^2 and y0^2 both lie in the non-identity coset, so x0^2 * y0^2 ∈ sqZ.range!
    have hx2y2_sq : (⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z) * ⟨y0 ^ 2, hYpow y0 hy0Y⟩ ∈ sqZ.range := by
      have hcard2 : Nat.card (S.Z ⧸ sqZ.range) = 2 := by rw [hsqZ_idx, hV_card2]
      have hqx : (⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z) ∉ sqZ.range := hnot_sqZ x0 hx0Y hx0EZ
      have hqy : (⟨y0 ^ 2, hYpow y0 hy0Y⟩ : S.Z) ∉ sqZ.range := hnot_sqZ y0 hy0Y hy0EZ
      have heq_q : (QuotientGroup.mk (s := sqZ.range) ⟨x0 ^ 2, hYpow x0 hx0Y⟩) =
          (QuotientGroup.mk (s := sqZ.range) ⟨y0 ^ 2, hYpow y0 hy0Y⟩) := by
        by_contra hne_q
        have h3 : 3 ≤ Nat.card (S.Z ⧸ sqZ.range) := by
          let f : Fin 3 → (S.Z ⧸ sqZ.range) := fun i => match i with
            | ⟨0, _⟩ => 1
            | ⟨1, _⟩ => QuotientGroup.mk ⟨x0 ^ 2, hYpow x0 hx0Y⟩
            | ⟨2, _⟩ => QuotientGroup.mk ⟨y0 ^ 2, hYpow y0 hy0Y⟩
          have hinj : Function.Injective f := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
            · exact absurd ((QuotientGroup.eq_one_iff _).mp hij.symm) hqx
            · exact absurd ((QuotientGroup.eq_one_iff _).mp hij.symm) hqy
            · rcases hij with ⟨a, ha, h⟩; exact hqx ⟨⟨a, ha⟩, h⟩
            · exact absurd hij hne_q
            · rcases hij with ⟨a, ha, h⟩; exact hqy ⟨⟨a, ha⟩, h⟩
            · exact absurd hij.symm hne_q
          letI : Fintype (S.Z ⧸ sqZ.range) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj
        omega
      have hinv_mem : (⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z)⁻¹ * ⟨y0 ^ 2, hYpow y0 hy0Y⟩ ∈ sqZ.range :=
        QuotientGroup.eq.mp heq_q
      have hsq_mem : (⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z) ^ 2 ∈ sqZ.range := ⟨⟨x0 ^ 2, hYpow x0 hx0Y⟩, rfl⟩
      have heq : (⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z) * ⟨y0 ^ 2, hYpow y0 hy0Y⟩ =
          (⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z) ^ 2 * ((⟨x0 ^ 2, hYpow x0 hx0Y⟩ : S.Z)⁻¹ * ⟨y0 ^ 2, hYpow y0 hy0Y⟩) := by group
      rw [heq]; exact sqZ.range.mul_mem hsq_mem hinv_mem
    -- And [y0, x0] ∈ V ≤ sqZ.range, so (x0 * y0)^2 = x0^2 * y0^2 * [y0, x0] ∈ sqZ.range! Contradiction!
    have hcommV : y0⁻¹ * x0⁻¹ * y0 * x0 ∈ S.V := hYcomm y0 hy0Y x0 hx0Y
    have hcomm_sqZ : (⟨y0⁻¹ * x0⁻¹ * y0 * x0, hcommV.1⟩ : S.Z) ∈ sqZ.range := by
      rcases hv_uniq _ hcommV with h1 | hv1
      · rw [show (⟨y0⁻¹ * x0⁻¹ * y0 * x0, hcommV.1⟩ : S.Z) = 1 from Subtype.ext h1]; exact sqZ.range.one_mem
      · rw [show (⟨y0⁻¹ * x0⁻¹ * y0 * x0, hcommV.1⟩ : S.Z) = ⟨v.1, v.2.1⟩ from Subtype.ext hv1]; exact hv_in_sqZ
    have hprod_sq : (x0 * y0) ^ 2 = x0 ^ 2 * y0 ^ 2 * (y0⁻¹ * x0⁻¹ * y0 * x0) := by
      have h1 := mul_pow_of_commutator_central x0 y0
        (Subgroup.mem_center_iff.mp hcommV.1 x0) (Subgroup.mem_center_iff.mp hcommV.1 y0) 2
      simpa using h1
    have hxy_in_sqZ : (⟨(x0 * y0) ^ 2, hYpow _ (S.Y.mul_mem hx0Y hy0Y)⟩ : S.Z) ∈ sqZ.range := by
      have heq : (⟨(x0 * y0) ^ 2, hYpow _ (S.Y.mul_mem hx0Y hy0Y)⟩ : S.Z) =
          (⟨x0 ^ 2, hYpow x0 hx0Y⟩ * ⟨y0 ^ 2, hYpow y0 hy0Y⟩) * ⟨y0⁻¹ * x0⁻¹ * y0 * x0, hcommV.1⟩ :=
        Subtype.ext hprod_sq
      rw [heq]; exact sqZ.range.mul_mem hx2y2_sq hcomm_sqZ
    exact hnot_sqZ (x0 * y0) (S.Y.mul_mem hx0Y hy0Y) hx0y0EZ hxy_in_sqZ
  -- Since Z = V ≤ E, we have E ⊔ Z = E, and every element of Y \ E has square v!
  have hEZ_eq_E : S.E ⊔ S.Z = S.E := sup_eq_left.mpr (hZ_eq_V ▸ fun _ hv => hv.2)
  have hsq_v : ∀ x ∈ S.Y, x ∉ S.E → x ^ 2 = v.1 := fun x hxY hxE =>
    (hv_uniq _ (hZ_eq_V ▸ hYpow x hxY)).resolve_left (fun h1 => hxE (hYord x hxY h1))
  have hcomm_v : ∀ a ∈ S.Y, ∀ b ∈ S.Y, a ∉ S.E → b ∉ S.E → a * b ∉ S.E →
      b⁻¹ * a⁻¹ * b * a = v.1 := by
    intro a haY b hbY haE hbE habE
    have hcommV := hYcomm b hbY a haY
    have hprod := mul_pow_of_commutator_central a b
      (Subgroup.mem_center_iff.mp hcommV.1 a) (Subgroup.mem_center_iff.mp hcommV.1 b) 2
    simp only [Nat.choose_self, pow_one] at hprod
    rw [hsq_v _ (S.Y.mul_mem haY hbY) habE, hsq_v a haY haE, hsq_v b hbY hbE, ← sq, hv_sq1, one_mul] at hprod
    exact hprod.symm
  -- Prove h = 2: if h ≥ 3, pick x3 ∈ Y \ (E ⊔ ⟨x0, y0⟩) and get [y0 * x3, x0] = v^2 = 1 ≠ v!
  have hx0E : x0 ∉ S.E := hEZ_eq_E ▸ hx0EZ
  have hy0E : y0 ∉ S.E := hEZ_eq_E ▸ hy0EZ
  have hx0y0E : x0 * y0 ∉ S.E := hEZ_eq_E ▸ hx0y0EZ
  have hx0_inv_y0E : x0⁻¹ * y0 ∉ S.E := fun h => hx0y0E (by
    have : x0 * y0 = x0 ^ 2 * (x0⁻¹ * y0) := by group
    rw [this, hsq_v x0 hx0Y hx0E]; exact S.E.mul_mem v.2.2 h)
  have hY_cov : ∀ g ∈ S.Y, g ∈ S.E ∨ x0⁻¹ * g ∈ S.E ∨ y0⁻¹ * g ∈ S.E ∨ (x0 * y0)⁻¹ * g ∈ S.E := by
    intro g hgY
    by_contra hnone; push Not at hnone
    rcases hnone with ⟨hgE, hxgE, hygE, hxygE⟩
    have hx0gE : x0 * g ∉ S.E := fun h => hxgE (by
      have : x0⁻¹ * g = (x0 ^ 2)⁻¹ * (x0 * g) := by group
      rw [this, hsq_v x0 hx0Y hx0E]; exact S.E.mul_mem (S.E.inv_mem v.2.2) h)
    have hy0gE : y0 * g ∉ S.E := fun h => hygE (by
      have : y0⁻¹ * g = (y0 ^ 2)⁻¹ * (y0 * g) := by group
      rw [this, hsq_v y0 hy0Y hy0E]; exact S.E.mul_mem (S.E.inv_mem v.2.2) h)
    have hx0y0gE : x0 * (y0 * g) ∉ S.E := fun h => hxygE (by
      have hcommV := hYcomm y0 hy0Y x0 hx0Y
      have h1 : (x0 * y0)⁻¹ * g = ((x0 * y0) ^ 2)⁻¹ * (x0 * (y0 * g)) := by rw [sq]; group
      rw [h1, hsq_v _ (S.Y.mul_mem hx0Y hy0Y) hx0y0E]
      exact S.E.mul_mem (S.E.inv_mem v.2.2) h)
    have hc1 : y0⁻¹ * x0⁻¹ * y0 * x0 = v.1 := hcomm_v x0 hx0Y y0 hy0Y hx0E hy0E hx0y0E
    have hc2 : g⁻¹ * x0⁻¹ * g * x0 = v.1 := hcomm_v x0 hx0Y g hgY hx0E hgE hx0gE
    have hc3 : (y0 * g)⁻¹ * x0⁻¹ * (y0 * g) * x0 = v.1 :=
      hcomm_v x0 hx0Y (y0 * g) (S.Y.mul_mem hy0Y hgY) hx0E hy0gE hx0y0gE
    -- Since [y0, x0] ∈ Z(P), [y0 * g, x0] = [y0, x0] * [g, x0] = v^2 = 1!
    have hmul_comm : (y0 * g)⁻¹ * x0⁻¹ * (y0 * g) * x0 = (y0⁻¹ * x0⁻¹ * y0 * x0) * (g⁻¹ * x0⁻¹ * g * x0) := by
      have hcz : g⁻¹ * (y0⁻¹ * x0⁻¹ * y0 * x0) * g = y0⁻¹ * x0⁻¹ * y0 * x0 := by
        rw [hc1, mul_assoc, ← Subgroup.mem_center_iff.mp v.2.1 g]; group
      calc (y0 * g)⁻¹ * x0⁻¹ * (y0 * g) * x0
          = (g⁻¹ * (y0⁻¹ * x0⁻¹ * y0 * x0) * g) * (g⁻¹ * x0⁻¹ * g * x0) := by group
        _ = (y0⁻¹ * x0⁻¹ * y0 * x0) * (g⁻¹ * x0⁻¹ * g * x0) := by rw [hcz]
    rw [hmul_comm, hc1, hc2, ← sq, hv_sq1] at hc3
    exact hv_ne1' hc3.symm
  have hcomm_x0y0 : x0⁻¹ * y0⁻¹ * x0 * y0 = x0 ^ 2 := by
    have h1 := hcomm_v y0 hy0Y x0 hx0Y hy0E hx0E (fun h => hx0y0E (by
      have hc := hYcomm y0 hy0Y x0 hx0Y
      have : x0 * y0 = (y0 * x0) * (y0⁻¹ * x0⁻¹ * y0 * x0)⁻¹ := by group
      rw [this]; exact S.E.mul_mem h (S.E.inv_mem hc.2)))
    rw [hsq_v x0 hx0Y hx0E]; exact h1
  exact ⟨hZ_eq_V, hz1, hDY, hν0, x0, y0, hx0Y, hy0Y, hx0E, hy0E, hx0_inv_y0E,
    by rw [hsq_v x0 hx0Y hx0E]; exact hv_ne1',
    by rw [hsq_v x0 hx0Y hx0E, hsq_v y0 hy0Y hy0E],
    hcomm_x0y0, hY_cov⟩

/-! ### Proposition 6.4 (`invertcase`) -/

/-- Proposition 6.4: If `p = 2`, `E` is saturated, and `b_G(E) > 0`, then `P` has a
    noninner involution. -/
lemma MaxElemAbelian.prop_invertcase {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hb_pos : 0 < bVal S.conjRep) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hZ_eq_V, hz1, hDY, hν0, y, t, hyY, htY, hyE, htE, hytE, hy2_ne1, hy2_eq_t2, hcomm_yt, hY_cov⟩ :=
    S.prop_large hP hsat hb_pos
  have hQ_p : IsPGroup 2 (P ⧸ S.Y) := hP.to_quotient S.Y
  obtain ⟨eFree⟩ := (hVal_eq_zero_iff_free hQ_p S.quotYRep).mp hν0
  have hρQ_fixed : S.quotYRep.fixed = S.conjRep.fixed := by
    ext x; constructor
    · intro hx q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← S.quotYRep_act_mk]; exact hx (g : P ⧸ S.Y)
    · intro hx q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [S.quotYRep_act_mk]; exact hx (g : P ⧸ S.E)
  have hfixed_dim1 : Module.finrank (ZMod 2) S.quotYRep.fixed = 1 := by rw [hρQ_fixed]; exact hz1
  -- Case split on Q = 1 vs Q ≠ 1!
  by_cases hQ_sub : Subsingleton (P ⧸ S.Y)
  · -- Q = 1 ⇒ |E| = 2 and |P| = |Y| = 8, nonabelian ⇒ order_eight!
    have hE_card : Nat.card S.E = 2 := by
      have h1 : Module.finrank (ZMod 2) (EMod S) =
          Module.finrank (ZMod 2) ((P ⧸ S.Y) → S.quotYRep.fixed) := eFree.equiv.finrank_eq
      letI : Fintype (P ⧸ S.Y) := Fintype.ofFinite _
      have hcardQ1 : Fintype.card (P ⧸ S.Y) = 1 := Fintype.card_eq_one_iff.mpr ⟨1, fun q => Subsingleton.elim q 1⟩
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcardQ1, one_smul, hfixed_dim1] at h1
      letI : Fintype (EMod S) := Fintype.ofFinite _
      have heq : Nat.card S.E = Nat.card (EMod S) :=
        Nat.card_congr { toFun := S.toE, invFun := S.ofE, left_inv := S.ofE_toE, right_inv := S.toE_ofE }
      rw [heq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, h1]; norm_num
    have hY_top : S.Y = ⊤ := eq_top_iff.mpr fun g _ =>
      (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim (g : P ⧸ S.Y) 1)
    have hYE_card : Nat.card (S.Y ⧸ S.E.subgroupOf S.Y) = 4 := by
      have : (S.E.subgroupOf S.Y).Normal := ⟨fun x hx g => S.hnorm.conj_mem x.1 hx g.1⟩
      let f : Fin 4 → (S.Y ⧸ S.E.subgroupOf S.Y) := fun i => match i with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => QuotientGroup.mk ⟨y, hyY⟩
        | ⟨2, _⟩ => QuotientGroup.mk ⟨t, htY⟩
        | ⟨3, _⟩ => QuotientGroup.mk ⟨y * t, S.Y.mul_mem hyY htY⟩
      have hytE' : y * t ∉ S.E := fun h => hytE (by
        have hy2E : y ^ 2 ∈ S.E := (hZ_eq_V ▸ S.prop_power_basic.2.1 y hyY).2
        have : y⁻¹ * t = (y ^ 2)⁻¹ * (y * t) := by group
        rw [this]; exact S.E.mul_mem (S.E.inv_mem hy2E) h)
      have hbij : Function.Bijective f := by
        refine ⟨fun i j hij => ?_, fun q => ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
          · exact absurd ((QuotientGroup.eq_one_iff _).mp hij.symm) hyE
          · exact absurd ((QuotientGroup.eq_one_iff _).mp hij.symm) htE
          · exact absurd ((QuotientGroup.eq_one_iff _).mp hij.symm) hytE'
          · exact absurd hij hyE
          · exact absurd (QuotientGroup.eq.mp hij) hytE
          · exact absurd (by have h := QuotientGroup.eq.mp hij; change y⁻¹ * (y * t) ∈ S.E at h; simpa using h) htE
          · exact absurd hij htE
          · exact absurd (by have h := QuotientGroup.eq.mp hij.symm; exact h) hytE
          · exact absurd (by
              have h := QuotientGroup.eq.mp hij; change t⁻¹ * (y * t) ∈ S.E at h
              have hc : y⁻¹ * t⁻¹ * y * t ∈ S.E := (S.prop_power_basic.1 y hyY t htY).2
              have : y = (t⁻¹ * (y * t)) * (y⁻¹ * t⁻¹ * y * t)⁻¹ := by group
              rw [this]; exact S.E.mul_mem h (S.E.inv_mem hc)) hyE
          · exact absurd hij hytE'
          · exact absurd (by have h := QuotientGroup.eq.mp hij.symm; change y⁻¹ * (y * t) ∈ S.E at h; simpa using h) htE
          · exact absurd (by
              have h := QuotientGroup.eq.mp hij.symm; change t⁻¹ * (y * t) ∈ S.E at h
              have hc : y⁻¹ * t⁻¹ * y * t ∈ S.E := (S.prop_power_basic.1 y hyY t htY).2
              have : y = (t⁻¹ * (y * t)) * (y⁻¹ * t⁻¹ * y * t)⁻¹ := by group
              rw [this]; exact S.E.mul_mem h (S.E.inv_mem hc)) hyE
        · obtain ⟨⟨g, hgY⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rcases hY_cov g hgY with h0 | h1 | h2 | h3
          · exact ⟨⟨0, by norm_num⟩, ((QuotientGroup.eq_one_iff (N := S.E.subgroupOf S.Y) ⟨g, hgY⟩).mpr h0).symm⟩
          · exact ⟨⟨1, by norm_num⟩, QuotientGroup.eq.mpr h1⟩
          · exact ⟨⟨2, by norm_num⟩, QuotientGroup.eq.mpr h2⟩
          · exact ⟨⟨3, by norm_num⟩, QuotientGroup.eq.mpr h3⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij)]; simp
    have hP_card8 : Nat.card P = 8 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (S.E.subgroupOf S.Y)
      have h2 : Nat.card (S.E.subgroupOf S.Y) = Nat.card S.E :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun e => ⟨⟨e.1, S.E_le_Y e.2⟩, e.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have h3 : Nat.card S.Y = Nat.card P := by
        rw [hY_top]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
      rw [h3, hYE_card, h2, hE_card] at h1; exact h1
    have hP_nc : ¬ ∀ a b : P, a * b = b * a := fun hab => by
      have : y⁻¹ * t⁻¹ * y * t = 1 := by rw [mul_assoc (y⁻¹ * t⁻¹), hab y t]; group
      rw [hcomm_yt] at this; exact hy2_ne1 this
    exact order_eight hP_card8 hP_nc
  · -- Q ≠ 1: B := E ⊔ ⟨y⟩, lift nonzero character χ : Q → 𝔽_2 via cocycle_shapiro_coboundary!
    have hQ_nt : Nontrivial (P ⧸ S.Y) := not_subsingleton_iff_nontrivial.mp hQ_sub
    let B : Subgroup P := S.E ⊔ Subgroup.zpowers y
    have hB_le_Y : B ≤ S.Y := sup_le S.E_le_Y (Subgroup.zpowers_le.mpr hyY)
    have hB_norm : B.Normal := by
      constructor; intro x hx g
      rcases (mem_sup_normal S.E (Subgroup.zpowers y)).mp hx with ⟨e, he, _, ⟨k, rfl⟩, rfl⟩
      have hge : g * e * g⁻¹ ∈ B := Subgroup.mem_sup_left (S.hnorm.conj_mem e he g)
      have hgy : g * y * g⁻¹ ∈ B := by
        have h1 : g * y * g⁻¹ = y * (y⁻¹ * g * y * g⁻¹) := by group
        have hcommE : y⁻¹ * g * y * g⁻¹ ∈ S.E := by
          have h2 := ((S.mem_Y_iff y).mp hyY).2 g⁻¹
          have h3 : (g⁻¹)⁻¹ * y⁻¹ * g⁻¹ * y = g * y⁻¹ * g⁻¹ * y := by group
          rw [h3] at h2
          have h4 : y⁻¹ * g * y * g⁻¹ = (g * y⁻¹ * g⁻¹ * y)⁻¹ := by group
          rw [h4]; exact S.E.inv_mem h2
        rw [h1]; exact B.mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers y)) (Subgroup.mem_sup_left hcommE)
      have hgyk : g * y ^ k * g⁻¹ ∈ B := by
        have := conj_zpow_eq g⁻¹ y k; simp only [inv_inv] at this
        rw [← this]; exact B.zpow_mem hgy k
      have heq : g * (e * y ^ k) * g⁻¹ = (g * e * g⁻¹) * (g * y ^ k * g⁻¹) := by group
      change g * (e * y ^ k) * g⁻¹ ∈ B
      rw [heq]; exact B.mul_mem hge hgyk
    have : B.Normal := hB_norm
    have hB_ab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
      intro a ha b hb
      rcases (mem_sup_normal S.E (Subgroup.zpowers y)).mp ha with ⟨e₁, he₁, _, ⟨k₁, rfl⟩, rfl⟩
      rcases (mem_sup_normal S.E (Subgroup.zpowers y)).mp hb with ⟨e₂, he₂, _, ⟨k₂, rfl⟩, rfl⟩
      change e₁ * y ^ k₁ * (e₂ * y ^ k₂) = e₂ * y ^ k₂ * (e₁ * y ^ k₁)
      have hc1 : Commute e₁ e₂ := S.hcomm e₁ he₁ e₂ he₂
      have hc2 : Commute e₁ (y ^ k₂) := (Commute.zpow_right (hyY.1 e₁ he₁) k₂)
      have hc3 : Commute (y ^ k₁) e₂ := (Commute.zpow_left (hyY.1 e₂ he₂).symm k₁)
      have hc4 : Commute (y ^ k₁) (y ^ k₂) := (Commute.refl y).zpow_left k₁ |>.zpow_right k₂
      calc e₁ * y ^ k₁ * (e₂ * y ^ k₂) = e₁ * (y ^ k₁ * e₂) * y ^ k₂ := by group
        _ = e₁ * (e₂ * y ^ k₁) * y ^ k₂ := by rw [hc3.eq]
        _ = (e₁ * e₂) * (y ^ k₁ * y ^ k₂) := by group
        _ = (e₂ * e₁) * (y ^ k₂ * y ^ k₁) := by rw [hc1.eq, hc4.eq]
        _ = e₂ * (e₁ * y ^ k₂) * y ^ k₁ := by group
        _ = e₂ * (y ^ k₂ * e₁) * y ^ k₁ := by rw [hc2.eq]
        _ = e₂ * y ^ k₂ * (e₁ * y ^ k₁) := by group
    -- t inverts B and induces id on P / B!
    have hy2V : y ^ 2 ∈ S.V := hZ_eq_V ▸ S.prop_power_basic.2.1 y hyY
    have hy4 : y ^ 4 = 1 := by
      have : y ^ 4 = (y ^ 2) ^ 2 := by rw [← pow_mul]
      rw [this, S.hexp _ hy2V.2]
    have ht_inv_y : t * y * t⁻¹ = y⁻¹ := by
      have h1 : t⁻¹ * y * t = y ^ 3 := by
        calc t⁻¹ * y * t = y * (y⁻¹ * t⁻¹ * y * t) := by group
          _ = y * y ^ 2 := by rw [hcomm_yt]
          _ = y ^ 3 := by rw [← pow_succ']
      have h2 : y ^ 3 = y⁻¹ := by
        calc y ^ 3 = y ^ 4 * y⁻¹ := by group
          _ = y⁻¹ := by rw [hy4, one_mul]
      have ht2Z : t ^ 2 ∈ S.Z := S.prop_power_basic.2.1 t htY
      have ht_eq : t = t⁻¹ * t ^ 2 := by group
      calc t * y * t⁻¹ = (t⁻¹ * t ^ 2) * y * (t⁻¹ * t ^ 2)⁻¹ := by conv_lhs => rw [ht_eq]
        _ = t⁻¹ * (t ^ 2 * y) * (t ^ 2)⁻¹ * t := by group
        _ = t⁻¹ * (y * t ^ 2) * (t ^ 2)⁻¹ * t := by rw [Subgroup.mem_center_iff.mp ht2Z y]
        _ = t⁻¹ * y * t := by group
        _ = y⁻¹ := by rw [h1, h2]
    have ht_inv_B : ∀ b ∈ B, t * b * t⁻¹ = b⁻¹ := by
      intro b hb
      rcases (mem_sup_normal S.E (Subgroup.zpowers y)).mp hb with ⟨e, he, _, ⟨k, rfl⟩, rfl⟩
      change t * (e * y ^ k) * t⁻¹ = (e * y ^ k)⁻¹
      have hte : t * e * t⁻¹ = e⁻¹ := by
        have h1 : e⁻¹ = e := mul_left_cancel (a := e) (by rw [mul_inv_cancel, ← sq, S.hexp e he])
        rw [h1, ← htY.1 e he]; group
      have htyk : t * y ^ k * t⁻¹ = (y ^ k)⁻¹ := by
        have := conj_zpow_eq t⁻¹ y k; simp only [inv_inv] at this
        rw [← this, ht_inv_y, inv_zpow]
      have hc := hB_ab e (Subgroup.mem_sup_left he) (y ^ k) (Subgroup.mem_sup_right ⟨k, rfl⟩)
      calc t * (e * y ^ k) * t⁻¹ = (t * e * t⁻¹) * (t * y ^ k * t⁻¹) := by group
        _ = e⁻¹ * (y ^ k)⁻¹ := by rw [hte, htyk]
        _ = (y ^ k * e)⁻¹ := (mul_inv_rev _ _).symm
        _ = (e * y ^ k)⁻¹ := by rw [hc]
    have ht_quot : ∀ g : P, g⁻¹ * (t * g * t⁻¹) ∈ B := fun g =>
      Subgroup.mem_sup_left (((S.conj_mem_stabAut_iff t).mpr htY).2 g)
    -- Construct nonzero character χ : L → ZMod 2 vanishing on H = Y / B (where L = P / B).
    let L := P ⧸ B
    let H : Subgroup L := S.Y.map (QuotientGroup.mk' B)
    let φLQ : L →* (P ⧸ S.Y) := QuotientGroup.map B S.Y (MonoidHom.id P) hB_le_Y
    have hφLQ_surj : Function.Surjective φLQ := fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨(g : P ⧸ B), rfl⟩
    have hφLQ_ker : φLQ.ker = H := by
      ext l; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective l; constructor
      · intro h; exact ⟨g, (QuotientGroup.eq_one_iff g).mp h, rfl⟩
      · rintro ⟨x, hxY, hxq⟩
        have hxb : x⁻¹ * g ∈ B := QuotientGroup.eq.mp hxq
        have hgY : g ∈ S.Y := by
          have : g = x * (x⁻¹ * g) := by group
          rw [this]; exact S.Y.mul_mem hxY (hB_le_Y hxb)
        exact (QuotientGroup.eq_one_iff g).mpr hgY
    have hbot_lt_Q : (⊥ : Subgroup (P ⧸ S.Y)) < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
      obtain ⟨q, hq⟩ := exists_ne (1 : P ⧸ S.Y)
      have : q ∈ (⊥ : Subgroup (P ⧸ S.Y)) := htop ▸ Subgroup.mem_top q
      exact hq this
    obtain ⟨MQ, _, hMQ_lt, hMQ_max⟩ := exists_maximal_proper_subgroup hbot_lt_Q
    obtain ⟨_, ψQ, _, hψQ_surj⟩ := exists_hom_zmod_ker_eq_of_maximal hQ_p hMQ_lt hMQ_max
    let χ : L → ZMod 2 := fun l => Multiplicative.toAdd (ψQ (φLQ l))
    have hχ_one : χ 1 = 0 := by simp [χ]
    have hχ_mul : ∀ l₁ l₂ : L, χ (l₁ * l₂) = χ l₁ + χ l₂ := fun l₁ l₂ => by
      simp [χ, map_mul]
    have hχ_H : ∀ h ∈ H, χ h = 0 := fun h hh => by
      have hker : h ∈ φLQ.ker := hφLQ_ker.symm ▸ hh
      have : φLQ h = 1 := hker
      simp [χ, this]
    have hχ_ne0 : ∃ l : L, χ l ≠ 0 := by
      obtain ⟨q, hq⟩ := hψQ_surj (Multiplicative.ofAdd (1 : ZMod 2))
      obtain ⟨l, rfl⟩ := hφLQ_surj q
      exact ⟨l, by simp [χ, hq]⟩
    -- Naive lift f₀ : L → B and its E-valued 2-cocycle defect c : L → L → EMod S!
    let f₀ : L → P := fun l => if χ l = 0 then 1 else y
    have hf₀_B : ∀ l : L, f₀ l ∈ B := fun l => by
      dsimp only [f₀]; split_ifs
      · exact B.one_mem
      · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
    -- Right action of L on B (independent of representative since B is abelian!).
    have hconjB_rep : ∀ (g₁ g₂ : P), (g₁ : L) = (g₂ : L) → ∀ b ∈ B, g₁⁻¹ * b * g₁ = g₂⁻¹ * b * g₂ := by
      intro g₁ g₂ hq b hb
      have hgb : g₁⁻¹ * g₂ ∈ B := QuotientGroup.eq.mp hq
      have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      have h1 : g₁⁻¹ * b * g₁ ∈ B := by
        have := hB_norm.conj_mem b hb g₁⁻¹; simpa [mul_assoc] using this
      conv_rhs => rw [hg₂]
      calc g₁⁻¹ * b * g₁ = (g₁⁻¹ * g₂)⁻¹ * ((g₁⁻¹ * g₂) * (g₁⁻¹ * b * g₁)) := by group
        _ = (g₁⁻¹ * g₂)⁻¹ * ((g₁⁻¹ * b * g₁) * (g₁⁻¹ * g₂)) := by rw [hB_ab _ hgb _ h1]
        _ = (g₁ * (g₁⁻¹ * g₂))⁻¹ * b * (g₁ * (g₁⁻¹ * g₂)) := by group
    let actB : L → P → P := fun l b => (qOut B l)⁻¹ * b * (qOut B l)
    have hactB_mk : ∀ (g : P) (b : P), b ∈ B → actB (g : L) b = g⁻¹ * b * g := fun g b hb =>
      hconjB_rep (qOut B (g : L)) g (qOut_mk B _) b hb
    have hactB_B : ∀ (l : L) (b : P), b ∈ B → actB l b ∈ B := fun l b hb => by
      have := hB_norm.conj_mem b hb (qOut B l)⁻¹; simpa [actB, mul_assoc] using this
    have hactB_one : ∀ b ∈ B, actB 1 b = b := fun b hb => by
      have := hactB_mk 1 b hb; simpa using this
    have hactB_mul : ∀ (l₁ l₂ : L) (b : P), b ∈ B → actB (l₁ * l₂) b = actB l₂ (actB l₁ b) := by
      intro l₁ l₂ b hb
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective l₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective l₂
      rw [← QuotientGroup.mk_mul, hactB_mk _ b hb, hactB_mk g₁ b hb,
        hactB_mk g₂ _ (by have := hB_norm.conj_mem b hb g₁⁻¹; simpa [mul_assoc] using this)]
      group
    have hactB_mul_elem : ∀ (l : L) (b₁ b₂ : P), actB l (b₁ * b₂) = actB l b₁ * actB l b₂ := fun l b₁ b₂ => by
      dsimp only [actB]; group
    have hactB_inv_elem : ∀ (l : L) (b : P), actB l b⁻¹ = (actB l b)⁻¹ := fun l b => by
      dsimp only [actB]; group
    have hactB_y_modE : ∀ l : L, y⁻¹ * actB l y ∈ S.E := fun l => by
      have h1 := ((S.mem_Y_iff y).mp hyY).2 (qOut B l)
      -- ((qOut B l)⁻¹ * y⁻¹ * qOut B l * y) ∈ E; invert to get y⁻¹ * (qOut B l)⁻¹ * y * qOut B l ∈ E!
      have h2 : (qOut B l)⁻¹ * y⁻¹ * qOut B l * y = (y⁻¹ * actB l y)⁻¹ := by dsimp only [actB]; group
      rw [h2] at h1
      simpa using S.E.inv_mem h1
    have hc₀_memE : ∀ l₁ l₂ : L, actB l₂ (f₀ l₁) * f₀ l₂ * (f₀ (l₁ * l₂))⁻¹ ∈ S.E := by
      intro l₁ l₂
      have hy2E : y ^ 2 ∈ S.E := hy2V.2
      have hact_y : actB l₂ y = y * (y⁻¹ * actB l₂ y) := by group
      rcases zmod2_eq_zero_or_one (χ l₁) with h1 | h1 <;> rcases zmod2_eq_zero_or_one (χ l₂) with h2 | h2
      · have h12 : χ (l₁ * l₂) = 0 := by rw [hχ_mul, h1, h2, zero_add]
        simp [f₀, h1, h2, h12, actB, S.E.one_mem]
      · have h12 : χ (l₁ * l₂) = 1 := by rw [hχ_mul, h1, h2, zero_add]
        simp only [f₀, h1, h2, h12, ↓reduceIte, one_ne_zero]
        have : actB l₂ 1 * y * y⁻¹ = 1 := by dsimp only [actB]; group
        rw [this]; exact S.E.one_mem
      · have h12 : χ (l₁ * l₂) = 1 := by rw [hχ_mul, h1, h2, add_zero]
        simp only [f₀, h1, h2, h12, ↓reduceIte, one_ne_zero, mul_one]
        have : actB l₂ y * y⁻¹ = y * (y⁻¹ * actB l₂ y) * y⁻¹ := by rw [← hact_y]
        rw [this]; exact S.hnorm.conj_mem _ (hactB_y_modE l₂) y
      · have h12 : χ (l₁ * l₂) = 0 := by rw [hχ_mul, h1, h2, zmod2_one_add_one]
        simp only [f₀, h1, h2, h12, ↓reduceIte, one_ne_zero, inv_one, mul_one]
        have : actB l₂ y * y = (y * (y⁻¹ * actB l₂ y) * y⁻¹) * y ^ 2 := by rw [← hact_y]; group
        rw [this]; exact S.E.mul_mem (S.hnorm.conj_mem _ (hactB_y_modE l₂) y) hy2E
    let ρL : RightRep 2 L (EMod S) := S.quotYRep.inflate φLQ
    let c : L → L → EMod S := fun l₁ l₂ =>
      S.toE ⟨actB l₂ (f₀ l₁) * f₀ l₂ * (f₀ (l₁ * l₂))⁻¹, hc₀_memE l₁ l₂⟩
    have hc_cocycle : IsTwoCocycle ρL c := by
      refine ⟨fun l => ?_, fun l => ?_, fun l₁ l₂ l₃ => ?_⟩
      · change S.toE ⟨actB l (f₀ 1) * f₀ l * (f₀ (1 * l))⁻¹, _⟩ = 0
        have : actB l (f₀ 1) * f₀ l * (f₀ (1 * l))⁻¹ = 1 := by
          simp only [f₀, hχ_one, ↓reduceIte, one_mul, actB]; group
        rw [show (⟨_, hc₀_memE 1 l⟩ : S.E) = 1 from Subtype.ext this, S.toE_one]
      · change S.toE ⟨actB 1 (f₀ l) * f₀ 1 * (f₀ (l * 1))⁻¹, _⟩ = 0
        have : actB 1 (f₀ l) * f₀ 1 * (f₀ (l * 1))⁻¹ = 1 := by
          rw [hactB_one _ (hf₀_B l)]; simp only [f₀, hχ_one, ↓reduceIte, mul_one]; group
        rw [show (⟨_, hc₀_memE l 1⟩ : S.E) = 1 from Subtype.ext this, S.toE_one]
      · have hact_E : ∀ (l : L) (e : S.E), ρL.act l (S.toE e) =
            S.toE ⟨actB l e.1, by
              have := S.hnorm.conj_mem e.1 e.2 (qOut B l)⁻¹; simpa [actB, mul_assoc] using this⟩ := by
          intro l e
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective l
          change S.quotYRep.act (g : P ⧸ S.Y) (S.toE e) = _
          rw [S.quotYRep_act_mk, S.conjRep_act_mk]
          apply congrArg S.toE; ext
          exact (hactB_mk g e.1 (Subgroup.mem_sup_left e.2)).symm
        change ρL.act l₃ (c l₁ l₂) + c (l₁ * l₂) l₃ = c l₁ (l₂ * l₃) + c l₂ l₃
        rw [hact_E, ← S.toE_mul, ← S.toE_mul]
        apply congrArg S.toE; ext
        change actB l₃ (actB l₂ (f₀ l₁) * f₀ l₂ * (f₀ (l₁ * l₂))⁻¹) *
            (actB l₃ (f₀ (l₁ * l₂)) * f₀ l₃ * (f₀ ((l₁ * l₂) * l₃))⁻¹) =
          (actB (l₂ * l₃) (f₀ l₁) * f₀ (l₂ * l₃) * (f₀ (l₁ * (l₂ * l₃)))⁻¹) *
            (actB l₃ (f₀ l₂) * f₀ l₃ * (f₀ (l₂ * l₃))⁻¹)
        rw [hactB_mul_elem, hactB_mul_elem, hactB_inv_elem, hactB_mul l₂ l₃ _ (hf₀_B l₁), mul_assoc l₁ l₂ l₃]
        -- All factors are in the abelian group B!
        set a1 := actB l₃ (actB l₂ (f₀ l₁))
        set a2 := actB l₃ (f₀ l₂)
        set a3 := actB l₃ (f₀ (l₁ * l₂))
        set b1 := f₀ l₃
        set b2 := f₀ (l₁ * (l₂ * l₃))
        set b3 := f₀ (l₂ * l₃)
        have ha1 : a1 ∈ B := hactB_B _ _ (hactB_B _ _ (hf₀_B _))
        have ha2 : a2 ∈ B := hactB_B _ _ (hf₀_B _)
        have ha3 : a3 ∈ B := hactB_B _ _ (hf₀_B _)
        have hb1 : b1 ∈ B := hf₀_B _
        have hb2 : b2 ∈ B := hf₀_B _
        have hb3 : b3 ∈ B := hf₀_B _
        have hLHS : a1 * a2 * a3⁻¹ * (a3 * b1 * b2⁻¹) = a1 * a2 * b1 * b2⁻¹ := by group
        have hRHS : a1 * b3 * b2⁻¹ * (a2 * b1 * b3⁻¹) = a1 * a2 * b1 * b2⁻¹ := by
          have hc1 : b3 * (b2⁻¹ * a2) = (b2⁻¹ * a2) * b3 := hB_ab _ hb3 _ (B.mul_mem (B.inv_mem hb2) ha2)
          have hc2 : b3 * b1 = b1 * b3 := hB_ab _ hb3 _ hb1
          have hc3 : b2⁻¹ * (a2 * b1) = (a2 * b1) * b2⁻¹ := hB_ab _ (B.inv_mem hb2) _ (B.mul_mem ha2 hb1)
          calc a1 * b3 * b2⁻¹ * (a2 * b1 * b3⁻¹)
              = a1 * (b3 * (b2⁻¹ * a2)) * b1 * b3⁻¹ := by group
            _ = a1 * ((b2⁻¹ * a2) * b3) * b1 * b3⁻¹ := by rw [hc1]
            _ = a1 * b2⁻¹ * a2 * (b3 * b1) * b3⁻¹ := by group
            _ = a1 * b2⁻¹ * a2 * (b1 * b3) * b3⁻¹ := by rw [hc2]
            _ = a1 * (b2⁻¹ * (a2 * b1)) := by group
            _ = a1 * ((a2 * b1) * b2⁻¹) := by rw [hc3]
            _ = a1 * a2 * b1 * b2⁻¹ := by group
        rw [hLHS, hRHS]
    have hc_H : ∀ u v : H, c u.1 v.1 = 0 := by
      intro u v
      have hu : χ u.1 = 0 := hχ_H u.1 u.2
      have hv : χ v.1 = 0 := hχ_H v.1 v.2
      have huv : χ (u.1 * v.1) = 0 := hχ_H _ (H.mul_mem u.2 v.2)
      change S.toE ⟨actB v.1 (f₀ u.1) * f₀ v.1 * (f₀ (u.1 * v.1))⁻¹, _⟩ = 0
      have : actB v.1 (f₀ u.1) * f₀ v.1 * (f₀ (u.1 * v.1))⁻¹ = 1 := by
        simp only [f₀, hu, hv, huv, ↓reduceIte, actB]; group
      rw [show (⟨_, hc₀_memE u.1 v.1⟩ : S.E) = 1 from Subtype.ext this, S.toE_one]
    -- Identify ρL ≃ cosetRep (trivial 2 L (ZMod 2)) H and apply cocycle_shapiro_coboundary!
    have hV_iso : Nonempty (S.quotYRep.fixed ≃ₗ[ZMod 2] ZMod 2) := by
      have : Module.finrank (ZMod 2) S.quotYRep.fixed = Module.finrank (ZMod 2) (ZMod 2) := by
        rw [hfixed_dim1, Module.finrank_self]
      exact ⟨LinearEquiv.ofFinrankEq _ _ this⟩
    obtain ⟨eV⟩ := hV_iso
    let eCoset : (P ⧸ S.Y) ≃ (L ⧸ H) :=
      ((QuotientGroup.quotientKerEquivOfSurjective φLQ hφLQ_surj).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hφLQ_ker)).toEquiv
    have heCoset_mul : ∀ (l : L) (x : L ⧸ H), eCoset.symm (l • x) = φLQ l * eCoset.symm x := by
      intro l x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      change φLQ (l * y) = φLQ l * φLQ y
      exact map_mul φLQ l y
    let isoL : RightRep.Iso ρL (cosetRep (RightRep.trivial 2 L (ZMod 2)) H) :=
      { equiv := eFree.equiv.trans
          { toFun := fun f x => eV (f (eCoset.symm x))
            invFun := fun f q => eV.symm (f (eCoset q))
            left_inv := fun f => by ext q; simp
            right_inv := fun f => by ext x; simp
            map_add' := fun _ _ => by ext x; simp
            map_smul' := fun _ _ => by ext x; simp }
        map_act := fun l m => by
          ext x
          change eV ((eFree.equiv (S.quotYRep.act (φLQ l) m)) (eCoset.symm x)) =
            eV ((eFree.equiv m) (eCoset.symm (l • x)))
          rw [eFree.map_act, heCoset_mul]; rfl }
    let cT : L → L → ((L ⧸ H) → ZMod 2) := fun l₁ l₂ => isoL.equiv (c l₁ l₂)
    have hcT_coc : IsTwoCocycle (cosetRep (RightRep.trivial 2 L (ZMod 2)) H) cT :=
      ⟨fun l => by simp [cT, hc_cocycle.1],
       fun l => by simp [cT, hc_cocycle.2.1],
       fun l₁ l₂ l₃ => by
         dsimp only [cT]
         rw [← isoL.map_act, ← map_add, ← map_add, hc_cocycle.2.2]⟩
    have hcT_H : ∀ u v : H, cT u.1 v.1 (baseCoset H) = 0 := fun u v => by
      simp [cT, hc_H u v]
    obtain ⟨aT, haT⟩ := cocycle_shapiro_coboundary H cT hcT_coc hcT_H
    let a : L → EMod S := fun l => isoL.equiv.symm (aT l)
    have ha_cob : ∀ l₁ l₂ : L, c l₁ l₂ = ρL.act l₂ (a l₁) + a l₂ - a (l₁ * l₂) := by
      intro l₁ l₂
      apply isoL.equiv.injective
      rw [map_sub, map_add, isoL.map_act]
      simp only [a, isoL.equiv.apply_symm_apply]
      exact haT l₁ l₂
    -- Define f : L → B by f l := f₀ l * (S.ofE (a l)).1, and γ(g) = g * f(gB)!
    let f : L → P := fun l => f₀ l * (S.ofE (a l)).1
    have hf_B : ∀ l : L, f l ∈ B := fun l =>
      B.mul_mem (hf₀_B l) (Subgroup.mem_sup_left (S.ofE (a l)).2)
    have hf_der : ∀ l₁ l₂ : L, f (l₁ * l₂) = actB l₂ (f l₁) * f l₂ := by
      intro l₁ l₂
      have hact_E : ∀ (l : L) (x : EMod S), (S.ofE (ρL.act l x)).1 = actB l (S.ofE x).1 := by
        intro l x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective l
        change (S.ofE (S.quotYRep.act (g : P ⧸ S.Y) x)).1 = actB (g : L) (S.ofE x).1
        rw [S.quotYRep_act_mk, S.conjRep_act_mk, S.ofE_toE, hactB_mk g _ (Subgroup.mem_sup_left (S.ofE x).2)]
      -- In char 2, c l₁ l₂ + ρL.act l₂ (a l₁) + a l₂ = a (l₁ * l₂)!
      have hchar2 : ∀ x : EMod S, x + x = 0 := fun x => by
        rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp
      have ha_eq : c l₁ l₂ + (ρL.act l₂ (a l₁) + a l₂) = a (l₁ * l₂) := by
        have h1 := ha_cob l₁ l₂
        have hneg : ∀ x : EMod S, -x = x := fun x => neg_eq_iff_add_eq_zero.mpr (hchar2 x)
        rw [sub_eq_add_neg, hneg] at h1
        calc c l₁ l₂ + (ρL.act l₂ (a l₁) + a l₂)
            = ((ρL.act l₂ (a l₁) + a l₂) + a (l₁ * l₂)) + (ρL.act l₂ (a l₁) + a l₂) := by rw [h1]
          _ = ((ρL.act l₂ (a l₁) + a l₂) + (ρL.act l₂ (a l₁) + a l₂)) + a (l₁ * l₂) := by abel
          _ = a (l₁ * l₂) := by rw [hchar2, zero_add]
      have hprodE : (actB l₂ (f₀ l₁) * f₀ l₂ * (f₀ (l₁ * l₂))⁻¹) *
          (actB l₂ (S.ofE (a l₁)).1 * (S.ofE (a l₂)).1) = (S.ofE (a (l₁ * l₂))).1 := by
        have h2 := congrArg (fun x => (S.ofE x).1) ha_eq
        rw [S.ofE_add, S.ofE_add, Subgroup.coe_mul, Subgroup.coe_mul, hact_E] at h2
        simpa [c, S.ofE_toE] using h2
      dsimp only [f]
      rw [hactB_mul_elem, ← hprodE]
      -- Cancel f₀ (l₁ * l₂) in abelian B!
      set u1 := actB l₂ (f₀ l₁)
      set u2 := f₀ l₂
      set u3 := f₀ (l₁ * l₂)
      set e1 := actB l₂ (S.ofE (a l₁)).1
      set e2 := (S.ofE (a l₂)).1
      have hu1 : u1 ∈ B := hactB_B _ _ (hf₀_B _)
      have hu2 : u2 ∈ B := hf₀_B _
      have hu3 : u3 ∈ B := hf₀_B _
      have he1 : e1 ∈ B := hactB_B _ _ (Subgroup.mem_sup_left (S.ofE _).2)
      have he2 : e2 ∈ B := Subgroup.mem_sup_left (S.ofE _).2
      have hc1 : u3 * (u1 * u2 * u3⁻¹) = u1 * u2 := by
        calc u3 * (u1 * u2 * u3⁻¹) = (u3 * (u1 * u2)) * u3⁻¹ := by group
          _ = ((u1 * u2) * u3) * u3⁻¹ := by rw [hB_ab _ hu3 _ (B.mul_mem hu1 hu2)]
          _ = u1 * u2 := by group
      have hc2 : u2 * e1 = e1 * u2 := hB_ab _ hu2 _ he1
      calc u3 * (u1 * u2 * u3⁻¹ * (e1 * e2)) = (u3 * (u1 * u2 * u3⁻¹)) * (e1 * e2) := by group
        _ = u1 * (u2 * e1) * e2 := by rw [hc1]; group
        _ = u1 * (e1 * u2) * e2 := by rw [hc2]
        _ = u1 * e1 * (u2 * e2) := by group
    have hf_one : f 1 = 1 := by
      have h1 := hf_der 1 1
      rw [mul_one, hactB_one _ (hf_B 1)] at h1
      exact mul_left_cancel (a := f 1) (by rw [mul_one]; exact h1.symm)
    let γHom : P →* P :=
      { toFun := fun g => g * f (g : L)
        map_one' := by simp [hf_one]
        map_mul' := fun g₁ g₂ => by
          rw [QuotientGroup.mk_mul, hf_der, hactB_mk g₂ _ (hf_B _)]; group }
    have hγ_inj : Function.Injective γHom := fun g₁ g₂ h => by
      have hq : (g₁ : L) = (g₂ : L) := by
        have h1 : QuotientGroup.mk (s := B) (g₁ * f (g₁ : L)) =
            QuotientGroup.mk (s := B) (g₂ * f (g₂ : L)) := congrArg (QuotientGroup.mk (s := B)) h
        have hf1 : QuotientGroup.mk (s := B) (f (g₁ : L)) = 1 := (QuotientGroup.eq_one_iff _).mpr (hf_B _)
        have hf2 : QuotientGroup.mk (s := B) (f (g₂ : L)) = 1 := (QuotientGroup.eq_one_iff _).mpr (hf_B _)
        have hmk : ∀ a b : P, QuotientGroup.mk (s := B) (a * b) =
            QuotientGroup.mk (s := B) a * QuotientGroup.mk (s := B) b := fun a b => QuotientGroup.mk_mul B a b
        rw [hmk g₁ (f (g₁ : L)), hmk g₂ (f (g₂ : L)), hf1, hf2, mul_one, mul_one] at h1
        exact h1
      change g₁ * f (g₁ : L) = g₂ * f (g₂ : L) at h
      rw [hq] at h; exact mul_right_cancel h
    let γ : MulAut P := MulEquiv.ofBijective γHom ⟨hγ_inj, Finite.injective_iff_surjective.mp hγ_inj⟩
    have hγ_fix : ∀ b ∈ B, γ b = b := fun b hb => by
      change b * f (b : L) = b
      rw [(QuotientGroup.eq_one_iff b).mpr hb, hf_one, mul_one]
    have hγ_quot : ∀ g : P, g⁻¹ * γ g ∈ B := fun g => by
      change g⁻¹ * (g * f (g : L)) ∈ B; simpa using hf_B (g : L)
    have hγ_out : γ ∉ (MulAut.conj (G := P)).range := by
      rintro ⟨w, hw⟩
      have hwD : w ∈ S.D := fun e he => by
        have h1 := congrArg (fun φ : MulAut P => φ e) hw
        change w * e * w⁻¹ = γ e at h1
        rw [hγ_fix e (Subgroup.mem_sup_left he)] at h1
        calc e * w = (w * e * w⁻¹) * w := by rw [h1]
          _ = w * e := by group
      have hwY : w ∈ S.Y := hDY ▸ hwD
      obtain ⟨l, hl⟩ := hχ_ne0
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective l
      have hmemE : g⁻¹ * γ g ∈ S.E := by
        have h1 : γ g = w * g * w⁻¹ := (congrArg (fun φ : MulAut P => φ g) hw).symm
        rw [h1]; exact ((S.conj_mem_stabAut_iff w).mpr hwY).2 g
      have hfg : g⁻¹ * γ g = y * (S.ofE (a (g : L))).1 := by
        change g⁻¹ * (g * (f₀ (g : L) * (S.ofE (a (g : L))).1)) = _
        simp only [f₀, hl, ↓reduceIte]; group
      rw [hfg] at hmemE
      have hy_in_E : y ∈ S.E := by
        have : y = (y * (S.ofE (a (g : L))).1) * ((S.ofE (a (g : L))).1)⁻¹ := by group
        rw [this]; exact S.E.mul_mem hmemE (S.E.inv_mem (S.ofE _).2)
      exact hyE hy_in_E
    exact ⟨MulAut.conj t * γ, invert_aut B t ht_inv_B ht_quot γ hγ_fix hγ_quot hγ_out⟩

/-! ### Proposition 6.5 (`split-two`) -/

/-- Proposition 6.5: If `p = 2`, `E` is saturated, and `D = E`, then `P` has a
    noninner involution. -/
lemma MaxElemAbelian.prop_split_two {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P)
    (hnc : ¬ ∀ a b : P, a * b = b * a) (hsat : S.IsSaturated) (hDE : S.D = S.E) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  have hE_lt : S.E < ⊤ := lt_top_iff_ne_top.mpr fun htop => hnc fun a b =>
    S.hcomm a (htop ▸ Subgroup.mem_top a) b (htop ▸ Subgroup.mem_top b)
  have hYEZ : S.Y = S.E ⊔ S.Z := S.prop_free_of_D_eq_E hP hsat hDE
  obtain ⟨hh0, _, _, hVW_imp, hlift⟩ := S.prop_free hP hsat hYEZ
  have hVW : S.conjRep.fixed ≤ S.conjRep.commSub := hVW_imp hE_lt
  have hP_nt : Nontrivial P := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnc fun a b => Subsingleton.elim _ _
  have hE_nt : Nontrivial (EMod S) := by
    obtain ⟨v, hvZ, hv_ord⟩ := exists_central_order_p hP
    have hvE : v ∈ S.E := S.mem_E_of_mem_center_pow_eq_one hvZ (pow_eq_one_of_orderOf_eq hv_ord)
    exact ⟨S.toE ⟨v, hvE⟩, 0, fun h => by
      have hv1 : v = 1 := congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h)
      rw [hv1, orderOf_one] at hv_ord; norm_num at hv_ord⟩
  obtain ⟨v0, hv0_ne, hv0_fix⟩ := RightRep.exists_ne_zero_fixed hG_p S.conjRep
  obtain ⟨φ, hφ_ne, hφ_inv⟩ := RightRep.exists_ne_zero_inv_dual hG_p S.conjRep
  have hφ_W : ∀ w ∈ S.conjRep.commSub, φ w = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨m, g, rfl⟩; rw [map_sub, hφ_inv g m, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  let s : EMod S →ₗ[ZMod 2] EMod S :=
    { toFun := fun x => φ x • v0
      map_add' := fun a b => by rw [map_add, add_smul]
      map_smul' := fun c a => by simp [smul_smul] }
  have hsV : ∀ x, s x ∈ S.conjRep.fixed := fun x => S.conjRep.fixed.smul_mem (φ x) hv0_fix
  have hsW : ∀ x ∈ S.conjRep.commSub, s x = 0 := fun x hx => by
    change φ x • v0 = 0; rw [hφ_W x hx, zero_smul]
  have hs2 : ∀ x, s (s x) = 0 := fun x => hsW (s x) (hVW (hsV x))
  obtain ⟨χ, hχV, hχE, α, hα⟩ := hlift s hsV hsW hs2
  have hα_sq : α ^ 2 = 1 := by
    rw [sq]; ext g
    change α (α g) = g
    rw [hα (α g), hα g, map_mul]
    have hχχ : χ (χ g) = 1 := by
      have h1 := hχE ⟨χ g, (hχV g).2⟩
      have hfix : S.toE ⟨χ g, (hχV g).2⟩ ∈ S.conjRep.fixed :=
        (S.mem_fixed_conjRep_iff _).mpr (hχV g).1
      rw [h1, hsW _ (hVW hfix), S.ofE_zero]; rfl
    rw [hχχ, mul_one, mul_assoc, ← sq, S.hexp _ (hχV g).2, mul_one]
  have hs_ne0 : ∃ x0 : EMod S, s x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hφ_ne; ext x
    have h1 := hall x; change φ x • v0 = 0 at h1
    rcases smul_eq_zero.mp h1 with h0 | hv
    · exact h0
    · exact absurd hv hv0_ne
  have hα_ne1 : α ≠ 1 := fun h1 => by
    obtain ⟨x0, hx0⟩ := hs_ne0
    have h2 : α (S.ofE x0).1 = (S.ofE x0).1 := by rw [h1]; rfl
    rw [hα, hχE, S.toE_ofE] at h2
    have h3 : S.ofE (s x0) = 1 :=
      Subtype.ext (mul_left_cancel (a := (S.ofE x0).1) (by rw [Subgroup.coe_one, mul_one]; exact h2))
    exact hx0 (S.ofE_injective (h3.trans S.ofE_zero.symm))
  have hα_ord : orderOf α = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hα_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hα_ne1
    · exact h2
  by_cases hα_out : α ∉ (MulAut.conj (G := P)).range
  · exact ⟨α, hα_out, hα_ord⟩
  · -- α = conj w ⇒ rank(wE - 1) = rank(s) = 1 while rank(wE - 1) ≥ n/2 ⇒ n = |G| = 2 ⇒ |P| = 8!
    push Not at hα_out
    obtain ⟨w, hw⟩ := hα_out
    let q : P ⧸ S.E := QuotientGroup.mk w⁻¹
    have hact_q : ∀ x : EMod S, S.conjRep.act q x - x = s x := by
      intro x
      have h1 : α (S.ofE x).1 = (S.ofE x).1 * (S.ofE (s x)).1 := by
        rw [hα, hχE, S.toE_ofE]
      have h2 : w * (S.ofE x).1 * w⁻¹ = (S.ofE x).1 * (S.ofE (s x)).1 := by
        rw [← h1]; exact congrArg (fun f : MulAut P => f (S.ofE x).1) hw
      have h3 : S.conjRep.act q x = x + s x := by
        dsimp only [q]
        rw [S.conjRep_act_mk]
        apply S.ofE_injective; ext
        rw [S.ofE_toE, S.ofE_add]; simpa using h2
      rw [h3]; abel
    have hq_ne1 : q ≠ 1 := fun h1 => by
      obtain ⟨x0, hx0⟩ := hs_ne0
      have h2 := hact_q x0
      rw [h1, S.conjRep.act_one_apply, sub_self] at h2
      exact hx0 h2.symm
    obtain ⟨eFree⟩ := (hVal_eq_zero_iff_free hG_p S.conjRep).mp hh0
    let G := P ⧸ S.E
    let V := S.conjRep.fixed
    let T : (G → V) →ₗ[ZMod 2] (G → V) := (freeRep 2 G V).act q - LinearMap.id
    have hT_range_le1 : Module.finrank (ZMod 2) (LinearMap.range T) ≤ 1 := by
      have hconj : ∀ x : EMod S, T (eFree.equiv x) = eFree.equiv (s x) := fun x => by
        change (freeRep 2 G V).act q (eFree.equiv x) - eFree.equiv x = eFree.equiv (s x)
        rw [← eFree.map_act, ← map_sub, hact_q]
      have hrange_eq : LinearMap.range T = (LinearMap.range s).map eFree.equiv.toLinearMap := by
        ext y; constructor
        · rintro ⟨f, rfl⟩
          refine ⟨s (eFree.equiv.symm f), ⟨eFree.equiv.symm f, rfl⟩, ?_⟩
          change eFree.equiv (s (eFree.equiv.symm f)) = T f
          rw [← hconj, eFree.equiv.apply_symm_apply]
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eFree.equiv x, hconj x⟩
      rw [hrange_eq, LinearEquiv.finrank_map_eq]
      have hle_span : LinearMap.range s ≤ Submodule.span (ZMod 2) {v0} := by
        rintro _ ⟨x, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨φ x, rfl⟩
      exact (Submodule.finrank_mono hle_span).trans (by rw [finrank_span_singleton hv0_ne])
    let H : Subgroup G := Subgroup.zpowers q
    have hH_card_ge2 : 2 ≤ Nat.card H := by
      rw [Nat.card_zpowers]
      have hpos : 0 < orderOf q := orderOf_pos q
      have hne1 : orderOf q ≠ 1 := fun h => hq_ne1 (orderOf_eq_one_iff.mp h)
      omega
    -- Embed ker T injectively into (G ⧸ H) → V via f ↦ (fun c => f (qOut H c)⁻¹)!
    let emb : LinearMap.ker T →ₗ[ZMod 2] ((G ⧸ H) → V) :=
      { toFun := fun f c => f.1 (qOut H c)⁻¹
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hemb_inj : Function.Injective emb := by
      intro f₁ f₂ h
      have hinv : ∀ f ∈ LinearMap.ker T, ∀ (u : G), u ∈ H → ∀ g : G, f (u * g) = f g := by
        intro f hf u hu g
        have hq_fix : ∀ x : G, f (q * x) = f x := fun x =>
          sub_eq_zero.mp (congrFun hf x)
        have hq_inv : ∀ x : G, f (q⁻¹ * x) = f x := fun x => by
          have := hq_fix (q⁻¹ * x); simpa using this.symm
        rcases hu with ⟨k, rfl⟩
        change f (q ^ k * g) = f g
        induction k using Int.induction_on generalizing g with
        | zero => simp
        | succ n ih =>
          rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, mul_assoc, hq_fix, ih]
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one, mul_assoc, hq_inv, ih]
      apply Subtype.ext; funext g
      let c : G ⧸ H := QuotientGroup.mk g⁻¹
      have hmem : (qOut H c)⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (qOut_mk H c)
      have hrel : g = ((qOut H c)⁻¹ * g⁻¹)⁻¹ * (qOut H c)⁻¹ := by group
      have h1 := hinv f₁.1 f₁.2 _ (H.inv_mem hmem) (qOut H c)⁻¹
      have h2 := hinv f₂.1 f₂.2 _ (H.inv_mem hmem) (qOut H c)⁻¹
      rw [← hrel] at h1 h2
      rw [h1, h2]
      exact congrFun h c
    letI : Fintype G := Fintype.ofFinite _
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker T) ≤
        Nat.card (G ⧸ H) * Module.finrank (ZMod 2) V := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hemb_inj
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card] at h1
      exact h1
    have hdom_dim : Module.finrank (ZMod 2) (G → V) = Nat.card G * Module.finrank (ZMod 2) V := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hdom_dim] at hrn
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    have hV_ge1 : 1 ≤ Module.finrank (ZMod 2) V := by
      have hcardV := S.card_V_eq_pow
      have hnt : Nontrivial V := ⟨⟨v0, hv0_fix⟩, 0, fun h => hv0_ne (congrArg Subtype.val h)⟩
      have hlt : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr hnt
      letI : Fintype V := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hlt
      by_contra h0; have : Module.finrank (ZMod 2) V = 0 := by omega
      rw [this, pow_zero] at hlt; omega
    have hG_ge2 : 2 ≤ Nat.card G := by
      have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
      nlinarith
    have hG_eq2 : Nat.card G = 2 := by nlinarith
    have hV_eq1 : Module.finrank (ZMod 2) V = 1 := by nlinarith
    have hE_dim2 : Module.finrank (ZMod 2) (EMod S) = 2 := by
      rw [eFree.equiv.finrank_eq, hdom_dim, hG_eq2, hV_eq1]
    have hE_card4 : Nat.card S.E = 4 := by
      letI : Fintype (EMod S) := Fintype.ofFinite _
      have heq : Nat.card S.E = Nat.card (EMod S) :=
        Nat.card_congr { toFun := S.toE, invFun := S.ofE, left_inv := S.ofE_toE, right_inv := S.toE_ofE }
      rw [heq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hE_dim2]; norm_num
    have hP_card8 : Nat.card P = 8 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup S.E
      rw [show Nat.card (P ⧸ S.E) = 2 from hG_eq2, hE_card4] at h1; exact h1
    exact order_eight hP_card8 hnc

end Section6

end BerkovichOuterOrder
