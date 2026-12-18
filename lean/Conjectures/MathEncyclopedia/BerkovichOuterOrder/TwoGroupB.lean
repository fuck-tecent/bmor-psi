import Conjectures.MathEncyclopedia.BerkovichOuterOrder.TwoGroupA
import Conjectures.MathEncyclopedia.BerkovichOuterOrder.GorensteinTwo

/-!
# Two-Groups: Section 7.1 (`local`, `outer`, `supplement`, `four`, `support`)

Original formalization of Section 7.1 of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (`arXiv:2611.29482`).
-/

namespace BerkovichOuterOrder

open scoped BigOperators

section Section7Part1

/-- In a finite cyclic 2-group, any two involutions are equal. -/
lemma eq_of_orderOf_eq_two_of_isCyclic {C : Type} [Group C] [Finite C]
    (hC : IsPGroup 2 C) (hcyc : IsCyclic C) {x y : C}
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  obtain ⟨a, ha⟩ := hcyc
  obtain ⟨k, hk⟩ := hC.exists_card_eq
  have ha_ord : orderOf a = 2 ^ k := by rw [orderOf_eq_card_of_forall_mem_zpowers ha, hk]
  have hk_pos : 1 ≤ k := by
    have hdvd : 2 ∣ 2 ^ k := by rw [← hk, ← hx]; exact orderOf_dvd_natCard x
    by_contra h0; have : k = 0 := by omega
    rw [this, pow_zero] at hdvd; omega
  have huniq : ∀ z : C, orderOf z = 2 → z = a ^ (2 ^ (k - 1)) := by
    intro z hz
    obtain ⟨r, hr⟩ := ha z
    have hrz : a ^ r = z := hr
    have hpow : a ^ (2 * r) = 1 := by
      rw [mul_comm, zpow_mul, hrz, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact pow_eq_one_of_orderOf_eq hz
    have hdvd := orderOf_dvd_of_zpow_eq_one' hpow
    rw [ha_ord, show ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) by
      push_cast; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']] at hdvd
    have hdiv : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ r :=
      (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
    obtain ⟨s, rfl⟩ := hdiv
    have hdiv2 := Int.mul_ediv_add_emod s 2
    have hak : a ^ ((2 ^ k : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq ha_ord
    have h2k : ((2 ^ (k - 1) : ℕ) : ℤ) * 2 = ((2 ^ k : ℕ) : ℤ) := by
      push_cast; rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exfalso
      have hz1 : z = 1 := by
        rw [← hrz, ← hdiv2, h0, add_zero, ← mul_assoc, h2k, zpow_mul, hak, one_zpow]
      rw [hz1, orderOf_one] at hz; norm_num at hz
    · rw [← hrz, ← hdiv2, h1, mul_add, mul_one, zpow_add, ← mul_assoc, h2k,
        zpow_mul, hak, one_zpow, one_mul, zpow_natCast]
  rw [huniq x hx, huniq y hy]

/-- Helper: extract the unique non-identity element `v ∈ S.V` when `dim V = 1`. -/
lemma MaxElemAbelian.exists_unique_v_of_finrank_one {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hdim : Module.finrank (ZMod 2) S.conjRep.fixed = 1) :
    ∃ v : S.V, v.1 ≠ 1 ∧ ∀ w ∈ S.V, w = 1 ∨ w = v.1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card S.V = 2 := by rw [S.card_V_eq_pow, hdim]; norm_num
  have hnt : Nontrivial S.V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne (1 : S.V)
  refine ⟨v, fun h => hv (Subtype.ext h), fun w hw => ?_⟩
  by_contra hboth; push Not at hboth
  have h3 : 3 ≤ Nat.card S.V := by
    let f : Fin 3 → S.V := fun i => match i with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => v | ⟨2, _⟩ => ⟨w, hw⟩
    have hinj : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact absurd hij.symm hv
      · exact absurd (congrArg Subtype.val hij).symm hboth.1
      · exact absurd hij hv
      · exact absurd (congrArg Subtype.val hij).symm hboth.2
      · exact absurd hij hboth.1
      · exact absurd (congrArg Subtype.val hij) hboth.2
    classical
    have : Fintype S.V := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj
  omega

/-! ### Lemma 7.1 (`local`) -/

/-- Lemma 7.1: Under Proposition 3.4 hypotheses (`p = 2`), every `b ∈ N \ E` has `b^2 = v`,
    `dim E ≥ 3`, and every involution `x ∈ G \ S` lifts to an involution of `P`. -/
lemma MaxElemAbelian.lemma_local {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (U : Subgroup (P ⧸ S.E))
    (hU_S : U ≤ S.D.map (QuotientGroup.mk' S.E))
    (hU_cent : U ≤ Subgroup.center (P ⧸ S.E))
    (hU_card : Nat.card U = 2)
    (hN_Y : U.comap (QuotientGroup.mk' S.E) ≤ S.Y)
    (hN_pow : ∀ a ∈ U.comap (QuotientGroup.mk' S.E), a ^ 2 ∈ S.V)
    (v : S.V) (hv_ne : v.1 ≠ 1) (hv_uniq : ∀ w ∈ S.V, w = 1 ∨ w = v.1) :
    (∀ b ∈ U.comap (QuotientGroup.mk' S.E), b ∉ S.E → b ^ 2 = v.1) ∧
    3 ≤ Module.finrank (ZMod 2) (EMod S) ∧
    (∀ x : P ⧸ S.E, orderOf x = 2 → x ∉ S.D.map (QuotientGroup.mk' S.E) →
      ∃ t : P, (t : P ⧸ S.E) = x ∧ t ^ 2 = 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  obtain ⟨hS_cyc, hD_ab, hb0, _, _, hz1, hG_nc, ⟨_, _, _, _, _, _, _, hfree_inv⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  -- Part (i): b ∈ N \ E ⇒ b^2 = v
  have hpart1 : ∀ b ∈ U.comap (QuotientGroup.mk' S.E), b ∉ S.E → b ^ 2 = v.1 := by
    intro b hbN hbE
    have hsqV : b ^ 2 ∈ S.V := hN_pow b hbN
    have hsq_ne : b ^ 2 ≠ 1 := fun h1 => hbE (S.prop_power_basic.2.2 b (hN_Y hbN) h1)
    exact (hv_uniq _ hsqV).resolve_left hsq_ne
  -- Part (ii-a): 3 ≤ dim E
  have hpart2 : 3 ≤ Module.finrank (ZMod 2) (EMod S) := by
    have hD_lt_top : S.D < ⊤ := lt_top_iff_ne_top.mpr fun htop => hG_nc (by
      have hStop : S.D.map (QuotientGroup.mk' S.E) = ⊤ := eq_top_iff.mpr fun q _ => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨g, htop ▸ Subgroup.mem_top g, rfl⟩
      obtain ⟨⟨a, _⟩, ha⟩ := hS_cyc
      refine ⟨⟨a, fun q => ?_⟩⟩
      obtain ⟨k, hk⟩ := ha ⟨q, hStop ▸ Subgroup.mem_top q⟩
      exact ⟨k, congrArg Subtype.val hk⟩)
    have hv0_ne : S.toE ⟨v.1, v.2.2⟩ ≠ 0 := fun h0 =>
      hv_ne (congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h0))
    have hv0_fix : S.toE ⟨v.1, v.2.2⟩ ∈ S.conjRep.fixed :=
      (S.mem_fixed_conjRep_iff _).mpr v.2.1
    have hV_span : S.conjRep.fixed = Submodule.span (ZMod 2) {S.toE ⟨v.1, v.2.2⟩} :=
      (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hv0_fix)
        (by rw [hz1, finrank_span_singleton hv0_ne])).symm
    -- Cannot have dim E ≤ 1 (else G acts trivially on E, so D = ⊤)
    have hdim_ge2 : 2 ≤ Module.finrank (ZMod 2) (EMod S) := by
      have hle : Module.finrank (ZMod 2) S.conjRep.fixed ≤ Module.finrank (ZMod 2) (EMod S) :=
        Submodule.finrank_le _
      by_contra hlt
      have hdim1 : Module.finrank (ZMod 2) (EMod S) = 1 := by omega
      have hfix_top : S.conjRep.fixed = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hz1, hdim1])
      obtain ⟨g, _, hgD⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hD_lt_top)
      apply hgD; intro e he
      have hfix := (hfix_top ▸ Submodule.mem_top : S.toE ⟨e, he⟩ ∈ S.conjRep.fixed) (g : P ⧸ S.E)
      rw [S.conjRep_act_mk] at hfix
      have h1 : g⁻¹ * e * g = e := by
        have := congrArg (fun x => (S.ofE x).1) hfix; simpa [S.ofE_toE] using this
      calc e * g = g * (g⁻¹ * e * g) := by group
        _ = g * e := by rw [h1]
    -- Cannot have dim E = 2 (else P/D ≅ C_2, E free over 𝔽_2[P/D], y ∈ Y \ (E ⊔ Z) gives contradiction)
    by_contra hlt3
    have hdim2 : Module.finrank (ZMod 2) (EMod S) = 2 := by omega
    have hV_lt_top : S.conjRep.fixed < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
      have : Module.finrank (ZMod 2) S.conjRep.fixed =
          Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (EMod S)) := by rw [htop]
      rw [hz1, finrank_top, hdim2] at this; omega
    obtain ⟨e0, _, he0V⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hV_lt_top)
    set v0 := S.toE ⟨v.1, v.2.2⟩
    -- Every element of EMod S is a•e0 + b•v0; any g ∈ P fixes v0 and sends e0 to e0 + c(g)•v0!
    have hspan_top : Submodule.span (ZMod 2) {v0, e0} = ⊤ := by
      have hinf : S.conjRep.fixed ⊓ Submodule.span (ZMod 2) {e0} = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hxV, hxe⟩
        rcases Submodule.mem_span_singleton.mp hxe with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · have hc1 : c = 1 := (zmod2_eq_zero_or_one c).resolve_left hc
          subst hc1; rw [one_smul] at hxV; exact absurd hxV he0V
      have he0_ne : e0 ≠ 0 := fun h0 => he0V (h0 ▸ S.conjRep.fixed.zero_mem)
      have hsup_eq : S.conjRep.fixed ⊔ Submodule.span (ZMod 2) {e0} = Submodule.span (ZMod 2) {v0, e0} := by
        rw [hV_span, Submodule.span_insert, sup_comm]
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq S.conjRep.fixed (Submodule.span (ZMod 2) {e0})
      rw [hinf, finrank_bot, add_zero, hz1, finrank_span_singleton he0_ne, hsup_eq] at hdim_sup
      exact Submodule.eq_top_of_finrank_eq (by rw [hdim_sup, hdim2])
    have hact_e0 : ∀ g : P, S.conjRep.act (g : P ⧸ S.E) e0 = e0 ∨ S.conjRep.act (g : P ⧸ S.E) e0 = e0 + v0 := by
      intro g
      have hmem : S.conjRep.act (g : P ⧸ S.E) e0 ∈ Submodule.span (ZMod 2) {v0, e0} :=
        hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_pair] at hmem
      obtain ⟨a, b, hab⟩ := hmem
      have hb1 : b = 1 := by
        by_contra hb0
        have hb0' : b = 0 := (zmod2_eq_zero_or_one b).resolve_right hb0
        rw [hb0', zero_smul, add_zero] at hab
        have h1 : S.conjRep.act (g : P ⧸ S.E) e0 = S.conjRep.act (g : P ⧸ S.E) (a • v0) := by
          rw [map_smul, hv0_fix, hab]
        have heq : e0 = a • v0 := (S.conjRep.act_bijective _).1 h1
        exact he0V (heq ▸ S.conjRep.fixed.smul_mem a hv0_fix)
      subst hb1; rw [one_smul] at hab
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · left; rw [zero_smul, zero_add] at hab; exact hab.symm
      · right; rw [one_smul, add_comm] at hab; exact hab.symm
    let χP : P →* Multiplicative (ZMod 2) :=
      { toFun := fun g => if S.conjRep.act (g : P ⧸ S.E) e0 = e0 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
        map_one' := by simp [S.conjRep.act_one_apply]
        map_mul' := fun g₁ g₂ => by
          have h12 : S.conjRep.act ((g₁ * g₂ : P) : P ⧸ S.E) e0 =
              S.conjRep.act (g₂ : P ⧸ S.E) (S.conjRep.act (g₁ : P ⧸ S.E) e0) := by
            rw [QuotientGroup.mk_mul, S.conjRep.act_mul_apply]
          have hchar2 : v0 + v0 = 0 := by
            rw [← two_smul (ZMod 2) v0]; change (0 : ZMod 2) • v0 = 0; simp
          have hne_add : e0 + v0 ≠ e0 := fun h => hv0_ne (add_left_cancel (a := e0) (by rw [add_zero]; exact h))
          rcases hact_e0 g₁ with h1 | h1 <;> rcases hact_e0 g₂ with h2 | h2
          · rw [h12, h1, h2]; simp [h1, h2]
          · rw [h12, h1, h2]; simp [h1, h2, hne_add]
          · rw [h12, h1, map_add, h2, hv0_fix]
            simp [h1, h2, hne_add]
          · rw [h12, h1, map_add, h2, hv0_fix, add_assoc, hchar2, add_zero]
            simp only [h1, h2, hne_add, ↓reduceIte]
            change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd ((1 : ZMod 2) + 1)
            exact congrArg Multiplicative.ofAdd zmod2_one_add_one.symm }
    have hχP_ker : χP.ker = S.D := by
      ext g; constructor
      · intro hg
        have he0_fix : S.conjRep.act (g : P ⧸ S.E) e0 = e0 := by
          by_contra hne
          have h1 : χP g = Multiplicative.ofAdd (1 : ZMod 2) := by simp [χP, hne]
          have h2 : χP g = 1 := hg
          rw [h2] at h1
          exact one_ne_zero (congrArg Multiplicative.toAdd h1.symm)
        have hall_fix : ∀ x : EMod S, S.conjRep.act (g : P ⧸ S.E) x = x := by
          intro x
          have hx : x ∈ Submodule.span (ZMod 2) {v0, e0} := hspan_top ▸ Submodule.mem_top
          rw [Submodule.mem_span_pair] at hx
          obtain ⟨a, b, rfl⟩ := hx
          rw [map_add, map_smul, map_smul, hv0_fix, he0_fix]
        intro e he
        have h1 := hall_fix (S.toE ⟨e, he⟩)
        rw [S.conjRep_act_mk] at h1
        have h2 : g⁻¹ * e * g = e := by
          have := congrArg (fun x => (S.ofE x).1) h1; simpa [S.ofE_toE] using this
        calc e * g = g * (g⁻¹ * e * g) := by group
          _ = g * e := by rw [h2]
      · intro hgD
        have he0_fix : S.conjRep.act (g : P ⧸ S.E) e0 = e0 := by
          rw [S.conjRep_act_mk]
          have h1 : g⁻¹ * (S.ofE e0).1 * g = (S.ofE e0).1 := by
            rw [mul_assoc, hgD (S.ofE e0).1 (S.ofE e0).2]; group
          rw [show (⟨g⁻¹ * (S.ofE e0).1 * g, _⟩ : S.E) = S.ofE e0 from Subtype.ext h1, S.toE_ofE]
        change χP g = 1; simp [χP, he0_fix]
    -- Pick y ∈ S.Y \ (S.E ⊔ S.Z) (exists since h = z + b = 1 ⇒ |Y : E ⊔ Z| = 2)
    have hh1 : hVal S.conjRep = 1 := by
      have hcoe := hVal_coe S.conjRep; rw [hb0, hz1] at hcoe
      exact_mod_cast (show (hVal S.conjRep : ℤ) = 1 by push_cast at hcoe; linarith)
    have hEZ_lt_Y : S.E ⊔ S.Z < S.Y := lt_of_le_of_ne (sup_le S.E_le_Y S.Z_le_Y) (fun heq => by
      have hsat_c := S.isSaturated_iff_card.mp hsat
      rw [hh1, heq] at hsat_c
      have hpos : 0 < Nat.card S.Y := Nat.card_pos
      have : 2 ^ 1 = 1 := mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact hsat_c)
      omega)
    obtain ⟨y, hyY, hyEZ⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hEZ_lt_Y)
    -- Pick g0 ∈ P \ D (so χP g0 ≠ 1, hence g0 shifts e0 by v0); compute [g0, y] ∈ EMod S!
    obtain ⟨g0, _, hg0D⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hD_lt_top)
    have hg0_shift : S.conjRep.act (g0 : P ⧸ S.E) e0 = e0 + v0 := by
      rcases hact_e0 g0 with hfix | hsh
      · exfalso; apply hg0D; rw [← hχP_ker]; change χP g0 = 1; simp [χP, hfix]
      · exact hsh
    -- Look at the derivation d(g) = toE(g⁻¹ * (y * g * y⁻¹))!
    -- For d ∈ D, y ∈ Y ≤ D and D is abelian, so d(g) = 0 for all g ∈ D!
    -- For g0 ∉ D: g0^2 ∈ D (since ker χP = D and |ZMod 2| = 2), so d(g0^2) = 0 ⇒ d(g0)^g0 + d(g0) = 0 ⇒ d(g0) ∈ V!
    -- Therefore d(g0) = c • v0 = (c • e0)^g0 - (c • e0) for some c : ZMod 2!
    -- Then y * (S.ofE (c • e0)).1⁻¹ centralizes both D and g0, hence centralizes P, so y ∈ E ⊔ Z! Contradiction!
    let dP : P → EMod S := fun g => S.toE ⟨g⁻¹ * (y * g * y⁻¹), ((S.conj_mem_stabAut_iff y).mpr hyY).2 g⟩
    have hdP_mul : ∀ a b : P, dP (a * b) = S.conjRep.act (b : P ⧸ S.E) (dP a) + dP b := by
      intro a b
      rw [S.conjRep_act_mk, ← S.toE_mul]
      apply congrArg S.toE; ext; simp only [dP, Subgroup.coe_mul, S.ofE_toE]; group
    have hdP_D : ∀ g ∈ S.D, dP g = 0 := fun g hg => by
      have hcomm : y * g = g * y := hD_ab y hyY.1 g hg
      have h1 : g⁻¹ * (y * g * y⁻¹) = 1 := by rw [hcomm]; group
      exact (S.toE_eq_zero_iff _).mpr (Subtype.ext h1)
    have hχP_val : ∀ x : P, x ∉ S.D → χP x = Multiplicative.ofAdd (1 : ZMod 2) := fun x hx => by
      change (if S.conjRep.act (x : P ⧸ S.E) e0 = e0 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
      split_ifs with h
      · exact absurd (by rw [← hχP_ker]; change (if S.conjRep.act (x : P ⧸ S.E) e0 = e0 then 1 else _) = 1; simp [h]) hx
      · rfl
    have hg0_sq_D : g0 ^ 2 ∈ S.D := by
      rw [← hχP_ker]; change χP (g0 ^ 2) = 1
      rw [map_pow, sq, hχP_val g0 hg0D]
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      exact congrArg Multiplicative.ofAdd zmod2_one_add_one
    have hd_g0_fix : S.conjRep.act (g0 : P ⧸ S.E) (dP g0) = dP g0 := by
      have h1 := hdP_mul g0 g0
      rw [← sq, hdP_D _ hg0_sq_D] at h1
      have hchar2 : ∀ x : EMod S, x + x = 0 := fun x => by
        rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp
      calc S.conjRep.act (g0 : P ⧸ S.E) (dP g0)
          = (S.conjRep.act (g0 : P ⧸ S.E) (dP g0) + dP g0) + dP g0 := by rw [add_assoc, hchar2, add_zero]
        _ = 0 + dP g0 := by rw [← h1]
        _ = dP g0 := zero_add _
    have hd_g0_in_V : dP g0 ∈ S.conjRep.fixed := by
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      by_cases hg : g ∈ S.D
      · rw [S.conjRep_act_mk]; conv_rhs => rw [← S.toE_ofE (dP g0)]
        apply congrArg S.toE; ext
        change g⁻¹ * (S.ofE (dP g0)).1 * g = (S.ofE (dP g0)).1
        rw [mul_assoc, hg _ (S.ofE _).2]; group
      · have hg0g : g0⁻¹ * g ∈ S.D := by
          rw [← hχP_ker]; change χP (g0⁻¹ * g) = 1
          rw [map_mul, map_inv, hχP_val g0 hg0D, hχP_val g hg, inv_mul_cancel]
        have hg_eq : g = g0 * (g0⁻¹ * g) := by group
        rw [hg_eq, QuotientGroup.mk_mul, S.conjRep.act_mul_apply, hd_g0_fix, S.conjRep_act_mk]
        conv_rhs => rw [← S.toE_ofE (dP g0)]
        apply congrArg S.toE; ext
        change (g0⁻¹ * g)⁻¹ * (S.ofE (dP g0)).1 * (g0⁻¹ * g) = (S.ofE (dP g0)).1
        rw [mul_assoc, hg0g _ (S.ofE _).2]; group
    rw [hV_span, Submodule.mem_span_singleton] at hd_g0_in_V
    obtain ⟨c, hc⟩ := hd_g0_in_V
    let e_c : S.E := S.ofE (c • e0)
    have hye_Z : y * e_c.1⁻¹ ∈ S.Z := by
      change y * e_c.1⁻¹ ∈ Subgroup.center P; rw [Subgroup.mem_center_iff]; intro g
      -- Show (y * e_c⁻¹) commutes with g!
      have hcomm_D : ∀ d ∈ S.D, d * (y * e_c.1⁻¹) = (y * e_c.1⁻¹) * d := fun d hd => by
        have h1 : d * y = y * d := hD_ab d hd y hyY.1
        have h2 : d * e_c.1⁻¹ = e_c.1⁻¹ * d := (hd _ (S.E.inv_mem e_c.2)).symm
        calc d * (y * e_c.1⁻¹) = (d * y) * e_c.1⁻¹ := by group
          _ = y * (d * e_c.1⁻¹) := by rw [h1]; group
          _ = (y * e_c.1⁻¹) * d := by rw [h2]; group
      have hcomm_g0 : g0 * (y * e_c.1⁻¹) = (y * e_c.1⁻¹) * g0 := by
        have h1 : g0⁻¹ * (y * g0 * y⁻¹) = (S.ofE (c • v0)).1 := by
          have := congrArg (fun x => (S.ofE x).1) hc
          simpa [dP, S.ofE_toE] using this.symm
        have h2 : g0⁻¹ * e_c.1 * g0 = e_c.1 * (S.ofE (c • v0)).1 := by
          have hact : S.conjRep.act (g0 : P ⧸ S.E) (c • e0) = c • e0 + c • v0 := by
            rw [map_smul, hg0_shift, smul_add]
          rw [S.conjRep_act_mk] at hact
          have := congrArg (fun x => (S.ofE x).1) hact
          simpa [e_c, S.ofE_toE, S.ofE_add] using this
        have he_inv : e_c.1⁻¹ = e_c.1 :=
          mul_left_cancel (a := e_c.1) (by rw [mul_inv_cancel, ← sq, S.hexp _ e_c.2])
        have h3 : y * g0 * y⁻¹ = g0 * (S.ofE (c • v0)).1 := by
          calc y * g0 * y⁻¹ = g0 * (g0⁻¹ * (y * g0 * y⁻¹)) := by group
            _ = g0 * (S.ofE (c • v0)).1 := by rw [h1]
        have h4 : e_c.1⁻¹ * g0 * e_c.1 = g0 * (S.ofE (c • v0)).1 := by
          have h5 : e_c.1 * (S.ofE (c • v0)).1 = (S.ofE (c • v0)).1 * e_c.1 :=
            S.hcomm _ e_c.2 _ (S.ofE _).2
          have h6 : g0⁻¹ * e_c.1 * g0 * e_c.1 = (S.ofE (c • v0)).1 := by
            rw [h2, mul_assoc, ← h5, ← mul_assoc, ← sq, S.hexp _ e_c.2, one_mul]
          calc e_c.1⁻¹ * g0 * e_c.1 = g0 * (g0⁻¹ * e_c.1 * g0 * e_c.1) := by rw [he_inv]; group
            _ = g0 * (S.ofE (c • v0)).1 := by rw [h6]
        have h5 : (y * e_c.1⁻¹) * g0 * (y * e_c.1⁻¹)⁻¹ = g0 := by
          have hsv_y : y * (S.ofE (c • v0)).1 * y⁻¹ = (S.ofE (c • v0)).1 := by
            rw [← hyY.1 _ (S.ofE _).2]; group
          calc (y * e_c.1⁻¹) * g0 * (y * e_c.1⁻¹)⁻¹
              = y * (e_c.1⁻¹ * g0 * e_c.1) * y⁻¹ := by group
            _ = y * (g0 * (S.ofE (c • v0)).1) * y⁻¹ := by rw [h4]
            _ = (y * g0 * y⁻¹) * (y * (S.ofE (c • v0)).1 * y⁻¹) := by group
            _ = (g0 * (S.ofE (c • v0)).1) * (S.ofE (c • v0)).1 := by rw [h3, hsv_y]
            _ = g0 * ((S.ofE (c • v0)).1 ^ 2) := by rw [mul_assoc, sq]
            _ = g0 := by rw [S.hexp _ (S.ofE _).2, mul_one]
        calc g0 * (y * e_c.1⁻¹) = ((y * e_c.1⁻¹) * g0 * (y * e_c.1⁻¹)⁻¹) * (y * e_c.1⁻¹) := by rw [h5]
          _ = (y * e_c.1⁻¹) * g0 := by group
      by_cases hgD : g ∈ S.D
      · exact hcomm_D g hgD
      · have hg0g : g0⁻¹ * g ∈ S.D := by
          rw [← hχP_ker]; change χP (g0⁻¹ * g) = 1
          rw [map_mul, map_inv, hχP_val g0 hg0D, hχP_val g hgD, inv_mul_cancel]
        have hg_eq : g = g0 * (g0⁻¹ * g) := by group
        rw [hg_eq, mul_assoc, hcomm_D _ hg0g, ← mul_assoc, hcomm_g0, mul_assoc]
    have hy_in_EZ : y ∈ S.E ⊔ S.Z := by
      have : y = e_c.1 * (y * e_c.1⁻¹) := by
        have hc := hyY.1 e_c.1 e_c.2
        calc y = (e_c.1 * y) * e_c.1⁻¹ := by rw [hc]; group
          _ = e_c.1 * (y * e_c.1⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left e_c.2) (Subgroup.mem_sup_right hye_Z)
    exact hyEZ hy_in_EZ
  -- Part (ii-b): every involution x ∈ G \ Ssub lifts to an involution in P!
  have hpart3 : ∀ x : P ⧸ S.E, orderOf x = 2 → x ∉ S.D.map (QuotientGroup.mk' S.E) →
      ∃ t : P, (t : P ⧸ S.E) = x ∧ t ^ 2 = 1 := by
    intro x hx_ord hx_notS
    have hh0 := hfree_inv x hx_ord hx_notS
    let H := Subgroup.zpowers x
    let cH : H → H → EMod S := fun u v => S.extCocycle u.1 v.1
    have hcH : IsTwoCocycle (S.conjRep.restrict H) cH :=
      ⟨fun u => S.extCocycle_isTwoCocycle.1 u.1,
       fun u => S.extCocycle_isTwoCocycle.2.1 u.1,
       fun u v w => S.extCocycle_isTwoCocycle.2.2 u.1 v.1 w.1⟩
    obtain ⟨ψ, hψ⟩ := split_cocycle_of_hVal_zero (hG_p.to_subgroup H) (S.conjRep.restrict H) hh0 cH hcH
    let t : P := S.extSec x * (S.ofE (ψ ⟨x, Subgroup.mem_zpowers x⟩)).1
    refine ⟨t, ?_, ?_⟩
    · dsimp only [t]
      rw [QuotientGroup.mk_mul, S.extSec_mk, (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one]
    · have hx2 : x * x = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf_eq hx_ord
      have hψ1 : ψ 1 = 0 := by
        have h1 := hψ 1 1
        simp only [cH, mul_one, Subgroup.coe_one, S.extCocycle_isTwoCocycle.1, RightRep.act_one_apply, add_sub_cancel_right] at h1
        exact h1.symm
      have hmul_sec : S.extSec x * S.extSec x = (S.ofE (S.extCocycle x x)).1 := by
        have h1 : (S.extSec (x * x))⁻¹ * (S.extSec x * S.extSec x) = (S.ofE (S.extCocycle x x)).1 := by
          simp [MaxElemAbelian.extCocycle, S.ofE_toE]
        rw [hx2, S.extSec_one, inv_one, one_mul] at h1; exact h1
      have hconj : (S.extSec x)⁻¹ * (S.ofE (ψ ⟨x, Subgroup.mem_zpowers x⟩)).1 * S.extSec x =
          (S.ofE (S.conjRep.act x (ψ ⟨x, Subgroup.mem_zpowers x⟩))).1 := by
        have h1 := S.conjRep_act_mk (S.extSec x) (ψ ⟨x, Subgroup.mem_zpowers x⟩)
        rw [S.extSec_mk] at h1
        have := congrArg (fun a => (S.ofE a).1) h1
        simpa [S.ofE_toE] using this.symm
      have hcoc_eq : S.extCocycle x x + (S.conjRep.act x (ψ ⟨x, Subgroup.mem_zpowers x⟩) +
          ψ ⟨x, Subgroup.mem_zpowers x⟩) = 0 := by
        have h1 := hψ ⟨x, Subgroup.mem_zpowers x⟩ ⟨x, Subgroup.mem_zpowers x⟩
        have hxx1 : (⟨x, Subgroup.mem_zpowers x⟩ : H) * ⟨x, Subgroup.mem_zpowers x⟩ = 1 := Subtype.ext hx2
        rw [hxx1, hψ1, sub_zero] at h1
        change S.extCocycle x x = S.conjRep.act x (ψ ⟨x, Subgroup.mem_zpowers x⟩) + ψ ⟨x, Subgroup.mem_zpowers x⟩ at h1
        rw [h1, ← two_smul (ZMod 2)]; change (0 : ZMod 2) • _ = 0; simp
      calc t ^ 2 = (S.extSec x * S.extSec x) *
            ((S.extSec x)⁻¹ * (S.ofE (ψ ⟨x, Subgroup.mem_zpowers x⟩)).1 * S.extSec x) *
            (S.ofE (ψ ⟨x, Subgroup.mem_zpowers x⟩)).1 := by dsimp only [t]; rw [sq]; group
        _ = (S.ofE (S.extCocycle x x)).1 *
            ((S.ofE (S.conjRep.act x (ψ ⟨x, Subgroup.mem_zpowers x⟩))).1 *
              (S.ofE (ψ ⟨x, Subgroup.mem_zpowers x⟩)).1) := by rw [hmul_sec, hconj, mul_assoc]
        _ = (S.ofE (S.extCocycle x x + (S.conjRep.act x (ψ ⟨x, Subgroup.mem_zpowers x⟩) +
              ψ ⟨x, Subgroup.mem_zpowers x⟩))).1 := by rw [← Subgroup.coe_mul, ← S.ofE_add, ← Subgroup.coe_mul, ← S.ofE_add]
        _ = 1 := by rw [hcoc_eq, S.ofE_zero]; rfl
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Lemma 7.2 (`outer`) -/

/-- Lemma 7.2: Any involution `α` of `P` restricting to `1 + s` on `E` for a nonzero linear
    map `s : E → V` is noninner (under Section 7 hypotheses). -/
lemma MaxElemAbelian.lemma_outer {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (α : MulAut P) (hα_sq : α ^ 2 = 1)
    (s : EMod S →ₗ[ZMod 2] EMod S) (hs_ne : s ≠ 0)
    (hsV : ∀ x, s x ∈ S.conjRep.fixed)
    (hαE : ∀ e : S.E, α e.1 = e.1 * (S.ofE (s (S.toE e))).1) :
    α ∉ (MulAut.conj (G := P)).range ∧ orderOf α = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  obtain ⟨_, _, _, hY2Z, _, hz1, _, ⟨U, hU_S, hU_cent, hU_card, _, hN_Y, hN_pow, hfree_inv⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨_, hdim_ge3, _⟩ := S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  have hα_ne1 : α ≠ 1 := fun h1 => by
    apply hs_ne; ext x
    have h2 : α (S.ofE x).1 = (S.ofE x).1 := by rw [h1]; rfl
    rw [hαE, S.toE_ofE] at h2
    have h3 : (S.ofE (s x)).1 = 1 := mul_left_cancel (a := (S.ofE x).1) (by rw [mul_one]; exact h2)
    exact S.ofE_injective ((Subtype.ext h3).trans S.ofE_zero.symm)
  have hα_ord : orderOf α = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hα_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hα_ne1
    · exact h2
  refine ⟨?_, hα_ord⟩
  rintro ⟨w, hw⟩
  have hw2Z : w ^ 2 ∈ S.Z := by
    change w ^ 2 ∈ Subgroup.center P; rw [Subgroup.mem_center_iff]; intro g
    have h1 : (MulAut.conj w ^ 2) g = g := by rw [hw, hα_sq]; rfl
    have h2 : w ^ 2 * g * (w ^ 2)⁻¹ = g := by simpa [sq, mul_assoc] using h1
    calc g * w ^ 2 = (w ^ 2 * g * (w ^ 2)⁻¹) * w ^ 2 := by rw [h2]
      _ = w ^ 2 * g := by group
  have hw_notD : w ∉ S.D := fun hwD => by
    apply hs_ne; ext x
    have h1 : α (S.ofE x).1 = (S.ofE x).1 := by
      rw [← hw]; change w * (S.ofE x).1 * w⁻¹ = (S.ofE x).1
      rw [← hwD _ (S.ofE x).2]; group
    rw [hαE, S.toE_ofE] at h1
    have h2 : (S.ofE (s x)).1 = 1 := mul_left_cancel (a := (S.ofE x).1) (by rw [mul_one]; exact h1)
    exact S.ofE_injective ((Subtype.ext h2).trans S.ofE_zero.symm)
  obtain ⟨y, hyY, hy2⟩ := hY2Z (w ^ 2) hw2Z
  let x : P ⧸ S.E := QuotientGroup.mk (w * y⁻¹)⁻¹
  have hx_notS : x ∉ S.D.map (QuotientGroup.mk' S.E) := by
    rintro ⟨d, hdD, hdx⟩
    have hmem : d⁻¹ * (w * y⁻¹)⁻¹ ∈ S.E := QuotientGroup.eq.mp hdx
    have hwD : w ∈ S.D := by
      have : w = (d * (d⁻¹ * (w * y⁻¹)⁻¹))⁻¹ * y := by group
      rw [this]; exact S.D.mul_mem (S.D.inv_mem (S.D.mul_mem hdD (S.E_le_D hmem))) hyY.1
    exact hw_notD hwD
  have hx_sq : x ^ 2 = 1 := by
    have hy_cent : (y : P ⧸ S.E) ∈ Subgroup.center (P ⧸ S.E) := hyY.2
    have hc : Commute (w : P ⧸ S.E) ((y : P ⧸ S.E)⁻¹) :=
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hy_cent) (w : P ⧸ S.E)
    have h1 : ((w * y⁻¹ : P) : P ⧸ S.E) ^ 2 = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hc.mul_pow, inv_pow,
        ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, hy2, mul_inv_cancel]
    change ((w * y⁻¹ : P) : P ⧸ S.E)⁻¹ ^ 2 = 1
    rw [inv_pow, h1, inv_one]
  have hx_ne1 : x ≠ 1 := fun h1 => hx_notS (h1 ▸ Subgroup.one_mem _)
  have hx_ord : orderOf x = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hx_ne1
    · exact h2
  have hact_x : ∀ m : EMod S, S.conjRep.act x m - m = s m := by
    intro m
    have h1 : α (S.ofE m).1 = (S.ofE m).1 * (S.ofE (s m)).1 := by rw [hαE, S.toE_ofE]
    have h2 : w * (S.ofE m).1 * w⁻¹ = (S.ofE m).1 * (S.ofE (s m)).1 := by
      rw [← h1]; exact congrArg (fun f : MulAut P => f (S.ofE m).1) hw
    have hy_fix : y⁻¹ * (S.ofE m).1 * y = (S.ofE m).1 := by
      rw [mul_assoc, hyY.1 _ (S.ofE m).2]; group
    have h3 : S.conjRep.act x m = m + s m := by
      dsimp only [x]
      rw [S.conjRep_act_mk]
      apply S.ofE_injective; ext
      rw [S.ofE_toE, S.ofE_add]
      calc ((w * y⁻¹)⁻¹)⁻¹ * (S.ofE m).1 * (w * y⁻¹)⁻¹
          = w * (y⁻¹ * (S.ofE m).1 * y) * w⁻¹ := by group
        _ = w * (S.ofE m).1 * w⁻¹ := by rw [hy_fix]
        _ = (S.ofE m).1 * (S.ofE (s m)).1 := h2
    rw [h3]; abel
  -- Free over ⟨x⟩ ⇒ rank(x - 1) = n / 2; but rank(x - 1) = rank(s) ≤ 1, contradicting n ≥ 3!
  have hh0 := hfree_inv x hx_ord hx_notS
  let H := Subgroup.zpowers x
  obtain ⟨eFree⟩ := (hVal_eq_zero_iff_free (hG_p.to_subgroup H) (S.conjRep.restrict H)).mp hh0
  let F := (S.conjRep.restrict H).fixed
  let xH : H := ⟨x, Subgroup.mem_zpowers x⟩
  let T : (H → F) →ₗ[ZMod 2] (H → F) := (freeRep 2 H F).act xH - LinearMap.id
  have hT_range_le1 : Module.finrank (ZMod 2) (LinearMap.range T) ≤ 1 := by
    have hconj : ∀ m : EMod S, T (eFree.equiv m) = eFree.equiv (s m) := fun m => by
      change (freeRep 2 H F).act xH (eFree.equiv m) - eFree.equiv m = eFree.equiv (s m)
      rw [← eFree.map_act, ← map_sub]
      exact congrArg eFree.equiv (hact_x m)
    have hrange_eq : LinearMap.range T = (LinearMap.range s).map eFree.equiv.toLinearMap := by
      ext f; constructor
      · rintro ⟨g, rfl⟩
        refine ⟨s (eFree.equiv.symm g), ⟨eFree.equiv.symm g, rfl⟩, ?_⟩
        change eFree.equiv (s (eFree.equiv.symm g)) = T g
        rw [← hconj, eFree.equiv.apply_symm_apply]
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨eFree.equiv m, hconj m⟩
    rw [hrange_eq, LinearEquiv.finrank_map_eq]
    have hleV : LinearMap.range s ≤ S.conjRep.fixed := by rintro _ ⟨m, rfl⟩; exact hsV m
    exact (Submodule.finrank_mono hleV).trans (by rw [hz1])
  have hT_ker : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ Module.finrank (ZMod 2) F := by
    let ev1 : LinearMap.ker T →ₗ[ZMod 2] F :=
      { toFun := fun f => f.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev1_inj : Function.Injective ev1 := fun f₁ f₂ h => Subtype.ext (funext fun u => by
      have hfix : ∀ f ∈ LinearMap.ker T, ∀ u : H, f u = f 1 := fun f hf u => by
        have hx_f : ∀ y : H, f (xH * y) = f y := fun y => sub_eq_zero.mp (congrFun hf y)
        have hcardH : Nat.card H = 2 := by rw [Nat.card_zpowers, hx_ord]
        have hu_cases : u = 1 ∨ u = xH := by
          rcases u.2 with ⟨k, hk⟩
          have hx2z : x ^ (2 : ℤ) = 1 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact hx_sq
          have hdiv := Int.mul_ediv_add_emod k 2
          have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · left; apply Subtype.ext
            rw [← hk]; change x ^ k = 1
            rw [← hdiv, h0, add_zero, zpow_mul, hx2z, one_zpow]
          · right; apply Subtype.ext
            rw [← hk]; change x ^ k = x
            rw [← hdiv, h1, zpow_add, zpow_mul, hx2z, one_zpow, one_mul, zpow_one]
        rcases hu_cases with rfl | rfl
        · rfl
        · simpa using hx_f 1
      rw [hfix f₁.1 f₁.2 u, hfix f₂.1 f₂.2 u]; exact h)
    exact LinearMap.finrank_le_finrank_of_injective hev1_inj
  have : Fintype H := Fintype.ofFinite _
  have hH_card2 : Fintype.card H = 2 := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx_ord]
  have hdom : Module.finrank (ZMod 2) (H → F) = 2 * Module.finrank (ZMod 2) F := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hH_card2, smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hdom] at hrn
  have hdim_eq : Module.finrank (ZMod 2) (EMod S) = 2 * Module.finrank (ZMod 2) F := by
    rw [eFree.equiv.finrank_eq, hdom]
  omega

/-! ### Lemma 7.3 (`supplement`) -/

/-- Lemma 7.3: Under Section 7 hypotheses, if `P = H ⊔ E` for a proper subgroup `H < ⊤`,
    then `P` has a noninner involution. -/
lemma MaxElemAbelian.lemma_supplement {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (H : Subgroup P) (hH_lt : H < ⊤) (hHE : H ⊔ S.E = ⊤) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, _, _, _, _, hz1, _, ⟨U, hU_S, hU_cent, hU_card, _, hN_Y, hN_pow, _⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨hb2_v, _, _⟩ := S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  obtain ⟨M, hHM, hM_lt, hM_max⟩ := exists_maximal_proper_subgroup hH_lt
  obtain ⟨_, φ, hφ_ker, _⟩ := exists_hom_zmod_ker_eq_of_maximal hP hM_lt hM_max
  have hE_not_M : ¬ S.E ≤ M := fun hEM => by
    have : H ⊔ S.E ≤ M := sup_le hHM hEM
    rw [hHE] at this; exact hM_lt.ne (top_le_iff.mp this)
  -- Show v ∈ M (since v = b^2 for b ∈ N \ E, and φ(b^2) = (φ b)^2 = 1)!
  have hvM : v.1 ∈ M := by
    have hU_nt : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu_ne⟩ := exists_ne (1 : U)
    obtain ⟨b, hb_mk⟩ := QuotientGroup.mk_surjective u.1
    have hbN : b ∈ U.comap (QuotientGroup.mk' S.E) := by change (b : P ⧸ S.E) ∈ U; rw [hb_mk]; exact u.2
    have hbE : b ∉ S.E := fun h => hu_ne (Subtype.ext (by rw [← hb_mk]; exact (QuotientGroup.eq_one_iff b).mpr h))
    have hb2 : b ^ 2 = v.1 := hb2_v b hbN hbE
    rw [← hb2, ← hφ_ker, map_pow]
    change Multiplicative.ofAdd (2 • Multiplicative.toAdd (φ b)) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    have : (2 : ℕ) • Multiplicative.toAdd (φ b) = (0 : ZMod 2) * Multiplicative.toAdd (φ b) := by
      rw [nsmul_eq_mul]; rfl
    rw [this, zero_mul]
  let χ : P →* P :=
    { toFun := fun g => if φ g = 1 then 1 else v.1
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        have hcases : ∀ g : P, φ g = 1 ∨ φ g = Multiplicative.ofAdd (1 : ZMod 2) := fun g => by
          rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φ g)) with h0 | h1
          · left; exact congrArg Multiplicative.ofAdd h0
          · right; exact congrArg Multiplicative.ofAdd h1
        have h1ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := fun h =>
          one_ne_zero (congrArg Multiplicative.toAdd h)
        rcases hcases g₁ with h1 | h1 <;> rcases hcases g₂ with h2 | h2
        · simp [map_mul, h1, h2]
        · simp [map_mul, h1, h2, h1ne]
        · simp [map_mul, h1, h2, h1ne]
        · have h12 : φ (g₁ * g₂) = 1 := by
            rw [map_mul, h1, h2]
            change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
            exact congrArg Multiplicative.ofAdd zmod2_one_add_one
          simp only [h1, h2, h12, h1ne, ↓reduceIte, ← sq, S.hexp v.1 v.2.2] }
  have hχV : ∀ g : P, χ g ∈ S.V := fun g => by
    change (if φ g = 1 then 1 else v.1) ∈ S.V; split_ifs; exact S.V.one_mem; exact v.2
  have hχv : χ v.1 = 1 := by
    change (if φ v.1 = 1 then 1 else v.1) = 1; simp [(hφ_ker v.1).mpr hvM]
  have hχχ : ∀ g : P, χ (χ g) = 1 := fun g => by
    change χ (if φ g = 1 then 1 else v.1) = 1; split_ifs
    · exact map_one χ
    · exact hχv
  let αHom : P →* P :=
    { toFun := fun g => g * χ g
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        rw [map_mul]
        have hc := Subgroup.mem_center_iff.mp (hχV g₁).1 g₂
        calc g₁ * g₂ * (χ g₁ * χ g₂) = g₁ * (g₂ * χ g₁) * χ g₂ := by group
          _ = g₁ * (χ g₁ * g₂) * χ g₂ := by rw [hc]
          _ = g₁ * χ g₁ * (g₂ * χ g₂) := by group }
  have hα_inv : Function.LeftInverse αHom αHom := fun g => by
    change (g * χ g) * χ (g * χ g) = g
    rw [map_mul, hχχ g, mul_one, mul_assoc, ← sq, S.hexp _ (hχV g).2, mul_one]
  let α : MulAut P := MulEquiv.ofBijective αHom ⟨hα_inv.injective, hα_inv.surjective⟩
  have hα_sq : α ^ 2 = 1 := by rw [sq]; ext g; exact hα_inv g
  let s : EMod S →ₗ[ZMod 2] EMod S :=
    { toFun := fun x => S.toE ⟨χ (S.ofE x).1, (hχV _).2⟩
      map_add' := fun a b => by
        rw [← S.toE_mul]; apply congrArg S.toE; ext
        change χ (S.ofE (a + b)).1 = χ (S.ofE a).1 * χ (S.ofE b).1
        rw [S.ofE_add, Subgroup.coe_mul, map_mul]
      map_smul' := fun c a => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp [S.ofE_zero]; exact S.toE_one
        · simp }
  have hs_ne : s ≠ 0 := fun h0 => by
    obtain ⟨e, heE, heM⟩ := SetLike.not_le_iff_exists.mp hE_not_M
    have h1 := congrArg (fun f : EMod S →ₗ[ZMod 2] EMod S => f (S.toE ⟨e, heE⟩)) h0
    change S.toE ⟨χ (S.ofE (S.toE ⟨e, heE⟩)).1, _⟩ = 0 at h1
    rw [S.ofE_toE] at h1
    have h2 : χ e = 1 := congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h1)
    have hφne : φ e ≠ 1 := fun h => heM ((hφ_ker e).mp h)
    dsimp only [χ] at h2; simp [hφne] at h2
    exact hv_ne (congrArg Subtype.val h2)
  have hsV : ∀ x, s x ∈ S.conjRep.fixed := fun x => (S.mem_fixed_conjRep_iff _).mpr (hχV _).1
  have hαE : ∀ e : S.E, α e.1 = e.1 * (S.ofE (s (S.toE e))).1 := fun e => by
    change e.1 * χ e.1 = e.1 * (S.ofE (S.toE ⟨χ (S.ofE (S.toE e)).1, _⟩)).1
    rw [S.ofE_toE, S.ofE_toE]
  exact ⟨α, S.lemma_outer hP hsat hD_gt hb_le α hα_sq s hs_ne hsV hαE⟩

/-! ### Proposition 7.4 (`four`) -/

/-- Proposition 7.4: Under Section 7 hypotheses, if `G = P / E` has a normal four-subgroup,
    then `P` has a noninner involution. -/
lemma MaxElemAbelian.prop_four {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (K : Subgroup (P ⧸ S.E)) (hK_norm : K.Normal) (hK_card : Nat.card K = 4)
    (hK_exp : ∀ k ∈ K, k ^ 2 = 1) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  let Ssub := S.D.map (QuotientGroup.mk' S.E)
  obtain ⟨hS_cyc, _, hb0, _, _, hz1, _, ⟨U, hU_S, hU_cent, hU_card, hbU, hN_Y, hN_pow, hfree_inv⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨_, hdim_ge3, _⟩ := S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  -- Pick unique involution u of U (hence unique involution of cyclic Ssub).
  have hU_nt : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu_ne⟩ := exists_ne (1 : U)
  have hu_ord : orderOf u.1 = 2 := by
    have hdvd : orderOf u ∣ 2 := by have h1 := orderOf_dvd_natCard u; rwa [hU_card] at h1
    rw [← Subgroup.orderOf_coe] at hdvd
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h1)) hu_ne
    · exact h2
  have hU_eq_zp : U = Subgroup.zpowers u.1 :=
    (subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.2) (by
      rw [hU_card, Nat.card_zpowers, hu_ord])).symm
  -- Find x ∈ G with orderOf x = 2, x ∉ Ssub, and (U ⊔ ⟨x⟩).Normal!
  have hex_x : ∃ x : P ⧸ S.E, orderOf x = 2 ∧ x ∉ Ssub ∧ (U ⊔ Subgroup.zpowers x).Normal := by
    have hnotS_of_notU : ∀ x : P ⧸ S.E, orderOf x = 2 → x ∉ U → x ∉ Ssub := by
      intro x hx_ord hxU hxS
      have h1 : (⟨x, hxS⟩ : Ssub) = ⟨u.1, hU_S u.2⟩ :=
        eq_of_orderOf_eq_two_of_isCyclic (hG_p.to_subgroup Ssub) hS_cyc
          (by rw [← Subgroup.orderOf_coe]; exact hx_ord) (by rw [← Subgroup.orderOf_coe]; exact hu_ord)
      have hx_eq : x = u.1 := congrArg Subtype.val h1
      exact hxU (hx_eq ▸ u.2)
    by_cases hUK : U ≤ K
    · have hU_lt_K : U < K := lt_of_le_of_ne hUK (fun heq => by rw [heq] at hU_card; omega)
      obtain ⟨x, hxK, hxU⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hU_lt_K)
      have hx_ord : orderOf x = 2 := by
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hK_exp x hxK)) with h1 | h2
        · exact absurd (orderOf_eq_one_iff.mp h1 ▸ U.one_mem) hxU
        · exact h2
      have hU2_eq_K : U ⊔ Subgroup.zpowers x = K := by
        have hle : U ⊔ Subgroup.zpowers x ≤ K := sup_le hUK (Subgroup.zpowers_le.mpr hxK)
        have hU_lt : U < U ⊔ Subgroup.zpowers x := lt_of_le_of_ne le_sup_left (fun heq =>
          hxU (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
        obtain ⟨m, hm⟩ := (hG_p.to_subgroup (U ⊔ Subgroup.zpowers x)).exists_card_eq
        have hlt1 : 2 < 2 ^ m := by
          have : Fintype (P ⧸ S.E) := Fintype.ofFinite _
          have hltU : Nat.card U < Nat.card (U ⊔ Subgroup.zpowers x : Subgroup (P ⧸ S.E)) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hU_lt)
          omega
        have hm2 : 2 ≤ m := by
          by_contra h; have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
        have hge4 : 4 ≤ Nat.card (U ⊔ Subgroup.zpowers x : Subgroup (P ⧸ S.E)) := by
          rw [hm]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm2)
        exact subgroup_eq_of_le_of_card_ge hle (by omega)
      exact ⟨x, hx_ord, hnotS_of_notU x hx_ord hxU, hU2_eq_K ▸ hK_norm⟩
    · have : K.Normal := hK_norm
      have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hxK, hxZ, hx_ord⟩ := exists_central_order_p_of_normal hG_p K
      have hxU : x ∉ U := fun h => hUK (by
        have hxu : x = u.1 := by
          have : (⟨x, h⟩ : U) = u := eq_of_orderOf_eq_two_of_isCyclic (hG_p.to_subgroup U)
            ⟨⟨u, fun y => by
              have hy : y.1 ∈ Subgroup.zpowers u.1 := hU_eq_zp ▸ y.2
              rcases hy with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩⟩
            (by rw [← Subgroup.orderOf_coe]; exact hx_ord) (by rw [← Subgroup.orderOf_coe]; exact hu_ord)
          exact congrArg Subtype.val this
        rw [hU_eq_zp, Subgroup.zpowers_le, ← hxu]; exact hxK)
      have hnorm : (U ⊔ Subgroup.zpowers x).Normal :=
        Subgroup.normal_of_le_center (sup_le hU_cent (Subgroup.zpowers_le.mpr hxZ))
      exact ⟨x, hx_ord, hnotS_of_notU x hx_ord hxU, hnorm⟩
  obtain ⟨x, hx_ord, hx_notS, hU2_norm⟩ := hex_x
  -- σx := act x - id commutes with G (since g⁻¹ * x * g ∈ {x, u * x} and u acts trivially)!
  let σx : EMod S →ₗ[ZMod 2] EMod S := S.conjRep.act x - LinearMap.id
  have hσx_comm : ∀ g : P ⧸ S.E, ∀ m : EMod S, σx (S.conjRep.act g m) = S.conjRep.act g (σx m) := by
    intro g m
    have hconj_mem : g⁻¹ * x * g ∈ U ⊔ Subgroup.zpowers x := by
      have := hU2_norm.conj_mem x (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) g⁻¹
      simpa [mul_assoc] using this
    have : U.Normal := Subgroup.normal_of_le_center hU_cent
    rcases (mem_sup_normal U (Subgroup.zpowers x)).mp hconj_mem with ⟨u1, hu1U, _, ⟨k, rfl⟩, hgx⟩
    have hgx' : u1 * x ^ k = g⁻¹ * x * g := hgx.symm
    have hx_act : ∀ m' : EMod S, S.conjRep.act (g⁻¹ * x * g) m' = S.conjRep.act x m' := by
      intro m'
      have hu1_triv : ∀ y : EMod S, S.conjRep.act u1 y = y := fun y => by
        rcases hU_S hu1U with ⟨d, hdD, rfl⟩
        change S.conjRep.act (d : P ⧸ S.E) y = y
        rw [S.conjRep_act_mk]; conv_rhs => rw [← S.toE_ofE y]
        apply congrArg S.toE; ext
        change d⁻¹ * (S.ofE y).1 * d = (S.ofE y).1
        rw [mul_assoc, hdD _ (S.ofE y).2]; group
      have hxk_cases : x ^ k = 1 ∨ x ^ k = x := by
        have hx2z : x ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact pow_eq_one_of_orderOf_eq hx_ord
        have hdiv := Int.mul_ediv_add_emod k 2
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left; rw [← hdiv, h0, add_zero, zpow_mul, hx2z, one_zpow]
        · right; rw [← hdiv, h1, zpow_add, zpow_mul, hx2z, one_zpow, one_mul, zpow_one]
      rcases hxk_cases with h1 | hx1
      · exfalso
        have hgxU : g⁻¹ * x * g ∈ U := by rw [← hgx', h1, mul_one]; exact hu1U
        have hxU : x ∈ U := by
          have := ‹U.Normal›.conj_mem _ hgxU g
          simpa [mul_assoc] using this
        exact hx_notS (hU_S hxU)
      · rw [← hgx', hx1, S.conjRep.act_mul_apply, hu1_triv]
    change S.conjRep.act x (S.conjRep.act g m) - S.conjRep.act g m =
      S.conjRep.act g (S.conjRep.act x m - m)
    rw [map_sub, ← S.conjRep.act_mul_apply, ← S.conjRep.act_mul_apply]
    have hmul : g * x = x * g * (g⁻¹ * x⁻¹ * g * x) := by group
    have h2 : S.conjRep.act (g * x) m = S.conjRep.act (x * g) m := by
      have : g * (g⁻¹ * x * g) = x * g := by group
      calc S.conjRep.act (g * x) m = S.conjRep.act x (S.conjRep.act g m) := S.conjRep.act_mul_apply g x m
        _ = S.conjRep.act (g⁻¹ * x * g) (S.conjRep.act g m) := (hx_act (S.conjRep.act g m)).symm
        _ = S.conjRep.act (g * (g⁻¹ * x * g)) m := (S.conjRep.act_mul_apply _ _ _).symm
        _ = S.conjRep.act (x * g) m := by rw [this]
    -- Wait: let's match act g (act x m) = act (x * g) m and act x (act g m) = act (g * x) m!
    rw [h2]
  -- E₀ = {e | σx e ∈ V} is G-invariant and dim E₀ = n/2 + 1 < n!
  let E₀ : Submodule (ZMod 2) (EMod S) := S.conjRep.fixed.comap σx
  have hE₀_inv : S.conjRep.IsInv E₀ := fun g m hm => by
    change σx (S.conjRep.act g m) ∈ S.conjRep.fixed
    rw [hσx_comm]
    have hfix : S.conjRep.act g (σx m) = σx m := hm g
    rw [hfix]; exact hm
  have hE₀_lt_top : E₀ < ⊤ := by
    have hh0 := hfree_inv x hx_ord hx_notS
    let H := Subgroup.zpowers x
    obtain ⟨eFree⟩ := (hVal_eq_zero_iff_free (hG_p.to_subgroup H) (S.conjRep.restrict H)).mp hh0
    let F := (S.conjRep.restrict H).fixed
    have : Fintype H := Fintype.ofFinite _
    have hH_card2 : Fintype.card H = 2 := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx_ord]
    have hn_eq : Module.finrank (ZMod 2) (EMod S) = 2 * Module.finrank (ZMod 2) F := by
      rw [eFree.equiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hH_card2, smul_eq_mul]
    have hker_eq : LinearMap.ker σx = F := by
      ext m; constructor
      · intro hm ⟨u, hu⟩
        have hxm : S.conjRep.act x m = m := sub_eq_zero.mp hm
        rcases hu with ⟨k, rfl⟩
        change S.conjRep.act (x ^ k) m = m
        have hx2z : x ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact pow_eq_one_of_orderOf_eq hx_ord
        have hdiv := Int.mul_ediv_add_emod k 2
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · rw [← hdiv, h0, add_zero, zpow_mul, hx2z, one_zpow, S.conjRep.act_one_apply]
        · rw [← hdiv, h1, zpow_add, zpow_mul, hx2z, one_zpow, one_mul, zpow_one, hxm]
      · intro hm; exact sub_eq_zero.mpr (hm ⟨x, Subgroup.mem_zpowers x⟩)
    -- Map E₀ →ₗ[ZMod 2] V via σx has kernel ker σx = F, so dim E₀ ≤ dim F + dim V = dim F + 1 < 2 * dim F = n!
    let σE₀ : E₀ →ₗ[ZMod 2] S.conjRep.fixed :=
      { toFun := fun m => ⟨σx m.1, m.2⟩
        map_add' := fun a b => Subtype.ext (map_add σx a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul σx c a.1) }
    have hkerE₀ : Module.finrank (ZMod 2) (LinearMap.ker σE₀) ≤ Module.finrank (ZMod 2) F := by
      let emb : LinearMap.ker σE₀ →ₗ[ZMod 2] F :=
        { toFun := fun m => ⟨m.1.1, hker_eq ▸ (congrArg Subtype.val m.2)⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := emb)
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : F => x.1) h)))
    have hrn := LinearMap.finrank_range_add_finrank_ker σE₀
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range σE₀) ≤ 1 := by
      rw [← hz1]; exact Submodule.finrank_le _
    have hE₀_lt : Module.finrank (ZMod 2) E₀ < Module.finrank (ZMod 2) (EMod S) := by omega
    exact lt_top_iff_ne_top.mpr fun htop => by rw [htop, finrank_top] at hE₀_lt; omega
  -- Pick nonzero G-invariant linear map s : EMod S → V vanishing on E₀!
  have : Finite (EMod S ⧸ E₀) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective E₀)
  have : Nontrivial (EMod S ⧸ E₀) := Submodule.Quotient.nontrivial_iff.mpr hE₀_lt_top.ne
  obtain ⟨φ, hφ_ne, hφ_inv⟩ := RightRep.exists_ne_zero_inv_dual hG_p (S.conjRep.quot E₀ hE₀_inv)
  set v0 := S.toE ⟨v.1, v.2.2⟩
  have hv0_ne : v0 ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h0))
  have hv0_fix : v0 ∈ S.conjRep.fixed := (S.mem_fixed_conjRep_iff _).mpr v.2.1
  let s : EMod S →ₗ[ZMod 2] EMod S :=
    { toFun := fun m => φ (Submodule.Quotient.mk m) • v0
      map_add' := fun a b => by rw [Submodule.Quotient.mk_add, map_add, add_smul]
      map_smul' := fun c a => by simp [smul_smul] }
  have hsV : ∀ m, s m ∈ S.conjRep.fixed := fun m => S.conjRep.fixed.smul_mem _ hv0_fix
  have hsequiv : ∀ g : P ⧸ S.E, ∀ m : EMod S, s (S.conjRep.act g m) = s m := fun g m => by
    change φ (Submodule.Quotient.mk (S.conjRep.act g m)) • v0 = φ (Submodule.Quotient.mk m) • v0
    have h1 : Submodule.Quotient.mk (p := E₀) (S.conjRep.act g m) =
        (S.conjRep.quot E₀ hE₀_inv).act g (Submodule.Quotient.mk m) := rfl
    rw [h1, hφ_inv]
  have hs_kerE₀ : ∀ m ∈ E₀, s m = 0 := fun m hm => by
    change φ (Submodule.Quotient.mk m) • v0 = 0
    rw [(Submodule.Quotient.mk_eq_zero E₀).mpr hm, map_zero, zero_smul]
  have hs_kerV : ∀ m ∈ S.conjRep.fixed, s m = 0 := fun m hm =>
    hs_kerE₀ m (by change σx m ∈ S.conjRep.fixed; simp [σx, hm x])
  have hs_ne : s ≠ 0 := fun h0 => by
    apply hφ_ne; ext m
    have h1 := congrArg (fun f : EMod S →ₗ[ZMod 2] EMod S => f m) h0
    change φ (Submodule.Quotient.mk m) • v0 = 0 at h1
    rcases smul_eq_zero.mp h1 with h | hv
    · exact h
    · exact absurd hv hv0_ne
  -- Lift s to α via lift_transvection, then adjust via transfer_lemmas (iv)!
  obtain ⟨δ, _, hδE, α, hα⟩ := S.lift_transvection hP hsat hb_le s hsV hsequiv hs_kerV
  have hα_fixW : ∀ w ∈ S.conjRep.commSub, α (S.ofE w).1 = (S.ofE w).1 := fun w hw => by
    rw [hα, hδE, S.toE_ofE]
    have hsw : s w = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨m, g, rfl⟩; rw [map_sub, hsequiv, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    rw [hsw, S.ofE_zero]; simp
  obtain ⟨_, _, _, _, htr4⟩ := S.transfer_lemmas hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU
  obtain ⟨e, hα'_eq, hα'_E, hδ'_E₀⟩ := htr4 α δ hα hα_fixW x hx_ord hx_notS hU2_norm
  let α' : MulAut P := MulAut.conj e.1⁻¹ * α
  let δ' : P → EMod S := fun g => δ g - (S.conjRep.act (g : P ⧸ S.E) (S.toE e) - S.toE e)
  have hα'E : ∀ u : S.E, α' u.1 = u.1 * (S.ofE (s (S.toE u))).1 := fun u => by
    rw [hα'_E u.1 u.2, hα, hδE]
  have hα'_sq : α' ^ 2 = 1 := by
    rw [sq]; ext g
    change α' (α' g) = g
    rw [hα'_eq g, map_mul, hα'_eq g, hα'E (S.ofE (δ' g)), S.toE_ofE,
      hs_kerE₀ (δ' g) (hδ'_E₀ g), S.ofE_zero, Subgroup.coe_one, mul_one,
      mul_assoc, ← sq, S.hexp _ (S.ofE (δ' g)).2, mul_one]
  exact ⟨α', S.lemma_outer hP hsat hD_gt hb_le α' hα'_sq s hs_ne hsV hα'E⟩

/-! ### Lemma 7.5 (`support`) -/

/-- Lemma 7.5 (Dihedral case): If `G = P / E` is dihedral of order `2 * m ≥ 16`,
    then `P` has a noninner involution. -/
lemma MaxElemAbelian.lemma_support_dihedral {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (m : ℕ) (r t : P ⧸ S.E)
    (hm : ∃ j : ℕ, 3 ≤ j ∧ m = 2 ^ j)
    (hr_ord : orderOf r = m)
    (ht_notR : t ∉ Subgroup.zpowers r)
    (hG_cov : ∀ g : P ⧸ S.E, g ∈ Subgroup.zpowers r ∨ t⁻¹ * g ∈ Subgroup.zpowers r)
    (ht_act : t⁻¹ * r * t = r ^ (m - 1))
    (ht_sq : t ^ 2 = 1) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, hj3, rfl⟩ := hm
  let m := 2 ^ j
  have hm_ge8 : 8 ≤ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
  have hm_even : 2 * (m / 2) = m := by
    have : m = 2 * 2 ^ (j - 1) := by dsimp only [m]; conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    omega
  obtain ⟨hS_cyc, _, _, _, _, hz1, _, ⟨U, hU_S, hU_cent, hU_card, _, hN_Y, hN_pow, _⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨hb2_v, hdim_ge3, hlift_inv⟩ :=
    S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  -- Center of D_{2m} is {1, r^(m/2)}, so U = ⟨r^(m/2)⟩!
  have hrm : r ^ m = 1 := pow_eq_one_of_orderOf_eq hr_ord
  have ht_inv_r : t⁻¹ * r * t = r⁻¹ := by
    rw [ht_act]
    have hrm1 : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc r ^ (m - 1) = r ^ m * r⁻¹ := by rw [hrm1]; group
      _ = r⁻¹ := by rw [hrm, one_mul]
  have hcenter_eq : ∀ z : P ⧸ S.E, z ∈ Subgroup.center (P ⧸ S.E) → z = 1 ∨ z = r ^ (m / 2) := by
    intro z hz
    rcases hG_cov z with hzR | htzR
    · rcases hzR with ⟨k, hk⟩
      have hzk : r ^ k = z := hk
      have hfix : t⁻¹ * r ^ k * t = r ^ k := by rw [hzk, mul_assoc, ← Subgroup.mem_center_iff.mp hz t]; group
      rw [← conj_zpow_eq, ht_inv_r, inv_zpow, ← zpow_neg] at hfix
      have hpow : r ^ (2 * k) = 1 := by
        calc r ^ (2 * k) = r ^ k * r ^ k := by rw [two_mul, zpow_add]
          _ = r ^ (-k) * r ^ k := congrArg (· * r ^ k) hfix.symm
          _ = 1 := by rw [zpow_neg, inv_mul_cancel]
      have hdvd := orderOf_dvd_of_zpow_eq_one' hpow
      rw [hr_ord, show (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) by omega] at hdvd
      have hdiv : ((m / 2 : ℕ) : ℤ) ∣ k := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
      obtain ⟨s, rfl⟩ := hdiv
      have hdiv2 := Int.mul_ediv_add_emod s 2
      have hrmz : r ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact hrm
      have h2m : ((m / 2 : ℕ) : ℤ) * 2 = (m : ℤ) := by omega
      have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left; rw [← hzk, ← hdiv2, h0, add_zero, ← mul_assoc, h2m, zpow_mul, hrmz, one_zpow]
      · right; rw [← hzk, ← hdiv2, h1, mul_add, mul_one, zpow_add, ← mul_assoc, h2m,
          zpow_mul, hrmz, one_zpow, one_mul, zpow_natCast]
    · exfalso
      rcases htzR with ⟨k, hk⟩
      have hk' : r ^ k = t⁻¹ * z := hk
      have hz_eq : z = t * r ^ k := by rw [hk']; group
      have h1 : z⁻¹ * r * z = r := by rw [mul_assoc, Subgroup.mem_center_iff.mp hz r]; group
      have h2 : z⁻¹ * r * z = r⁻¹ := by
        calc z⁻¹ * r * z = r ^ (-k) * (t⁻¹ * r * t) * r ^ k := by rw [hz_eq, zpow_neg]; group
          _ = r ^ (-k) * r⁻¹ * r ^ k := by rw [ht_inv_r]
          _ = r⁻¹ := by
              rw [← zpow_neg_one, ← zpow_add, ← zpow_add]; congr 1; ring
      rw [h1] at h2
      have hsq : r ^ 2 = 1 := by calc r ^ 2 = r * r := sq r
        _ = r * r⁻¹ := by rw [← h2]
        _ = 1 := mul_inv_cancel r
      have hdvd : m ∣ 2 := by have h0 := orderOf_dvd_of_pow_eq_one hsq; rw [hr_ord] at h0; exact h0
      have := Nat.le_of_dvd (by norm_num) hdvd; omega
  have hrm2_mem_U : r ^ (m / 2) ∈ U := by
    have hU_nt : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu_ne⟩ := exists_ne (1 : U)
    have hu_eq : u.1 = r ^ (m / 2) := (hcenter_eq u.1 (hU_cent u.2)).resolve_left (fun h => hu_ne (Subtype.ext h))
    exact hu_eq ▸ u.2
  -- t and t * r are non-central involutions, hence outside Ssub (since unique involution of Ssub is central)!
  have ht_ord : orderOf t = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one ht_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1 ▸ Subgroup.one_mem _) ht_notR
    · exact h2
  have htr_sq : (t * r) ^ 2 = 1 := by
    calc (t * r) ^ 2 = t ^ 2 * (t⁻¹ * r * t) * r := by rw [sq, sq]; group
      _ = 1 * r⁻¹ * r := by rw [ht_sq, ht_inv_r]
      _ = 1 := by group
  have htr_notR : t * r ∉ Subgroup.zpowers r := fun h => ht_notR (by
    have : t = (t * r) * r⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (Subgroup.mem_zpowers r)))
  have htr_ord : orderOf (t * r) = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one htr_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1 ▸ Subgroup.one_mem _) htr_notR
    · exact h2
  have hnotS : ∀ x : P ⧸ S.E, orderOf x = 2 → x ∉ Subgroup.zpowers r → x ∉ S.D.map (QuotientGroup.mk' S.E) := by
    intro x hx_ord hxR hxS
    have hU_nt : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu_ne⟩ := exists_ne (1 : U)
    have hu_ord : orderOf u.1 = 2 := by
      have hdvd : orderOf u ∣ 2 := by have h1 := orderOf_dvd_natCard u; rwa [hU_card] at h1
      rw [← Subgroup.orderOf_coe] at hdvd
      rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
      · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h1)) hu_ne
      · exact h2
    have h1 : (⟨x, hxS⟩ : S.D.map (QuotientGroup.mk' S.E)) = ⟨u.1, hU_S u.2⟩ :=
      eq_of_orderOf_eq_two_of_isCyclic ((hP.to_quotient S.E).to_subgroup _) hS_cyc
        (by rw [← Subgroup.orderOf_coe]; exact hx_ord) (by rw [← Subgroup.orderOf_coe]; exact hu_ord)
    have hx_eq : x = u.1 := congrArg Subtype.val h1
    have hx_cent : x ∈ Subgroup.center (P ⧸ S.E) := hx_eq ▸ hU_cent u.2
    rcases hcenter_eq x hx_cent with h1' | h2'
    · exact hxR (h1' ▸ Subgroup.one_mem _)
    · exact hxR (h2' ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _)
  obtain ⟨t₁, ht₁_mk, ht₁_sq⟩ := hlift_inv t ht_ord (hnotS t ht_ord ht_notR)
  obtain ⟨t₂, ht₂_mk, ht₂_sq⟩ := hlift_inv (t * r) htr_ord (hnotS (t * r) htr_ord htr_notR)
  let p₀ : P := t₁ * t₂
  have hp₀_mk : (p₀ : P ⧸ S.E) = r := by
    dsimp only [p₀]; rw [QuotientGroup.mk_mul, ht₁_mk, ht₂_mk, ← mul_assoc, ← sq, ht_sq, one_mul]
  have hp₀_2m : p₀ ^ (2 * m) = 1 := by
    have hmemN : p₀ ^ (m / 2) ∈ U.comap (QuotientGroup.mk' S.E) := by
      change ((p₀ ^ (m / 2) : P) : P ⧸ S.E) ∈ U
      rw [QuotientGroup.mk_pow, hp₀_mk]; exact hrm2_mem_U
    have hnotE : p₀ ^ (m / 2) ∉ S.E := fun hE => by
      have h1 : r ^ (m / 2) = 1 := by rw [← hp₀_mk, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hE
      have hdvd : m ∣ m / 2 := by have h0 := orderOf_dvd_of_pow_eq_one h1; rw [hr_ord] at h0; exact h0
      have hpos : 0 < m / 2 := by omega
      have := Nat.le_of_dvd hpos hdvd; omega
    have hpm : p₀ ^ m = v.1 := by
      have h1 := hb2_v (p₀ ^ (m / 2)) hmemN hnotE
      rwa [← pow_mul, mul_comm, hm_even] at h1
    rw [mul_comm, pow_mul, hpm, S.hexp v.1 v.2.2]
  have ht₁_inv : t₁⁻¹ = t₁ := mul_left_cancel (a := t₁) (by rw [mul_inv_cancel, ← sq, ht₁_sq])
  have ht₂_inv : t₂⁻¹ = t₂ := mul_left_cancel (a := t₂) (by rw [mul_inv_cancel, ← sq, ht₂_sq])
  have ht₁_p₀ : t₁⁻¹ * p₀ * t₁ = p₀⁻¹ := by
    dsimp only [p₀]
    calc t₁⁻¹ * (t₁ * t₂) * t₁ = t₂ * t₁ := by group
      _ = t₂⁻¹ * t₁⁻¹ := by rw [ht₁_inv, ht₂_inv]
      _ = (t₁ * t₂)⁻¹ := (mul_inv_rev t₁ t₂).symm
  -- Build H = ⟨p₀, t₁⟩ explicitly as {p₀^i * t₁^ε | i < 2m, ε < 2}!
  have hp₀_red : ∀ k : ℤ, ∃ i : Fin (2 * m), p₀ ^ k = p₀ ^ i.1 := fun k => by
    have hm2_pos : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by omega
    refine ⟨⟨(k % ((2 * m : ℕ) : ℤ)).toNat, by
      have := Int.emod_lt_of_pos k hm2_pos; have := Int.emod_nonneg k hm2_pos.ne'; omega⟩, ?_⟩
    have hdiv := Int.mul_ediv_add_emod k ((2 * m : ℕ) : ℤ)
    have hcast : ((k % ((2 * m : ℕ) : ℤ)).toNat : ℤ) = k % ((2 * m : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k hm2_pos.ne')
    have hpz : p₀ ^ ((2 * m : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hp₀_2m
    conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hpz, one_zpow, one_mul, ← hcast, zpow_natCast]
  have hmul_form : ∀ (i₁ i₂ : Fin (2 * m)) (b₁ b₂ : Fin 2),
      ∃ (i₃ : Fin (2 * m)) (b₃ : Fin 2), (p₀ ^ i₁.1 * t₁ ^ b₁.1) * (p₀ ^ i₂.1 * t₁ ^ b₂.1) = p₀ ^ i₃.1 * t₁ ^ b₃.1 := by
    intro i₁ i₂ b₁ b₂
    have ht1_conj : ∀ k : ℕ, t₁ ^ b₁.1 * p₀ ^ k = p₀ ^ (if b₁.1 = 0 then (k : ℤ) else -(k : ℤ)) * t₁ ^ b₁.1 := by
      intro k; fin_cases b₁
      · simp
      · simp only [pow_one, one_ne_zero, ↓reduceIte, zpow_neg, zpow_natCast]
        have h1 : t₁⁻¹ * p₀ ^ k * t₁ = (p₀ ^ k)⁻¹ := by rw [← conj_pow_eq, ht₁_p₀, inv_pow]
        calc t₁ * p₀ ^ k = (t₁ * p₀ ^ k * t₁⁻¹) * t₁ := by group
          _ = (t₁⁻¹ * p₀ ^ k * t₁) * t₁ := by rw [ht₁_inv]
          _ = (p₀ ^ k)⁻¹ * t₁ := by rw [h1]
    obtain ⟨i₃, hi₃⟩ := hp₀_red ((i₁.1 : ℤ) + (if b₁.1 = 0 then (i₂.1 : ℤ) else -(i₂.1 : ℤ)))
    have hb_cases : ∃ b₃ : Fin 2, t₁ ^ b₁.1 * t₁ ^ b₂.1 = t₁ ^ b₃.1 := by
      fin_cases b₁ <;> fin_cases b₂
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [← sq, ht₁_sq]⟩
    obtain ⟨b₃, hb₃⟩ := hb_cases
    refine ⟨i₃, b₃, ?_⟩
    calc (p₀ ^ i₁.1 * t₁ ^ b₁.1) * (p₀ ^ i₂.1 * t₁ ^ b₂.1)
        = p₀ ^ i₁.1 * (t₁ ^ b₁.1 * p₀ ^ i₂.1) * t₁ ^ b₂.1 := by group
      _ = p₀ ^ i₁.1 * (p₀ ^ (if b₁.1 = 0 then (i₂.1 : ℤ) else -(i₂.1 : ℤ)) * t₁ ^ b₁.1) * t₁ ^ b₂.1 := by rw [ht1_conj]
      _ = (p₀ ^ (i₁.1 : ℤ) * p₀ ^ (if b₁.1 = 0 then (i₂.1 : ℤ) else -(i₂.1 : ℤ))) * (t₁ ^ b₁.1 * t₁ ^ b₂.1) := by
          rw [zpow_natCast]; group
      _ = p₀ ^ i₃.1 * t₁ ^ b₃.1 := by rw [← zpow_add, hi₃, hb₃]
  let H : Subgroup P :=
    { carrier := {g : P | ∃ (i : Fin (2 * m)) (b : Fin 2), g = p₀ ^ i.1 * t₁ ^ b.1}
      one_mem' := ⟨⟨0, by omega⟩, 0, by simp⟩
      mul_mem' := by rintro _ _ ⟨i₁, b₁, rfl⟩ ⟨i₂, b₂, rfl⟩; exact hmul_form i₁ i₂ b₁ b₂
      inv_mem' := by
        rintro _ ⟨i, b, rfl⟩
        have h1 : (p₀ ^ i.1 * t₁ ^ b.1)⁻¹ = t₁ ^ b.1 * p₀ ^ (-(i.1 : ℤ)) := by
          rw [mul_inv_rev, zpow_neg, zpow_natCast]
          fin_cases b <;> simp [ht₁_inv]
        obtain ⟨i', hi'⟩ := hp₀_red (-(i.1 : ℤ))
        have h2 : (p₀ ^ i.1 * t₁ ^ b.1)⁻¹ = (p₀ ^ (0 : Fin (2 * m)).1 * t₁ ^ b.1) * (p₀ ^ i'.1 * t₁ ^ (0 : Fin 2).1) := by
          rw [h1, hi']; simp
        rw [h2]; exact hmul_form ⟨0, by omega⟩ i' b 0 }
  have hH_card_le : Nat.card H ≤ 4 * m := by
    let f : Fin (2 * m) × Fin 2 → H := fun q => ⟨p₀ ^ q.1.1 * t₁ ^ q.2.1, ⟨q.1, q.2, rfl⟩⟩
    have hf_surj : Function.Surjective f := by rintro ⟨_, ⟨i, b, rfl⟩⟩; exact ⟨(i, b), rfl⟩
    have : Fintype H := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_surjective f hf_surj
    simp only [Fintype.card_prod, Fintype.card_fin] at hle; omega
  have hG_card : Nat.card (P ⧸ S.E) = 2 * m := by
    let R := Subgroup.zpowers r
    have hR_card : Nat.card R = m := by rw [Nat.card_zpowers, hr_ord]
    have hR_idx : Nat.card ((P ⧸ S.E) ⧸ R) = 2 := by
      let f : Fin 2 → ((P ⧸ S.E) ⧸ R) := fun b => if b.1 = 0 then QuotientGroup.mk 1 else QuotientGroup.mk t
      have hbij : Function.Bijective f := by
        refine ⟨fun a b hab => ?_, fun q => ?_⟩
        · fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
          · exact absurd (by simpa using QuotientGroup.eq.mp hab) ht_notR
          · exact absurd (by simpa using QuotientGroup.eq.mp hab.symm) ht_notR
        · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          rcases hG_cov g with hgR | htgR
          · exact ⟨0, by simp [f]; exact QuotientGroup.eq.mpr (by simpa using hgR)⟩
          · exact ⟨1, by simp [f]; exact QuotientGroup.eq.mpr htgR⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij)]; simp
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    rw [hR_idx, hR_card] at hlag; exact hlag
  have hE_card_ge8 : 8 ≤ Nat.card S.E := by
    have : Fintype (EMod S) := Fintype.ofFinite _
    have heq : Nat.card S.E = Nat.card (EMod S) :=
      Nat.card_congr { toFun := S.toE, invFun := S.ofE, left_inv := S.ofE_toE, right_inv := S.toE_ofE }
    rw [heq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hdim_ge3)
  have hP_card_ge : 16 * m ≤ Nat.card P := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup S.E
    rw [hG_card] at hlag; nlinarith
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have : Nat.card H = Nat.card P := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    omega
  have hHE : H ⊔ S.E = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hp₀H : p₀ ∈ H := ⟨⟨1, by omega⟩, 0, by simp⟩
    have ht₁H : t₁ ∈ H := ⟨⟨0, by omega⟩, 1, by simp⟩
    rcases hG_cov (g : P ⧸ S.E) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hq : ((p₀ ^ k : P) : P ⧸ S.E) = (g : P ⧸ S.E) := by
        rw [QuotientGroup.mk_zpow, hp₀_mk]; exact hk
      have he : (p₀ ^ k)⁻¹ * g ∈ S.E := QuotientGroup.eq.mp hq
      have : g = p₀ ^ k * ((p₀ ^ k)⁻¹ * g) := by group
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (H.zpow_mem hp₀H k)) (Subgroup.mem_sup_right he)
    · have hq : ((t₁ * p₀ ^ k : P) : P ⧸ S.E) = (g : P ⧸ S.E) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ht₁_mk, hp₀_mk]
        have hk' : r ^ k = t⁻¹ * (g : P ⧸ S.E) := hk
        rw [hk']; group
      have he : (t₁ * p₀ ^ k)⁻¹ * g ∈ S.E := QuotientGroup.eq.mp hq
      have : g = (t₁ * p₀ ^ k) * ((t₁ * p₀ ^ k)⁻¹ * g) := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (H.mul_mem ht₁H (H.zpow_mem hp₀H k)))
        (Subgroup.mem_sup_right he)
  exact S.lemma_supplement hP hsat hD_gt hb_le H hH_lt hHE

/-- Lemma 7.5 (Cyclic index-2 with `dim E^R = 2` case): If `R ≤ G` is a cyclic index-2
    subgroup containing `U` with `dim E^R = 2`, then `P` has a noninner involution. -/
lemma MaxElemAbelian.lemma_support_dim2 {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (U : Subgroup (P ⧸ S.E))
    (hU_S : U ≤ S.D.map (QuotientGroup.mk' S.E))
    (hU_cent : U ≤ Subgroup.center (P ⧸ S.E))
    (hU_card : Nat.card U = 2)
    (hbU : bVal (S.conjRep.restrict U) = 0)
    (hN_Y : U.comap (QuotientGroup.mk' S.E) ≤ S.Y)
    (hN_pow : ∀ a ∈ U.comap (QuotientGroup.mk' S.E), a ^ 2 ∈ S.V)
    (R : Subgroup (P ⧸ S.E)) (hR_cyc : IsCyclic R) (hR_idx : Nat.card ((P ⧸ S.E) ⧸ R) = 2)
    (hU_le_R : U ≤ R)
    (hER_dim : Module.finrank (ZMod 2) (S.conjRep.restrict R).fixed = 2) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  obtain ⟨_, _, hb0, _, _, hz1, _, _⟩ := S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨hb2_v, hdim_ge3, _⟩ :=
    S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  -- R has index 2 in 2-group G, hence R is maximal and normal!
  have hR_lt : R < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have : Nat.card ((P ⧸ S.E) ⧸ R) = 1 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup R
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
      have hpos : 0 < Nat.card (P ⧸ S.E) := Nat.card_pos
      rw [htop]
      exact mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact h1.symm)
    omega
  have hR_max : ∀ K : Subgroup (P ⧸ S.E), R < K → K = ⊤ := by
    intro K hRK
    have hcardG := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    have hcardK := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    obtain ⟨a, ha⟩ := (hG_p.to_subgroup R).exists_card_eq
    obtain ⟨b, hb⟩ := (hG_p.to_subgroup K).exists_card_eq
    have hlt1 : Nat.card R < Nat.card K := by
      have : Fintype (P ⧸ S.E) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hRK)
    have hle2 : Nat.card K ≤ Nat.card (P ⧸ S.E) := by
      have : Fintype (P ⧸ S.E) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hR_idx, ha] at hcardG; rw [ha, hb] at hlt1; rw [hb, hcardG] at hle2
    have hgt : a < b := by
      by_contra hle; have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hle1 : b ≤ a + 1 := by
      by_contra hgt1
      have : 2 ^ (a + 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
      have : 0 < 2 ^ a := pow_pos (by norm_num) _
      omega
    have hbeq : b = a + 1 := by omega
    exact subgroup_eq_of_le_of_card_ge le_top (by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardG, hb, hbeq, pow_succ'])
  obtain ⟨hR_norm, φR, hφR_ker, hφR_surj⟩ := exists_hom_zmod_ker_eq_of_maximal hG_p hR_lt hR_max
  have : R.Normal := hR_norm
  obtain ⟨t, ht_phi⟩ := hφR_surj (Multiplicative.ofAdd (1 : ZMod 2))
  have ht_notR : t ∉ R := fun h => by
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := by rw [← ht_phi, (hφR_ker t).mpr h]
    exact one_ne_zero (congrArg Multiplicative.toAdd h1)
  have hG_cov : ∀ g : P ⧸ S.E, g ∈ R ∨ t⁻¹ * g ∈ R := fun g => by
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φR g)) with h0 | h1
    · left; exact (hφR_ker g).mp (congrArg Multiplicative.ofAdd h0)
    · right
      have hφg : φR g = Multiplicative.ofAdd (1 : ZMod 2) := congrArg Multiplicative.ofAdd h1
      rw [← hφR_ker, map_mul, map_inv, ht_phi, hφg, inv_mul_cancel]
  have ht2R : t ^ 2 ∈ R := by
    rw [← hφR_ker, map_pow, ht_phi, sq]
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    exact congrArg Multiplicative.ofAdd zmod2_one_add_one
  -- ER := E^R is G-invariant of dim 2, isomorphic to Map(G/R, ZMod 2) with (1, 1) ↦ v0!
  let ER : Submodule (ZMod 2) (EMod S) := (S.conjRep.restrict R).fixed
  have hER_inv : S.conjRep.IsInv ER := fun g m hm r => by
    change S.conjRep.act r.1 (S.conjRep.act g m) = S.conjRep.act g m
    have hconj : g * r.1 * g⁻¹ ∈ R := hR_norm.conj_mem r.1 r.2 g
    have h1 := hm ⟨g * r.1 * g⁻¹, hconj⟩
    change S.conjRep.act (g * r.1 * g⁻¹) m = m at h1
    calc S.conjRep.act r.1 (S.conjRep.act g m) = S.conjRep.act (g * r.1) m := (S.conjRep.act_mul_apply g r.1 m).symm
      _ = S.conjRep.act ((g * r.1 * g⁻¹) * g) m := by congr 1; group
      _ = S.conjRep.act g (S.conjRep.act (g * r.1 * g⁻¹) m) := S.conjRep.act_mul_apply _ _ _
      _ = S.conjRep.act g m := by rw [h1]
  have hER_act : ∀ r ∈ R, ∀ m ∈ ER, S.conjRep.act r m = m := fun r hr m hm => hm ⟨r, hr⟩
  have hV_lt_ER : S.conjRep.fixed < ER :=
    lt_of_le_of_ne (fun m hm r => hm r.1) (fun heq => by
      change Module.finrank (ZMod 2) ER = 2 at hER_dim; rw [← heq, hz1] at hER_dim; omega)
  obtain ⟨e₀, he₀ER, he₀V⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hV_lt_ER)
  let e₁ : EMod S := S.conjRep.act t e₀
  have he₁ER : e₁ ∈ ER := hER_inv t e₀ he₀ER
  have he₁_ne : e₁ ≠ e₀ := fun heq => he₀V (fun g => by
    rcases hG_cov g with hgR | htgR
    · exact he₀ER ⟨g, hgR⟩
    · have : g = t * (t⁻¹ * g) := by group
      rw [this, S.conjRep.act_mul_apply]; change S.conjRep.act (t⁻¹ * g) e₁ = e₀
      rw [heq]; exact he₀ER ⟨t⁻¹ * g, htgR⟩)
  have ht_e₁ : S.conjRep.act t e₁ = e₀ := by
    dsimp only [e₁]; rw [← S.conjRep.act_mul_apply, ← sq]; exact he₀ER ⟨t ^ 2, ht2R⟩
  set v0 := S.toE ⟨v.1, v.2.2⟩
  have hv0_ne : v0 ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h0))
  have hv0_fix : v0 ∈ S.conjRep.fixed := (S.mem_fixed_conjRep_iff _).mpr v.2.1
  have hchar2 : ∀ x : EMod S, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp
  have he01_eq_v0 : e₀ + e₁ = v0 := by
    have hfix : e₀ + e₁ ∈ S.conjRep.fixed := fun g => by
      rcases hG_cov g with hgR | htgR
      · rw [map_add, hER_act g hgR e₀ he₀ER, hER_act g hgR e₁ he₁ER]
      · have : g = t * (t⁻¹ * g) := by group
        rw [this, S.conjRep.act_mul_apply, map_add]
        change S.conjRep.act (t⁻¹ * g) (e₁ + S.conjRep.act t e₁) = e₀ + e₁
        rw [ht_e₁, add_comm, map_add, hER_act _ htgR e₀ he₀ER, hER_act _ htgR e₁ he₁ER]
    have hne0 : e₀ + e₁ ≠ 0 := fun h0 => he₁_ne (by
      calc e₁ = (e₀ + e₁) + e₀ := by rw [add_comm e₀ e₁, add_assoc, hchar2, add_zero]
        _ = e₀ := by rw [h0, zero_add])
    have hV_span : S.conjRep.fixed = Submodule.span (ZMod 2) {v0} :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv0_fix)
        (by rw [hz1, finrank_span_singleton hv0_ne])).symm
    rw [hV_span, Submodule.mem_span_singleton] at hfix
    obtain ⟨c, hc⟩ := hfix
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc; exact absurd hc.symm hne0
    · rw [one_smul] at hc; exact hc.symm
  -- Build the cyclic double-cover 2-cocycle cR : R → R → ZMod 2!
  obtain ⟨a, ha_gen⟩ := hR_cyc
  let m := Nat.card R
  have ha_ord : orderOf a = m := orderOf_eq_card_of_forall_mem_zpowers ha_gen
  have hm_pos : 0 < m := Nat.card_pos
  have hex_idx : ∀ x : R, ∃ i : Fin m, a ^ i.1 = x := fun x => by
    obtain ⟨k, hk⟩ := ha_gen x
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
    refine ⟨⟨(k % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos k hmZ; have := Int.emod_nonneg k hmZ.ne'; omega⟩, ?_⟩
    have hdiv := Int.mul_ediv_add_emod k (m : ℤ)
    have hcast : ((k % (m : ℤ)).toNat : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hmZ.ne')
    have ham : a ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq ha_ord
    rw [← hk]; change a ^ (k % (m : ℤ)).toNat = a ^ k
    conv_rhs => rw [← hdiv, zpow_add, zpow_mul, ham, one_zpow, one_mul, ← hcast, zpow_natCast]
  let idx : R → Fin m := fun x => Classical.choose (hex_idx x)
  have hidx_spec : ∀ x : R, a ^ (idx x).1 = x := fun x => Classical.choose_spec (hex_idx x)
  have hidx_inj : ∀ i j : Fin m, a ^ i.1 = a ^ j.1 → i = j := fun i j hij => by
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this j i hij.symm (by omega)).symm
    have hsub : a ^ (j.1 - i.1) = 1 := mul_left_cancel (a := a ^ i.1) (by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hij.symm)
    have hdvd : m ∣ j.1 - i.1 := by have h0 := orderOf_dvd_of_pow_eq_one hsub; rwa [ha_ord] at h0
    have h0 : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  have hidx_one : (idx 1).1 = 0 := by
    have : idx 1 = ⟨0, hm_pos⟩ := hidx_inj (idx 1) ⟨0, hm_pos⟩ (by rw [hidx_spec, pow_zero])
    exact congrArg Fin.val this
  have hidx_mul : ∀ x y : R, (idx (x * y)).1 = ((idx x).1 + (idx y).1) % m := fun x y => by
    have h1 : a ^ ((idx x).1 + (idx y).1) = a ^ (((idx x).1 + (idx y).1) % m) := by
      conv_lhs => rw [← Nat.div_add_mod ((idx x).1 + (idx y).1) m, pow_add, pow_mul,
        pow_eq_one_of_orderOf_eq ha_ord, one_pow, one_mul]
    have h2 : a ^ (idx (x * y)).1 = a ^ (((idx x).1 + (idx y).1) % m) := by
      rw [hidx_spec, ← h1, pow_add, hidx_spec, hidx_spec]
    exact congrArg Fin.val (hidx_inj (idx (x * y)) ⟨((idx x).1 + (idx y).1) % m, Nat.mod_lt _ hm_pos⟩ h2)
  let cR : R → R → ZMod 2 := fun x y => (((idx x).1 + (idx y).1) / m : ℕ)
  have hcR : IsTwoCocycle (RightRep.trivial 2 R (ZMod 2)) cR := by
    refine ⟨fun x => by simp [cR, hidx_one, Nat.div_eq_of_lt (idx x).2],
            fun x => by simp [cR, hidx_one, Nat.div_eq_of_lt (idx x).2],
            fun x y z => ?_⟩
    dsimp only [cR, RightRep.trivial, LinearMap.id_apply]
    rw [hidx_mul x y, hidx_mul y z, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    set A := (idx x).1; set B := (idx y).1; set C := (idx z).1
    have hAB := Nat.div_add_mod (A + B) m
    have hBC := Nat.div_add_mod (B + C) m
    have hL : (A + B) / m + ((A + B) % m + C) / m = (A + B + C) / m := by
      have h1 : A + B + C = ((A + B) % m + C) + m * ((A + B) / m) := by omega
      rw [h1, Nat.add_mul_div_left _ _ hm_pos, add_comm]
    have hR : (A + (B + C) % m) / m + (B + C) / m = (A + B + C) / m := by
      have h1 : A + B + C = (A + (B + C) % m) + m * ((B + C) / m) := by omega
      rw [h1, Nat.add_mul_div_left _ _ hm_pos]
    rw [hL, hR]
  -- Induce cR via cocycle_shapiro_induce to Map(G/R, ZMod 2), then map into ER ≤ EMod S!
  let cInd : (P ⧸ S.E) → (P ⧸ S.E) → ((P ⧸ S.E) ⧸ R → ZMod 2) := cocycle_shapiro_induce R cR
  have hcInd := cocycle_shapiro_induce_isTwoCocycle (p := 2) R cR hcR
  let evalMap : ((P ⧸ S.E) ⧸ R → ZMod 2) →ₗ[ZMod 2] EMod S :=
    { toFun := fun f => f (baseCoset R) • e₀ + f (QuotientGroup.mk t) • e₁
      map_add' := fun f₁ f₂ => by simp [add_smul]; abel
      map_smul' := fun c f => by simp [smul_add, smul_smul] }
  have heval_ER : ∀ f, evalMap f ∈ ER := fun f =>
    ER.add_mem (ER.smul_mem _ he₀ER) (ER.smul_mem _ he₁ER)
  have heval_equiv : ∀ (g : P ⧸ S.E) (f : (P ⧸ S.E) ⧸ R → ZMod 2),
      evalMap ((cosetRep (RightRep.trivial 2 (P ⧸ S.E) (ZMod 2)) R).act g f) =
        S.conjRep.act g (evalMap f) := by
    intro g f
    have hsmul_R : ∀ r ∈ R, r • baseCoset R = baseCoset R ∧ r • QuotientGroup.mk (s := R) t = QuotientGroup.mk (s := R) t := by
      intro r hr; refine ⟨smul_baseCoset_of_mem R hr, ?_⟩
      change QuotientGroup.mk (s := R) (r * t) = QuotientGroup.mk (s := R) t
      rw [QuotientGroup.eq]
      have : (r * t)⁻¹ * t = t⁻¹ * r⁻¹ * t := by group
      rw [this]; have := hR_norm.conj_mem r⁻¹ (R.inv_mem hr) t⁻¹; simpa [mul_assoc] using this
    have hsmul_t : t • baseCoset R = QuotientGroup.mk (s := R) t ∧
        t • QuotientGroup.mk (s := R) t = baseCoset R := by
      refine ⟨smul_baseCoset R t, ?_⟩
      change QuotientGroup.mk (s := R) (t * t) = QuotientGroup.mk (s := R) 1
      rw [QuotientGroup.eq, ← sq]; simpa using R.inv_mem ht2R
    rcases hG_cov g with hgR | htgR
    · dsimp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, cosetRep, RightRep.trivial, LinearMap.id_apply]
      rw [(hsmul_R g hgR).1, (hsmul_R g hgR).2, map_add, map_smul, map_smul,
        hER_act g hgR e₀ he₀ER, hER_act g hgR e₁ he₁ER]
    · have hg_eq : g = t * (t⁻¹ * g) := by group
      have h1 : g • baseCoset R = QuotientGroup.mk (s := R) t := by
        conv_lhs => rw [hg_eq, mul_smul, (hsmul_R _ htgR).1, hsmul_t.1]
      have h2 : g • QuotientGroup.mk (s := R) t = baseCoset R := by
        conv_lhs => rw [hg_eq, mul_smul, (hsmul_R _ htgR).2, hsmul_t.2]
      dsimp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, cosetRep, RightRep.trivial, LinearMap.id_apply]
      rw [h1, h2]
      conv_rhs => rw [hg_eq, S.conjRep.act_mul_apply, map_add, map_smul, map_smul]
      change f (QuotientGroup.mk t) • e₀ + f (baseCoset R) • e₁ =
        S.conjRep.act (t⁻¹ * g) (f (baseCoset R) • e₁ + f (QuotientGroup.mk t) • S.conjRep.act t e₁)
      rw [ht_e₁, map_add, map_smul, map_smul, hER_act _ htgR e₁ he₁ER, hER_act _ htgR e₀ he₀ER, add_comm]
  let c : (P ⧸ S.E) → (P ⧸ S.E) → EMod S := fun g h => evalMap (cInd g h)
  have hc_coc : IsTwoCocycle S.conjRep c :=
    ⟨fun g => by dsimp only [c, cInd]; rw [hcInd.1]; exact map_zero _,
     fun g => by dsimp only [c, cInd]; rw [hcInd.2.1]; exact map_zero _,
     fun g h k => by
       dsimp only [c]
       rw [← heval_equiv, ← map_add, ← map_add, hcInd.2.2]⟩
  -- Check c(u, u) = v0 = extCocycle(u, u) for the unique involution u ∈ U!
  have hU_nt : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu_ne⟩ := exists_ne (1 : U)
  have hu_ord : orderOf u.1 = 2 := by
    have hdvd : orderOf u ∣ 2 := by have h1 := orderOf_dvd_natCard u; rwa [hU_card] at h1
    rw [← Subgroup.orderOf_coe] at hdvd
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h1)) hu_ne
    · exact h2
  have hu_uniq : ∀ w : U, w = 1 ∨ w = u := fun w => by
    by_contra hboth; push Not at hboth
    have h3 : 3 ≤ Nat.card U := by
      let f : Fin 3 → U := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => u | ⟨2, _⟩ => w
      have hinj : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact absurd hij.symm hu_ne
        · exact absurd hij.symm hboth.1
        · exact absurd hij hu_ne
        · exact absurd hij.symm hboth.2
        · exact absurd hij hboth.1
        · exact absurd hij hboth.2
      have : Fintype U := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj
    omega
  have hu_R : u.1 ∈ R := hU_le_R u.2
  have hcR_uu : cR ⟨u.1, hu_R⟩ ⟨u.1, hu_R⟩ = 1 := by
    have hidx_u : 2 * (idx ⟨u.1, hu_R⟩).1 = m := by
      have hsq : (⟨u.1, hu_R⟩ : R) * ⟨u.1, hu_R⟩ = 1 := Subtype.ext (by rw [← sq]; exact pow_eq_one_of_orderOf_eq hu_ord)
      have h0 : ((idx ⟨u.1, hu_R⟩).1 + (idx ⟨u.1, hu_R⟩).1) % m = 0 := by
        rw [← hidx_mul, hsq, hidx_one]
      have hpos : 0 < (idx ⟨u.1, hu_R⟩).1 := by
        by_contra hle; have h0' : (idx ⟨u.1, hu_R⟩).1 = 0 := by omega
        have h1 : (⟨u.1, hu_R⟩ : R) = 1 := by rw [← hidx_spec ⟨u.1, hu_R⟩, h0', pow_zero]
        have hu1 : u.1 = 1 := congrArg Subtype.val h1
        exact hu_ne (Subtype.ext hu1)
      have hlt : (idx ⟨u.1, hu_R⟩).1 < m := (idx ⟨u.1, hu_R⟩).2
      have hdvd : m ∣ (idx ⟨u.1, hu_R⟩).1 + (idx ⟨u.1, hu_R⟩).1 := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk; omega
    dsimp only [cR]
    have h1 : ((idx ⟨u.1, hu_R⟩).1 + (idx ⟨u.1, hu_R⟩).1) / m = 1 := by
      rw [show (idx ⟨u.1, hu_R⟩).1 + (idx ⟨u.1, hu_R⟩).1 = m by omega, Nat.div_self hm_pos]
    rw [h1]; norm_num
  have hc_uu : c u.1 u.1 = v0 := by
    have hcf : ∀ x : (P ⧸ S.E) ⧸ R, cosetFactor R u.1 x = ⟨u.1, hu_R⟩ := fun x => by
      have hux : u.1 • x = x := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        change QuotientGroup.mk (s := R) (u.1 * g) = QuotientGroup.mk (s := R) g
        rw [QuotientGroup.eq]
        have : (u.1 * g)⁻¹ * g = u.1⁻¹ := by rw [← Subgroup.mem_center_iff.mp (hU_cent u.2) g]; group
        rw [this]; exact R.inv_mem hu_R
      ext
      change (cosetRepElem R (u.1 • x))⁻¹ * u.1 * cosetRepElem R x = u.1
      rw [hux, mul_assoc, ← Subgroup.mem_center_iff.mp (hU_cent u.2) (cosetRepElem R x)]; group
    have hconst : cInd u.1 u.1 = fun _ => (1 : ZMod 2) := by
      ext x; change cR (cosetFactor R u.1 (u.1 • x)) (cosetFactor R u.1 x) = 1
      rw [hcf, hcf, hcR_uu]
    change evalMap (cInd u.1 u.1) = v0
    rw [hconst]; simp [evalMap, he01_eq_v0]
  have hext_uu : S.extCocycle u.1 u.1 = v0 := by
    have hu2 : u.1 * u.1 = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf_eq hu_ord
    have hsecN : S.extSec u.1 ∈ U.comap (QuotientGroup.mk' S.E) := by
      change (S.extSec u.1 : P ⧸ S.E) ∈ U; rw [S.extSec_mk]; exact u.2
    have hsecE : S.extSec u.1 ∉ S.E := fun h => hu_ne (Subtype.ext (by
      rw [← S.extSec_mk u.1]; exact (QuotientGroup.eq_one_iff _).mpr h))
    have hsq : S.extSec u.1 * S.extSec u.1 = v.1 := by rw [← sq]; exact hb2_v _ hsecN hsecE
    apply S.ofE_injective; ext
    have h1 : (S.extSec (u.1 * u.1))⁻¹ * (S.extSec u.1 * S.extSec u.1) = (S.ofE (S.extCocycle u.1 u.1)).1 := by
      simp [MaxElemAbelian.extCocycle, S.ofE_toE]
    rw [hu2, S.extSec_one, inv_one, one_mul, hsq] at h1
    rw [← h1, S.ofE_toE]
  -- Apply split_cocycle to extCocycle - c (which vanishes on U × U)!
  let d : (P ⧸ S.E) → (P ⧸ S.E) → EMod S := fun g h => S.extCocycle g h - c g h
  have hd_coc : IsTwoCocycle S.conjRep d :=
    ⟨fun g => by simp [d, S.extCocycle_isTwoCocycle.1, hc_coc.1],
     fun g => by simp [d, S.extCocycle_isTwoCocycle.2.1, hc_coc.2.1],
     fun g h k => by
       dsimp only [d]; rw [map_sub]
       have h1 := S.extCocycle_isTwoCocycle.2.2 g h k
       have h2 := hc_coc.2.2 g h k
       have h3 : (S.conjRep.act k (S.extCocycle g h) + S.extCocycle (g * h) k) -
           (S.conjRep.act k (c g h) + c (g * h) k) =
           (S.extCocycle g (h * k) + S.extCocycle h k) - (c g (h * k) + c h k) := by rw [h1, h2]
       calc S.conjRep.act k (S.extCocycle g h) - S.conjRep.act k (c g h) + (S.extCocycle (g * h) k - c (g * h) k)
           = (S.conjRep.act k (S.extCocycle g h) + S.extCocycle (g * h) k) -
               (S.conjRep.act k (c g h) + c (g * h) k) := by abel
         _ = (S.extCocycle g (h * k) + S.extCocycle h k) - (c g (h * k) + c h k) := h3
         _ = S.extCocycle g (h * k) - c g (h * k) + (S.extCocycle h k - c h k) := by abel⟩
  have hd_U : ∀ x y : U, d x.1 y.1 = 0 := fun x y => by
    rcases hu_uniq x with rfl | rfl <;> rcases hu_uniq y with rfl | rfl
    · simp [d, S.extCocycle_isTwoCocycle.1, hc_coc.1]
    · simp [d, S.extCocycle_isTwoCocycle.1, hc_coc.1]
    · simp [d, S.extCocycle_isTwoCocycle.2.1, hc_coc.2.1]
    · simp [d, hext_uu, hc_uu]
  obtain ⟨ψ, hψ⟩ := split_cocycle hG_p S.conjRep U (by rw [hbU, hb0, mul_zero]) d hd_coc hd_U
  have hψ1 : ψ 1 = 0 := by
    have h1 := hψ 1 1
    simp only [d, S.extCocycle_isTwoCocycle.1, hc_coc.1, sub_self, S.conjRep.act_one_apply,
      mul_one, add_sub_cancel_right] at h1
    exact h1.symm
  -- Build H = {extSec g * ofE(ψ g + e) | g ∈ G, e ∈ ER} < ⊤ with H ⊔ E = ⊤!
  have hmul_H : ∀ (g₁ g₂ : P ⧸ S.E) (e₁ e₂ : EMod S), e₁ ∈ ER → e₂ ∈ ER →
      ∃ e₃ ∈ ER, (S.extSec g₁ * (S.ofE (ψ g₁ + e₁)).1) * (S.extSec g₂ * (S.ofE (ψ g₂ + e₂)).1) =
        S.extSec (g₁ * g₂) * (S.ofE (ψ (g₁ * g₂) + e₃)).1 := by
    intro g₁ g₂ e₁ e₂ he₁ he₂
    refine ⟨c g₁ g₂ + S.conjRep.act g₂ e₁ + e₂,
      ER.add_mem (ER.add_mem (heval_ER _) (hER_inv g₂ e₁ he₁)) he₂, ?_⟩
    have hsec : S.extSec g₁ * S.extSec g₂ = S.extSec (g₁ * g₂) * (S.ofE (S.extCocycle g₁ g₂)).1 := by
      have h1 : (S.extSec (g₁ * g₂))⁻¹ * (S.extSec g₁ * S.extSec g₂) = (S.ofE (S.extCocycle g₁ g₂)).1 := by
        simp [MaxElemAbelian.extCocycle, S.ofE_toE]
      calc S.extSec g₁ * S.extSec g₂ = S.extSec (g₁ * g₂) * ((S.extSec (g₁ * g₂))⁻¹ * (S.extSec g₁ * S.extSec g₂)) := by group
        _ = S.extSec (g₁ * g₂) * (S.ofE (S.extCocycle g₁ g₂)).1 := by rw [h1]
    have hconj : (S.extSec g₂)⁻¹ * (S.ofE (ψ g₁ + e₁)).1 * S.extSec g₂ =
        (S.ofE (S.conjRep.act g₂ (ψ g₁ + e₁))).1 := by
      have h1 := S.conjRep_act_mk (S.extSec g₂) (ψ g₁ + e₁)
      rw [S.extSec_mk] at h1
      have := congrArg (fun a => (S.ofE a).1) h1
      simpa [S.ofE_toE] using this.symm
    have hneg : ∀ x : EMod S, -x = x := fun x => neg_eq_iff_add_eq_zero.mpr (hchar2 x)
    have hsum_eq : S.extCocycle g₁ g₂ + S.conjRep.act g₂ (ψ g₁ + e₁) + (ψ g₂ + e₂) =
        ψ (g₁ * g₂) + (c g₁ g₂ + S.conjRep.act g₂ e₁ + e₂) := by
      have h1 := hψ g₁ g₂
      dsimp only [d] at h1
      rw [sub_eq_add_neg, hneg, sub_eq_add_neg, hneg] at h1
      have h2 : S.extCocycle g₁ g₂ = c g₁ g₂ + (S.conjRep.act g₂ (ψ g₁) + ψ g₂ + ψ (g₁ * g₂)) := by
        calc S.extCocycle g₁ g₂ = (S.extCocycle g₁ g₂ + c g₁ g₂) + c g₁ g₂ := by rw [add_assoc, hchar2, add_zero]
          _ = (S.conjRep.act g₂ (ψ g₁) + ψ g₂ + ψ (g₁ * g₂)) + c g₁ g₂ := by rw [h1]
          _ = c g₁ g₂ + (S.conjRep.act g₂ (ψ g₁) + ψ g₂ + ψ (g₁ * g₂)) := add_comm _ _
      rw [h2, map_add]
      calc c g₁ g₂ + (S.conjRep.act g₂ (ψ g₁) + ψ g₂ + ψ (g₁ * g₂)) +
              (S.conjRep.act g₂ (ψ g₁) + S.conjRep.act g₂ e₁) + (ψ g₂ + e₂)
          = ((S.conjRep.act g₂ (ψ g₁) + S.conjRep.act g₂ (ψ g₁)) + (ψ g₂ + ψ g₂)) +
              (ψ (g₁ * g₂) + (c g₁ g₂ + S.conjRep.act g₂ e₁ + e₂)) := by abel
        _ = ψ (g₁ * g₂) + (c g₁ g₂ + S.conjRep.act g₂ e₁ + e₂) := by rw [hchar2, hchar2, add_zero, zero_add]
    calc (S.extSec g₁ * (S.ofE (ψ g₁ + e₁)).1) * (S.extSec g₂ * (S.ofE (ψ g₂ + e₂)).1)
        = (S.extSec g₁ * S.extSec g₂) * ((S.extSec g₂)⁻¹ * (S.ofE (ψ g₁ + e₁)).1 * S.extSec g₂) *
            (S.ofE (ψ g₂ + e₂)).1 := by group
      _ = S.extSec (g₁ * g₂) * ((S.ofE (S.extCocycle g₁ g₂)).1 *
            (S.ofE (S.conjRep.act g₂ (ψ g₁ + e₁))).1 * (S.ofE (ψ g₂ + e₂)).1) := by
          rw [hsec, hconj]; group
      _ = S.extSec (g₁ * g₂) * (S.ofE (S.extCocycle g₁ g₂ + S.conjRep.act g₂ (ψ g₁ + e₁) + (ψ g₂ + e₂))).1 := by
          rw [← Subgroup.coe_mul, ← S.ofE_add, ← Subgroup.coe_mul, ← S.ofE_add]
      _ = S.extSec (g₁ * g₂) * (S.ofE (ψ (g₁ * g₂) + (c g₁ g₂ + S.conjRep.act g₂ e₁ + e₂))).1 := by rw [hsum_eq]
  let Hsubmon : Submonoid P :=
    { carrier := {x : P | ∃ g : P ⧸ S.E, ∃ e ∈ ER, x = S.extSec g * (S.ofE (ψ g + e)).1}
      one_mem' := ⟨1, 0, ER.zero_mem, by simp [S.extSec_one, hψ1]⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, e₁, he₁, rfl⟩ ⟨g₂, e₂, he₂, rfl⟩
        obtain ⟨e₃, he₃, h3⟩ := hmul_H g₁ g₂ e₁ e₂ he₁ he₂
        exact ⟨g₁ * g₂, e₃, he₃, h3⟩ }
  let H : Subgroup P :=
    { toSubmonoid := Hsubmon
      inv_mem' := fun {x} hx => by
        have hpos : 0 < orderOf x := orderOf_pos x
        have hinv : x⁻¹ = x ^ (orderOf x - 1) := mul_left_cancel (a := x) (by
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one])
        rw [hinv]; exact Hsubmon.pow_mem hx _ }
  have hHE : H ⊔ S.E = ⊤ := by
    rw [eq_top_iff]; intro x _
    let g : P ⧸ S.E := (x : P ⧸ S.E)
    let h : P := S.extSec g * (S.ofE (ψ g + 0)).1
    have hhH : h ∈ H := ⟨g, 0, ER.zero_mem, rfl⟩
    have hq : (h : P ⧸ S.E) = (x : P ⧸ S.E) := by
      dsimp only [h]; rw [QuotientGroup.mk_mul, S.extSec_mk, (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one]
    have he : h⁻¹ * x ∈ S.E := QuotientGroup.eq.mp hq
    have : x = h * (h⁻¹ * x) := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hhH) (Subgroup.mem_sup_right he)
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have hER_lt : ER < ⊤ := lt_top_iff_ne_top.mpr fun h => by
      have : Module.finrank (ZMod 2) ER = Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (EMod S)) := by rw [h]
      change Module.finrank (ZMod 2) ER = 2 at hER_dim; rw [hER_dim, finrank_top] at this; omega
    obtain ⟨e_out, _, he_out⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hER_lt)
    rcases (htop ▸ Subgroup.mem_top (S.ofE e_out).1 : (S.ofE e_out).1 ∈ H) with ⟨g, e, heER, hEq⟩
    have hg1 : g = 1 := by
      have h1 : ((S.ofE e_out).1 : P ⧸ S.E) = ((S.extSec g * (S.ofE (ψ g + e)).1 : P) : P ⧸ S.E) := congrArg _ hEq
      rw [(QuotientGroup.eq_one_iff _).mpr (S.ofE e_out).2, QuotientGroup.mk_mul, S.extSec_mk,
        (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one] at h1
      exact h1.symm
    subst hg1
    rw [S.extSec_one, one_mul, hψ1, zero_add] at hEq
    exact he_out (S.ofE_injective (Subtype.ext hEq) ▸ heER)
  exact S.lemma_supplement hP hsat hD_gt hb_le H hH_lt hHE

/-- Lemma 7.5 (`Q_8` case): If `G = P / E` has order 8 and every index-2 subgroup is cyclic,
    then `P` has a noninner involution. -/
lemma MaxElemAbelian.lemma_support_Q8 {P : Type} [Group P] [Finite P]
    (S : MaxElemAbelian 2 P) (hP : IsPGroup 2 P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (hQ8_card : Nat.card (P ⧸ S.E) = 8)
    (hQ8_cyc : ∀ R : Subgroup (P ⧸ S.E), Nat.card ((P ⧸ S.E) ⧸ R) = 2 → IsCyclic R) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_p : IsPGroup 2 (P ⧸ S.E) := hP.to_quotient S.E
  obtain ⟨_, _, _, _, _, hz1, _, ⟨U, hU_S, hU_cent, hU_card, hbU, hN_Y, hN_pow, _⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  obtain ⟨v, hv_ne, hv_uniq⟩ := S.exists_unique_v_of_finrank_one hz1
  obtain ⟨_, hdim_ge3, _⟩ :=
    S.lemma_local hP hsat hD_gt hb_le U hU_S hU_cent hU_card hN_Y hN_pow v hv_ne hv_uniq
  set V := S.conjRep.fixed
  have hV_inv : S.conjRep.IsInv V := fun g m hm => by rw [hm g]; exact hm
  have hV_lt_top : V < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (EMod S)) := by rw [htop]
    rw [hz1, finrank_top] at this; omega
  have : Finite (EMod S ⧸ V) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V)
  have : Nontrivial (EMod S ⧸ V) := Submodule.Quotient.nontrivial_iff.mpr hV_lt_top.ne
  obtain ⟨q0, hq0_ne, hq0_fix⟩ := RightRep.exists_ne_zero_fixed hG_p (S.conjRep.quot V hV_inv)
  obtain ⟨e0, rfl⟩ := Submodule.Quotient.mk_surjective V q0
  have he0_notV : e0 ∉ V := fun h => hq0_ne ((Submodule.Quotient.mk_eq_zero V).mpr h)
  have he0_shift : ∀ g : P ⧸ S.E, S.conjRep.act g e0 - e0 ∈ V := fun g => by
    have h1 := hq0_fix g
    change Submodule.Quotient.mk (p := V) (S.conjRep.act g e0) = Submodule.Quotient.mk e0 at h1
    exact (Submodule.Quotient.eq V).mp h1
  set v0 := S.toE ⟨v.1, v.2.2⟩
  have hv0_ne : v0 ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val ((S.toE_eq_zero_iff _).mp h0))
  have hv0_fix : v0 ∈ V := (S.mem_fixed_conjRep_iff _).mpr v.2.1
  have hV_span : V = Submodule.span (ZMod 2) {v0} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv0_fix)
      (by rw [hz1, finrank_span_singleton hv0_ne])).symm
  have hchar2 : ∀ x : EMod S, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp
  -- Define hom φ : G →* Multiplicative (ZMod 2) recording whether g fixes e0 or shifts e0 by v0!
  have hact_cases : ∀ g : P ⧸ S.E, S.conjRep.act g e0 = e0 ∨ S.conjRep.act g e0 = e0 + v0 := fun g => by
    have h1 := he0_shift g; rw [hV_span, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left; rw [zero_smul] at hc; exact sub_eq_zero.mp hc.symm
    · right; rw [one_smul] at hc
      calc S.conjRep.act g e0 = (S.conjRep.act g e0 - e0) + e0 := by abel
        _ = v0 + e0 := by rw [← hc]
        _ = e0 + v0 := add_comm _ _
  have hne_add : e0 + v0 ≠ e0 := fun h => hv0_ne (add_left_cancel (a := e0) (by rw [add_zero]; exact h))
  let φ : (P ⧸ S.E) →* Multiplicative (ZMod 2) :=
    { toFun := fun g => if S.conjRep.act g e0 = e0 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp [S.conjRep.act_one_apply]
      map_mul' := fun g₁ g₂ => by
        rw [S.conjRep.act_mul_apply]
        rcases hact_cases g₁ with h1 | h1 <;> rcases hact_cases g₂ with h2 | h2
        · simp [h1, h2]
        · simp [h1, h2, hne_add]
        · rw [h1, map_add, h2, hv0_fix]; simp [h1, h2, hne_add]
        · rw [h1, map_add, h2, hv0_fix, add_assoc, hchar2, add_zero]
          simp only [h1, h2, hne_add, ↓reduceIte]
          change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd ((1 : ZMod 2) + 1)
          apply congrArg Multiplicative.ofAdd; exact zmod2_one_add_one.symm }
  have hφ_surj : Function.Surjective φ := by
    intro c
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd c) with h0 | h1
    · exact ⟨1, by rw [map_one]; exact (congrArg Multiplicative.ofAdd h0).symm⟩
    · have hex : ∃ g : P ⧸ S.E, S.conjRep.act g e0 ≠ e0 := by
        by_contra hall; push Not at hall; exact he0_notV hall
      obtain ⟨g, hg⟩ := hex
      refine ⟨g, ?_⟩
      change (if S.conjRep.act g e0 = e0 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = c
      simp only [hg, ↓reduceIte]
      exact (congrArg Multiplicative.ofAdd h1).symm
  let R : Subgroup (P ⧸ S.E) := φ.ker
  have hR_idx : Nat.card ((P ⧸ S.E) ⧸ R) = 2 := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [h1]; change Nat.card (Multiplicative (ZMod 2)) = 2
    rw [Nat.card_congr Multiplicative.toAdd]; simp
  have hR_cyc : IsCyclic R := hQ8_cyc R hR_idx
  have hU_le_R : U ≤ R := fun u hu => by
    rcases hU_S hu with ⟨d, hdD, rfl⟩
    change φ (d : P ⧸ S.E) = 1
    have hfix : S.conjRep.act (d : P ⧸ S.E) e0 = e0 := by
      rw [S.conjRep_act_mk]; have : d⁻¹ * (S.ofE e0).1 * d = (S.ofE e0).1 := by
        rw [mul_assoc, hdD _ (S.ofE e0).2]; group
      rw [show (⟨d⁻¹ * (S.ofE e0).1 * d, _⟩ : S.E) = S.ofE e0 from Subtype.ext this, S.toE_ofE]
    simp [φ, hfix]
  -- Compute dim E^R = 2: E₁ = V ⊔ span {e0} ≤ E^R gives ≥ 2; (t - 1) on E^R has ker V and im ≤ V gives ≤ 2!
  let ER := (S.conjRep.restrict R).fixed
  have hE1_le : V ⊔ Submodule.span (ZMod 2) {e0} ≤ ER := by
    refine sup_le (fun m hm r => hm r.1) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr fun r => ?_)
    have hr1 : φ r.1 = 1 := r.2
    by_contra hne
    have hne' : S.conjRep.act r.1 e0 ≠ e0 := hne
    have h1 : φ r.1 = Multiplicative.ofAdd (1 : ZMod 2) := by
      change (if S.conjRep.act r.1 e0 = e0 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _; simp [hne']
    rw [hr1] at h1; exact one_ne_zero (congrArg Multiplicative.toAdd h1.symm)
  have hER_ge2 : 2 ≤ Module.finrank (ZMod 2) ER := by
    have hinf : V ⊓ Submodule.span (ZMod 2) {e0} = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxV, hxe⟩
      rcases Submodule.mem_span_singleton.mp hxe with ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hxV; exact absurd hxV he0_notV
    have he0_ne : e0 ≠ 0 := fun h => he0_notV (h ▸ V.zero_mem)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span (ZMod 2) {e0})
    rw [hinf, finrank_bot, add_zero, hz1, finrank_span_singleton he0_ne] at hdim
    have hle := Submodule.finrank_mono hE1_le
    omega
  have hER_le2 : Module.finrank (ZMod 2) ER ≤ 2 := by
    obtain ⟨t, ht_phi⟩ := hφ_surj (Multiplicative.ofAdd (1 : ZMod 2))
    have ht2R : t ^ 2 ∈ R := by
      change φ (t ^ 2) = 1; rw [map_pow, ht_phi, sq]
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      exact congrArg Multiplicative.ofAdd zmod2_one_add_one
    have hG_cov : ∀ g : P ⧸ S.E, g ∈ R ∨ t⁻¹ * g ∈ R := fun g => by
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φ g)) with h0 | h1
      · left; exact congrArg Multiplicative.ofAdd h0
      · right; change φ (t⁻¹ * g) = 1
        have hφg : φ g = Multiplicative.ofAdd (1 : ZMod 2) := congrArg Multiplicative.ofAdd h1
        rw [map_mul, map_inv, ht_phi, hφg, inv_mul_cancel]
    have hER_inv : S.conjRep.IsInv ER := fun g m hm r => by
      have hconj : g * r.1 * g⁻¹ ∈ R := by
        change φ (g * r.1 * g⁻¹) = 1; rw [map_mul, map_mul, map_inv, r.2, mul_one, mul_inv_cancel]
      have h1 := hm ⟨g * r.1 * g⁻¹, hconj⟩
      change S.conjRep.act (g * r.1 * g⁻¹) m = m at h1
      calc S.conjRep.act r.1 (S.conjRep.act g m) = S.conjRep.act ((g * r.1 * g⁻¹) * g) m := by
            rw [← S.conjRep.act_mul_apply]; congr 1; group
        _ = S.conjRep.act g (S.conjRep.act (g * r.1 * g⁻¹) m) := S.conjRep.act_mul_apply _ _ _
        _ = S.conjRep.act g m := by rw [h1]
    let τ : ER →ₗ[ZMod 2] V :=
      { toFun := fun m => ⟨S.conjRep.act t m.1 - m.1, fun g => by
          have ht_fix : S.conjRep.act t (S.conjRep.act t m.1 - m.1) = S.conjRep.act t m.1 - m.1 := by
            have htm2 : S.conjRep.act (t ^ 2) m.1 = m.1 := m.2 ⟨t ^ 2, ht2R⟩
            rw [map_sub, ← S.conjRep.act_mul_apply, ← sq, htm2]
            have hneg : ∀ x : EMod S, -x = x := fun x => neg_eq_iff_add_eq_zero.mpr (hchar2 x)
            rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, add_comm]
          have hr_fix : ∀ r ∈ R, S.conjRep.act r (S.conjRep.act t m.1 - m.1) = S.conjRep.act t m.1 - m.1 :=
            fun r hr => (ER.sub_mem (hER_inv t m.1 m.2) m.2) ⟨r, hr⟩
          rcases hG_cov g with hgR | htgR
          · exact hr_fix g hgR
          · have : g = t * (t⁻¹ * g) := by group
            rw [this, S.conjRep.act_mul_apply, ht_fix, hr_fix _ htgR]⟩
        map_add' := fun a b => Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c a => Subtype.ext (by simp [map_smul, smul_sub]) }
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker τ) ≤ 1 := by
      let emb : LinearMap.ker τ →ₗ[ZMod 2] V :=
        { toFun := fun m => ⟨m.1.1, fun g => by
            have ht_m : S.conjRep.act t m.1.1 = m.1.1 := sub_eq_zero.mp (congrArg Subtype.val m.2)
            rcases hG_cov g with hgR | htgR
            · exact m.1.2 ⟨g, hgR⟩
            · have : g = t * (t⁻¹ * g) := by group
              rw [this, S.conjRep.act_mul_apply, ht_m]; exact m.1.2 ⟨t⁻¹ * g, htgR⟩⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      rw [← hz1]
      exact LinearMap.finrank_le_finrank_of_injective (f := emb)
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : V => x.1) h)))
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range τ) ≤ 1 := by
      rw [← hz1]; exact Submodule.finrank_le _
    have hrn := LinearMap.finrank_range_add_finrank_ker τ
    omega
  exact S.lemma_support_dim2 hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU hN_Y hN_pow
    R hR_cyc hR_idx hU_le_R (show Module.finrank (ZMod 2) ER = 2 by omega)

end Section7Part1

end BerkovichOuterOrder
