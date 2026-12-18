import Conjectures.MathEncyclopedia.BerkovichOuterOrder.GorensteinOdd

/-!
# Elementary `p = 2` Classification (Gorenstein Theorem 5.4.10(i))

Self-contained classification of finite noncyclic `2`-groups with no normal
four-subgroup (`Q_8`, dihedral, generalized quaternion, and semidihedral groups).
-/

namespace BerkovichOuterOrder

open scoped BigOperators

section Gorenstein5410

/-! ### Elementary `p = 2` Classification (Gorenstein Theorem 5.4.10(i)) -/

/-- Modular arithmetic helper for `(Z/2^j Z)ˣ` (`j ≥ 3`): any odd `u` either satisfies
    `u % 2^j ∈ {1, 2^j - 1, 2^(j-1) - 1}` or has a 2-power `u^(2^r) ≡ 1 + 2^(j-1) [MOD 2^j]`. -/
lemma two_pow_aut_avoid_mid {j : ℕ} (hj : 3 ≤ j) {u : ℕ} (hu : u % 2 = 1) :
    u % 2 ^ j = 1 ∨ u % 2 ^ j = 2 ^ j - 1 ∨ u % 2 ^ j = 2 ^ (j - 1) - 1 ∨
      ∃ r : ℕ, u ^ (2 ^ r) ≡ 1 + 2 ^ (j - 1) [MOD 2 ^ j] := by
  have hstep : ∀ d : ℕ, ∀ s v : ℕ, 2 ≤ s → s + d = j - 1 →
      (∃ t : ℕ, t % 2 = 1 ∧ v ≡ 1 + 2 ^ s * t [MOD 2 ^ j]) →
      ∃ r : ℕ, v ^ (2 ^ r) ≡ 1 + 2 ^ (j - 1) [MOD 2 ^ j] := by
    intro d
    induction d with
    | zero =>
      intro s v _ hsd ⟨t, ht, hv⟩
      have hsj : s = j - 1 := by omega
      subst hsj
      refine ⟨0, ?_⟩
      rw [pow_zero, pow_one]
      have ht2 : t = 2 * (t / 2) + 1 := by omega
      have hmod_rhs : 1 + 2 ^ (j - 1) * t ≡ 1 + 2 ^ (j - 1) [MOD 2 ^ j] := by
        have heq : 1 + 2 ^ (j - 1) * t = (1 + 2 ^ (j - 1)) + 2 ^ j * (t / 2) := by
          have h2j : 2 ^ j = 2 ^ (j - 1) * 2 := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          calc 1 + 2 ^ (j - 1) * t = 1 + 2 ^ (j - 1) * (2 * (t / 2) + 1) := by rw [← ht2]
            _ = (1 + 2 ^ (j - 1)) + (2 ^ (j - 1) * 2) * (t / 2) := by ring
            _ = (1 + 2 ^ (j - 1)) + 2 ^ j * (t / 2) := by rw [← h2j]
        rw [heq]
        exact (Nat.modEq_iff_dvd' (by omega)).mpr (by
          refine ⟨t / 2, ?_⟩; omega) |>.symm
      exact hv.trans hmod_rhs
    | succ d ih =>
      intro s v hs2 hsd ⟨t, ht, hv⟩
      have hv2 : v ^ 2 ≡ (1 + 2 ^ s * t) ^ 2 [MOD 2 ^ j] := hv.pow 2
      let t' : ℕ := t + 2 ^ (s - 1) * t ^ 2
      have ht'_odd : t' % 2 = 1 := by
        have h2s : 2 ∣ 2 ^ (s - 1) := dvd_pow_self 2 (by omega)
        obtain ⟨q, hq⟩ := h2s
        have : t' = t + 2 * (q * t ^ 2) := by dsimp only [t']; rw [hq]; ring
        omega
      have hsq_eq : (1 + 2 ^ s * t) ^ 2 = 1 + 2 ^ (s + 1) * t' := by
        have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        have h2s1 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
        dsimp only [t']
        calc (1 + 2 ^ s * t) ^ 2 = 1 + (2 * 2 ^ s) * t + 2 ^ s * 2 ^ s * t ^ 2 := by ring
          _ = 1 + 2 ^ (s + 1) * t + (2 * 2 ^ (s - 1)) * 2 ^ s * t ^ 2 := by rw [← h2s1, ← h2s]
          _ = 1 + 2 ^ (s + 1) * (t + 2 ^ (s - 1) * t ^ 2) := by rw [h2s1]; ring
      rw [hsq_eq] at hv2
      obtain ⟨r, hr⟩ := ih (s + 1) (v ^ 2) (by omega) (by omega) ⟨t', ht'_odd, hv2⟩
      refine ⟨r + 1, ?_⟩
      rwa [pow_succ', pow_mul]
  have h1mod4 : ∀ v : ℕ, v % 4 = 1 → v % 2 ^ j ≠ 1 →
      ∃ r : ℕ, v ^ (2 ^ r) ≡ 1 + 2 ^ (j - 1) [MOD 2 ^ j] := by
    intro v hv4 hne1
    have hv1 : 1 ≤ v := by omega
    have hnot : ¬ 2 ^ j ∣ v - 1 := by
      intro hd
      have hmod : v ≡ 1 [MOD 2 ^ j] := (Nat.modEq_iff_dvd' hv1).mpr hd |>.symm
      have hlt1 : 1 < 2 ^ j := by
        have : 8 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
        omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at hmod
      exact hne1 hmod
    let Sset : Finset ℕ := (Finset.range j).filter (fun s => 2 ^ s ∣ v - 1)
    have h2mem : 2 ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨v / 4, by omega⟩⟩
    obtain ⟨s, hsmem, hsmax⟩ := Finset.exists_max_image Sset id ⟨2, h2mem⟩
    have hslt : s < j := Finset.mem_range.mp (Finset.mem_filter.mp hsmem).1
    have hsdvd : 2 ^ s ∣ v - 1 := (Finset.mem_filter.mp hsmem).2
    have hs2 : 2 ≤ s := hsmax 2 h2mem
    have hsndvd : ¬ 2 ^ (s + 1) ∣ v - 1 := by
      intro hsucc
      by_cases htop : s + 1 = j
      · exact hnot (htop ▸ hsucc)
      · have hmem1 : s + 1 ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
        have hle1 : id (s + 1) ≤ id s := hsmax (s + 1) hmem1
        dsimp only [id] at hle1; omega
    obtain ⟨t, ht⟩ := hsdvd
    have ht_odd : t % 2 = 1 := by
      by_contra heven
      have h2t : 2 ∣ t := by omega
      obtain ⟨q, hq⟩ := h2t
      apply hsndvd
      exact ⟨q, by rw [ht, hq, pow_succ]; ring⟩
    exact hstep (j - 1 - s) s v hs2 (by omega) ⟨t, ht_odd, by
      have : v = 1 + 2 ^ s * t := by omega
      rw [this]⟩
  by_cases h4 : u % 4 = 1
  · by_cases h1 : u % 2 ^ j = 1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (h1mod4 u h4 h1)))
  · have hu3 : u % 4 = 3 := by omega
    have hu2_4 : u ^ 2 % 4 = 1 := by
      have : u = 4 * (u / 4) + 3 := by omega
      rw [this]; ring_nf; omega
    by_cases hsq1 : u ^ 2 % 2 ^ j = 1
    · -- 2^j ∣ (u % 2^j)^2 - 1 = (u' - 1) * (u' + 1) with u' % 4 = 3 ⇒ 2^(j-1) ∣ u' + 1!
      let u' := u % 2 ^ j
      have hu'_lt : u' < 2 ^ j := Nat.mod_lt _ (pow_pos (by norm_num) _)
      have h4_dvd : 4 ∣ 2 ^ j := by
        have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
        simpa using this
      have hu'_4 : u' % 4 = 3 := by
        have h1 : u' % 4 = (u % 2 ^ j) % 4 := rfl
        rw [h1, Nat.mod_mod_of_dvd u h4_dvd, hu3]
      have hu'_sq : u' ^ 2 % 2 ^ j = 1 := by
        have h1 : u' ≡ u [MOD 2 ^ j] := Nat.mod_modEq u (2 ^ j)
        have h2 : u' ^ 2 ≡ u ^ 2 [MOD 2 ^ j] := h1.pow 2
        rw [Nat.ModEq] at h2; rw [h2, hsq1]
      have hlt1 : 1 < 2 ^ j := by
        have : 8 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
        omega
      have hdvd_sq : 2 ^ j ∣ u' ^ 2 - 1 := by
        have hmod : u' ^ 2 ≡ 1 [MOD 2 ^ j] := by rw [Nat.ModEq, hu'_sq, Nat.mod_eq_of_lt hlt1]
        have hu'1 : 1 ≤ u' := by omega
        exact (Nat.modEq_iff_dvd' (by nlinarith)).mp hmod.symm
      have hfac : u' ^ 2 - 1 = (u' - 1) * (u' + 1) := by
        have : 1 ≤ u' := by omega
        zify [this, show 1 ≤ u' ^ 2 by nlinarith]; ring
      rw [hfac] at hdvd_sq
      have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      have hu'm1 : u' - 1 = 2 * (2 * (u' / 4) + 1) := by omega
      rw [h2j, hu'm1, mul_assoc] at hdvd_sq
      have hdvd1 : 2 ^ (j - 1) ∣ (2 * (u' / 4) + 1) * (u' + 1) :=
        (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hdvd_sq
      have hcop : Nat.Coprime (2 ^ (j - 1)) (2 * (u' / 4) + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have hdvd_p1 : 2 ^ (j - 1) ∣ u' + 1 := hcop.dvd_of_dvd_mul_left hdvd1
      obtain ⟨c, hc⟩ := hdvd_p1
      have hc_le : c ≤ 2 := by
        have : 2 ^ (j - 1) * c ≤ 2 ^ (j - 1) * 2 := by rw [← hc, mul_comm _ 2, ← h2j]; omega
        exact Nat.le_of_mul_le_mul_left this (pow_pos (by norm_num) _)
      have hc_pos : 1 ≤ c := by
        by_contra h0; have : c = 0 := by omega
        rw [this, mul_zero] at hc; omega
      have hc_cases : c = 1 ∨ c = 2 := by omega
      rcases hc_cases with rfl | rfl
      · right; right; left; change u' = 2 ^ (j - 1) - 1; omega
      · right; left; change u' = 2 ^ j - 1; omega
    · obtain ⟨r, hr⟩ := h1mod4 (u ^ 2) hu2_4 hsq1
      exact Or.inr (Or.inr (Or.inr ⟨r + 1, by rwa [pow_succ', pow_mul]⟩))

/-- Elementary Gorenstein Theorem 5.4.10(i) for `p = 2`:
    A finite noncyclic `2`-group `G` with no normal four-subgroup is either:
    (1) `Q_8` (order 8, every subgroup of index 2 is cyclic), OR
    (2) dihedral (`(m - 1, 0)`), generalized quaternion (`(m - 1, m / 2)`), or
        semidihedral (`(m / 2 - 1, 0)`) of order `2 * m ≥ 16` (`m = 2^j`, `j ≥ 3`). -/
lemma classify_twoGroup_no_normal_four {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hnc : ¬ IsCyclic G)
    (hno4 : ∀ H : Subgroup G, H.Normal → Nat.card H = 4 → (∀ h ∈ H, h ^ 2 = 1) → False) :
    (Nat.card G = 8 ∧ ∀ R : Subgroup G, Nat.card (G ⧸ R) = 2 → IsCyclic R) ∨
    (∃ (m k l : ℕ) (r t : G),
      (∃ j : ℕ, 3 ≤ j ∧ m = 2 ^ j) ∧
      orderOf r = m ∧
      t ∉ Subgroup.zpowers r ∧
      (∀ g : G, g ∈ Subgroup.zpowers r ∨ t⁻¹ * g ∈ Subgroup.zpowers r) ∧
      t⁻¹ * r * t = r ^ k ∧
      t ^ 2 = r ^ l ∧
      ((k = m - 1 ∧ l = 0) ∨ (k = m - 1 ∧ l = m / 2) ∨ (k = m / 2 - 1 ∧ l = 0))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Every normal abelian subgroup of G is cyclic (else Ω₁ gives a normal four-subgroup)!
  have hall_cyc : ∀ B : Subgroup G, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → IsCyclic B := by
    intro B hBn hBab
    by_contra hBnc
    haveI : B.Normal := hBn
    let Ω : Subgroup G :=
      { carrier := {b : G | b ∈ B ∧ b ^ 2 = 1}
        one_mem' := ⟨B.one_mem, one_pow 2⟩
        mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
          rw [Commute.mul_pow (hBab a ha.1 b hb.1) 2, ha.2, hb.2, mul_one]⟩
        inv_mem' := fun {a} ha => ⟨B.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hΩ_norm : Ω.Normal := ⟨fun x hx g => ⟨hBn.conj_mem x hx.1 g, by
      have := conj_pow_eq g⁻¹ x 2; simpa [hx.2] using this⟩⟩
    haveI : Ω.Normal := hΩ_norm
    have hΩ_card : 4 ≤ Nat.card Ω := card_omega1_ge_p_sq_of_noncyclic_abelian hG B hBab hBnc
    have hΩ_nt : Nontrivial Ω := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
    obtain ⟨u, _, huZ, hu_ord⟩ := exists_central_order_p_of_normal hG Ω
    let U : Subgroup G := Subgroup.zpowers u
    have hU_cent : U ≤ Subgroup.center G := Subgroup.zpowers_le.mpr huZ
    have hU_card : Nat.card U = 2 := by rw [Nat.card_zpowers, hu_ord]
    obtain ⟨x, hx_ord, hx_notU, hH_norm⟩ :=
      exists_normal_elemAbelian_rank2_of_noncyclic_normal_abelian hG B hBab hBnc U hU_cent hU_card
    let H : Subgroup G := U ⊔ Subgroup.zpowers x
    haveI : U.Normal := Subgroup.normal_of_le_center hU_cent
    have hH_exp : ∀ h ∈ H, h ^ 2 = 1 := by
      intro h hh
      rcases (mem_sup_normal U (Subgroup.zpowers x)).mp hh with ⟨u1, hu1, x1, hx1, rfl⟩
      have hcomm : Commute u1 x1 := (Subgroup.mem_center_iff.mp (hU_cent hu1) x1).symm
      rw [hcomm.mul_pow]
      have hu1_sq : u1 ^ 2 = 1 := by
        rcases hu1 with ⟨k, rfl⟩
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          pow_eq_one_of_orderOf_eq hu_ord, one_zpow]
      have hx1_sq : x1 ^ 2 = 1 := by
        rcases hx1 with ⟨k, rfl⟩
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          pow_eq_one_of_orderOf_eq hx_ord, one_zpow]
      rw [hu1_sq, hx1_sq, mul_one]
    have hH_card : Nat.card H = 4 := by
      have hU_le_H : U ≤ H := le_sup_left
      let UH := U.subgroupOf H
      have : UH.Normal := ⟨fun x hx g => (Subgroup.normal_of_le_center hU_cent).conj_mem x.1 hx g.1⟩
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup UH
      have hcard_UH : Nat.card UH = 2 := by
        rw [← hU_card]
        exact Nat.card_congr
          { toFun := fun a => ⟨a.1.1, a.2⟩
            invFun := fun a => ⟨⟨a.1, hU_le_H a.2⟩, a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcard_Q : Nat.card (H ⧸ UH) = 2 := by
        let qx : H ⧸ UH := QuotientGroup.mk (s := UH) ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
        have hqx_ne : qx ≠ 1 := fun h => hx_notU ((QuotientGroup.eq_one_iff (N := UH) _).mp h)
        have hqx_sq : qx ^ 2 = 1 := by
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
          change x ^ 2 ∈ U; rw [pow_eq_one_of_orderOf_eq hx_ord]; exact U.one_mem
        have hqx_ord : orderOf qx = 2 := by
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqx_sq) with h1 | h2
          · exact absurd (orderOf_eq_one_iff.mp h1) hqx_ne
          · exact h2
        have hQ_eq : Subgroup.zpowers qx = ⊤ := by
          rw [eq_top_iff]; intro q _
          obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rcases (mem_sup_normal U (Subgroup.zpowers x)).mp hh with ⟨u1, hu1, _, ⟨k, rfl⟩, rfl⟩
          refine ⟨k, ?_⟩
          change qx ^ k = QuotientGroup.mk (s := UH) ⟨u1 * x ^ k, hh⟩
          rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]
          change (x ^ k)⁻¹ * (u1 * x ^ k) ∈ U
          have := Subgroup.mem_center_iff.mp (hU_cent hu1) (x ^ k)
          have heq : (x ^ k)⁻¹ * (u1 * x ^ k) = u1 := by rw [← this]; group
          rw [heq]; exact hu1
        have htop_c : Nat.card (Subgroup.zpowers qx) = Nat.card (H ⧸ UH) := by
          rw [hQ_eq]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
        rw [← htop_c, Nat.card_zpowers, hqx_ord]
      rw [hcard_Q, hcard_UH] at h1; exact h1
    exact hno4 H hH_norm hH_card hH_exp
  -- Step 2: Take maximal normal abelian A; A = ⟨a⟩ is cyclic of order 2^j with C_G(A) = A, A < ⊤, j ≥ 2!
  obtain ⟨A, hA_norm, hA_ab, hA_max⟩ := exists_max_normal_abelian (G := G)
  haveI : A.Normal := hA_norm
  have hA_cyc : IsCyclic A := hall_cyc A hA_norm hA_ab
  have hCA : Subgroup.centralizer (A : Set G) = A :=
    centralizer_eq_of_max_normal_abelian hG A hA_ab hA_max
  have hA_lt : A < ⊤ := lt_top_iff_ne_top.mpr (fun htop => hnc (by
    obtain ⟨⟨a, _⟩, ha⟩ := hA_cyc
    refine ⟨⟨a, fun g => ?_⟩⟩
    obtain ⟨k, hk⟩ := ha ⟨g, htop ▸ Subgroup.mem_top g⟩
    exact ⟨k, congrArg Subtype.val hk⟩))
  obtain ⟨a, ha_gen⟩ := hA_cyc
  obtain ⟨j, hj_card⟩ := (hG.to_subgroup A).exists_card_eq
  have ha_ord : orderOf a.1 = 2 ^ j := by
    have h1 : orderOf a = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers ha_gen
    rw [Subgroup.orderOf_coe, h1, hj_card]
  have hA_eq_zp : A = Subgroup.zpowers a.1 := by
    apply (subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.2) (by
      rw [hj_card, Nat.card_zpowers, ha_ord])).symm
  -- Conjugation action of G on A = ⟨a⟩: for each g, g⁻¹ * a * g = a^(u g) with u g < 2^j odd!
  have hconj_ex : ∀ g : G, ∃ u : ℕ, u < 2 ^ j ∧ g⁻¹ * a.1 * g = a.1 ^ u := by
    intro g
    have hmem : g⁻¹ * a.1 * g ∈ A := by
      have := hA_norm.conj_mem a.1 a.2 g⁻¹; simpa [mul_assoc] using this
    obtain ⟨m, hm⟩ := ha_gen ⟨g⁻¹ * a.1 * g, hmem⟩
    have h2j_pos : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
    refine ⟨(m % ((2 ^ j : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos m h2j_pos
      have := Int.emod_nonneg m h2j_pos.ne'; omega
    · have h1 : a.1 ^ m = g⁻¹ * a.1 * g := congrArg Subtype.val hm
      have hdiv := Int.mul_ediv_add_emod m ((2 ^ j : ℕ) : ℤ)
      have hnn := Int.emod_nonneg m h2j_pos.ne'
      have hcast : ((m % ((2 ^ j : ℕ) : ℤ)).toNat : ℤ) = m % ((2 ^ j : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      have hap : a.1 ^ ((2 ^ j : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq ha_ord
      rw [← h1]
      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hap, one_zpow, one_mul, ← hcast, zpow_natCast]
  let uOf : G → ℕ := fun g => Classical.choose (hconj_ex g)
  have huOf_lt : ∀ g : G, uOf g < 2 ^ j := fun g => (Classical.choose_spec (hconj_ex g)).1
  have huOf_eq : ∀ g : G, g⁻¹ * a.1 * g = a.1 ^ (uOf g) := fun g => (Classical.choose_spec (hconj_ex g)).2
  have ha_pow_eq_iff : ∀ m n : ℕ, a.1 ^ m = a.1 ^ n ↔ m ≡ n [MOD 2 ^ j] := by
    intro m n
    constructor
    · intro h
      wlog hle : m ≤ n generalizing m n
      · exact (this n m h.symm (by omega)).symm
      have hsub : a.1 ^ (n - m) = 1 := by
        have : a.1 ^ m * a.1 ^ (n - m) = a.1 ^ m * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact h.symm
        exact mul_left_cancel this
      have hdvd : 2 ^ j ∣ n - m := ha_ord ▸ orderOf_dvd_of_pow_eq_one hsub
      exact (Nat.modEq_iff_dvd' hle).mpr hdvd
    · intro h
      have hmod : a.1 ^ (m % 2 ^ j) = a.1 ^ (n % 2 ^ j) := by rw [h]
      have hred : ∀ k : ℕ, a.1 ^ k = a.1 ^ (k % 2 ^ j) := fun k => by
        conv_lhs => rw [← Nat.div_add_mod k (2 ^ j), pow_add, pow_mul,
          pow_eq_one_of_orderOf_eq ha_ord, one_pow, one_mul]
      rw [hred m, hred n, hmod]
  have huOf_mul : ∀ g h : G, uOf (g * h) ≡ uOf g * uOf h [MOD 2 ^ j] := by
    intro g h
    rw [← ha_pow_eq_iff, ← huOf_eq (g * h)]
    calc (g * h)⁻¹ * a.1 * (g * h) = h⁻¹ * (g⁻¹ * a.1 * g) * h := by group
      _ = h⁻¹ * a.1 ^ (uOf g) * h := by rw [huOf_eq g]
      _ = (h⁻¹ * a.1 * h) ^ (uOf g) := (conj_pow_eq h a.1 _).symm
      _ = (a.1 ^ uOf h) ^ (uOf g) := by rw [huOf_eq h]
      _ = a.1 ^ (uOf g * uOf h) := by rw [← pow_mul, mul_comm]
  have huOf_pow : ∀ (g : G) (n : ℕ), (g ^ n)⁻¹ * a.1 * g ^ n = a.1 ^ ((uOf g) ^ n) := by
    intro g n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_inv_rev, pow_succ]
      calc g⁻¹ * (g ^ n)⁻¹ * a.1 * (g ^ n * g) = g⁻¹ * ((g ^ n)⁻¹ * a.1 * g ^ n) * g := by group
        _ = g⁻¹ * a.1 ^ (uOf g ^ n) * g := by rw [ih]
        _ = (g⁻¹ * a.1 * g) ^ (uOf g ^ n) := (conj_pow_eq g a.1 _).symm
        _ = (a.1 ^ uOf g) ^ (uOf g ^ n) := by rw [huOf_eq]
        _ = a.1 ^ (uOf g ^ n * uOf g) := by rw [← pow_mul, mul_comm]
  have huOf_mem_A : ∀ g : G, g ∈ A ↔ uOf g = 1 % 2 ^ j := by
    intro g
    rw [← hCA, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg
      have h1 : g⁻¹ * a.1 * g = a.1 ^ 1 := by
        rw [pow_one]; calc g⁻¹ * a.1 * g = g⁻¹ * (g * a.1) := by rw [mul_assoc, hg a.1 a.2]
          _ = a.1 := by group
      rw [huOf_eq] at h1
      have hmod := (ha_pow_eq_iff _ _).mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt g)] at hmod
      exact hmod
    · intro hu1 x hx
      obtain ⟨k, hk⟩ := ha_gen ⟨x, hx⟩
      have hx_eq : x = a.1 ^ k := (congrArg Subtype.val hk).symm
      have hga : a.1 * g = g * a.1 := by
        have h1 : g⁻¹ * a.1 * g = a.1 := by
          rw [huOf_eq]
          simpa only [pow_one] using
            (ha_pow_eq_iff (uOf g) 1).mpr (by rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt g), hu1])
        calc a.1 * g = g * (g⁻¹ * a.1 * g) := by group
          _ = g * a.1 := by rw [h1]
      rw [hx_eq]; exact Commute.zpow_left hga k
  have huOf_comm : ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ A := by
    intro g h
    rw [huOf_mem_A]
    have h1 : (g⁻¹ * h⁻¹ * g * h)⁻¹ * a.1 * (g⁻¹ * h⁻¹ * g * h) = a.1 := by
      have hprod : uOf (g⁻¹ * h⁻¹) = uOf (h⁻¹ * g⁻¹) := by
        have h1 := huOf_mul g⁻¹ h⁻¹
        have h2 := huOf_mul h⁻¹ g⁻¹
        rw [mul_comm (uOf h⁻¹)] at h2
        have h3 := h1.trans h2.symm
        rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _), Nat.mod_eq_of_lt (huOf_lt _)] at h3
        exact h3
      have hgh : (g⁻¹ * h⁻¹)⁻¹ * a.1 * (g⁻¹ * h⁻¹) = (h⁻¹ * g⁻¹)⁻¹ * a.1 * (h⁻¹ * g⁻¹) := by
        rw [huOf_eq, huOf_eq, hprod]
      calc (g⁻¹ * h⁻¹ * g * h)⁻¹ * a.1 * (g⁻¹ * h⁻¹ * g * h)
          = (g * h)⁻¹ * ((g⁻¹ * h⁻¹)⁻¹ * a.1 * (g⁻¹ * h⁻¹)) * (g * h) := by group
        _ = (g * h)⁻¹ * ((h⁻¹ * g⁻¹)⁻¹ * a.1 * (h⁻¹ * g⁻¹)) * (g * h) := by rw [hgh]
        _ = a.1 := by group
    -- Actually simpler: uOf(g⁻¹*h⁻¹*g*h) ≡ uOf(g⁻¹)*uOf(h⁻¹)*uOf(g)*uOf(h) ≡ 1!
    have h2 : a.1 ^ uOf (g⁻¹ * h⁻¹ * g * h) = a.1 ^ 1 := by rw [← huOf_eq, pow_one]; exact h1
    have hmod := (ha_pow_eq_iff _ _).mp h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _)] at hmod
    exact hmod
  -- Note j ≥ 2: if j ≤ 1, then uOf g < 2, and uOf g is odd (or 2^0=1), forcing uOf g = 1 % 2^j for all g, so A = ⊤!
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj_cases : j = 0 ∨ j = 1 := by omega
    obtain ⟨g, _, hgA⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hA_lt)
    have hne : uOf g ≠ 1 % 2 ^ j := fun h => hgA ((huOf_mem_A g).mpr h)
    have hult := huOf_lt g
    rcases hj_cases with rfl | rfl
    · omega
    · -- j = 1: uOf g < 2 and a.1^(uOf g) = g⁻¹ * a.1 * g ≠ 1 (since orderOf a.1 = 2)!
      have hu0 : uOf g = 0 := by omega
      have h1 : g⁻¹ * a.1 * g = 1 := by rw [huOf_eq, hu0, pow_zero]
      have ha1 : a.1 = 1 := by calc a.1 = g * (g⁻¹ * a.1 * g) * g⁻¹ := by group
        _ = 1 := by rw [h1]; group
      rw [ha1, orderOf_one] at ha_ord; norm_num at ha_ord
  have huOf_odd : ∀ g : G, uOf g % 2 = 1 := by
    intro g
    by_contra heven
    have h2u : 2 ∣ uOf g := by omega
    obtain ⟨q, hq⟩ := h2u
    have h1 : (g⁻¹ * a.1 * g) ^ (2 ^ (j - 1)) = 1 := by
      rw [huOf_eq, hq, ← pow_mul, show 2 * q * 2 ^ (j - 1) = 2 ^ j * q by
        have : 2 * 2 ^ (j - 1) = 2 ^ j := by conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        nlinarith, pow_mul, pow_eq_one_of_orderOf_eq ha_ord, one_pow]
    have h2 : a.1 ^ (2 ^ (j - 1)) = 1 := by
      have hc := conj_pow_eq g a.1 (2 ^ (j - 1))
      rw [h1] at hc
      calc a.1 ^ 2 ^ (j - 1) = g * (g⁻¹ * a.1 ^ 2 ^ (j - 1) * g) * g⁻¹ := by group
        _ = 1 := by rw [← hc]; group
    have hdvd : 2 ^ j ∣ 2 ^ (j - 1) := ha_ord ▸ orderOf_dvd_of_pow_eq_one h2
    have hle := Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd
    have hlt : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- Split j = 2 vs j ≥ 3!
  by_cases hj2_eq : j = 2
  · -- Case j = 2: |A| = 4, uOf g ∈ {1, 3}, |G| = 8, Q_8!
    left
    obtain ⟨t, _, htA⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hA_lt)
    have hut : uOf t = 3 := by
      have h1 := huOf_lt t; have h2 := huOf_odd t
      have h3 : uOf t ≠ 1 := fun h => htA ((huOf_mem_A t).mpr (by rw [hj2_eq]; exact h))
      rw [hj2_eq] at h1; omega
    have hta : t⁻¹ * a.1 * t = a.1⁻¹ := by
      rw [huOf_eq, hut]
      have ha4 : a.1 ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 ^ j by rw [hj2_eq]; norm_num]
        exact pow_eq_one_of_orderOf_eq ha_ord
      calc a.1 ^ 3 = a.1 ^ 4 * a.1⁻¹ := by group
        _ = a.1⁻¹ := by rw [ha4, one_mul]
    have hall_t : ∀ g : G, g ∈ A ∨ t⁻¹ * g ∈ A := by
      intro g
      by_cases hg : g ∈ A
      · exact Or.inl hg
      · right
        have hug : uOf g = 3 := by
          have h1 := huOf_lt g; have h2 := huOf_odd g
          have h3 : uOf g ≠ 1 := fun h => hg ((huOf_mem_A g).mpr (by rw [hj2_eq]; exact h))
          rw [hj2_eq] at h1; omega
        rw [huOf_mem_A, hj2_eq]
        have h1 : uOf t * uOf (t⁻¹ * g) ≡ uOf g [MOD 4] := by
          have := huOf_mul t (t⁻¹ * g)
          rw [mul_inv_cancel_left, hj2_eq] at this; exact this.symm
        rw [hut, hug] at h1
        have hlt := huOf_lt (t⁻¹ * g); rw [hj2_eq] at hlt
        rw [Nat.ModEq] at h1; omega
    have ht2A : t ^ 2 ∈ A := by
      rw [huOf_mem_A, hj2_eq]
      have h1 := huOf_mul t t
      rw [← sq, hut, hj2_eq] at h1
      have hlt := huOf_lt (t ^ 2); rw [hj2_eq] at hlt
      rw [Nat.ModEq] at h1; omega
    have ht2_eq : t ^ 2 = 1 ∨ t ^ 2 = a.1 ^ 2 := by
      obtain ⟨k, hk⟩ := ha_gen ⟨t ^ 2, ht2A⟩
      have ht2k : t ^ 2 = a.1 ^ k := (congrArg Subtype.val hk).symm
      have hfix : t⁻¹ * t ^ 2 * t = t ^ 2 := by group
      rw [ht2k, ← conj_zpow_eq, hta, inv_zpow, ← zpow_neg] at hfix
      have hpow1 : a.1 ^ (2 * k) = 1 := by
        have hkk : a.1 ^ (k + k) = 1 := by
          calc a.1 ^ (k + k) = a.1 ^ k * a.1 ^ k := zpow_add _ _ _
            _ = a.1 ^ (-k) * a.1 ^ k := congrArg (· * a.1 ^ k) hfix.symm
            _ = 1 := by rw [zpow_neg, inv_mul_cancel]
        rwa [← two_mul] at hkk
      have hdvd : (4 : ℤ) ∣ 2 * k := by
        have := orderOf_dvd_of_zpow_eq_one' hpow1
        rw [ha_ord, hj2_eq] at this; norm_num at this; exact this
      have h2k : (2 : ℤ) ∣ k := by omega
      obtain ⟨s, rfl⟩ := h2k
      have hdiv := Int.mul_ediv_add_emod s 2
      have ha4z : a.1 ^ (4 : ℤ) = 1 := by
        rw [show (4 : ℤ) = ((2 ^ j : ℕ) : ℤ) by rw [hj2_eq]; norm_num, zpow_natCast]
        exact pow_eq_one_of_orderOf_eq ha_ord
      have hmod_cases : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hmod_cases with h0 | h1
      · left; rw [ht2k, ← hdiv, h0, add_zero, show (2 : ℤ) * (2 * (s / 2)) = 4 * (s / 2) by ring,
          zpow_mul, ha4z, one_zpow]
      · right; rw [ht2k, ← hdiv, h1, show (2 : ℤ) * (2 * (s / 2) + 1) = 4 * (s / 2) + 2 by ring,
          zpow_add, zpow_mul, ha4z, one_zpow, one_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hcardG : Nat.card G = 8 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      have hcardQ : Nat.card (G ⧸ A) = 2 := by
        have hqt_ord : orderOf (t : G ⧸ A) = 2 := by
          have hsq : (t : G ⧸ A) ^ 2 = 1 := by
            rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ht2A
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
          · exact absurd ((QuotientGroup.eq_one_iff t).mp (orderOf_eq_one_iff.mp h1)) htA
          · exact h2
        have htop : Subgroup.zpowers (t : G ⧸ A) = ⊤ := by
          rw [eq_top_iff]; intro q _
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          rcases hall_t g with hg | htg
          · exact ⟨0, by simp [(QuotientGroup.eq_one_iff g).mpr hg]⟩
          · refine ⟨1, ?_⟩
            change (t : G ⧸ A) ^ (1 : ℤ) = (g : G ⧸ A)
            rw [zpow_one]; exact (QuotientGroup.eq.mpr htg)
        have htc : Nat.card (Subgroup.zpowers (t : G ⧸ A)) = Nat.card (G ⧸ A) := by
          rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
        rw [← htc, Nat.card_zpowers, hqt_ord]
      rw [hcardQ, hj_card, hj2_eq] at h1; norm_num at h1; exact h1
    have ht2_a2 : t ^ 2 = a.1 ^ 2 := by
      rcases ht2_eq with ht1 | hta2
      · exfalso
        -- ⟨a^2, t⟩ is a normal four-subgroup of G!
        have ha2_cent : a.1 ^ 2 ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]; intro g
          rcases hall_t g with hg | htg
          · exact hA_ab g hg (a.1 ^ 2) (A.pow_mem a.2 2)
          · have hg_eq : g = t * (t⁻¹ * g) := by group
            have h1 : t⁻¹ * a.1 ^ 2 * t = a.1 ^ 2 := by
              rw [← conj_pow_eq, hta, inv_pow]
              have ha4 : a.1 ^ 4 = 1 := by
                rw [show (4 : ℕ) = 2 ^ j by rw [hj2_eq]; norm_num]
                exact pow_eq_one_of_orderOf_eq ha_ord
              calc (a.1 ^ 2)⁻¹ = a.1 ^ 4 * (a.1 ^ 2)⁻¹ := by rw [ha4, one_mul]
                _ = a.1 ^ 2 := by group
            have hct : t * a.1 ^ 2 = a.1 ^ 2 * t := by
              calc t * a.1 ^ 2 = t * (t⁻¹ * a.1 ^ 2 * t) := by rw [h1]
                _ = a.1 ^ 2 * t := by group
            have hca : (t⁻¹ * g) * a.1 ^ 2 = a.1 ^ 2 * (t⁻¹ * g) :=
              hA_ab _ htg _ (A.pow_mem a.2 2)
            rw [hg_eq, mul_assoc, hca, ← mul_assoc, hct, mul_assoc]
        let H : Subgroup G := Subgroup.zpowers (a.1 ^ 2) ⊔ Subgroup.zpowers t
        have ha2_ord : orderOf (a.1 ^ 2) = 2 := by
          rw [orderOf_pow' a.1 (by norm_num), ha_ord, hj2_eq]; norm_num
        have ht_ord : orderOf t = 2 := by
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one ht1) with h1 | h2
          · exact absurd (orderOf_eq_one_iff.mp h1 ▸ A.one_mem) htA
          · exact h2
        haveI : (Subgroup.zpowers (a.1 ^ 2)).Normal :=
          Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ha2_cent)
        have hH_exp : ∀ h ∈ H, h ^ 2 = 1 := by
          intro h hh
          rcases (mem_sup_normal (Subgroup.zpowers (a.1 ^ 2)) (Subgroup.zpowers t)).mp hh with
            ⟨_, ⟨k1, rfl⟩, _, ⟨k2, rfl⟩, rfl⟩
          have hc : Commute ((a.1 ^ 2) ^ k1) (t ^ k2) :=
            (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ ha2_cent k1) _).symm
          rw [hc.mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k1 ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
            pow_eq_one_of_orderOf_eq ha2_ord, one_zpow, one_mul,
            ← zpow_natCast, ← zpow_mul, mul_comm k2 ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
            pow_eq_one_of_orderOf_eq ht_ord, one_zpow]
        have hH_card : Nat.card H = 4 := by
          let U0 := (Subgroup.zpowers (a.1 ^ 2)).subgroupOf H
          have : U0.Normal := ⟨fun x hx g =>
            (Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ha2_cent)).conj_mem x.1 hx g.1⟩
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U0
          have hcU0 : Nat.card U0 = 2 := by
            have h2 : Nat.card (Subgroup.zpowers (a.1 ^ 2)) = 2 := by rw [Nat.card_zpowers, ha2_ord]
            rw [← h2]
            exact Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have ht_notU0 : t ∉ Subgroup.zpowers (a.1 ^ 2) := fun ht0 =>
            htA ((Subgroup.zpowers_le.mpr (A.pow_mem a.2 2)) ht0)
          have hcQ : Nat.card (H ⧸ U0) = 2 := by
            let qt : H ⧸ U0 := QuotientGroup.mk (s := U0) ⟨t, Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩
            have hqt_ord : orderOf qt = 2 := by
              have hsq : qt ^ 2 = 1 := by
                rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
                change t ^ 2 ∈ Subgroup.zpowers (a.1 ^ 2); rw [ht1]; exact Subgroup.one_mem _
              rcases Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
              · exact absurd ((QuotientGroup.eq_one_iff (N := U0) _).mp (orderOf_eq_one_iff.mp h1)) ht_notU0
              · exact h2
            have htop : Subgroup.zpowers qt = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective q
              rcases (mem_sup_normal (Subgroup.zpowers (a.1 ^ 2)) (Subgroup.zpowers t)).mp hh with
                ⟨u1, hu1, _, ⟨k, rfl⟩, rfl⟩
              refine ⟨k, ?_⟩
              change qt ^ k = QuotientGroup.mk (s := U0) ⟨u1 * t ^ k, hh⟩
              rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]
              change (t ^ k)⁻¹ * (u1 * t ^ k) ∈ Subgroup.zpowers (a.1 ^ 2)
              have hcu : (t ^ k) * u1 = u1 * (t ^ k) :=
                Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr ha2_cent hu1) (t ^ k)
              have : (t ^ k)⁻¹ * (u1 * t ^ k) = u1 := by rw [← hcu]; group
              rw [this]; exact hu1
            have htc : Nat.card (Subgroup.zpowers qt) = Nat.card (H ⧸ U0) := by
              rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
            rw [← htc, Nat.card_zpowers, hqt_ord]
          rw [hcQ, hcU0] at h1; exact h1
        have hH_norm : H.Normal := by
          have hH_lt : H < ⊤ := by
            rw [lt_top_iff_ne_top]; intro htop
            have : Nat.card H = Nat.card G := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
            omega
          have hH_max : ∀ K : Subgroup G, H < K → K = ⊤ := by
            intro K hHK
            obtain ⟨m, hm⟩ := (hG.to_subgroup K).exists_card_eq
            have hlt1 : Nat.card H < Nat.card K := by
              classical
              letI : Fintype G := Fintype.ofFinite G
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hHK)
            have hle2 : Nat.card K ≤ Nat.card G := by
              classical
              letI : Fintype G := Fintype.ofFinite G
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            have hK8 : Nat.card K = 8 := by
              rw [hm] at hlt1 hle2; rw [hH_card] at hlt1; rw [hcardG] at hle2
              have hm3 : m = 3 := by
                have hgt2 : 2 < m := by
                  by_contra hle
                  have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                have hlt4 : m < 4 := by
                  by_contra hge
                  have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                omega
              rw [hm, hm3]; norm_num
            exact subgroup_eq_of_le_of_card_ge le_top (by
              rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardG, hK8])
          exact (exists_hom_zmod_ker_eq_of_maximal hG hH_lt hH_max).1
        exact hno4 H hH_norm hH_card hH_exp
      · exact hta2
    -- In Q_8, every element outside ⟨a^2⟩ has square a^2 ≠ 1, so every subgroup of index 2 is cyclic!
    refine ⟨hcardG, fun R hR_idx => ?_⟩
    have hR_card : Nat.card R = 4 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup R
      rw [hR_idx, hcardG] at h1; omega
    have hR_not_exp2 : ∃ r ∈ R, r ^ 2 ≠ 1 := by
      by_contra hall
      push Not at hall
      have hR_lt : R < ⊤ := by
        rw [lt_top_iff_ne_top]; intro htop
        have : Nat.card R = Nat.card G := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
        omega
      have hR_max : ∀ K : Subgroup G, R < K → K = ⊤ := by
        intro K hRK
        obtain ⟨m, hm⟩ := (hG.to_subgroup K).exists_card_eq
        have hlt1 : Nat.card R < Nat.card K := by
          classical
          letI : Fintype G := Fintype.ofFinite G
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hRK)
        have hle2 : Nat.card K ≤ Nat.card G := by
          classical
          letI : Fintype G := Fintype.ofFinite G
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        have hK8 : Nat.card K = 8 := by
          rw [hm] at hlt1 hle2; rw [hR_card] at hlt1; rw [hcardG] at hle2
          have hm3 : m = 3 := by
            have : 2 < m := by
              by_contra h
              have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            have : m < 4 := by
              by_contra h
              have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            omega
          rw [hm, hm3]; norm_num
        exact subgroup_eq_of_le_of_card_ge le_top (by
          rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardG, hK8])
      exact hno4 R (exists_hom_zmod_ker_eq_of_maximal hG hR_lt hR_max).1 hR_card hall
    obtain ⟨r, hrR, hr2⟩ := hR_not_exp2
    have hr_ord : orderOf (⟨r, hrR⟩ : R) = 4 := by
      have hdvd : orderOf (⟨r, hrR⟩ : R) ∣ 4 := hR_card ▸ orderOf_dvd_natCard _
      have h1 : orderOf (⟨r, hrR⟩ : R) ≠ 1 := fun h => by
        have : r = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp h)
        exact hr2 (by rw [this, one_pow])
      have h2 : orderOf (⟨r, hrR⟩ : R) ≠ 2 := fun h =>
        hr2 (congrArg Subtype.val (pow_eq_one_of_orderOf_eq h))
      have hle : orderOf (⟨r, hrR⟩ : R) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < orderOf (⟨r, hrR⟩ : R) := orderOf_pos _
      have : orderOf (⟨r, hrR⟩ : R) = 1 ∨ orderOf (⟨r, hrR⟩ : R) = 2 ∨ orderOf (⟨r, hrR⟩ : R) = 4 := by
        obtain ⟨k, hk⟩ := hdvd
        have hk_pos : 1 ≤ k := by nlinarith
        have hk_le : k ≤ 4 := by nlinarith
        interval_cases k <;> omega
      rcases this with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    refine ⟨⟨⟨r, hrR⟩, fun x => ?_⟩⟩
    have htop : Subgroup.zpowers (⟨r, hrR⟩ : R) = ⊤ :=
      subgroup_eq_of_le_of_card_ge le_top (by
        rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hR_card, Nat.card_zpowers, hr_ord])
    have hx : x ∈ Subgroup.zpowers (⟨r, hrR⟩ : R) := htop ▸ Subgroup.mem_top x
    exact hx
  · -- Case j ≥ 3: |A| = 2^j ≥ 8!
    right
    have hj3 : 3 ≤ j := by omega
    -- Key Claim 1: NO element y ∈ G can satisfy uOf y = 1 + 2^(j-1)!
    have hno_mid : ∀ y : G, uOf y ≠ 1 + 2 ^ (j - 1) := by
      intro y huy
      have hyA_not : y ∉ A := by
        intro hyA
        have h1 := (huOf_mem_A y).mp hyA
        have hlt1 : 1 < 2 ^ j := by
          have : 8 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
          omega
        rw [Nat.mod_eq_of_lt hlt1] at h1
        have hpos : 0 < 2 ^ (j - 1) := pow_pos (by norm_num) _
        omega
      have hy2A : y ^ 2 ∈ A := by
        rw [huOf_mem_A]
        have h1 := huOf_mul y y
        rw [← sq, huy] at h1
        have hsq : (1 + 2 ^ (j - 1)) * (1 + 2 ^ (j - 1)) ≡ 1 [MOD 2 ^ j] := by
          have heq : (1 + 2 ^ (j - 1)) * (1 + 2 ^ (j - 1)) = 1 + 2 ^ j * (1 + 2 ^ (j - 2)) := by
            have h2a : 2 ^ j = 2 * 2 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
            have h2b : 2 ^ (j - 1) * 2 ^ (j - 1) = 2 ^ j * 2 ^ (j - 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc (1 + 2 ^ (j - 1)) * (1 + 2 ^ (j - 1))
                = 1 + 2 * 2 ^ (j - 1) + 2 ^ (j - 1) * 2 ^ (j - 1) := by ring
              _ = 1 + 2 ^ j + 2 ^ j * 2 ^ (j - 2) := by rw [← h2a, h2b]
              _ = 1 + 2 ^ j * (1 + 2 ^ (j - 2)) := by ring
          rw [heq]
          exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨1 + 2 ^ (j - 2), by omega⟩ |>.symm
        have h2 := h1.trans hsq
        rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _)] at h2
        exact h2
      -- Write y^2 = a^r; since y fixes y^2, 2 ∣ r!
      obtain ⟨r, hr⟩ := ha_gen ⟨y ^ 2, hy2A⟩
      have hy2_eq : y ^ 2 = a.1 ^ r := (congrArg Subtype.val hr).symm
      have h2_dvd_r : (2 : ℤ) ∣ r := by
        have hfix : y⁻¹ * a.1 ^ r * y = a.1 ^ r := by rw [← hy2_eq]; group
        rw [← conj_zpow_eq, huOf_eq, huy, ← zpow_natCast, ← zpow_mul] at hfix
        have hpow1 : a.1 ^ (((1 + 2 ^ (j - 1) : ℕ) : ℤ) * r - r) = 1 := by
          rw [zpow_sub, hfix, mul_inv_cancel]
        have hdvd := orderOf_dvd_of_zpow_eq_one' hpow1
        rw [ha_ord] at hdvd
        have heq : ((1 + 2 ^ (j - 1) : ℕ) : ℤ) * r - r = ((2 ^ (j - 1) : ℕ) : ℤ) * r := by
          push_cast; ring
        rw [heq] at hdvd
        have h2j : ((2 ^ j : ℕ) : ℤ) = ((2 ^ (j - 1) : ℕ) : ℤ) * 2 := by
          push_cast; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [h2j] at hdvd
        exact (mul_dvd_mul_iff_left (by positivity)).mp hdvd
      obtain ⟨m, hm⟩ := h2_dvd_r
      -- Choose z = y * a^s ∈ H \ A with z^2 = 1!
      let s : ℤ := if m % 2 = 0 then -m else -m + (2 ^ (j - 2) : ℕ)
      let z : G := y * a.1 ^ s
      have hz_sq : z ^ 2 = 1 := by
        have hya : y⁻¹ * a.1 ^ s * y = a.1 ^ (((1 + 2 ^ (j - 1) : ℕ) : ℤ) * s) := by
          rw [← conj_zpow_eq, huOf_eq, huy, ← zpow_natCast, ← zpow_mul]
        have hsq : z ^ 2 = a.1 ^ (2 * m + ((2 + 2 ^ (j - 1) : ℕ) : ℤ) * s) := by
          calc z ^ 2 = y ^ 2 * (y⁻¹ * a.1 ^ s * y) * a.1 ^ s := by dsimp only [z]; rw [sq, sq]; group
            _ = a.1 ^ (2 * m) * a.1 ^ (((1 + 2 ^ (j - 1) : ℕ) : ℤ) * s) * a.1 ^ s := by
                rw [hy2_eq, hm, hya]
            _ = a.1 ^ (2 * m + ((2 + 2 ^ (j - 1) : ℕ) : ℤ) * s) := by
                rw [← zpow_add, ← zpow_add]; congr 1; push_cast; ring
        rw [hsq]
        have hdvd : ((2 ^ j : ℕ) : ℤ) ∣ 2 * m + ((2 + 2 ^ (j - 1) : ℕ) : ℤ) * s := by
          have h2a : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
          have h2b : (2 : ℤ) ^ (j - 1) = 2 * (2 : ℤ) ^ (j - 2) := by
            conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
          dsimp only [s]
          split_ifs with hev
          · obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k := ⟨m / 2, by omega⟩
            refine ⟨-k, ?_⟩
            push_cast; rw [h2a]; ring
          · obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
            have h2c : (2 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (j - 2) = (2 : ℤ) ^ j * (2 : ℤ) ^ (j - 3) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            refine ⟨-k + ((2 ^ (j - 3) : ℕ) : ℤ), ?_⟩
            push_cast
            calc 2 * (2 * k + 1) + (2 + 2 ^ (j - 1)) * (-(2 * k + 1) + 2 ^ (j - 2))
                = 2 * 2 ^ (j - 2) - (2 : ℤ) ^ (j - 1) * (2 * k + 1) + (2 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (j - 2) := by ring
              _ = (2 : ℤ) ^ (j - 1) - (2 : ℤ) ^ (j - 1) * (2 * k + 1) + (2 : ℤ) ^ j * (2 : ℤ) ^ (j - 3) := by
                  rw [← h2b, h2c]
              _ = (2 : ℤ) ^ j * (-k + 2 ^ (j - 3)) := by rw [h2a]; ring
        obtain ⟨q, hq⟩ := hdvd
        have ha2j : a.1 ^ ((2 ^ j : ℕ) : ℤ) = 1 := by
          rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq ha_ord
        rw [hq, zpow_mul, ha2j, one_zpow]
      have hzA_not : z ∉ A := fun hzA => by
        have : y = z * a.1 ^ (-s) := by dsimp only [z]; group
        exact hyA_not (this ▸ A.mul_mem hzA (A.zpow_mem a.2 _))
      have hz_act : z⁻¹ * a.1 * z = a.1 ^ (1 + 2 ^ (j - 1)) := by
        calc z⁻¹ * a.1 * z = a.1 ^ (-s) * (y⁻¹ * a.1 * y) * a.1 ^ s := by dsimp only [z]; group
          _ = a.1 ^ (-s) * a.1 ^ (1 + 2 ^ (j - 1)) * a.1 ^ s := by rw [huOf_eq, huy]
          _ = a.1 ^ (1 + 2 ^ (j - 1)) := by
              rw [← zpow_natCast, ← zpow_add, ← zpow_add]
              simp only [neg_add_cancel_comm, zpow_natCast]
      -- H := A ⊔ ⟨z⟩ is normal in G (since G/A is abelian via huOf_comm!), and Ω₁(H) = ⟨a^(2^(j-1)), z⟩ is a normal four-subgroup!
      let H : Subgroup G := A ⊔ Subgroup.zpowers z
      have hH_mem : ∀ h ∈ H, h ∈ A ∨ z⁻¹ * h ∈ A := by
        intro h hh
        rcases (mem_sup_normal A (Subgroup.zpowers z)).mp hh with ⟨x, hxA, _, ⟨k, rfl⟩, rfl⟩
        have hz2z : z ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact hz_sq
        have hdiv := Int.mul_ediv_add_emod k 2
        have hzk : z ^ k = 1 ∨ z ^ k = z := by
          have : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases this with h0 | h1
          · left; rw [← hdiv, h0, add_zero, zpow_mul, hz2z, one_zpow]
          · right; rw [← hdiv, h1, zpow_add, zpow_mul, hz2z, one_zpow, one_mul, zpow_one]
        dsimp only
        rcases hzk with h1 | hz1
        · left; rw [h1, mul_one]; exact hxA
        · right; rw [hz1]
          have h1 : z⁻¹ * (x * z) = z⁻¹ * x * z := by group
          rw [h1]; have := hA_norm.conj_mem x hxA z⁻¹; simpa [mul_assoc] using this
      have hH_norm : H.Normal := by
        constructor; intro h hh g
        rcases hH_mem h hh with hA | hzA
        · exact Subgroup.mem_sup_left (hA_norm.conj_mem h hA g)
        · have hh_eq : h = z * (z⁻¹ * h) := by group
          have hgz : g * z * g⁻¹ = z * (z⁻¹ * g * z * g⁻¹) := by group
          have hcommA : z⁻¹ * g * z * g⁻¹ ∈ A := by
            have := huOf_comm z g⁻¹
            simpa [mul_assoc] using this
          have hgzH : g * z * g⁻¹ ∈ H := by
            rw [hgz]; exact H.mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
              (Subgroup.mem_sup_left hcommA)
          have hgaH : g * (z⁻¹ * h) * g⁻¹ ∈ H :=
            Subgroup.mem_sup_left (hA_norm.conj_mem _ hzA g)
          have hgh_eq : g * h * g⁻¹ = (g * z * g⁻¹) * (g * (z⁻¹ * h) * g⁻¹) := by
            rw [hh_eq]; group
          rw [hgh_eq]; exact H.mul_mem hgzH hgaH
      -- Compute Ω₁(H) = {h ∈ H | h^2 = 1} = ⟨a^(2^(j-1)), z⟩!
      have ha_mid_comm : z * a.1 ^ (2 ^ (j - 1)) = a.1 ^ (2 ^ (j - 1)) * z := by
        have h1 : z⁻¹ * a.1 ^ (2 ^ (j - 1)) * z = a.1 ^ (2 ^ (j - 1)) := by
          rw [← conj_pow_eq, hz_act, ← pow_mul]
          have heq : (1 + 2 ^ (j - 1)) * 2 ^ (j - 1) = 2 ^ (j - 1) + 2 ^ j * 2 ^ (j - 2) := by
            have : 2 ^ (j - 1) * 2 ^ (j - 1) = 2 ^ j * 2 ^ (j - 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            nlinarith
          rw [heq, pow_add, pow_mul, pow_eq_one_of_orderOf_eq ha_ord, one_pow, mul_one]
        calc z * a.1 ^ 2 ^ (j - 1) = z * (z⁻¹ * a.1 ^ 2 ^ (j - 1) * z) := by rw [h1]
          _ = a.1 ^ 2 ^ (j - 1) * z := by group
      have ha_mid_ord : orderOf (a.1 ^ (2 ^ (j - 1))) = 2 := by
        rw [orderOf_pow' a.1 (pow_ne_zero _ (by norm_num)), ha_ord,
          Nat.gcd_eq_right (pow_dvd_pow 2 (by omega))]
        have : 2 ^ j = 2 ^ (j - 1) * 2 := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        rw [this, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]
      let Ω : Subgroup G :=
        { carrier := {h : G | ∃ i k : ℤ, h = (a.1 ^ (2 ^ (j - 1))) ^ i * z ^ k}
          one_mem' := ⟨0, 0, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨i₁, k₁, rfl⟩ ⟨i₂, k₂, rfl⟩
            have hc : z ^ k₁ * (a.1 ^ (2 ^ (j - 1))) ^ i₂ = (a.1 ^ (2 ^ (j - 1))) ^ i₂ * z ^ k₁ :=
              (Commute.zpow_left ha_mid_comm k₁).zpow_right i₂
            refine ⟨i₁ + i₂, k₁ + k₂, ?_⟩
            rw [zpow_add, zpow_add]
            calc (a.1 ^ 2 ^ (j - 1)) ^ i₁ * z ^ k₁ * ((a.1 ^ 2 ^ (j - 1)) ^ i₂ * z ^ k₂)
                = (a.1 ^ 2 ^ (j - 1)) ^ i₁ * (z ^ k₁ * (a.1 ^ 2 ^ (j - 1)) ^ i₂) * z ^ k₂ := by group
              _ = (a.1 ^ 2 ^ (j - 1)) ^ i₁ * ((a.1 ^ 2 ^ (j - 1)) ^ i₂ * z ^ k₁) * z ^ k₂ := by rw [hc]
              _ = _ := by group
          inv_mem' := by
            rintro _ ⟨i, k, rfl⟩
            have hc : z ^ (-k) * (a.1 ^ (2 ^ (j - 1))) ^ (-i) = (a.1 ^ (2 ^ (j - 1))) ^ (-i) * z ^ (-k) :=
              (Commute.zpow_left ha_mid_comm (-k)).zpow_right (-i)
            refine ⟨-i, -k, ?_⟩
            rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, hc] }
      have hΩ_iff : ∀ h : G, h ∈ Ω ↔ h ∈ H ∧ h ^ 2 = 1 := by
        intro h; constructor
        · rintro ⟨i, k, rfl⟩
          refine ⟨H.mul_mem (Subgroup.mem_sup_left (A.zpow_mem (A.pow_mem a.2 _) i))
            (Subgroup.mem_sup_right ⟨k, rfl⟩), ?_⟩
          have hc : Commute ((a.1 ^ (2 ^ (j - 1))) ^ i) (z ^ k) :=
            ((Commute.zpow_left ha_mid_comm k).zpow_right i).symm
          rw [hc.mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm i ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
            pow_eq_one_of_orderOf_eq ha_mid_ord, one_zpow, one_mul,
            ← zpow_natCast, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast, hz_sq, one_zpow]
        · rintro ⟨hhH, hh2⟩
          rcases hH_mem h hhH with hhA | hzhA
          · obtain ⟨r, hr⟩ := ha_gen ⟨h, hhA⟩
            have hr' : a.1 ^ r = h := congrArg Subtype.val hr
            have hpow1 : a.1 ^ (2 * r) = 1 := by
              rw [mul_comm, zpow_mul, hr', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
              exact hh2
            have hdvd := orderOf_dvd_of_zpow_eq_one' hpow1
            rw [ha_ord, show ((2 ^ j : ℕ) : ℤ) = 2 * ((2 ^ (j - 1) : ℕ) : ℤ) by
              push_cast; conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']] at hdvd
            have hdiv : ((2 ^ (j - 1) : ℕ) : ℤ) ∣ r :=
              (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
            obtain ⟨t, rfl⟩ := hdiv
            exact ⟨t, 0, by rw [← hr', zpow_zero, mul_one, zpow_mul, zpow_natCast]⟩
          · obtain ⟨r, hr⟩ := ha_gen ⟨z⁻¹ * h, hzhA⟩
            have hh_eq : h = z * a.1 ^ r := by
              have h1 : a.1 ^ r = z⁻¹ * h := congrArg Subtype.val hr
              rw [h1]; group
            have hsq : h ^ 2 = a.1 ^ (((2 + 2 ^ (j - 1) : ℕ) : ℤ) * r) := by
              calc h ^ 2 = z ^ 2 * (z⁻¹ * a.1 ^ r * z) * a.1 ^ r := by rw [hh_eq, sq, sq]; group
                _ = 1 * a.1 ^ (((1 + 2 ^ (j - 1) : ℕ) : ℤ) * r) * a.1 ^ r := by
                    rw [hz_sq, ← conj_zpow_eq, hz_act, ← zpow_natCast, ← zpow_mul]
                _ = a.1 ^ (((2 + 2 ^ (j - 1) : ℕ) : ℤ) * r) := by
                    rw [one_mul, ← zpow_add]; congr 1; push_cast; ring
            rw [hh2] at hsq
            have hdvd := orderOf_dvd_of_zpow_eq_one' hsq.symm
            rw [ha_ord] at hdvd
            have h2j : ((2 ^ j : ℕ) : ℤ) = 2 * ((2 ^ (j - 1) : ℕ) : ℤ) := by
              push_cast; conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
            have hfac : ((2 + 2 ^ (j - 1) : ℕ) : ℤ) = 2 * ((1 + 2 ^ (j - 2) : ℕ) : ℤ) := by
              push_cast; have : (2 : ℤ) ^ (j - 1) = 2 * (2 : ℤ) ^ (j - 2) := by
                conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
              linarith
            rw [h2j, hfac, mul_assoc] at hdvd
            have hdvd1 : ((2 ^ (j - 1) : ℕ) : ℤ) ∣ ((1 + 2 ^ (j - 2) : ℕ) : ℤ) * r :=
              (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
            have hcop : Nat.Coprime (2 ^ (j - 1)) (1 + 2 ^ (j - 2)) := by
              apply Nat.Coprime.pow_left
              rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
              have h2d : 2 ∣ 2 ^ (j - 2) := dvd_pow_self 2 (by omega)
              obtain ⟨q, hq⟩ := h2d; omega
            have hdvd_nat : 2 ^ (j - 1) ∣ r.natAbs := by
              have hnat : 2 ^ (j - 1) ∣ (1 + 2 ^ (j - 2)) * r.natAbs := by
                have := Int.natCast_dvd.mp hdvd1
                rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
              exact hcop.dvd_of_dvd_mul_left hnat
            have hdiv : ((2 ^ (j - 1) : ℕ) : ℤ) ∣ r := Int.natCast_dvd.mpr hdvd_nat
            obtain ⟨t, rfl⟩ := hdiv
            refine ⟨t, 1, ?_⟩
            rw [hh_eq, zpow_one, zpow_mul, zpow_natCast]
            exact (Commute.zpow_right ha_mid_comm t).eq
      have hΩ_norm : Ω.Normal := by
        constructor; intro x hx g
        rw [hΩ_iff] at hx ⊢
        exact ⟨hH_norm.conj_mem x hx.1 g, by
          have := conj_pow_eq g⁻¹ x 2; simpa [hx.2] using this⟩
      have hΩ_exp : ∀ x ∈ Ω, x ^ 2 = 1 := fun x hx => ((hΩ_iff x).mp hx).2
      have hΩ_card : Nat.card Ω = 4 := by
        let f : Fin 2 × Fin 2 → Ω := fun b =>
          ⟨(a.1 ^ (2 ^ (j - 1))) ^ b.1.1 * z ^ b.2.1, ⟨b.1.1, b.2.1, by simp⟩⟩
        have hbij : Function.Bijective f := by
          refine ⟨fun b₁ b₂ h => ?_, fun ⟨x, hx⟩ => ?_⟩
          · have heq : (a.1 ^ (2 ^ (j - 1))) ^ b₁.1.1 * z ^ b₁.2.1 =
                (a.1 ^ (2 ^ (j - 1))) ^ b₂.1.1 * z ^ b₂.2.1 := congrArg Subtype.val h
            have hb2 : b₁.2 = b₂.2 := by
              by_contra hne
              have hcases : (b₁.2.1 = 0 ∧ b₂.2.1 = 1) ∨ (b₁.2.1 = 1 ∧ b₂.2.1 = 0) := by
                have := b₁.2.2; have := b₂.2.2
                have : b₁.2.1 ≠ b₂.2.1 := fun he => hne (Fin.ext he)
                omega
              rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2, pow_zero, pow_one, mul_one] at heq
                have hzA : z ∈ A := by
                  have : z = ((a.1 ^ (2 ^ (j - 1))) ^ b₂.1.1)⁻¹ * (a.1 ^ (2 ^ (j - 1))) ^ b₁.1.1 := by
                    rw [heq]; group
                  rw [this]; exact A.mul_mem (A.inv_mem (A.pow_mem (A.pow_mem a.2 _) _)) (A.pow_mem (A.pow_mem a.2 _) _)
                exact hzA_not hzA
              · rw [h1, h2, pow_zero, pow_one, mul_one] at heq
                have hzA : z ∈ A := by
                  have : z = ((a.1 ^ (2 ^ (j - 1))) ^ b₁.1.1)⁻¹ * (a.1 ^ (2 ^ (j - 1))) ^ b₂.1.1 := by
                    rw [← heq]; group
                  rw [this]; exact A.mul_mem (A.inv_mem (A.pow_mem (A.pow_mem a.2 _) _)) (A.pow_mem (A.pow_mem a.2 _) _)
                exact hzA_not hzA
            rw [hb2] at heq
            have ha_eq := mul_right_cancel heq
            have hb1 : b₁.1 = b₂.1 := by
              by_contra hne
              have ha_ne1 : a.1 ^ (2 ^ (j - 1)) ≠ 1 := fun h1 => by
                rw [h1, orderOf_one] at ha_mid_ord; norm_num at ha_mid_ord
              have hcases : (b₁.1.1 = 0 ∧ b₂.1.1 = 1) ∨ (b₁.1.1 = 1 ∧ b₂.1.1 = 0) := by
                have := b₁.1.2; have := b₂.1.2
                have : b₁.1.1 ≠ b₂.1.1 := fun he => hne (Fin.ext he)
                omega
              rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2, pow_zero, pow_one] at ha_eq; exact ha_ne1 ha_eq.symm
              · rw [h1, h2, pow_zero, pow_one] at ha_eq; exact ha_ne1 ha_eq
            exact Prod.ext hb1 hb2
          · rcases hx with ⟨i, k, rfl⟩
            have hred : ∀ (w : G), w ^ 2 = 1 → ∀ n : ℤ, ∃ b : Fin 2, w ^ n = w ^ b.1 := by
              intro w hw n
              have hwz : w ^ (2 : ℤ) = 1 := by
                rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact hw
              have hdiv := Int.mul_ediv_add_emod n 2
              have : n % 2 = 0 ∨ n % 2 = 1 := by omega
              rcases this with h0 | h1
              · refine ⟨⟨0, by norm_num⟩, ?_⟩
                rw [← hdiv, h0, add_zero, zpow_mul, hwz, one_zpow, pow_zero]
              · refine ⟨⟨1, by norm_num⟩, ?_⟩
                rw [← hdiv, h1, zpow_add, zpow_mul, hwz, one_zpow, one_mul, zpow_one, pow_one]
            obtain ⟨b1, hb1⟩ := hred _ (pow_eq_one_of_orderOf_eq ha_mid_ord) i
            obtain ⟨b2, hb2⟩ := hred z hz_sq k
            exact ⟨(b1, b2), Subtype.ext (by dsimp only [f]; rw [hb1, hb2])⟩
        have hc := Nat.card_congr (Equiv.ofBijective f hbij)
        rw [← hc]; norm_num
      exact hno4 Ω hΩ_norm hΩ_card hΩ_exp
    -- Key Claim 2: Every g ∈ G has uOf g ∈ {1, 2^j - 1, 2^(j-1) - 1}, and both non-1 values can't coexist!
    have h2j_ge8 : 8 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
    have hmid_lt : 1 + 2 ^ (j - 1) < 2 ^ j := by
      have : 2 ^ j = 2 * 2 ^ (j - 1) := by conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      omega
    have huOf_trich : ∀ g : G, uOf g = 1 ∨ uOf g = 2 ^ j - 1 ∨ uOf g = 2 ^ (j - 1) - 1 := by
      intro g
      rcases two_pow_aut_avoid_mid hj3 (huOf_odd g) with h1 | h2 | h3 | ⟨r, hr⟩
      · left; rwa [Nat.mod_eq_of_lt (huOf_lt g)] at h1
      · right; left; rwa [Nat.mod_eq_of_lt (huOf_lt g)] at h2
      · right; right; rwa [Nat.mod_eq_of_lt (huOf_lt g)] at h3
      · exfalso
        have hu_pow_eq : uOf (g ^ (2 ^ r)) = 1 + 2 ^ (j - 1) := by
          have h1 : a.1 ^ uOf (g ^ (2 ^ r)) = a.1 ^ (1 + 2 ^ (j - 1)) := by
            rw [← huOf_eq, huOf_pow]
            exact (ha_pow_eq_iff _ _).mpr hr
          have hmod := (ha_pow_eq_iff _ _).mp h1
          rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _), Nat.mod_eq_of_lt hmid_lt] at hmod
          exact hmod
        exact hno_mid (g ^ (2 ^ r)) hu_pow_eq
    have hno_both : ∀ g₁ g₂ : G, uOf g₁ = 2 ^ j - 1 → uOf g₂ = 2 ^ (j - 1) - 1 → False := by
      intro g₁ g₂ h1 h2
      have hmul := huOf_mul g₁ g₂
      rw [h1, h2] at hmul
      have hprod : (2 ^ j - 1) * (2 ^ (j - 1) - 1) ≡ 1 + 2 ^ (j - 1) [MOD 2 ^ j] := by
        have h2a : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        have hpos1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
        have hpos2 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
        have heq : (2 ^ j - 1) * (2 ^ (j - 1) - 1) = (1 + 2 ^ (j - 1)) + 2 ^ j * (2 ^ (j - 1) - 2) := by
          zify [hpos1, hpos2, show 2 ≤ 2 ^ (j - 1) by omega]; rw [show (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) by exact_mod_cast h2a]; ring
        rw [heq]
        exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨2 ^ (j - 1) - 2, by omega⟩ |>.symm
      have h3 := hmul.trans hprod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _), Nat.mod_eq_of_lt hmid_lt] at h3
      exact hno_mid (g₁ * g₂) h3
    obtain ⟨t, _, htA⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hA_lt)
    have ht_ne1 : uOf t ≠ 1 := fun h => htA ((huOf_mem_A t).mpr (by rw [Nat.mod_eq_of_lt (by omega), h]))
    have ht_cases : uOf t = 2 ^ j - 1 ∨ uOf t = 2 ^ (j - 1) - 1 :=
      (huOf_trich t).resolve_left ht_ne1
    have hut_sq : uOf t * uOf t ≡ 1 [MOD 2 ^ j] := by
      have h2a : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      rcases ht_cases with h | h <;> rw [h]
      · have heq : (2 ^ j - 1) * (2 ^ j - 1) = 1 + 2 ^ j * (2 ^ j - 2) := by
          zify [show 1 ≤ 2 ^ j by omega, show 2 ≤ 2 ^ j by omega]; ring
        rw [heq]; exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨2 ^ j - 2, by omega⟩ |>.symm
      · have h2b : 2 ^ (j - 1) * 2 ^ (j - 1) = 2 ^ j * 2 ^ (j - 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have heq : (2 ^ (j - 1) - 1) * (2 ^ (j - 1) - 1) = 1 + 2 ^ j * (2 ^ (j - 2) - 1) := by
          have h1 : 1 ≤ 2 ^ (j - 1) := by omega
          have h2 : 1 ≤ 2 ^ (j - 2) := Nat.one_le_pow _ _ (by norm_num)
          zify [h1, h2]
          have h2a' : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := by exact_mod_cast h2a
          have h2b' : (2 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (j - 1) = (2 : ℤ) ^ j * (2 : ℤ) ^ (j - 2) := by exact_mod_cast h2b
          nlinarith
        rw [heq]; exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨2 ^ (j - 2) - 1, by omega⟩ |>.symm
    have hall_t : ∀ g : G, g ∈ Subgroup.zpowers a.1 ∨ t⁻¹ * g ∈ Subgroup.zpowers a.1 := by
      rw [← hA_eq_zp]
      intro g
      by_cases hg : g ∈ A
      · exact Or.inl hg
      · right
        have hug_ne1 : uOf g ≠ 1 := fun h => hg ((huOf_mem_A g).mpr (by rw [Nat.mod_eq_of_lt (by omega), h]))
        have hug_eq : uOf g = uOf t := by
          rcases (huOf_trich g).resolve_left hug_ne1 with h1 | h2 <;> rcases ht_cases with ht1 | ht2
          · rw [h1, ht1]
          · exact absurd ht2 (fun ht2' => hno_both g t h1 ht2')
          · exact absurd h2 (fun h2' => hno_both t g ht1 h2')
          · rw [h2, ht2]
        rw [huOf_mem_A]
        have h1 : uOf t * uOf (t⁻¹ * g) ≡ uOf g [MOD 2 ^ j] := by
          have := huOf_mul t (t⁻¹ * g); rw [mul_inv_cancel_left] at this; exact this.symm
        have h2 : uOf (t⁻¹ * g) ≡ uOf t * (uOf t * uOf (t⁻¹ * g)) [MOD 2 ^ j] := by
          rw [← mul_assoc]
          have := hut_sq.mul_right (uOf (t⁻¹ * g))
          simpa using this.symm
        have h3 := h2.trans (Nat.ModEq.mul_left (uOf t) (h1.trans (by rw [hug_eq])))
        have h4 := h3.trans hut_sq
        rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _)] at h4
        exact h4
    have ht2A : t ^ 2 ∈ A := by
      rw [huOf_mem_A]
      have h1 := (huOf_mul t t).trans hut_sq
      rw [← sq] at h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (huOf_lt _)] at h1
      exact h1
    have ht2_eq : t ^ 2 = 1 ∨ t ^ 2 = a.1 ^ (2 ^ (j - 1)) := by
      obtain ⟨r, hr⟩ := ha_gen ⟨t ^ 2, ht2A⟩
      have ht2r : t ^ 2 = a.1 ^ r := (congrArg Subtype.val hr).symm
      have hfix : t⁻¹ * a.1 ^ r * t = a.1 ^ r := by rw [← ht2r]; group
      rw [← conj_zpow_eq, huOf_eq, ← zpow_natCast, ← zpow_mul] at hfix
      have hpow1 : a.1 ^ (((uOf t : ℤ) - 1) * r) = 1 := by
        have : ((uOf t : ℤ) - 1) * r = (uOf t : ℤ) * r - r := by ring
        rw [this, zpow_sub, hfix, mul_inv_cancel]
      have hdvd := orderOf_dvd_of_zpow_eq_one' hpow1
      rw [ha_ord] at hdvd
      have hodd_fac : ∃ q : ℕ, q % 2 = 1 ∧ uOf t - 1 = 2 * q := by
        rcases ht_cases with h | h
        · refine ⟨2 ^ (j - 1) - 1, ?_, ?_⟩
          · have h2d : 2 ∣ 2 ^ (j - 1) := dvd_pow_self 2 (by omega)
            have hge : 2 ≤ 2 ^ (j - 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ j - 1 by omega))
            obtain ⟨c, hc⟩ := h2d; omega
          · have h2a : 2 ^ j = 2 * 2 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
            omega
        · refine ⟨2 ^ (j - 2) - 1, ?_, ?_⟩
          · have h2d : 2 ∣ 2 ^ (j - 2) := dvd_pow_self 2 (by omega)
            have hge : 2 ≤ 2 ^ (j - 2) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ j - 2 by omega))
            obtain ⟨c, hc⟩ := h2d; omega
          · have h2b : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
              conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
            omega
      obtain ⟨q, hq_odd, hq_eq⟩ := hodd_fac
      have hu_ge1 : 1 ≤ uOf t := by rcases ht_cases with h | h <;> omega
      have hsub_z : (uOf t : ℤ) - 1 = 2 * (q : ℤ) := by omega
      rw [hsub_z, mul_assoc, show ((2 ^ j : ℕ) : ℤ) = 2 * ((2 ^ (j - 1) : ℕ) : ℤ) by
        push_cast; conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']] at hdvd
      have hdvd1 : ((2 ^ (j - 1) : ℕ) : ℤ) ∣ (q : ℤ) * r :=
        (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
      have hcop : Nat.Coprime (2 ^ (j - 1)) q := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have hdiv_r : ((2 ^ (j - 1) : ℕ) : ℤ) ∣ r := by
        have hnat : 2 ^ (j - 1) ∣ q * r.natAbs := by
          have := Int.natCast_dvd.mp hdvd1; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hnat)
      obtain ⟨s, rfl⟩ := hdiv_r
      have hdiv := Int.mul_ediv_add_emod s 2
      have ha2jz : a.1 ^ ((2 ^ j : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq ha_ord
      have h2j_z : ((2 ^ (j - 1) : ℕ) : ℤ) * 2 = ((2 ^ j : ℕ) : ℤ) := by
        push_cast; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left; rw [ht2r, ← hdiv, h0, add_zero, ← mul_assoc, h2j_z, zpow_mul, ha2jz, one_zpow]
      · right; rw [ht2r, ← hdiv, h1, mul_add, mul_one, zpow_add, ← mul_assoc, h2j_z,
          zpow_mul, ha2jz, one_zpow, one_mul, zpow_natCast]
    have hdiv2 : 2 ^ j / 2 = 2 ^ (j - 1) := by
      have : 2 ^ j = 2 ^ (j - 1) * 2 := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      rw [this, Nat.mul_div_cancel _ (by norm_num)]
    rcases ht_cases with hkt | hkt
    · rcases ht2_eq with ht1 | hta
      · refine ⟨2 ^ j, 2 ^ j - 1, 0, a.1, t, ⟨j, hj3, rfl⟩, ha_ord, hA_eq_zp ▸ htA, hall_t,
          hkt ▸ huOf_eq t, by simpa using ht1, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨2 ^ j, 2 ^ j - 1, 2 ^ j / 2, a.1, t, ⟨j, hj3, rfl⟩, ha_ord, hA_eq_zp ▸ htA, hall_t,
          hkt ▸ huOf_eq t, by rw [hdiv2]; exact hta, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rcases ht2_eq with ht1 | hta
      · refine ⟨2 ^ j, 2 ^ j / 2 - 1, 0, a.1, t, ⟨j, hj3, rfl⟩, ha_ord, hA_eq_zp ▸ htA, hall_t,
          by rw [hdiv2, ← hkt]; exact huOf_eq t, by simpa using ht1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · -- Semidihedral with t^2 = a^(2^(j-1)): replace t by t' = t * a!
        let t' : G := t * a.1
        have ht'_not : t' ∉ Subgroup.zpowers a.1 := by
          rw [← hA_eq_zp]; intro h
          have : t = t' * a.1⁻¹ := by dsimp only [t']; group
          exact htA (this ▸ A.mul_mem h (A.inv_mem a.2))
        have hall_t' : ∀ g : G, g ∈ Subgroup.zpowers a.1 ∨ t'⁻¹ * g ∈ Subgroup.zpowers a.1 := by
          intro g
          rcases hall_t g with hg | htg
          · exact Or.inl hg
          · right
            have : t'⁻¹ * g = a.1⁻¹ * (t⁻¹ * g) := by dsimp only [t']; group
            rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers a.1)) htg
        have ht'_act : t'⁻¹ * a.1 * t' = a.1 ^ (2 ^ j / 2 - 1) := by
          calc t'⁻¹ * a.1 * t' = a.1⁻¹ * (t⁻¹ * a.1 * t) * a.1 := by dsimp only [t']; group
            _ = a.1⁻¹ * a.1 ^ (2 ^ (j - 1) - 1) * a.1 := by rw [huOf_eq t, hkt]
            _ = a.1 ^ (2 ^ j / 2 - 1) := by
                rw [hdiv2]
                have hc : a.1 ^ (2 ^ (j - 1) - 1) * a.1 = a.1 * a.1 ^ (2 ^ (j - 1) - 1) :=
                  ((Commute.refl a.1).pow_left _).eq
                calc a.1⁻¹ * a.1 ^ (2 ^ (j - 1) - 1) * a.1
                    = a.1⁻¹ * (a.1 ^ (2 ^ (j - 1) - 1) * a.1) := by rw [mul_assoc]
                  _ = a.1⁻¹ * (a.1 * a.1 ^ (2 ^ (j - 1) - 1)) := by rw [hc]
                  _ = a.1 ^ (2 ^ (j - 1) - 1) := by group
        have ht'_sq : t' ^ 2 = 1 := by
          calc t' ^ 2 = t ^ 2 * (t⁻¹ * a.1 * t) * a.1 := by dsimp only [t']; rw [sq, sq]; group
            _ = a.1 ^ (2 ^ (j - 1)) * a.1 ^ (2 ^ (j - 1) - 1) * a.1 := by rw [hta, huOf_eq t, hkt]
            _ = a.1 ^ (2 ^ (j - 1) + (2 ^ (j - 1) - 1) + 1) := by rw [← pow_add, ← pow_succ]
            _ = a.1 ^ (2 ^ j) := by
                congr 1
                have : 2 ^ j = 2 * 2 ^ (j - 1) := by
                  conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
                omega
            _ = 1 := pow_eq_one_of_orderOf_eq ha_ord
        refine ⟨2 ^ j, 2 ^ j / 2 - 1, 0, a.1, t', ⟨j, hj3, rfl⟩, ha_ord, ht'_not, hall_t',
          ht'_act, by simpa using ht'_sq, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

end Gorenstein5410

end BerkovichOuterOrder
