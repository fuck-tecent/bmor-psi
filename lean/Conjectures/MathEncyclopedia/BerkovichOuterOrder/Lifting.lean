import Conjectures.MathEncyclopedia.BerkovichOuterOrder.Centralizer

/-!
# Section 4 & Elementary Classification of `p`-Groups with Cyclic Normal Abelian Subgroups

Original formalization of Section 4 of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (arXiv:2611.29482)
— Lemmas 4.1 (`inner_lift`), 4.2 (`lift_transvection`), and 4.3 (`transfer`) —
together with a self-contained elementary proof of Gorenstein Theorem 5.4.10(i)
for both odd primes (Lemma 5.1, `plane`) and `p = 2` (dihedral / semidihedral /
generalized quaternion classification).
-/

namespace BerkovichOuterOrder

open scoped BigOperators

private lemma subgroup_eq_of_le_of_card_ge {G : Type} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) : H = K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hne
  have hlt : H < K := lt_of_le_of_ne hle hne
  have hlt_c : Fintype.card H < Fintype.card K :=
    Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  omega

namespace MaxElemAbelian

variable {p : ℕ} {P : Type} [Group P] (S : MaxElemAbelian p P)

/-! ### Lemma 4.1 (`inner_lift`) -/

/-- Lemma 4.1: For odd `p`, if `E` is saturated and `MulAut.conj y` induces the identity on `P/E`
    and acts on `E` as `1 + s` with `s^2 = 0`, then `y ∈ D = C_P(E)`. -/
lemma inner_lift [Fact p.Prime] [Finite P]
    (hodd : p ≠ 2) (hP : IsPGroup p P) (hsat : S.IsSaturated)
    (y : P) (hy_cent : (y : P ⧸ S.E) ∈ Subgroup.center (P ⧸ S.E))
    (hs2 : ∀ x : EMod S,
      S.conjRep.act (y : P ⧸ S.E) (S.conjRep.act (y : P ⧸ S.E) x) -
        2 • S.conjRep.act (y : P ⧸ S.E) x + x = 0) :
    y ∈ S.D := by
  have hp : p.Prime := Fact.out
  have hG_p : IsPGroup p (P ⧸ S.E) := hP.to_quotient S.E
  -- Actually note: if we apply iterate_aut_pow_prime to α = MulAut.conj y⁻¹ (which conjugates by y on right!),
  -- we get y^p ∈ Z(P)!
  have hyp_Z : y ^ p ∈ S.Z := by
    let α : MulAut P := MulAut.conj y⁻¹
    have hα_apply : ∀ g : P, α g = y⁻¹ * g * y := fun g => by
      simp [α, MulAut.conj_apply]
    have hE_inv : ∀ e ∈ S.E, α e ∈ S.E := fun e he => by
      rw [hα_apply]
      have := S.hnorm.conj_mem e he y⁻¹; simpa [mul_assoc] using this
    let s : S.E →* S.E :=
      { toFun := fun e => S.ofE (S.conjRep.act (y : P ⧸ S.E) (S.toE e) - S.toE e)
        map_one' := by simp
        map_mul' := fun a b => by
          rw [S.toE_mul, map_add]
          have : S.conjRep.act (y : P ⧸ S.E) (S.toE a) + S.conjRep.act (y : P ⧸ S.E) (S.toE b) -
              (S.toE a + S.toE b) =
            (S.conjRep.act (y : P ⧸ S.E) (S.toE a) - S.toE a) +
            (S.conjRep.act (y : P ⧸ S.E) (S.toE b) - S.toE b) := by abel
          rw [this, S.ofE_add] }
    have hs : ∀ e : S.E, α e.1 = e.1 * (s e).1 := by
      intro e
      rw [hα_apply]
      change y⁻¹ * e.1 * y = e.1 * (S.ofE (S.conjRep.act (y : P ⧸ S.E) (S.toE e) - S.toE e)).1
      rw [S.conjRep_act_mk, sub_eq_add_neg, S.ofE_add, S.ofE_neg, S.ofE_toE, S.ofE_toE]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      have hc := S.hcomm e.1 e.2 (y⁻¹ * e.1 * y) (hE_inv e.1 e.2 |> fun h => by rwa [hα_apply] at h)
      calc y⁻¹ * e.1 * y = (y⁻¹ * e.1 * y) * (e.1 * e.1⁻¹) := by group
        _ = (y⁻¹ * e.1 * y * e.1) * e.1⁻¹ := by group
        _ = (e.1 * (y⁻¹ * e.1 * y)) * e.1⁻¹ := by rw [← hc]
        _ = e.1 * ((y⁻¹ * e.1 * y) * e.1⁻¹) := by group
    have hs2' : ∀ e : S.E, s (s e) = 1 := by
      intro e
      change S.ofE (S.conjRep.act (y : P ⧸ S.E) (S.toE (S.ofE (S.conjRep.act (y : P ⧸ S.E) (S.toE e) - S.toE e))) -
        S.toE (S.ofE (S.conjRep.act (y : P ⧸ S.E) (S.toE e) - S.toE e))) = 1
      rw [S.toE_ofE, map_sub]
      have h0 := hs2 (S.toE e)
      have heq : S.conjRep.act (y : P ⧸ S.E) (S.conjRep.act (y : P ⧸ S.E) (S.toE e)) -
          S.conjRep.act (y : P ⧸ S.E) (S.toE e) -
          (S.conjRep.act (y : P ⧸ S.E) (S.toE e) - S.toE e) =
        S.conjRep.act (y : P ⧸ S.E) (S.conjRep.act (y : P ⧸ S.E) (S.toE e)) -
          2 • S.conjRep.act (y : P ⧸ S.E) (S.toE e) + S.toE e := by
        rw [two_smul]; abel
      rw [heq, h0]; rfl
    have hquot : ∀ g : P, g⁻¹ * α g ∈ S.E := by
      intro g
      rw [hα_apply]
      have hq : (g : P ⧸ S.E) = ((y⁻¹ * g * y : P) : P ⧸ S.E) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        have hc := Subgroup.mem_center_iff.mp hy_cent (g : P ⧸ S.E)
        calc (g : P ⧸ S.E) = (y : P ⧸ S.E)⁻¹ * ((y : P ⧸ S.E) * (g : P ⧸ S.E)) := by group
          _ = (y : P ⧸ S.E)⁻¹ * ((g : P ⧸ S.E) * (y : P ⧸ S.E)) := by rw [hc]
          _ = (y : P ⧸ S.E)⁻¹ * (g : P ⧸ S.E) * (y : P ⧸ S.E) := by group
      exact QuotientGroup.eq.mp hq
    have hpow := iterate_aut_pow_prime hp hodd α S.E hE_inv S.hexp s hs hs2' hquot
    rw [Z, Subgroup.mem_center_iff]
    intro g
    have h1 : (α ^ p) g = g := congrArg (fun f : MulAut P => f g) hpow
    have h2 : (α ^ p) g = (y ^ p)⁻¹ * g * y ^ p := by
      have hp_eq : α ^ p = MulAut.conj (y⁻¹ ^ p) :=
        (map_pow (MulAut.conj (G := P)) y⁻¹ p).symm
      rw [hp_eq, MulAut.conj_apply, inv_pow, inv_inv]
    rw [h2] at h1
    calc g * y ^ p = y ^ p * ((y ^ p)⁻¹ * g * y ^ p) := by group
      _ = y ^ p * g := by rw [h1]
  -- Case split: D = E vs E < D!
  by_cases hDE : S.D = S.E
  · have hYEZ := S.prop_free_of_D_eq_E hP hsat hDE
    have hh0 := (S.prop_free hP hsat hYEZ).1
    by_contra hyD
    have hyE : y ∉ S.E := hDE ▸ hyD
    have hyq : (y : P ⧸ S.E) ≠ 1 := fun h => hyE ((QuotientGroup.eq_one_iff y).mp h)
    have hntE : Nontrivial (EMod S) := by
      have hntP : Nontrivial P := ⟨⟨y, 1, fun h => hyE (h ▸ S.E.one_mem)⟩⟩
      obtain ⟨z, hzZ, hzord⟩ := exists_central_order_p hP
      have hzE := S.mem_E_of_mem_center_pow_eq_one hzZ (hzord ▸ pow_orderOf_eq_one z)
      exact ⟨⟨S.toE ⟨z, hzE⟩, 0, fun h => by
        have : z = 1 := congrArg (fun u => (S.ofE u).1) h
        rw [this, orderOf_one] at hzord; exact hp.ne_one hzord.symm⟩⟩
    obtain ⟨m, hm⟩ := free_sq_sub_one_ne_zero hodd hG_p S.conjRep hh0 hyq
    exact hm (hs2 m)
  · have hD_gt : S.E < S.D := lt_of_le_of_ne S.E_le_D (Ne.symm hDE)
    obtain ⟨_, _, _, hsat_imp⟩ := S.pow_hom_on_Y (Or.inl hodd)
    have hb_le : bVal S.conjRep ≤ 0 := (hsat_imp hsat).1
    obtain ⟨_, _, _, hYpZ, _, _, _, ⟨_, _, _, _, _, _, _, hfree_x⟩⟩ :=
      S.prop_structure hP hsat hD_gt hb_le
    obtain ⟨j, hjY, hjp⟩ := hYpZ (y ^ p) hyp_Z
    let q : P ⧸ S.E := (y * j⁻¹ : P)
    -- q acts on EMod S the same as y, because j ∈ Y ≤ D centralizes E!
    have hq_act : S.conjRep.act q = S.conjRep.act (y : P ⧸ S.E) := by
      ext x
      simp only [q, S.conjRep_act_mk]
      apply congrArg S.toE; ext
      have hje : (S.ofE x).1 * j = j * (S.ofE x).1 := hjY.1 (S.ofE x).1 (S.ofE x).2
      have h1 : (y * j⁻¹)⁻¹ * (S.ofE x).1 * (y * j⁻¹) = j * (y⁻¹ * (S.ofE x).1 * y) * j⁻¹ := by
        group
      have hye : y⁻¹ * (S.ofE x).1 * y ∈ S.E := by
        have := S.hnorm.conj_mem (S.ofE x).1 (S.ofE x).2 y⁻¹; simpa [mul_assoc] using this
      have hc := hjY.1 _ hye
      change (y * j⁻¹)⁻¹ * (S.ofE x).1 * (y * j⁻¹) = y⁻¹ * (S.ofE x).1 * y
      rw [h1, ← hc]; group
    -- q^p = 1 since yE, jE are central in G and y^p = j^p!
    have hqp : q ^ p = 1 := by
      have hj_cent : (j : P ⧸ S.E) ∈ Subgroup.center (P ⧸ S.E) := hjY.2
      have hcomm : Commute (y : P ⧸ S.E) ((j⁻¹ : P) : P ⧸ S.E) :=
        (Subgroup.mem_center_iff.mp hy_cent _).symm
      change ((y * j⁻¹ : P) : P ⧸ S.E) ^ p = 1
      rw [QuotientGroup.mk_mul, hcomm.mul_pow, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow,
        inv_pow, ← QuotientGroup.mk_mul, hjp, mul_inv_cancel]
      rfl
    by_contra hyD
    have hq_notS : q ∉ S.D.map (QuotientGroup.mk' S.E) := by
      rintro ⟨d, hdD, hdq⟩
      have he : d⁻¹ * (y * j⁻¹) ∈ S.E := QuotientGroup.eq.mp hdq
      have hy_eq : y = d * (d⁻¹ * (y * j⁻¹)) * j := by group
      exact hyD (hy_eq ▸ S.D.mul_mem (S.D.mul_mem hdD (S.E_le_D he)) hjY.1)
    have hq_ne1 : q ≠ 1 := fun h => hq_notS (h ▸ Subgroup.one_mem _)
    have hq_ord : orderOf q = p := by
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqp) with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hq_ne1
      · exact hp'
    have hh0_q : hVal (S.conjRep.restrict (Subgroup.zpowers q)) = 0 := hfree_x q hq_ord hq_notS
    have hntE : Nontrivial (EMod S) := by
      have hntP : Nontrivial P := ⟨⟨y, 1, fun h => hyD (h ▸ S.D.one_mem)⟩⟩
      obtain ⟨z, hzZ, hzord⟩ := exists_central_order_p hP
      have hzE := S.mem_E_of_mem_center_pow_eq_one hzZ (hzord ▸ pow_orderOf_eq_one z)
      exact ⟨⟨S.toE ⟨z, hzE⟩, 0, fun h => by
        have : z = 1 := congrArg (fun u => (S.ofE u).1) h
        rw [this, orderOf_one] at hzord; exact hp.ne_one hzord.symm⟩⟩
    obtain ⟨m, hm⟩ := free_sq_sub_one_ne_zero hodd (hG_p.to_subgroup _)
      (S.conjRep.restrict (Subgroup.zpowers q)) hh0_q
      (g := ⟨q, Subgroup.mem_zpowers q⟩) (fun h => hq_ne1 (congrArg Subtype.val h))
    have hm' : S.conjRep.act q (S.conjRep.act q m) - 2 • S.conjRep.act q m + m ≠ 0 := hm
    rw [hq_act] at hm'
    exact hm' (hs2 m)

/-! ### Lemma 4.2 (`lift_transvection`) -/

/-- Construct an automorphism `g ↦ g * δ(g)` from a derivation `δ : P → E` whose restriction to `E`
    satisfies `s^2 = 0`. -/
noncomputable def autOfDer [Fact p.Prime] [Finite P]
    (δ : P → EMod S) (hδ : δ ∈ Der (S.conjRep.inflate (QuotientGroup.mk' S.E)))
    (hs2 : ∀ e : S.E, δ (S.ofE (δ e.1)).1 = 0) :
    { α : MulAut P // ∀ g : P, α g = g * (S.ofE (δ g)).1 } := by
  let toF : P → P := fun g => g * (S.ofE (δ g)).1
  have hmul : ∀ g h : P, toF (g * h) = toF g * toF h := by
    intro g h
    simp only [toF, hδ g h, ofE_add, Subgroup.coe_mul]
    change g * h * ((S.ofE (S.conjRep.act (h : P ⧸ S.E) (δ g))).1 * (S.ofE (δ h)).1) = _
    rw [S.conjRep_act_mk, S.ofE_toE]
    group
  have hinj : Function.Injective toF := by
    intro a b hab
    have hq : (a : P ⧸ S.E) = (b : P ⧸ S.E) := by
      have ha : (toF a : P ⧸ S.E) = (a : P ⧸ S.E) := by
        simp only [toF, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one]
      have hb : (toF b : P ⧸ S.E) = (b : P ⧸ S.E) := by
        simp only [toF, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one]
      rw [← ha, hab, hb]
    have he : a⁻¹ * b ∈ S.E := QuotientGroup.eq.mp hq
    have h1 : toF (a⁻¹ * b) = 1 := by
      have hmul' : toF a * toF (a⁻¹ * b) = toF a * 1 := by
        rw [← hmul, mul_inv_cancel_left, mul_one, hab]
      exact mul_left_cancel hmul'
    -- So e * δ(e) = 1 where e = a⁻¹ * b ∈ E!
    let e : S.E := ⟨a⁻¹ * b, he⟩
    have he_eq : e.1 * (S.ofE (δ e.1)).1 = 1 := h1
    have hδ_add : ∀ x y : S.E, δ (x.1 * y.1) = δ x.1 + δ y.1 := by
      intro x y
      have h := hδ x.1 y.1
      have hy1 : (y.1 : P ⧸ S.E) = 1 := (QuotientGroup.eq_one_iff y.1).mpr y.2
      change δ (x.1 * y.1) = S.conjRep.act (y.1 : P ⧸ S.E) (δ x.1) + δ y.1 at h
      rw [hy1, S.conjRep.act_one_apply] at h
      exact h
    have hδe0 : δ e.1 = 0 := by
      have h0 : δ (e.1 * (S.ofE (δ e.1)).1) = 0 := by rw [he_eq]; exact der_one _ hδ
      rw [hδ_add e (S.ofE (δ e.1)), hs2 e, add_zero] at h0
      exact h0
    rw [hδe0, ofE_zero, Subgroup.coe_one, mul_one] at he_eq
    exact inv_mul_eq_one.mp he_eq
  have hbij : Function.Bijective toF := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have h1 : toF 1 = 1 := by simp [toF, der_one _ hδ]
  let homF : P →* P := { toFun := toF, map_one' := h1, map_mul' := hmul }
  exact ⟨MulEquiv.ofBijective homF hbij, fun _ => rfl⟩

/-- Lemma 4.2: Assuming `E` is saturated and `b_G(E) ≤ 0`, every `G`-equivariant linear map
    `s : E → V` vanishing on `V` extends to a derivation `δ : P → E`, yielding an automorphism
    `α(g) = g * δ(g)` inducing the identity on `P/E` and `1 + s` on `E`. -/
lemma lift_transvection [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) (hsat : S.IsSaturated) (hb_le : bVal S.conjRep ≤ 0)
    (s : EMod S →ₗ[ZMod p] EMod S)
    (hsV : ∀ x, s x ∈ S.conjRep.fixed)
    (hsequiv : ∀ g : P ⧸ S.E, ∀ x : EMod S, s (S.conjRep.act g x) = s x)
    (hs_kerV : ∀ v ∈ S.conjRep.fixed, s v = 0) :
    ∃ (δ : P → EMod S) (hδ : δ ∈ Der (S.conjRep.inflate (QuotientGroup.mk' S.E))),
      (∀ e : S.E, δ e.1 = s (S.toE e)) ∧
      ∃ α : MulAut P, ∀ g : P, α g = g * (S.ofE (δ g)).1 := by
  have hp : p.Prime := Fact.out
  have hG_p : IsPGroup p (P ⧸ S.E) := hP.to_quotient S.E
  have hsW : ∀ x ∈ S.conjRep.commSub, s x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, g, rfl⟩; rw [map_sub, hsequiv, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have hs2 : ∀ x, s (s x) = 0 := fun x => hs_kerV (s x) (hsV x)
  by_cases hDE : S.D = S.E
  · have hYEZ := S.prop_free_of_D_eq_E hP hsat hDE
    obtain ⟨_, _, _, _, hlift⟩ := S.prop_free hP hsat hYEZ
    obtain ⟨χ, hχV, hχE, α, hα⟩ := hlift s hsV hsW hs2
    let δ : P → EMod S := fun g => S.toE ⟨χ g, (hχV g).2⟩
    have hδ : δ ∈ Der (S.conjRep.inflate (QuotientGroup.mk' S.E)) := by
      intro g₁ g₂
      change S.toE ⟨χ (g₁ * g₂), _⟩ = S.conjRep.act (g₂ : P ⧸ S.E) (S.toE ⟨χ g₁, _⟩) + S.toE ⟨χ g₂, _⟩
      have hfix : S.conjRep.act (g₂ : P ⧸ S.E) (S.toE ⟨χ g₁, (hχV g₁).2⟩) = S.toE ⟨χ g₁, (hχV g₁).2⟩ :=
        ((S.mem_fixed_conjRep_iff (S.toE ⟨χ g₁, (hχV g₁).2⟩)).mpr (hχV g₁).1) (g₂ : P ⧸ S.E)
      rw [hfix, ← S.toE_mul]
      congr 1; ext; exact map_mul χ g₁ g₂
    refine ⟨δ, hδ, fun e => ?_, α, fun g => hα g⟩
    apply S.ofE_injective
    ext; exact hχE e
  · have hD_gt : S.E < S.D := lt_of_le_of_ne S.E_le_D (Ne.symm hDE)
    obtain ⟨_, hD_ab, hb0, _, _, _, _, ⟨U, hU_S, hU_cent, hU_card, hbU, hN_Y, hN_pow, _⟩⟩ :=
      S.prop_structure hP hsat hD_gt hb_le
    let N : Subgroup P := U.comap (QuotientGroup.mk' S.E)
    -- Pick a ∈ N \ E (lift of generator of U)
    have hU_nt : Nontrivial U := (Finite.one_lt_card_iff_nontrivial).mp (by rw [hU_card]; exact hp.one_lt)
    obtain ⟨⟨u0, hu0⟩, hu0_ne⟩ := exists_ne (1 : U)
    have hu0_ord : orderOf u0 = p := by
      have hdvd : orderOf (⟨u0, hu0⟩ : U) ∣ Nat.card U := orderOf_dvd_natCard _
      rw [hU_card, ← Subgroup.orderOf_coe] at hdvd
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h1)) hu0_ne
      · exact hp'
    obtain ⟨a, ha_mk⟩ := QuotientGroup.mk_surjective u0
    have haN : a ∈ N := by change (a : P ⧸ S.E) ∈ U; rw [ha_mk]; exact hu0
    have hU_eq_zp : U = Subgroup.zpowers u0 := by
      apply (subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu0) (by
        rw [hU_card, Nat.card_zpowers, hu0_ord])).symm
    -- Every element of N is uniquely a^i * e with i : Fin p and e ∈ E!
    have hN_rep : ∀ x : N, ∃! ie : Fin p × S.E, x.1 = a ^ ie.1.1 * ie.2.1 := by
      intro x
      have hxU : (x.1 : P ⧸ S.E) ∈ Subgroup.zpowers u0 := hU_eq_zp ▸ x.2
      rcases hxU with ⟨k, hk⟩
      have hk' : u0 ^ k = (x.1 : P ⧸ S.E) := hk
      have hpZ_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      let i : Fin p := ⟨(k % (p : ℤ)).toNat, by
        have := Int.emod_lt_of_pos k hpZ_pos
        have := Int.emod_nonneg k hpZ_pos.ne'; omega⟩
      have hui : u0 ^ i.1 = u0 ^ k := by
        have hdiv := Int.mul_ediv_add_emod k (p : ℤ)
        have hnn := Int.emod_nonneg k hpZ_pos.ne'
        have hcast : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
        have hu0p : u0 ^ (p : ℤ) = 1 := by rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq hu0_ord
        conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hu0p, one_zpow, one_mul, ← hcast, zpow_natCast]
      have hq : ((a ^ i.1 : P) : P ⧸ S.E) = (x.1 : P ⧸ S.E) := by
        rw [QuotientGroup.mk_pow, ha_mk, hui, hk']
      have he : (a ^ i.1)⁻¹ * x.1 ∈ S.E := QuotientGroup.eq.mp hq
      refine ⟨(i, ⟨(a ^ i.1)⁻¹ * x.1, he⟩), by group, ?_⟩
      rintro ⟨i', e'⟩ h'
      have hq' : u0 ^ i'.1 = u0 ^ i.1 := by
        have h1 : ((a ^ i'.1 * e'.1 : P) : P ⧸ S.E) = (x.1 : P ⧸ S.E) := congrArg _ h'.symm
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, ha_mk,
          (QuotientGroup.eq_one_iff _).mpr e'.2, mul_one] at h1
        rw [h1, hui, hk']
      have hi_eq : i' = i := by
        have hpow_inj : ∀ a b : Fin p, u0 ^ a.1 = u0 ^ b.1 → a = b := by
          intro a b hab
          wlog hle : a.1 ≤ b.1 generalizing a b
          · exact (this b a hab.symm (by omega)).symm
          have hsub : u0 ^ (b.1 - a.1) = 1 := by
            have : u0 ^ a.1 * u0 ^ (b.1 - a.1) = u0 ^ a.1 * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hab.symm
            exact mul_left_cancel this
          have hdvd : p ∣ b.1 - a.1 := by
            have h1 := orderOf_dvd_of_pow_eq_one hsub
            rwa [hu0_ord] at h1
          have h0 : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact Fin.ext (by omega)
        exact hpow_inj i' i hq'
      subst hi_eq
      have he_eq : e'.1 = (a ^ i.1)⁻¹ * x.1 := by
        have : a ^ i.1 * e'.1 = x.1 := h'.symm
        calc e'.1 = (a ^ i.1)⁻¹ * (a ^ i.1 * e'.1) := by group
          _ = (a ^ i.1)⁻¹ * x.1 := by rw [this]
      exact Prod.ext rfl (Subtype.ext he_eq)
    -- Define dN : N → EMod S sending a^i * e ↦ s(e)
    have hN_ab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := fun x hx y hy =>
      hD_ab x (hN_Y hx).1 y (hN_Y hy).1
    have hapV : a ^ p ∈ S.V := hN_pow a haN
    have hs_ap : s (S.toE ⟨a ^ p, hapV.2⟩) = 0 :=
      hs_kerV _ ((S.mem_fixed_conjRep_iff _).mpr hapV.1)
    let dN : Der ((S.conjRep.inflate (QuotientGroup.mk' S.E)).restrict N) :=
      { val := fun x => s (S.toE (Classical.choose (hN_rep x).exists).2)
        property := fun x y => by
          -- N acts trivially on EMod S!
          have hy_act : ((S.conjRep.inflate (QuotientGroup.mk' S.E)).restrict N).act y = LinearMap.id := by
            ext z
            change S.conjRep.act (y.1 : P ⧸ S.E) z = z
            rw [S.conjRep_act_mk]
            apply congrArg S.toE; ext
            have hc := (hN_Y y.2).1 (S.ofE z).1 (S.ofE z).2
            calc y.1⁻¹ * (S.ofE z).1 * y.1 = y.1⁻¹ * (y.1 * (S.ofE z).1) := by rw [mul_assoc, hc]
              _ = (S.ofE z).1 := by group
          dsimp only
          rw [hy_act, LinearMap.id_apply]
          set ie1 := Classical.choose (hN_rep x).exists
          set ie2 := Classical.choose (hN_rep y).exists
          have hx_eq : x.1 = a ^ ie1.1.1 * ie1.2.1 := Classical.choose_spec (hN_rep x).exists
          have hy_eq : y.1 = a ^ ie2.1.1 * ie2.2.1 := Classical.choose_spec (hN_rep y).exists
          have hcomm_e : ie1.2.1 * a ^ ie2.1.1 = a ^ ie2.1.1 * ie1.2.1 :=
            hN_ab _ (S.E_le_Y ie1.2.2 |> fun _ => by change (ie1.2.1 : P ⧸ S.E) ∈ U; rw [(QuotientGroup.eq_one_iff _).mpr ie1.2.2]; exact U.one_mem)
              _ (N.pow_mem haN _)
          have hprod : (x * y).1 = a ^ (ie1.1.1 + ie2.1.1) * (ie1.2.1 * ie2.2.1) := by
            change x.1 * y.1 = _
            rw [hx_eq, hy_eq, pow_add]
            calc a ^ ie1.1.1 * ie1.2.1 * (a ^ ie2.1.1 * ie2.2.1)
                = a ^ ie1.1.1 * (ie1.2.1 * a ^ ie2.1.1) * ie2.2.1 := by group
              _ = a ^ ie1.1.1 * (a ^ ie2.1.1 * ie1.2.1) * ie2.2.1 := by rw [hcomm_e]
              _ = a ^ ie1.1.1 * a ^ ie2.1.1 * (ie1.2.1 * ie2.2.1) := by group
          by_cases hlt : ie1.1.1 + ie2.1.1 < p
          · have huniq : Classical.choose (hN_rep (x * y)).exists =
                (⟨ie1.1.1 + ie2.1.1, hlt⟩, ie1.2 * ie2.2) :=
              (hN_rep (x * y)).unique (Classical.choose_spec (hN_rep (x * y)).exists) hprod
            rw [huniq, S.toE_mul, map_add]
          · have hge : p ≤ ie1.1.1 + ie2.1.1 := by omega
            have hlt' : ie1.1.1 + ie2.1.1 - p < p := by omega
            have hprod' : (x * y).1 = a ^ (ie1.1.1 + ie2.1.1 - p) * (a ^ p * (ie1.2.1 * ie2.2.1)) := by
              calc (x * y).1 = a ^ (ie1.1.1 + ie2.1.1) * (ie1.2.1 * ie2.2.1) := hprod
                _ = a ^ ((ie1.1.1 + ie2.1.1 - p) + p) * (ie1.2.1 * ie2.2.1) := by
                    rw [Nat.sub_add_cancel hge]
                _ = a ^ (ie1.1.1 + ie2.1.1 - p) * (a ^ p * (ie1.2.1 * ie2.2.1)) := by
                    rw [pow_add, mul_assoc]
            have huniq : Classical.choose (hN_rep (x * y)).exists =
                (⟨ie1.1.1 + ie2.1.1 - p, hlt'⟩, ⟨a ^ p, hapV.2⟩ * (ie1.2 * ie2.2)) :=
              (hN_rep (x * y)).unique (Classical.choose_spec (hN_rep (x * y)).exists) hprod'
            rw [huniq, S.toE_mul, S.toE_mul, map_add, map_add, hs_ap, zero_add] }
    have hdN_E : ∀ (e : S.E), dN.1 ⟨e.1, by
        change (e.1 : P ⧸ S.E) ∈ U; rw [(QuotientGroup.eq_one_iff e.1).mpr e.2]; exact U.one_mem⟩ =
        s (S.toE e) := by
      intro e
      have huniq : Classical.choose (hN_rep ⟨e.1, by
          change (e.1 : P ⧸ S.E) ∈ U; rw [(QuotientGroup.eq_one_iff e.1).mpr e.2]; exact U.one_mem⟩).exists =
          (⟨0, hp.pos⟩, e) :=
        (hN_rep ⟨e.1, by
          change (e.1 : P ⧸ S.E) ∈ U; rw [(QuotientGroup.eq_one_iff e.1).mpr e.2]; exact U.one_mem⟩).unique
          (Classical.choose_spec (hN_rep _).exists) (by simp)
      change s (S.toE (Classical.choose (hN_rep _).exists).2) = s (S.toE e)
      rw [huniq]
    have heq_b : bVal (S.conjRep.restrict U) =
        (Nat.card ((P ⧸ S.E) ⧸ U) : ℤ) * bVal S.conjRep := by
      rw [hbU, hb0, mul_zero]
    have hequiv_N : ∀ (r u : P) (hu : (QuotientGroup.mk' S.E) u = 1),
        dN.1 ⟨r⁻¹ * u * r, by
          change ((r⁻¹ * u * r : P) : P ⧸ S.E) ∈ U
          have hu' : (u : P ⧸ S.E) = 1 := hu
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hu']
          simp [U.one_mem]⟩ =
          S.conjRep.act (r : P ⧸ S.E) (dN.1 ⟨u, by
            change (u : P ⧸ S.E) ∈ U
            have hu' : (u : P ⧸ S.E) = 1 := hu
            rw [hu']; exact U.one_mem⟩) := by
      intro r u hu
      have huE : u ∈ S.E := (QuotientGroup.eq_one_iff u).mp hu
      have hconjE : r⁻¹ * u * r ∈ S.E := by
        have := S.hnorm.conj_mem u huE r⁻¹; simpa [mul_assoc] using this
      rw [hdN_E ⟨r⁻¹ * u * r, hconjE⟩, hdN_E ⟨u, huE⟩]
      have h1 : S.toE ⟨r⁻¹ * u * r, hconjE⟩ = S.conjRep.act (r : P ⧸ S.E) (S.toE ⟨u, huE⟩) :=
        (S.conjRep_act_mk r (S.toE ⟨u, huE⟩)).symm
      rw [h1, hsequiv, (hsV (S.toE ⟨u, huE⟩)) (r : P ⧸ S.E)]
    obtain ⟨δ, hδ_der, hδ_ker⟩ := extend_der hG_p S.conjRep (QuotientGroup.mk' S.E)
      QuotientGroup.mk_surjective U heq_b dN hequiv_N
    have hδE : ∀ e : S.E, δ e.1 = s (S.toE e) := fun e => by
      have hu : (QuotientGroup.mk' S.E) e.1 = 1 := (QuotientGroup.eq_one_iff e.1).mpr e.2
      rw [hδ_ker e.1 hu, hdN_E e]
    obtain ⟨α, hα⟩ := S.autOfDer δ hδ_der (fun e => by rw [hδE, hδE, S.toE_ofE, hs2])
    exact ⟨δ, hδ_der, hδE, α, hα⟩

/-! ### Lemma 4.3 (`transfer`) -/

/-- Lemma 4.3(i)–(iv): Transfer consequences under Proposition 3.4 hypotheses. -/
lemma transfer_lemmas [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0)
    (U : Subgroup (P ⧸ S.E))
    (hU_S : U ≤ S.D.map (QuotientGroup.mk' S.E))
    (hU_cent : U ≤ Subgroup.center (P ⧸ S.E))
    (hU_card : Nat.card U = p)
    (hbU : bVal (S.conjRep.restrict U) = 0) :
    let W := S.conjRep.commSub
    let N := U.comap (QuotientGroup.mk' S.E)
    -- (i) V ≤ W
    S.conjRep.fixed ≤ W ∧
    -- (ii) Every derivation G → E lands in W
    (∀ c ∈ Der S.conjRep, ∀ g : P ⧸ S.E, c g ∈ W) ∧
    -- (ii-cor) [P, N] ≤ W
    (∀ g : P, ∀ (y : P) (hy : y ∈ N), S.toE ⟨g⁻¹ * y⁻¹ * g * y, by
      have hgy : ((g⁻¹ * y⁻¹ * g * y : P) : P ⧸ S.E) = 1 := by
        have hyc : (g : P ⧸ S.E) * (y : P ⧸ S.E) = (y : P ⧸ S.E) * (g : P ⧸ S.E) :=
          Subgroup.mem_center_iff.mp (hU_cent hy) (g : P ⧸ S.E)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        calc (g : P ⧸ S.E)⁻¹ * (y : P ⧸ S.E)⁻¹ * (g : P ⧸ S.E) * (y : P ⧸ S.E)
            = (g : P ⧸ S.E)⁻¹ * (y : P ⧸ S.E)⁻¹ * ((y : P ⧸ S.E) * (g : P ⧸ S.E)) := by
                rw [mul_assoc _ (g : P ⧸ S.E), hyc]
          _ = 1 := by group
      exact (QuotientGroup.eq_one_iff _).mp hgy⟩ ∈ W) ∧
    -- (iii) If α(g) = g δ(g) fixes W pointwise, then δ(N) ≤ V
    (∀ (α : MulAut P) (δ : P → EMod S),
      (∀ g : P, α g = g * (S.ofE (δ g)).1) →
      (∀ w ∈ W, α (S.ofE w).1 = (S.ofE w).1) →
      ∀ y ∈ N, δ y ∈ S.conjRep.fixed) ∧
    -- (iv) Given normal U₂ = U ⊔ ⟨x⟩ in G with orderOf x = p and x ∉ Ssub,
    --      after composing α with conj e⁻¹ for some e ∈ E, δ'(g)(x - 1) ∈ V!
    (∀ (α : MulAut P) (δ : P → EMod S),
      (∀ g : P, α g = g * (S.ofE (δ g)).1) →
      (∀ w ∈ W, α (S.ofE w).1 = (S.ofE w).1) →
      ∀ (x : P ⧸ S.E), orderOf x = p → x ∉ S.D.map (QuotientGroup.mk' S.E) →
      (U ⊔ Subgroup.zpowers x).Normal →
      ∃ e : S.E,
        let α' : MulAut P := (MulAut.conj e.1⁻¹) * α
        let δ' : P → EMod S := fun g => δ g - (S.conjRep.act (g : P ⧸ S.E) (S.toE e) - S.toE e)
        (∀ g : P, α' g = g * (S.ofE (δ' g)).1) ∧
        (∀ u ∈ S.E, α' u = α u) ∧
        (∀ g : P, S.conjRep.act x (δ' g) - δ' g ∈ S.conjRep.fixed)) := by
  classical
  have hp : p.Prime := Fact.out
  have hG_p : IsPGroup p (P ⧸ S.E) := hP.to_quotient S.E
  obtain ⟨hSsub_cyc, _, hb0, _, _, hdimV1, hG_nc, ⟨_, _, _, _, _, _, _, hfree_x⟩⟩ :=
    S.prop_structure hP hsat hD_gt hb_le
  let W := S.conjRep.commSub
  let N := U.comap (QuotientGroup.mk' S.E)
  -- (i) V ≤ W: G ≠ Ssub so W ≠ ⊥, hence W contains a nonzero fixed vector, and dim V = 1!
  have hVW : S.conjRep.fixed ≤ W := by
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have hSsub_top : S.D.map (QuotientGroup.mk' S.E) = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨g, fun e he => ?_, rfl⟩
        have hmem : S.conjRep.act (g : P ⧸ S.E) (S.toE ⟨e, he⟩) - S.toE ⟨e, he⟩ ∈ W :=
          Submodule.subset_span ⟨S.toE ⟨e, he⟩, (g : P ⧸ S.E), rfl⟩
        rw [hbot, Submodule.mem_bot, sub_eq_zero, S.conjRep_act_mk] at hmem
        have h1 : g⁻¹ * e * g = e := congrArg (fun u => (S.ofE u).1) hmem
        calc e * g = g * (g⁻¹ * e * g) := by group
          _ = g * e := by rw [h1]
      apply hG_nc
      have : IsCyclic (⊤ : Subgroup (P ⧸ S.E)) := hSsub_top ▸ hSsub_cyc
      obtain ⟨⟨g0, _⟩, hg0⟩ := this
      refine ⟨⟨g0, fun y => ?_⟩⟩
      obtain ⟨k, hk⟩ := hg0 ⟨y, Subgroup.mem_top y⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
    obtain ⟨⟨w0, hw0W⟩, hw0_ne, hw0_fix⟩ :=
      RightRep.exists_ne_zero_fixed hG_p (S.conjRep.sub W S.conjRep.commSub_isInv)
    have hw0_inV : w0 ∈ S.conjRep.fixed := fun g => congrArg Subtype.val (hw0_fix g)
    have hline_le : Submodule.span (ZMod p) {⟨w0, hw0_inV⟩} ≤ (⊤ : Submodule (ZMod p) S.conjRep.fixed) :=
      le_top
    have hline_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({⟨w0, hw0_inV⟩} : Set S.conjRep.fixed)) = 1 :=
      finrank_span_singleton (fun h0 => hw0_ne (Subtype.ext (congrArg (fun u : S.conjRep.fixed => u.1) h0)))
    have hline_top : Submodule.span (ZMod p) ({⟨w0, hw0_inV⟩} : Set S.conjRep.fixed) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hline_dim, hdimV1])
    intro v hv
    have hvmem : (⟨v, hv⟩ : S.conjRep.fixed) ∈ Submodule.span (ZMod p) ({⟨w0, hw0_inV⟩} : Set S.conjRep.fixed) :=
      hline_top ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hvmem with ⟨c, hc⟩
    have hv_eq : v = c • w0 := (congrArg Subtype.val hc).symm
    rw [hv_eq]
    exact W.smul_mem c hw0W
  -- (ii) Transfer: every derivation c : G → E lands in W!
  have hder_W : ∀ c ∈ Der S.conjRep, ∀ g : P ⧸ S.E, c g ∈ W := by
    have : Fintype (P ⧸ S.E) := Fintype.ofFinite _
    haveI : U.Normal := Subgroup.normal_of_le_center hU_cent
    have : Fintype ((P ⧸ S.E) ⧸ U) := Fintype.ofFinite _
    have heq_b : bVal (S.conjRep.restrict U) =
        (Nat.card ((P ⧸ S.E) ⧸ U) : ℤ) * bVal S.conjRep := by
      rw [hbU, hb0, mul_zero]
    -- Exponent of noncyclic p-group G divides |G/U| = |G|/p!
    have hexp_G : ∀ g : P ⧸ S.E, g ^ Fintype.card ((P ⧸ S.E) ⧸ U) = 1 := by
      intro g
      have hcard_G := Subgroup.card_eq_card_quotient_mul_card_subgroup U
      rw [hU_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_G
      obtain ⟨k, hk⟩ := hG_p.exists_card_eq
      rw [Nat.card_eq_fintype_card] at hk
      have hord_dvd : orderOf g ∣ p ^ k := hk ▸ orderOf_dvd_card
      obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
      have hj_lt : j < k := by
        by_contra hge
        have hjk : j = k := by omega
        apply hG_nc
        refine ⟨⟨g, fun y => ?_⟩⟩
        have htop : Subgroup.zpowers g = ⊤ := by
          apply subgroup_eq_of_le_of_card_ge le_top
          rw [Nat.card_zpowers, hj, hjk, ← hk, ← Nat.card_eq_fintype_card]
          exact le_of_eq (Nat.card_congr Subgroup.topEquiv.toEquiv)
        have : y ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top y
        exact this
      have hcard_QU : Fintype.card ((P ⧸ S.E) ⧸ U) = p ^ (k - 1) := by
        have hk1 : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [hk, hk1] at hcard_G
        exact mul_right_cancel₀ hp.ne_zero hcard_G.symm
      have hdvd_QU : orderOf g ∣ Fintype.card ((P ⧸ S.E) ⧸ U) := by
        rw [hj, hcard_QU]; exact pow_dvd_pow p (by omega)
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_QU
    -- Projection π : EMod S → EMod S ⧸ W kills G-action
    let π := W.mkQ
    have hπ_act : ∀ (g : P ⧸ S.E) (x : EMod S), π (S.conjRep.act g x) = π x := fun g x => by
      change Submodule.Quotient.mk (p := W) (S.conjRep.act g x) = Submodule.Quotient.mk (p := W) x
      rw [Submodule.Quotient.eq]
      exact Submodule.subset_span ⟨x, g, rfl⟩
    intro c hc g
    obtain ⟨Δ, hΔ, hΔsum⟩ := restriction_eq_surj_eps hG_p S.conjRep U heq_b c hc
    -- Write Δ = cosetLiftDer d + princMap f where d = cosetEvalMap Δ!
    let d := cosetEvalMap S.conjRep U ⟨Δ, hΔ⟩
    have hker_diff : (⟨Δ, hΔ⟩ : Der (cosetRep S.conjRep U)) - cosetLiftDer S.conjRep U d ∈
        LinearMap.ker (cosetEvalMap S.conjRep U) := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 : cosetEvalMap S.conjRep U (cosetLiftDer S.conjRep U d) = d := by
        ext u; simp [cosetEvalMap, cosetLiftDer, cosetRepElem_base, cosetFactor_mem]
      rw [h1, sub_self]
    -- Actually even simpler: directly use Δ(g)(ξ) from Lemma 2.1(i) proof:
    -- Let Δ₀ := cosetLiftDer S.conjRep U d. Then Δ - Δ₀ is a principal derivation!
    -- Wait: we don't even need to re-extract f! From the proof of bVal_cosetRep:
    -- Define f(x) = ρ.act (r_x)⁻¹ ((Δ - Δ₀)(r_x)(baseCoset U)), so (Δ - Δ₀)(g)(x) = f(g•x)^g - f(x)!
    let Δ₀ := cosetLiftDer S.conjRep U d
    let Ddiff : Der (cosetRep S.conjRep U) := ⟨Δ, hΔ⟩ - Δ₀
    have hDdiff_ker : ∀ u : U, Ddiff.1 u.1 (baseCoset U) = 0 := fun u =>
      congrArg (fun x : Der (S.conjRep.restrict U) => x.1 u) hker_diff
    let f : ((P ⧸ S.E) ⧸ U) → EMod S := fun x =>
      S.conjRep.act (cosetRepElem U x)⁻¹ (Ddiff.1 (cosetRepElem U x) (baseCoset U))
    have hDdiff_eq : ∀ x : (P ⧸ S.E) ⧸ U,
        Ddiff.1 g x = S.conjRep.act g (f (g • x)) - f x := by
      intro x
      have heq : g * cosetRepElem U x = cosetRepElem U (g • x) * (cosetFactor U g x).1 := by
        simp [cosetFactor, mul_assoc]
      have hL1 := congrFun (Ddiff.2 g (cosetRepElem U x)) (baseCoset U)
      have hL2 := congrFun (Ddiff.2 (cosetRepElem U (g • x)) (cosetFactor U g x).1) (baseCoset U)
      rw [heq] at hL1
      have hrx : cosetRepElem U x • baseCoset U = x := by
        rw [smul_baseCoset]; exact cosetRepElem_mk U x
      have hn1 : (cosetFactor U g x).1 • baseCoset U = baseCoset U :=
        smul_baseCoset_of_mem U (cosetFactor U g x).2
      change Ddiff.1 _ (baseCoset U) =
          S.conjRep.act (cosetRepElem U x) (Ddiff.1 g (cosetRepElem U x • baseCoset U)) +
          Ddiff.1 (cosetRepElem U x) (baseCoset U) at hL1
      change Ddiff.1 _ (baseCoset U) =
          S.conjRep.act (cosetFactor U g x).1
            (Ddiff.1 (cosetRepElem U (g • x)) ((cosetFactor U g x).1 • baseCoset U)) +
          Ddiff.1 (cosetFactor U g x).1 (baseCoset U) at hL2
      rw [hrx] at hL1
      rw [hn1, hDdiff_ker, add_zero] at hL2
      have hcomb := hL1.symm.trans hL2
      have h3 := congrArg (S.conjRep.act (cosetRepElem U x)⁻¹) hcomb
      rw [map_add, S.conjRep.act_inv_act, ← S.conjRep.act_mul_apply] at h3
      have hfac : (cosetFactor U g x).1 * (cosetRepElem U x)⁻¹ = (cosetRepElem U (g • x))⁻¹ * g := by
        simp [cosetFactor, mul_assoc]
      rw [hfac, S.conjRep.act_mul_apply] at h3
      exact eq_sub_of_add_eq h3
    -- Now compute π (c g) = π (∑ x, Δ g x) = π (∑ x, Δ₀ g x) + π (∑ x, Ddiff g x)
    rw [← Submodule.Quotient.mk_eq_zero W]
    change π (c g) = 0
    rw [← hΔsum g, map_sum]
    have hsplit : ∀ x : (P ⧸ S.E) ⧸ U, π (Δ g x) = π (Δ₀.1 g x) + π (Ddiff.1 g x) := by
      intro x
      have h1 : Δ g x = Δ₀.1 g x + Ddiff.1 g x := by
        change Δ g x = Δ₀.1 g x + (Δ g x - Δ₀.1 g x); abel
      rw [h1, map_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    -- Part A: ∑ x, π (Ddiff g x) = 0!
    have hPartA : ∑ x : (P ⧸ S.E) ⧸ U, π (Ddiff.1 g x) = 0 := by
      simp_rw [hDdiff_eq, map_sub, hπ_act, Finset.sum_sub_distrib]
      have hperm : ∑ x : (P ⧸ S.E) ⧸ U, π (f (g • x)) = ∑ x : (P ⧸ S.E) ⧸ U, π (f x) :=
        Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)
      rw [hperm, sub_self]
    -- Part B: ∑ x, π (Δ₀ g x) = ∑ x, φ (cosetFactor U g x) = φ (g ^ |G/U|) = 0!
    have hPartB : ∑ x : (P ⧸ S.E) ⧸ U, π (Δ₀.1 g x) = 0 := by
      -- φ := π ∘ d : U → EMod S ⧸ W satisfies φ(u * v) = φ(u) + φ(v)!
      let φ : U → EMod S ⧸ W := fun u => π (d.1 u)
      have hφ_mul : ∀ u v : U, φ (u * v) = φ u + φ v := by
        intro u v
        simp only [φ, d.2 u v, map_add]
        congr 1
        exact hπ_act v.1 (d.1 u)
      have hφ_one : φ 1 = 0 := by simp [φ, der_one _ d.2]
      have hφ_pow : ∀ (u : U) (n : ℕ), φ (u ^ n) = n • φ u := by
        intro u n
        induction n with
        | zero => simp [hφ_one]
        | succ n ih => rw [pow_succ, hφ_mul, ih, succ_nsmul]
      have hterm : ∀ x : (P ⧸ S.E) ⧸ U, π (Δ₀.1 g x) = φ (cosetFactor U g x) := fun x =>
        hπ_act _ _
      simp_rw [hterm]
      -- Partition Q := (P ⧸ S.E) ⧸ U by right cosets of Hq := Subgroup.zpowers (g : Q)!
      let Q := (P ⧸ S.E) ⧸ U
      let q : Q := (g : Q)
      let Hq : Subgroup Q := Subgroup.zpowers q
      let ℓ := orderOf q
      have hℓ_pos : 0 < ℓ := orderOf_pos q
      -- For every x : Q, ∑_{i : Fin ℓ} φ (cosetFactor U g (g^i • x)) = φ ⟨g^ℓ, ...⟩!
      have hgℓ_mem : g ^ ℓ ∈ U := by
        have hqℓ : q ^ ℓ = 1 := pow_orderOf_eq_one q
        exact (QuotientGroup.eq_one_iff (g ^ ℓ)).mp (by simpa [q, QuotientGroup.mk_pow] using hqℓ)
      have horbit_sum : ∀ x : Q,
          ∑ i : Fin ℓ, φ (cosetFactor U g ((g ^ i.1) • x)) = φ ⟨g ^ ℓ, hgℓ_mem⟩ := by
        intro x
        -- Prove by induction on m ≤ ℓ: ∑_{i < m} φ(n(g, g^i • x)) = φ(n(g^m, x))!
        have hstep : ∀ m : ℕ,
            ∑ i ∈ Finset.range m, φ (cosetFactor U g ((g ^ i) • x)) =
              φ (cosetFactor U (g ^ m) x) := by
          intro m
          induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
            have h1 : cosetFactor U 1 x = 1 := by ext; simp [cosetFactor]
            rw [h1, hφ_one]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, pow_succ', cosetFactor_mul, hφ_mul, add_comm]
        rw [Fin.sum_univ_eq_sum_range (fun i => φ (cosetFactor U g ((g ^ i) • x))) ℓ, hstep ℓ]
        congr 1
        ext
        have hsm : g ^ ℓ • x = x := by
          obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
          change ((g ^ ℓ * y : P ⧸ S.E) : Q) = (y : Q)
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hgℓ_mem, one_mul]
        simp only [cosetFactor, hsm]
        have hcent := Subgroup.mem_center_iff.mp (hU_cent hgℓ_mem) (cosetRepElem U x)
        calc (cosetRepElem U x)⁻¹ * g ^ ℓ * cosetRepElem U x
            = (cosetRepElem U x)⁻¹ * (cosetRepElem U x * g ^ ℓ) := by rw [mul_assoc, hcent]
          _ = g ^ ℓ := by group
      -- Now sum over all x : Q by multiplying by ℓ? EVEN BETTER!!
      -- Look! If we sum over x ∈ Q:
      --   ℓ • (∑ x : Q, φ (n(g, x))) = ∑ i : Fin ℓ, ∑ x : Q, φ (n(g, g^i • x))
      --                              = ∑ x : Q, ∑ i : Fin ℓ, φ (n(g, g^i • x))
      --                              = |Q| • φ ⟨g^ℓ, hgℓ_mem⟩!!
      -- WAIT A SECOND!! Notice ℓ is a power of p, so we can't cancel ℓ in ZMod p — we DO need the coset partition!
      -- Bijection Q ≃ (Fin ℓ × (Q ⧸ Hq))?Wait: Hq need not be normal in Q, so use RIGHT cosets `Quotient (QuotientGroup.rightRel Hq)` or `Hq \ Q` — wait: LEFT cosets `Q ⧸ Hq` work if we put `g^i` on the RIGHT? No, left cosets of Hq have `r * h`!
      -- So RIGHT cosets of Hq have `h * r = q^i * r = g^i • r`!!
      -- Equivalently, `y ↦ y⁻¹` converts left cosets of `Hq` to right cosets of `Hq`!
      -- Look how clean: define `e : (Q ⧸ Hq) × Fin ℓ ≃ Q` by
      --   `e (c, i) := q ^ i.1 * (Quotient.out c)⁻¹`!!
      have hcard_Hq : Fintype.card Hq = ℓ := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
      let eFin : Fin ℓ ≃ Hq :=
        Equiv.ofBijective (fun i => ⟨q ^ i.1, Subgroup.pow_mem _ (Subgroup.mem_zpowers q) _⟩)
          (by
            refine ⟨fun i j hij => ?_, fun ⟨u, hu⟩ => ?_⟩
            · have hqij : q ^ i.1 = q ^ j.1 := congrArg Subtype.val hij
              clear hij
              wlog hle : i.1 ≤ j.1 generalizing i j
              · exact (this j i hqij.symm (by omega)).symm
              have hsub : q ^ (j.1 - i.1) = 1 := by
                have : q ^ i.1 * q ^ (j.1 - i.1) = q ^ i.1 * 1 := by
                  rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hqij.symm
                exact mul_left_cancel this
              have hdvd : ℓ ∣ j.1 - i.1 := orderOf_dvd_of_pow_eq_one hsub
              have h0 : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
              exact Fin.ext (by omega)
            · rcases hu with ⟨k, rfl⟩
              have hℓZ_pos : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ_pos
              refine ⟨⟨(k % (ℓ : ℤ)).toNat, by
                have := Int.emod_lt_of_pos k hℓZ_pos
                have := Int.emod_nonneg k hℓZ_pos.ne'; omega⟩, Subtype.ext ?_⟩
              have hdiv := Int.mul_ediv_add_emod k (ℓ : ℤ)
              have hnn := Int.emod_nonneg k hℓZ_pos.ne'
              have hcast : ((k % (ℓ : ℤ)).toNat : ℤ) = k % (ℓ : ℤ) := Int.toNat_of_nonneg hnn
              have hqℓ : q ^ (ℓ : ℤ) = 1 := by rw [zpow_natCast]; exact pow_orderOf_eq_one q
              change q ^ (k % (ℓ : ℤ)).toNat = q ^ k
              conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hqℓ, one_zpow, one_mul, ← hcast, zpow_natCast])
      let ePart : (Q ⧸ Hq) × Fin ℓ ≃ Q :=
        { toFun := fun ci => q ^ ci.2.1 * (qOut Hq ci.1)⁻¹
          invFun := fun y =>
            let c : Q ⧸ Hq := QuotientGroup.mk (s := Hq) y⁻¹
            let h : Hq := ⟨(qOut Hq c)⁻¹ * y⁻¹, QuotientGroup.eq.mp (qOut_mk Hq c)⟩
            (c, eFin.symm h⁻¹)
          left_inv := fun ⟨c, i⟩ => by
            set y := q ^ i.1 * (qOut Hq c)⁻¹
            have hyinv : y⁻¹ = qOut Hq c * (q ^ i.1)⁻¹ := by dsimp only [y]; group
            have hc : QuotientGroup.mk (s := Hq) y⁻¹ = c := by
              rw [hyinv]
              have h1 : QuotientGroup.mk (s := Hq) (qOut Hq c * (q ^ i.1)⁻¹) =
                  QuotientGroup.mk (s := Hq) (qOut Hq c) := by
                rw [QuotientGroup.eq]
                have : (qOut Hq c * (q ^ i.1)⁻¹)⁻¹ * qOut Hq c = q ^ i.1 := by group
                rw [this]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers q) _
              rw [h1, qOut_mk]
            apply Prod.ext hc
            have hh : (⟨(qOut Hq (QuotientGroup.mk (s := Hq) y⁻¹))⁻¹ * y⁻¹,
                QuotientGroup.eq.mp (qOut_mk Hq (QuotientGroup.mk (s := Hq) y⁻¹))⟩ : Hq)⁻¹ =
                eFin i := by
              ext
              change ((qOut Hq (QuotientGroup.mk (s := Hq) y⁻¹))⁻¹ * y⁻¹)⁻¹ = q ^ i.1
              rw [hc, hyinv]; group
            dsimp only
            rw [hh, Equiv.symm_apply_apply]
          right_inv := fun y => by
            set c : Q ⧸ Hq := QuotientGroup.mk (s := Hq) y⁻¹
            set h : Hq := ⟨(qOut Hq c)⁻¹ * y⁻¹, QuotientGroup.eq.mp (qOut_mk Hq c)⟩
            dsimp only
            have h1 : q ^ (eFin.symm h⁻¹).1 = h⁻¹.1 := congrArg Subtype.val (eFin.apply_symm_apply h⁻¹)
            rw [h1]
            change ((qOut Hq c)⁻¹ * y⁻¹)⁻¹ * (qOut Hq c)⁻¹ = y
            group }
      have : Fintype (Q ⧸ Hq) := Fintype.ofFinite _
      have hsum_eq : ∑ x : Q, φ (cosetFactor U g x) =
          ∑ ci : (Q ⧸ Hq) × Fin ℓ, φ (cosetFactor U g (ePart ci)) :=
        (Fintype.sum_equiv ePart _ _ (fun _ => rfl)).symm
      rw [hsum_eq, Fintype.sum_prod_type]
      have hinner : ∀ c : Q ⧸ Hq,
          ∑ i : Fin ℓ, φ (cosetFactor U g (ePart (c, i))) = φ ⟨g ^ ℓ, hgℓ_mem⟩ := by
        intro c
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (horbit_sum (qOut Hq c)⁻¹)
        have hsm : g ^ i.1 • (qOut Hq c)⁻¹ = ePart (c, i) := by
          change ((g ^ i.1 : P ⧸ S.E) : Q) * (qOut Hq c)⁻¹ = q ^ i.1 * (qOut Hq c)⁻¹
          rw [QuotientGroup.mk_pow]
        rw [hsm]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ]
      rw [← hφ_pow]
      have hcard_prod : Fintype.card (Q ⧸ Hq) * ℓ = Fintype.card Q := by
        have := Fintype.card_congr ePart
        rw [Fintype.card_prod, Fintype.card_fin] at this
        exact this
      have hpow_eq : (⟨g ^ ℓ, hgℓ_mem⟩ : U) ^ Fintype.card (Q ⧸ Hq) = 1 := by
        ext
        change (g ^ ℓ) ^ Fintype.card (Q ⧸ Hq) = 1
        rw [← pow_mul, mul_comm, hcard_prod]
        exact hexp_G g
      rw [hpow_eq, hφ_one]
    rw [hPartB, hPartA, add_zero]
  -- (ii-cor): [P, N] ≤ W
  have hPN_W : ∀ g : P, ∀ (y : P) (hy : y ∈ N), S.toE ⟨g⁻¹ * y⁻¹ * g * y, by
      have hgy : ((g⁻¹ * y⁻¹ * g * y : P) : P ⧸ S.E) = 1 := by
        have hyc : (g : P ⧸ S.E) * (y : P ⧸ S.E) = (y : P ⧸ S.E) * (g : P ⧸ S.E) :=
          Subgroup.mem_center_iff.mp (hU_cent hy) (g : P ⧸ S.E)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        calc (g : P ⧸ S.E)⁻¹ * (y : P ⧸ S.E)⁻¹ * (g : P ⧸ S.E) * (y : P ⧸ S.E)
            = (g : P ⧸ S.E)⁻¹ * (y : P ⧸ S.E)⁻¹ * ((y : P ⧸ S.E) * (g : P ⧸ S.E)) := by
                rw [mul_assoc _ (g : P ⧸ S.E), hyc]
          _ = 1 := by group
      exact (QuotientGroup.eq_one_iff _).mp hgy⟩ ∈ W := by
    intro g y hy
    have hyY : y ∈ S.Y := by
      rcases hU_S hy with ⟨d, hdD, hdy⟩
      have he : d⁻¹ * y ∈ S.E := QuotientGroup.eq.mp hdy
      have hyD : y ∈ S.D := (show y = d * (d⁻¹ * y) by group) ▸ S.D.mul_mem hdD (S.E_le_D he)
      exact ⟨hyD, hU_cent hy⟩
    let αy : stabAut S.E := ⟨MulAut.conj y⁻¹, (S.conj_mem_stabAut_iff y⁻¹).mpr (S.Y.inv_mem hyY)⟩
    let dy := S.stabAutEquivDer αy
    have hW := hder_W dy.1 dy.2 (g : P ⧸ S.E)
    -- Show dy.1 (g : P ⧸ S.E) = S.toE ⟨g⁻¹ * y⁻¹ * g * y, _⟩!
    have heq : dy.1 (g : P ⧸ S.E) = S.toE ⟨g⁻¹ * y⁻¹ * g * y, by
        have := (S.mem_Y_iff y).mp hyY; exact this.2 g⟩ := by
      have hrep : (qOut S.E (g : P ⧸ S.E))⁻¹ * (y⁻¹ * qOut S.E (g : P ⧸ S.E) * y) =
          g⁻¹ * y⁻¹ * g * y := by
        have he : g⁻¹ * qOut S.E (g : P ⧸ S.E) ∈ S.E :=
          QuotientGroup.eq.mp (qOut_mk S.E (g : P ⧸ S.E)).symm
        have hout : qOut S.E (g : P ⧸ S.E) = g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)) := by group
        have hcy := hyY.1 _ he
        have hce := S.hcomm (g⁻¹ * y⁻¹ * g * y) (((S.mem_Y_iff y).mp hyY).2 g) _ he
        conv_lhs => rw [hout]
        calc (g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)))⁻¹ * (y⁻¹ * (g * (g⁻¹ * qOut S.E (g : P ⧸ S.E))) * y)
            = (g⁻¹ * qOut S.E (g : P ⧸ S.E))⁻¹ * (g⁻¹ * y⁻¹ * g) * ((g⁻¹ * qOut S.E (g : P ⧸ S.E)) * y) := by
                group
          _ = (g⁻¹ * qOut S.E (g : P ⧸ S.E))⁻¹ * (g⁻¹ * y⁻¹ * g) * (y * (g⁻¹ * qOut S.E (g : P ⧸ S.E))) := by
                rw [hcy]
          _ = (g⁻¹ * qOut S.E (g : P ⧸ S.E))⁻¹ * ((g⁻¹ * y⁻¹ * g * y) * (g⁻¹ * qOut S.E (g : P ⧸ S.E))) := by
                group
          _ = g⁻¹ * y⁻¹ * g * y := by rw [hce]; group
      change S.toE _ = S.toE _
      apply congrArg S.toE; ext
      change (qOut S.E (g : P ⧸ S.E))⁻¹ * (MulAut.conj y⁻¹ (qOut S.E (g : P ⧸ S.E))) = g⁻¹ * y⁻¹ * g * y
      simp only [MulAut.conj_apply, inv_inv]
      exact hrep
    exact heq ▸ hW
  -- (iii) α fixes W pointwise ⇒ δ(N) ≤ V
  have hδN_V : ∀ (α : MulAut P) (δ : P → EMod S),
      (∀ g : P, α g = g * (S.ofE (δ g)).1) →
      (∀ w ∈ W, α (S.ofE w).1 = (S.ofE w).1) →
      ∀ y ∈ N, δ y ∈ S.conjRep.fixed := by
    intro α δ hα hαW y hy
    have hyD : y ∈ S.D := by
      rcases hU_S hy with ⟨d, hdD, hdy⟩
      have he : d⁻¹ * y ∈ S.E := QuotientGroup.eq.mp hdy
      exact (show y = d * (d⁻¹ * y) by group) ▸ S.D.mul_mem hdD (S.E_le_D he)
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    -- Compare α(g⁻¹ * y * g) two ways!
    have hgy_mem : g⁻¹ * y⁻¹ * g * y ∈ S.E := ((S.mem_Y_iff y).mp ⟨hyD, hU_cent hy⟩).2 g
    have hygy_mem : y⁻¹ * g⁻¹ * y * g ∈ S.E := by
      have : (g⁻¹ * y⁻¹ * g * y)⁻¹ = y⁻¹ * g⁻¹ * y * g := by group
      rw [← this]; exact S.E.inv_mem hgy_mem
    have hcomm_W : S.toE ⟨y⁻¹ * g⁻¹ * y * g, hygy_mem⟩ ∈ W := by
      have h1 := hPN_W g y hy
      have h2 := W.neg_mem h1
      have hneg : -(S.toE ⟨g⁻¹ * y⁻¹ * g * y, hgy_mem⟩) = S.toE ⟨y⁻¹ * g⁻¹ * y * g, hygy_mem⟩ := by
        rw [← S.toE_inv]; congr 1; ext; simp only [Subgroup.coe_inv]; group
      exact hneg ▸ h2
    have hfix_comm : α (y⁻¹ * g⁻¹ * y * g) = y⁻¹ * g⁻¹ * y * g := hαW _ hcomm_W
    have hLHS : α (g⁻¹ * y * g) = (g⁻¹ * y * g) * (S.ofE (δ y)).1 := by
      have hy_conj : g⁻¹ * y * g = y * (y⁻¹ * g⁻¹ * y * g) := by group
      conv_lhs => rw [hy_conj, map_mul, hα y, hfix_comm]
      have hc := S.hcomm (S.ofE (δ y)).1 (S.ofE (δ y)).2 (y⁻¹ * g⁻¹ * y * g) (by
        have hgy := (S.mem_Y_iff y).mp ⟨hyD, hU_cent hy⟩
        have : (g⁻¹ * y⁻¹ * g * y)⁻¹ = y⁻¹ * g⁻¹ * y * g := by group
        rw [← this]; exact S.E.inv_mem (hgy.2 g))
      calc y * (S.ofE (δ y)).1 * (y⁻¹ * g⁻¹ * y * g)
          = y * ((S.ofE (δ y)).1 * (y⁻¹ * g⁻¹ * y * g)) := by group
        _ = y * ((y⁻¹ * g⁻¹ * y * g) * (S.ofE (δ y)).1) := by rw [hc]
        _ = (g⁻¹ * y * g) * (S.ofE (δ y)).1 := by group
    have hRHS : α (g⁻¹ * y * g) = (g⁻¹ * y * g) * (S.ofE (S.conjRep.act (g : P ⧸ S.E) (δ y))).1 := by
      rw [map_mul, map_mul, map_inv, hα g, hα y, S.conjRep_act_mk, S.ofE_toE]
      -- (g * δg)⁻¹ * (y * δy) * (g * δg) = δg⁻¹ * g⁻¹ * y * δy * g * δg
      -- Since g⁻¹ * y * g ∈ N ≤ D commutes with δg ∈ E, and g⁻¹ * δy * g ∈ E commutes with δg ∈ E!
      have hgyD : g⁻¹ * y * g ∈ S.D := by
        haveI := S.D_normal; have := S.D_normal.conj_mem y hyD g⁻¹; simpa [mul_assoc] using this
      have hc1 : (S.ofE (δ g)).1 * (g⁻¹ * y * g) = (g⁻¹ * y * g) * (S.ofE (δ g)).1 :=
        hgyD _ (S.ofE (δ g)).2
      have hge : g⁻¹ * (S.ofE (δ y)).1 * g ∈ S.E := by
        have := S.hnorm.conj_mem _ (S.ofE (δ y)).2 g⁻¹; simpa [mul_assoc] using this
      have hc2 : (g⁻¹ * (S.ofE (δ y)).1 * g) * (S.ofE (δ g)).1 =
          (S.ofE (δ g)).1 * (g⁻¹ * (S.ofE (δ y)).1 * g) := S.hcomm _ hge _ (S.ofE (δ g)).2
      calc (g * (S.ofE (δ g)).1)⁻¹ * (y * (S.ofE (δ y)).1) * (g * (S.ofE (δ g)).1)
          = (S.ofE (δ g)).1⁻¹ * ((g⁻¹ * y * g) * (g⁻¹ * (S.ofE (δ y)).1 * g)) * (S.ofE (δ g)).1 := by
              group
        _ = (S.ofE (δ g)).1⁻¹ * (g⁻¹ * y * g) * ((g⁻¹ * (S.ofE (δ y)).1 * g) * (S.ofE (δ g)).1) := by
              group
        _ = (S.ofE (δ g)).1⁻¹ * (g⁻¹ * y * g) * ((S.ofE (δ g)).1 * (g⁻¹ * (S.ofE (δ y)).1 * g)) := by
              rw [hc2]
        _ = (S.ofE (δ g)).1⁻¹ * ((g⁻¹ * y * g) * (S.ofE (δ g)).1) * (g⁻¹ * (S.ofE (δ y)).1 * g) := by
              group
        _ = (S.ofE (δ g)).1⁻¹ * ((S.ofE (δ g)).1 * (g⁻¹ * y * g)) * (g⁻¹ * (S.ofE (δ y)).1 * g) := by
              rw [← hc1]
        _ = (g⁻¹ * y * g) * (g⁻¹ * (S.ofE (δ y)).1 * g) := by group
    have heq := mul_left_cancel (hRHS.symm.trans hLHS)
    apply S.ofE_injective; exact Subtype.ext heq
  -- (iv) Adjusting by conjugation by e ∈ E so that δ'(g)(x - 1) ∈ V!
  have hpart_iv : ∀ (α : MulAut P) (δ : P → EMod S),
      (∀ g : P, α g = g * (S.ofE (δ g)).1) →
      (∀ w ∈ W, α (S.ofE w).1 = (S.ofE w).1) →
      ∀ (x : P ⧸ S.E), orderOf x = p → x ∉ S.D.map (QuotientGroup.mk' S.E) →
      (U ⊔ Subgroup.zpowers x).Normal →
      ∃ e : S.E,
        let α' : MulAut P := (MulAut.conj e.1⁻¹) * α
        let δ' : P → EMod S := fun g => δ g - (S.conjRep.act (g : P ⧸ S.E) (S.toE e) - S.toE e)
        (∀ g : P, α' g = g * (S.ofE (δ' g)).1) ∧
        (∀ u ∈ S.E, α' u = α u) ∧
        (∀ g : P, S.conjRep.act x (δ' g) - δ' g ∈ S.conjRep.fixed) := by
    intro α δ hα hαW x hx_ord hx_notS hU₂_norm
    -- E is free over 𝔽_p⟨x⟩!
    let X : Subgroup (P ⧸ S.E) := Subgroup.zpowers x
    have hh0_X : hVal (S.conjRep.restrict X) = 0 := hfree_x x hx_ord hx_notS
    -- Split the preimage of X over E by Lemma 2.4(ii) to get a section σ : X →* P!
    have hX_split : ∃ σ : X →* P, ∀ q : X, (σ q : P ⧸ S.E) = q.1 := by
      let cX : X → X → EMod S := fun a b => S.extCocycle a.1 b.1
      have hcX : IsTwoCocycle (S.conjRep.restrict X) cX :=
        ⟨fun a => S.extCocycle_isTwoCocycle.1 a.1,
         fun a => S.extCocycle_isTwoCocycle.2.1 a.1,
         fun a b c => S.extCocycle_isTwoCocycle.2.2 a.1 b.1 c.1⟩
      obtain ⟨ψ, hψ⟩ := split_cocycle_of_hVal_zero (hG_p.to_subgroup X) (S.conjRep.restrict X) hh0_X cX hcX
      have hψ1 : ψ 1 = 0 := by
        have h := hψ 1 1
        rw [hcX.1 1, mul_one, RightRep.act_one_apply, add_sub_cancel_right] at h
        exact h.symm
      let σ : X →* P :=
        { toFun := fun q => S.extSec q.1 * (S.ofE (ψ q)).1⁻¹
          map_one' := by
            change S.extSec 1 * (S.ofE (ψ 1)).1⁻¹ = 1
            rw [S.extSec_one, hψ1, ofE_zero, Subgroup.coe_one, inv_one, mul_one]
          map_mul' := fun a b => by
            have hact : S.conjRep.act b.1 (ψ a) =
                S.toE ⟨(S.extSec b.1)⁻¹ * (S.ofE (ψ a)).1 * S.extSec b.1, by
                  have := S.hnorm.conj_mem _ (S.ofE (ψ a)).2 (S.extSec b.1)⁻¹
                  simpa [mul_assoc] using this⟩ := by
              conv_lhs => rw [← S.extSec_mk b.1]
              rw [S.conjRep_act_mk]
            have h1 : cX a b + (-(S.conjRep.act b.1 (ψ a)) + -(ψ b)) = -(ψ (a * b)) := by
              rw [hψ a b]
              change (S.conjRep.act b.1 (ψ a) + ψ b - ψ (a * b)) + (-(S.conjRep.act b.1 (ψ a)) + -(ψ b)) = -(ψ (a * b))
              abel
            change S.extCocycle a.1 b.1 + (-(S.conjRep.act b.1 (ψ a)) + -(ψ b)) = -(ψ (a * b)) at h1
            rw [hact] at h1
            have h2 := congrArg (fun u => (S.ofE u).1) h1
            simp only [ofE_add, ofE_neg, ofE_toE, Subgroup.coe_mul, Subgroup.coe_inv] at h2
            change (S.extSec (a.1 * b.1))⁻¹ * (S.extSec a.1 * S.extSec b.1) *
                (((S.extSec b.1)⁻¹ * (S.ofE (ψ a)).1 * S.extSec b.1)⁻¹ * (S.ofE (ψ b)).1⁻¹) =
                (S.ofE (ψ (a * b))).1⁻¹ at h2
            calc S.extSec (a.1 * b.1) * (S.ofE (ψ (a * b))).1⁻¹
                = S.extSec (a.1 * b.1) * ((S.extSec (a.1 * b.1))⁻¹ * (S.extSec a.1 * S.extSec b.1) *
                    (((S.extSec b.1)⁻¹ * (S.ofE (ψ a)).1 * S.extSec b.1)⁻¹ * (S.ofE (ψ b)).1⁻¹)) := by
                  rw [← h2]
              _ = (S.extSec a.1 * (S.ofE (ψ a)).1⁻¹) * (S.extSec b.1 * (S.ofE (ψ b)).1⁻¹) := by group }
      refine ⟨σ, fun q => ?_⟩
      change ((S.extSec q.1 * (S.ofE (ψ q)).1⁻¹ : P) : P ⧸ S.E) = q.1
      rw [QuotientGroup.mk_mul, S.extSec_mk,
        (QuotientGroup.eq_one_iff _).mpr (S.E.inv_mem (S.ofE _).2), mul_one]
    obtain ⟨σ, hσ⟩ := hX_split
    let t : P := σ ⟨x, Subgroup.mem_zpowers x⟩
    have ht_mk : (t : P ⧸ S.E) = x := hσ ⟨x, Subgroup.mem_zpowers x⟩
    have hδ_der : ∀ g₁ g₂ : P, δ (g₁ * g₂) = S.conjRep.act (g₂ : P ⧸ S.E) (δ g₁) + δ g₂ := by
      intro g₁ g₂
      have h1 : α (g₁ * g₂) = α g₁ * α g₂ := map_mul α g₁ g₂
      rw [hα (g₁ * g₂), hα g₁, hα g₂] at h1
      have h2 : (S.ofE (δ (g₁ * g₂))).1 = (g₂⁻¹ * (S.ofE (δ g₁)).1 * g₂) * (S.ofE (δ g₂)).1 := by
        calc (S.ofE (δ (g₁ * g₂))).1
            = (g₁ * g₂)⁻¹ * (g₁ * g₂ * (S.ofE (δ (g₁ * g₂))).1) := by group
          _ = (g₁ * g₂)⁻¹ * (g₁ * (S.ofE (δ g₁)).1 * (g₂ * (S.ofE (δ g₂)).1)) := by rw [h1]
          _ = (g₂⁻¹ * (S.ofE (δ g₁)).1 * g₂) * (S.ofE (δ g₂)).1 := by group
      apply S.ofE_injective; ext
      change (S.ofE (δ (g₁ * g₂))).1 = (S.ofE (S.conjRep.act (g₂ : P ⧸ S.E) (δ g₁) + δ g₂)).1
      rw [S.ofE_add, S.conjRep_act_mk]; exact h2
    let dX : Der (S.conjRep.restrict X) :=
      ⟨fun q => δ (σ q), fun q₁ q₂ => by
        change δ (σ (q₁ * q₂)) = S.conjRep.act q₂.1 (δ (σ q₁)) + δ (σ q₂)
        rw [map_mul, hδ_der, hσ q₂]⟩
    obtain ⟨e0, he0⟩ := (hVal_eq_zero_iff (S.conjRep.restrict X)).mp hh0_X dX.1 dX.2
    let e : S.E := S.ofE e0
    refine ⟨e, ?_, ?_, ?_⟩
    · intro g
      simp only [MulAut.mul_apply, MulAut.conj_apply, inv_inv]
      rw [hα g, sub_eq_add_neg, neg_sub, sub_eq_add_neg, S.ofE_add, S.ofE_add, S.ofE_neg,
        S.conjRep_act_mk, S.ofE_toE, S.ofE_toE]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      have hge : g⁻¹ * e.1 * g ∈ S.E := by
        have := S.hnorm.conj_mem e.1 e.2 g⁻¹; simpa [mul_assoc] using this
      have hc1 := S.hcomm (S.ofE (δ g)).1 (S.ofE (δ g)).2 (g⁻¹ * e.1 * g)⁻¹ (S.E.inv_mem hge)
      have hc3 := S.hcomm (g⁻¹ * e.1 * g)⁻¹ (S.E.inv_mem hge) e.1 e.2
      calc e.1⁻¹ * (g * (S.ofE (δ g)).1) * e.1
          = g * ((g⁻¹ * e.1 * g)⁻¹ * (S.ofE (δ g)).1 * e.1) := by group
        _ = g * (((S.ofE (δ g)).1 * (g⁻¹ * e.1 * g)⁻¹) * e.1) := by rw [← hc1]
        _ = g * ((S.ofE (δ g)).1 * (e.1 * (g⁻¹ * e.1 * g)⁻¹)) := by rw [mul_assoc, hc3]
    · intro u hu
      simp only [MulAut.mul_apply, MulAut.conj_apply, inv_inv]
      have hαuE : α u ∈ S.E := by
        rw [hα u]; exact S.E.mul_mem hu (S.ofE _).2
      have hc := S.hcomm e.1 e.2 (α u) hαuE
      calc e.1⁻¹ * α u * e.1 = e.1⁻¹ * (e.1 * α u) := by rw [mul_assoc, ← hc]
        _ = α u := by group
    · -- Show δ'(g)(x - 1) ∈ V!
      let α' : MulAut P := (MulAut.conj e.1⁻¹) * α
      let δ' : P → EMod S := fun g => δ g - (S.conjRep.act (g : P ⧸ S.E) (S.toE e) - S.toE e)
      have hα'_eq : ∀ g : P, α' g = g * (S.ofE (δ' g)).1 := by
        intro g
        dsimp only [α']
        simp only [MulAut.mul_apply, MulAut.conj_apply, inv_inv]
        rw [hα g]
        dsimp only [δ']
        rw [sub_eq_add_neg, neg_sub, sub_eq_add_neg, S.ofE_add, S.ofE_add, S.ofE_neg,
          S.conjRep_act_mk, S.ofE_toE, S.ofE_toE]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        have hge : g⁻¹ * e.1 * g ∈ S.E := by
          have := S.hnorm.conj_mem e.1 e.2 g⁻¹; simpa [mul_assoc] using this
        have hc1 := S.hcomm (S.ofE (δ g)).1 (S.ofE (δ g)).2 (g⁻¹ * e.1 * g)⁻¹ (S.E.inv_mem hge)
        have hc3 := S.hcomm (g⁻¹ * e.1 * g)⁻¹ (S.E.inv_mem hge) e.1 e.2
        calc e.1⁻¹ * (g * (S.ofE (δ g)).1) * e.1
            = g * ((g⁻¹ * e.1 * g)⁻¹ * (S.ofE (δ g)).1 * e.1) := by group
          _ = g * (((S.ofE (δ g)).1 * (g⁻¹ * e.1 * g)⁻¹) * e.1) := by rw [← hc1]
          _ = g * ((S.ofE (δ g)).1 * (e.1 * (g⁻¹ * e.1 * g)⁻¹)) := by rw [mul_assoc, hc3]
      have hα'W : ∀ w ∈ W, α' (S.ofE w).1 = (S.ofE w).1 := by
        intro w hw
        dsimp only [α']
        simp only [MulAut.mul_apply, MulAut.conj_apply, inv_inv]
        rw [hαW w hw]
        have hc := S.hcomm e.1 e.2 (S.ofE w).1 (S.ofE w).2
        calc e.1⁻¹ * (S.ofE w).1 * e.1 = e.1⁻¹ * (e.1 * (S.ofE w).1) := by rw [mul_assoc, ← hc]
          _ = (S.ofE w).1 := by group
      have hδ't : δ' t = 0 := by
        dsimp only [δ']
        rw [ht_mk, S.toE_ofE]
        have h1 : δ t = S.conjRep.act x e0 - e0 := he0 ⟨x, Subgroup.mem_zpowers x⟩
        rw [h1, sub_self]
      have hα't : α' t = t := by
        rw [hα'_eq t, hδ't, ofE_zero, Subgroup.coe_one, mul_one]
      -- Show U₂/U is normal of order p in G/U, hence central in G/U, so t⁻¹ * g⁻¹ * t * g ∈ N!
      have hcomm_N : ∀ g : P, t⁻¹ * g⁻¹ * t * g ∈ N := by
        haveI : U.Normal := Subgroup.normal_of_le_center hU_cent
        let Q := (P ⧸ S.E) ⧸ U
        have hQ_p : IsPGroup p Q := hG_p.to_quotient U
        let qx : Q := (x : Q)
        have hqx_ord : orderOf qx = p := by
          have hxp : qx ^ p = 1 := by
            change ((x : P ⧸ S.E) : Q) ^ p = 1
            rw [← QuotientGroup.mk_pow, pow_eq_one_of_orderOf_eq hx_ord]; rfl
          have hdvd := orderOf_dvd_of_pow_eq_one hxp
          rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
          · exfalso
            have hxU : x ∈ U := (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h1)
            exact hx_notS (hU_S hxU)
          · exact hp'
        let Q₂ : Subgroup Q := Subgroup.zpowers qx
        have hQ₂_eq : Q₂ = (U ⊔ Subgroup.zpowers x).map (QuotientGroup.mk' U) := by
          ext q; constructor
          · rintro ⟨k, rfl⟩
            exact ⟨x ^ k, Subgroup.mem_sup_right ⟨k, rfl⟩, by simp [qx, QuotientGroup.mk_zpow]⟩
          · rintro ⟨y, hy, rfl⟩
            rcases (mem_sup_normal U (Subgroup.zpowers x)).mp hy with ⟨u, hu, _, ⟨k, rfl⟩, rfl⟩
            refine ⟨k, ?_⟩
            change ((x : P ⧸ S.E) : Q) ^ k = ((u * x ^ k : P ⧸ S.E) : Q)
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr hu, one_mul, QuotientGroup.mk_zpow]
        have hQ₂_norm : Q₂.Normal := by
          rw [hQ₂_eq]
          constructor
          rintro _ ⟨y, hy, rfl⟩ q
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨g * y * g⁻¹, hU₂_norm.conj_mem y hy g, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩
        have hQ₂_card : Nat.card Q₂ = p := by rw [Nat.card_zpowers, hqx_ord]
        have hQ₂_cent : Q₂ ≤ Subgroup.center Q := by
          letI : MulAction Q Q₂ :=
            { smul := fun g y => ⟨g * y.1 * g⁻¹, hQ₂_norm.conj_mem y.1 y.2 g⟩
              one_smul := fun y => by ext; change 1 * y.1 * 1⁻¹ = y.1; group
              mul_smul := fun g h y => by ext; change (g * h) * y.1 * (g * h)⁻¹ = g * (h * y.1 * h⁻¹) * g⁻¹; group }
          have hmod := hQ_p.card_modEq_card_fixedPoints Q₂
          rw [hQ₂_card] at hmod
          have h1fix : (1 : Q₂) ∈ MulAction.fixedPoints Q Q₂ := fun g => by
            ext; change g * 1 * g⁻¹ = 1; group
          have hpos_fix : 0 < Nat.card (MulAction.fixedPoints Q Q₂) :=
            Nat.card_pos_iff.mpr ⟨⟨⟨1, h1fix⟩⟩, inferInstance⟩
          have hdvd_fix : p ∣ Nat.card (MulAction.fixedPoints Q Q₂) :=
            (Nat.ModEq.dvd_iff hmod dvd_rfl).mp dvd_rfl
          have hfix_ge : Nat.card Q₂ ≤ Nat.card (MulAction.fixedPoints Q Q₂) := by
            rw [hQ₂_card]; exact Nat.le_of_dvd hpos_fix hdvd_fix
          have hall : ∀ y : Q₂, y ∈ MulAction.fixedPoints Q Q₂ := by
            classical
            have : Fintype Q₂ := Fintype.ofFinite _
            intro y; by_contra hy
            have hlt : Fintype.card (MulAction.fixedPoints Q Q₂) < Fintype.card Q₂ := by
              have hss : (MulAction.fixedPoints Q Q₂ : Set Q₂) ⊂ Set.univ :=
                Set.ssubset_univ_iff.mpr (fun heq => hy (heq ▸ Set.mem_univ y))
              simpa using Set.card_lt_card hss
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hfix_ge
            omega
          intro y hy
          rw [Subgroup.mem_center_iff]
          intro g
          have hg := congrArg Subtype.val (hall ⟨y, hy⟩ g)
          change g * y * g⁻¹ = y at hg
          calc g * y = (g * y * g⁻¹) * g := by group
            _ = y * g := by rw [hg]
        intro g
        change ((t⁻¹ * g⁻¹ * t * g : P) : P ⧸ S.E) ∈ U
        rw [← QuotientGroup.eq_one_iff]
        have hc := Subgroup.mem_center_iff.mp (hQ₂_cent (Subgroup.mem_zpowers qx)) ((g : P ⧸ S.E) : Q)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht_mk]
        change qx⁻¹ * ((g : P ⧸ S.E) : Q)⁻¹ * qx * ((g : P ⧸ S.E) : Q) = 1
        calc qx⁻¹ * ((g : P ⧸ S.E) : Q)⁻¹ * qx * ((g : P ⧸ S.E) : Q)
            = qx⁻¹ * ((g : P ⧸ S.E) : Q)⁻¹ * (((g : P ⧸ S.E) : Q) * qx) := by
                rw [mul_assoc _ qx, hc]
          _ = 1 := by group
      intro g
      set b := t⁻¹ * g⁻¹ * t * g
      have hbN : b ∈ N := hcomm_N g
      have hgtg : g⁻¹ * t * g = t * b := by dsimp only [b]; group
      have hLHS : α' (g⁻¹ * t * g) = (g⁻¹ * t * g) * (S.ofE (δ' b)).1 := by
        rw [hgtg, map_mul, hα't, hα'_eq b]; dsimp only [b]; group
      have hRHS : α' (g⁻¹ * t * g) =
          (g⁻¹ * t * g) * (S.ofE (-(S.conjRep.act x (δ' g)) + δ' g)).1 := by
        have hact_gtg : S.conjRep.act ((g⁻¹ * t * g : P) : P ⧸ S.E) (δ' g) = S.conjRep.act x (δ' g) := by
          rw [hgtg, QuotientGroup.mk_mul, ht_mk, S.conjRep.act_mul_apply]
          -- b ∈ N ⇒ (b : P/E) ∈ U ≤ Ssub acts trivially on EMod S!
          rcases hU_S hbN with ⟨d, hdD, hdb⟩
          have he : d⁻¹ * b ∈ S.E := QuotientGroup.eq.mp hdb
          have hbD : b ∈ S.D := (show b = d * (d⁻¹ * b) by group) ▸ S.D.mul_mem hdD (S.E_le_D he)
          rw [S.conjRep_act_mk]
          apply S.ofE_injective; ext
          change b⁻¹ * (S.ofE (S.conjRep.act x (δ' g))).1 * b = (S.ofE (S.conjRep.act x (δ' g))).1
          have hc := hbD _ (S.ofE (S.conjRep.act x (δ' g))).2
          calc b⁻¹ * (S.ofE (S.conjRep.act x (δ' g))).1 * b
              = b⁻¹ * (b * (S.ofE (S.conjRep.act x (δ' g))).1) := by rw [mul_assoc, hc]
            _ = (S.ofE (S.conjRep.act x (δ' g))).1 := by group
        rw [map_mul, map_mul, map_inv, hα'_eq g, hα't, S.ofE_add, S.ofE_neg, ← hact_gtg,
          S.conjRep_act_mk]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, ofE_toE]
        group
      have heq_e := mul_left_cancel (hRHS.symm.trans hLHS)
      have heq_mod : -(S.conjRep.act x (δ' g)) + δ' g = δ' b :=
        S.ofE_injective (Subtype.ext heq_e)
      have hsub_eq : S.conjRep.act x (δ' g) - δ' g = -(δ' b) := by
        rw [← heq_mod]; abel
      rw [hsub_eq]
      exact S.conjRep.fixed.neg_mem (hδN_V α' δ' hα'_eq hα'W b hbN)
  exact ⟨hVW, hder_W, hPN_W, hδN_V, hpart_iv⟩

end MaxElemAbelian

end BerkovichOuterOrder
