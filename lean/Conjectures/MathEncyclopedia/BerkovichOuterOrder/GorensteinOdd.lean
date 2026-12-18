import Conjectures.MathEncyclopedia.BerkovichOuterOrder.Centralizer

/-!
# Elementary Classification of Finite `p`-Groups with Cyclic Normal Abelian Subgroups

Self-contained proof of Gorenstein Theorem 5.4.10(i) for both odd primes
(Lemma 5.1, `plane` in M. Yaşır Kızmaz, arXiv:2611.29482) and `p = 2`
(classification of finite noncyclic `2`-groups with no normal four-subgroup:
`Q_8`, dihedral, generalized quaternion, and semidihedral groups).
-/

namespace BerkovichOuterOrder

open scoped BigOperators

section Gorenstein5410

variable {p : ℕ}

lemma subgroup_eq_of_le_of_card_ge {G : Type} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) : H = K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hne
  have hlt : H < K := lt_of_le_of_ne hle hne
  have hlt_c : Fintype.card H < Fintype.card K :=
    Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  omega

lemma map_normal_of_surjective {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (N : Subgroup G) [N.Normal] :
    (N.map f).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ h
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨g * x * g⁻¹, ‹N.Normal›.conj_mem x hx g, by simp [map_mul, map_inv]⟩

/-- Any nontrivial normal subgroup `N` of a finite `p`-group `G` contains a central element of order `p`. -/
lemma exists_central_order_p_of_normal [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) (N : Subgroup G) [N.Normal] [Nontrivial N] :
    ∃ z : G, z ∈ N ∧ z ∈ Subgroup.center G ∧ orderOf z = p := by
  have hp : p.Prime := Fact.out
  let _ : MulAction G N :=
    { smul := fun g x => ⟨g * x.1 * g⁻¹, ‹N.Normal›.conj_mem x.1 x.2 g⟩
      one_smul := fun x => by ext; change 1 * x.1 * 1⁻¹ = x.1; group
      mul_smul := fun g h x => by
        ext; change (g * h) * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹; group }
  have hmod := hG.card_modEq_card_fixedPoints N
  have hcard_N : p ∣ Nat.card N := by
    obtain ⟨k, hk⟩ := (hG.to_subgroup N).exists_card_eq
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk
      classical
      have : Fintype N := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hk
      exact not_subsingleton N (Fintype.card_le_one_iff_subsingleton.mp hk.le)
    rw [hk]; exact dvd_pow_self p hk0
  have h1fix : (1 : N) ∈ MulAction.fixedPoints G N := fun g => by
    ext; change g * 1 * g⁻¹ = 1; group
  have hpos_fix : 0 < Nat.card (MulAction.fixedPoints G N) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, h1fix⟩⟩, inferInstance⟩
  have hdvd_fix : p ∣ Nat.card (MulAction.fixedPoints G N) :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hcard_N
  have hgt1 : 1 < Nat.card (MulAction.fixedPoints G N) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos_fix hdvd_fix)
  have : Nontrivial (MulAction.fixedPoints G N) := (Finite.one_lt_card_iff_nontrivial).mp hgt1
  obtain ⟨⟨⟨x, hxN⟩, hxfix⟩, hxne⟩ := exists_ne (⟨1, h1fix⟩ : MulAction.fixedPoints G N)
  have hx1 : x ≠ 1 := fun h => hxne (Subtype.ext (Subtype.ext h))
  have hxZ : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := congrArg Subtype.val (hxfix g)
    change g * x * g⁻¹ = x at hg
    calc g * x = (g * x * g⁻¹) * g := by group
      _ = x * g := by rw [hg]
  obtain ⟨k, hk⟩ := hG x
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  have hj_pos : 0 < j := by
    by_contra h0; have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hj; exact hx1 (orderOf_eq_one_iff.mp hj)
  refine ⟨x ^ (p ^ (j - 1)), N.pow_mem hxN _, Subgroup.pow_mem _ hxZ _, ?_⟩
  rw [orderOf_pow' x (pow_ne_zero _ hp.ne_zero), hj,
    Nat.gcd_eq_right (pow_dvd_pow p (by omega))]
  have hpow : p ^ j = p ^ (j - 1) * p := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  rw [hpow, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

/-- In a finite noncyclic abelian `p`-group `B`, `Ω₁(B) = {b ∈ B | b^p = 1}` has order at least `p^2`. -/
lemma card_omega1_ge_p_sq_of_noncyclic_abelian [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) (B : Subgroup G) (hB_ab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hB_nc : ¬ IsCyclic B) :
    let Ω : Subgroup G :=
      { carrier := {b : G | b ∈ B ∧ b ^ p = 1}
        one_mem' := ⟨B.one_mem, one_pow p⟩
        mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
          rw [Commute.mul_pow (hB_ab a ha.1 b hb.1) p, ha.2, hb.2, mul_one]⟩
        inv_mem' := fun {a} ha => ⟨B.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    p ^ 2 ≤ Nat.card Ω := by
  intro Ω
  have hp : p.Prime := Fact.out
  have hB_p : IsPGroup p B := hG.to_subgroup B
  have hd_ge2 : 2 ≤ dRank p B := by
    by_contra hlt
    exact hB_nc (isCyclic_of_dRank_le_one hB_p (by omega))
  -- Define φ : B →* B by b ↦ b^p!
  let φ : B →* B :=
    { toFun := fun b => b ^ p
      map_one' := one_pow p
      map_mul' := fun a b => Commute.mul_pow (Subtype.ext (hB_ab a.1 a.2 b.1 b.2)) p }
  have hrange_norm : φ.range.Normal := by
    constructor; intro x hx g
    have : g * x * g⁻¹ = x := by
      have hc : g * x = x * g := Subtype.ext (hB_ab g.1 g.2 x.1 x.2)
      rw [hc]; group
    rw [this]; exact hx
  haveI : φ.range.Normal := hrange_norm
  let Q := B ⧸ φ.range
  have hQ_comm : ∀ a b : Q, a * b = b * a := fun a b => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1; exact Subtype.ext (hB_ab x.1 x.2 y.1 y.2)
  have hQ_exp : ∀ a : Q, a ^ p = 1 := fun a => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  letI : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  letI : Module (ZMod p) (Additive Q) :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        change (1 : ZMod p).val • x = x
        rw [ZMod.val_one'' hp.ne_one, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [← mul_nsmul', ZMod.val_mul]
        have hpx : p • x = 0 := hQ_exp (Additive.toMul x)
        have hdiv := Nat.div_add_mod (a.val * b.val) p
        conv_rhs => rw [← hdiv, add_nsmul, mul_comm p, mul_nsmul', hpx, smul_zero, zero_add]
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c x y => nsmul_add x y c.val, add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [← add_nsmul, ZMod.val_add]
        have hpx : p • x = 0 := hQ_exp (Additive.toMul x)
        have hdiv := Nat.div_add_mod (a.val + b.val) p
        conv_rhs => rw [← hdiv, add_nsmul, mul_comm p, mul_nsmul', hpx, smul_zero, zero_add]
      zero_smul := fun x => by change (0 : ZMod p).val • x = 0; simp }
  -- Every derivation B → ZMod p vanishes on φ.range, giving an injection Der → Dual (Additive Q)!
  let emb : Der (RightRep.trivial p B (ZMod p)) →ₗ[ZMod p] Module.Dual (ZMod p) (Additive Q) :=
    { toFun := fun d =>
        have hvan : ∀ x ∈ φ.range, d.1 x = 0 := by
          rintro _ ⟨b, rfl⟩
          have hpow : ∀ n : ℕ, d.1 (b ^ n) = (n : ZMod p) * d.1 b := by
            intro n; induction n with
            | zero => simp [der_one _ d.2]
            | succ n ih =>
              rw [pow_succ, d.2]
              change d.1 (b ^ n) + d.1 b = _
              rw [ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          change d.1 (b ^ p) = 0
          rw [hpow p, ZMod.natCast_self, zero_mul]
        have hwd : ∀ x y : B, (x : Q) = (y : Q) → d.1 x = d.1 y := fun x y hxy => by
          have hmem : x⁻¹ * y ∈ φ.range := QuotientGroup.eq.mp hxy
          have hy : y = x * (x⁻¹ * y) := by group
          conv_rhs => rw [hy]
          rw [d.2]; change d.1 x = d.1 x + d.1 (x⁻¹ * y)
          rw [hvan _ hmem, add_zero]
        { toFun := fun q => d.1 (qOut φ.range (Additive.toMul q))
          map_add' := fun q₁ q₂ => by
            have h12 : ((qOut φ.range (Additive.toMul (q₁ + q₂)) : B) : Q) =
                ((qOut φ.range (Additive.toMul q₁) * qOut φ.range (Additive.toMul q₂) : B) : Q) := by
              rw [qOut_mk, QuotientGroup.mk_mul, qOut_mk, qOut_mk]; rfl
            rw [hwd _ _ h12, d.2]; rfl
          map_smul' := fun c q => by
            change d.1 (qOut φ.range (Additive.toMul (c.val • q))) = c * d.1 (qOut φ.range (Additive.toMul q))
            have hpow : ∀ n : ℕ, d.1 (qOut φ.range (Additive.toMul q) ^ n) =
                (n : ZMod p) * d.1 (qOut φ.range (Additive.toMul q)) := by
              intro n; induction n with
              | zero => simp [der_one _ d.2]
              | succ n ih =>
                rw [pow_succ, d.2]
                change d.1 _ + d.1 _ = _
                rw [ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            have hmk : ((qOut φ.range (Additive.toMul (c.val • q)) : B) : Q) =
                ((qOut φ.range (Additive.toMul q) ^ c.val : B) : Q) := by
              rw [qOut_mk, QuotientGroup.mk_pow, qOut_mk]; rfl
            rw [hwd _ _ hmk, hpow c.val, ZMod.natCast_zmod_val] }
      map_add' := fun a b => by ext q; rfl
      map_smul' := fun c a => by ext q; rfl }
  have hemb_inj : Function.Injective emb := by
    intro d₁ d₂ h
    ext b
    have hq := congrArg (fun f : Module.Dual (ZMod p) (Additive Q) => f (Additive.ofMul (b : Q))) h
    have hwd : ∀ (d : Der (RightRep.trivial p B (ZMod p))), d.1 (qOut φ.range (b : Q)) = d.1 b := by
      intro d
      have hmem : (qOut φ.range (b : Q))⁻¹ * b ∈ φ.range := QuotientGroup.eq.mp (qOut_mk φ.range (b : Q))
      rcases hmem with ⟨u, hu⟩
      have hu' : u ^ p = (qOut φ.range (b : Q))⁻¹ * b := hu
      have hb : b = qOut φ.range (b : Q) * u ^ p := by rw [hu']; group
      have hpow : ∀ n : ℕ, d.1 (u ^ n) = (n : ZMod p) * d.1 u := by
        intro n; induction n with
        | zero => simp [der_one _ d.2]
        | succ n ih =>
          rw [pow_succ, d.2]; change d.1 _ + d.1 _ = _
          rw [ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      conv_rhs => rw [hb]
      rw [d.2]; change d.1 _ = d.1 _ + d.1 (u ^ p)
      rw [hpow p, ZMod.natCast_self, zero_mul, add_zero]
    change d₁.1 (qOut φ.range (b : Q)) = d₂.1 (qOut φ.range (b : Q)) at hq
    rwa [hwd d₁, hwd d₂] at hq
  have hle_dim : 2 ≤ Module.finrank (ZMod p) (Additive Q) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hemb_inj
    rw [Subspace.dual_finrank_eq (K := ZMod p) (V := Additive Q)] at h1
    exact hd_ge2.trans h1
  have hcardQ : Nat.card Q = p ^ Module.finrank (ZMod p) (Additive Q) := by
    classical
    have : Fintype Q := Fintype.ofFinite _
    have : Fintype (Additive Q) := Fintype.ofFinite _
    have hM := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive Q)
    rw [ZMod.card] at hM
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Additive.ofMul, hM]
  have hcard_eq : Nat.card Ω = Nat.card Q := by
    have hker_eq : Nat.card φ.ker = Nat.card Ω :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, hker_eq] at h1
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.range
    have hpos : 0 < Nat.card φ.range := Nat.card_pos
    have : Nat.card Ω * Nat.card φ.range = Nat.card Q * Nat.card φ.range := by
      rw [mul_comm (Nat.card Ω), ← h1, h2]
    exact mul_right_cancel₀ hpos.ne' this
  rw [hcard_eq, hcardQ]
  exact Nat.pow_le_pow_right hp.pos hle_dim

/-- If `G` is a finite `p`-group containing a noncyclic normal abelian subgroup `B`,
    then for any central subgroup `U` of order `p`, there is `x` of order `p` outside `U`
    such that `U ⊔ ⟨x⟩` is normal in `G` (and elementary abelian of order `p^2`). -/
lemma exists_normal_elemAbelian_rank2_of_noncyclic_normal_abelian [Fact p.Prime]
    {G : Type} [Group G] [Finite G] (hG : IsPGroup p G)
    (B : Subgroup G) [B.Normal] (hB_ab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hB_nc : ¬ IsCyclic B)
    (U : Subgroup G) (hU_cent : U ≤ Subgroup.center G) (hU_card : Nat.card U = p) :
    ∃ x : G, orderOf x = p ∧ x ∉ U ∧ (U ⊔ Subgroup.zpowers x).Normal := by
  have hp : p.Prime := Fact.out
  let Ω : Subgroup G :=
    { carrier := {b : G | b ∈ B ∧ b ^ p = 1}
      one_mem' := ⟨B.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hB_ab a ha.1 b hb.1) p, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha => ⟨B.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hΩ_norm : Ω.Normal := by
    constructor; intro x hx g
    exact ⟨‹B.Normal›.conj_mem x hx.1 g, by
      have := conj_pow_eq g⁻¹ x p
      simpa [hx.2] using this⟩
  haveI : Ω.Normal := hΩ_norm
  have hΩ_card : p ^ 2 ≤ Nat.card Ω := card_omega1_ge_p_sq_of_noncyclic_abelian hG B hB_ab hB_nc
  have hU_norm : U.Normal := Subgroup.normal_of_le_center hU_cent
  haveI : U.Normal := hU_norm
  by_cases hUΩ : U ≤ Ω
  · -- Ω / U is a nontrivial normal subgroup of G / U!
    let Q := Ω.map (QuotientGroup.mk' U)
    have hQ_norm : Q.Normal := map_normal_of_surjective (QuotientGroup.mk' U) QuotientGroup.mk_surjective Ω
    haveI : Q.Normal := hQ_norm
    have hQ_nt : Nontrivial Q := by
      have hcard_lt : Nat.card U < Nat.card Ω := by
        rw [hU_card]; nlinarith [hp.two_le]
      have hnotle : ¬ Ω ≤ U := by
        intro hle
        classical
        have : Fintype G := Fintype.ofFinite G
        have : Fintype.card Ω ≤ Fintype.card U := by
          have := Set.card_le_card (SetLike.coe_subset_coe.mpr hle)
          simpa using this
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_lt
        omega
      obtain ⟨x, hxΩ, hxU⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
      exact ⟨⟨⟨(x : G ⧸ U), ⟨x, hxΩ, rfl⟩⟩, 1, fun h =>
        hxU ((QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val h))⟩⟩
    obtain ⟨q, ⟨x, hxΩ, rfl⟩, hq_cent, hq_ord⟩ :=
      exists_central_order_p_of_normal (hG.to_quotient U) Q
    have hq_cent' : (x : G ⧸ U) ∈ Subgroup.center (G ⧸ U) := hq_cent
    have hq_ord' : orderOf (x : G ⧸ U) = p := hq_ord
    have hx_notU : x ∉ U := fun hxU => by
      have h1 : (x : G ⧸ U) = 1 := (QuotientGroup.eq_one_iff x).mpr hxU
      rw [h1, orderOf_one] at hq_ord'; exact hp.ne_one hq_ord'.symm
    have hx_ord : orderOf x = p := by
      have hdvd := orderOf_dvd_of_pow_eq_one hxΩ.2
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1 ▸ U.one_mem) hx_notU
      · exact hp'
    refine ⟨x, hx_ord, hx_notU, ?_⟩
    have heq : U ⊔ Subgroup.zpowers x = (Subgroup.zpowers (x : G ⧸ U)).comap (QuotientGroup.mk' U) := by
      ext g; constructor
      · intro hg
        rcases (mem_sup_normal U (Subgroup.zpowers x)).mp hg with ⟨u, hu, _, ⟨k, rfl⟩, rfl⟩
        refine ⟨k, ?_⟩
        change (x : G ⧸ U) ^ k = ((u * x ^ k : G) : G ⧸ U)
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr hu, one_mul, QuotientGroup.mk_zpow]
      · rintro ⟨k, hk⟩
        have h1 : ((x ^ k : G) : G ⧸ U) = (g : G ⧸ U) := by simpa [QuotientGroup.mk_zpow] using hk
        have hu : (x ^ k)⁻¹ * g ∈ U := QuotientGroup.eq.mp h1
        have huc := Subgroup.mem_center_iff.mp (hU_cent hu) (x ^ k)
        have hg_eq : g = ((x ^ k)⁻¹ * g) * x ^ k := by rw [← huc]; group
        rw [hg_eq]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right ⟨k, rfl⟩)
    rw [heq]
    have hzp_norm : (Subgroup.zpowers (x : G ⧸ U)).Normal :=
      Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hq_cent')
    constructor
    intro g hg a
    change ((a * g * a⁻¹ : G) : G ⧸ U) ∈ Subgroup.zpowers (x : G ⧸ U)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact hzp_norm.conj_mem (g : G ⧸ U) hg (a : G ⧸ U)
  · -- Pick central x ∈ Ω ∩ Z(G) of order p; then x ∉ U since |U| = p and ¬ U ≤ Ω!
    have hΩ_nt : Nontrivial Ω :=
      (Finite.one_lt_card_iff_nontrivial).mp (by nlinarith [hp.two_le])
    obtain ⟨x, hxΩ, hxZ, hx_ord⟩ := exists_central_order_p_of_normal hG Ω
    have hx_notU : x ∉ U := by
      intro hxU
      have hU_eq : Subgroup.zpowers x = U :=
        subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxU) (by rw [Nat.card_zpowers, hx_ord, hU_card])
      exact hUΩ (hU_eq ▸ Subgroup.zpowers_le.mpr hxΩ)
    refine ⟨x, hx_ord, hx_notU, ?_⟩
    exact Subgroup.normal_of_le_center (sup_le hU_cent (Subgroup.zpowers_le.mpr hxZ))

/-- Any maximal normal abelian subgroup `A` of a finite `p`-group `G` is self-centralizing (`C_G(A) = A`). -/
lemma centralizer_eq_of_max_normal_abelian [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) (A : Subgroup G) [A.Normal]
    (hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA_max : ∀ B : Subgroup G, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A) :
    Subgroup.centralizer (A : Set G) = A := by
  apply le_antisymm _ (fun a ha b hb => hA_ab b hb a ha)
  by_contra hnotle
  let C := Subgroup.centralizer (A : Set G)
  have hC_norm : C.Normal := by
    constructor
    intro c hc g a ha
    have hga : g⁻¹ * a * g ∈ A := by
      have := ‹A.Normal›.conj_mem a ha g⁻¹; simpa [mul_assoc] using this
    have h1 := hc (g⁻¹ * a * g) hga
    calc a * (g * c * g⁻¹) = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [h1]
      _ = (g * c * g⁻¹) * a := by group
  have hAC : A < C := lt_of_le_of_ne (fun a ha b hb => hA_ab b hb a ha) (fun h => hnotle (le_of_eq h.symm))
  -- C/A is a nontrivial normal subgroup of the finite p-group G/A, so it meets Z(G/A) nontrivially!
  let CA : Subgroup (G ⧸ A) := C.map (QuotientGroup.mk' A)
  have hCA_norm : CA.Normal := map_normal_of_surjective (QuotientGroup.mk' A) QuotientGroup.mk_surjective C
  haveI : CA.Normal := hCA_norm
  have hCA_nt : Nontrivial CA := by
    obtain ⟨c, hcC, hcA⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    exact ⟨⟨⟨(c : G ⧸ A), ⟨c, hcC, rfl⟩⟩, 1, fun h => hcA ((QuotientGroup.eq_one_iff c).mp (congrArg Subtype.val h))⟩⟩
  have hGA_p : IsPGroup p (G ⧸ A) := hG.to_quotient A
  obtain ⟨q, ⟨c, hcC, rfl⟩, hq_cent, hq_ord⟩ := exists_central_order_p_of_normal hGA_p CA
  have hq_cent' : (c : G ⧸ A) ∈ Subgroup.center (G ⧸ A) := hq_cent
  have hq_ord' : orderOf (c : G ⧸ A) = p := hq_ord
  have hc_notA : c ∉ A := fun hcA => by
    have : (c : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff c).mpr hcA
    rw [this, orderOf_one] at hq_ord'; exact (Fact.out : p.Prime).ne_one hq_ord'.symm
  -- Let B = A ⊔ zpowers c! Then B is normal, abelian, and A < B!
  let B : Subgroup G := A ⊔ Subgroup.zpowers c
  have hB_mem : ∀ x ∈ B, ∃ a ∈ A, ∃ k : ℤ, x = a * c ^ k := by
    intro x hx
    rcases (mem_sup_normal A (Subgroup.zpowers c)).mp hx with ⟨a, ha, u, hu, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    exact ⟨a, ha, k, rfl⟩
  have hB_norm : B.Normal := by
    constructor
    intro x hx g
    rcases hB_mem x hx with ⟨a, ha, k, rfl⟩
    have hga : g * a * g⁻¹ ∈ A := ‹A.Normal›.conj_mem a ha g
    have hgc : g * c * g⁻¹ ∈ B := by
      have hfix' : (g : G ⧸ A) * (c : G ⧸ A) * (g : G ⧸ A)⁻¹ = (c : G ⧸ A) := by
        rw [Subgroup.mem_center_iff.mp hq_cent' (g : G ⧸ A)]; group
      have h1 : ((g * c * g⁻¹ : G) : G ⧸ A) = (c : G ⧸ A) := by
        simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hfix'
      have ha' : (g * c * g⁻¹) * c⁻¹ ∈ A := by
        have := QuotientGroup.eq.mp h1.symm
        have := ‹A.Normal›.conj_mem _ this c
        have h2 : c * (c⁻¹ * (g * c * g⁻¹)) * c⁻¹ = g * c * g⁻¹ * c⁻¹ := by group
        exact h2 ▸ this
      have : g * c * g⁻¹ = (g * c * g⁻¹ * c⁻¹) * c := by group
      rw [this]; exact B.mul_mem (Subgroup.mem_sup_left ha') (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))
    have heq : g * (a * c ^ k) * g⁻¹ = (g * a * g⁻¹) * (g * c * g⁻¹) ^ k := by
      have h1 : (g * c * g⁻¹) ^ k = g * c ^ k * g⁻¹ := by simpa using conj_zpow_eq g⁻¹ c k
      rw [h1]; group
    rw [heq]; exact B.mul_mem (Subgroup.mem_sup_left hga) (B.zpow_mem hgc k)
  have hB_ab : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := by
    intro x hx y hy
    rcases hB_mem x hx with ⟨a₁, ha₁, k₁, rfl⟩
    rcases hB_mem y hy with ⟨a₂, ha₂, k₂, rfl⟩
    have hc1 : ∀ a ∈ A, a * c ^ k₁ = c ^ k₁ * a := fun a ha => Commute.zpow_right (hcC a ha) k₁
    have hc2 : ∀ a ∈ A, a * c ^ k₂ = c ^ k₂ * a := fun a ha => Commute.zpow_right (hcC a ha) k₂
    calc (a₁ * c ^ k₁) * (a₂ * c ^ k₂) = a₁ * (c ^ k₁ * a₂) * c ^ k₂ := by group
      _ = a₁ * (a₂ * c ^ k₁) * c ^ k₂ := by rw [← hc1 a₂ ha₂]
      _ = (a₁ * a₂) * (c ^ k₁ * c ^ k₂) := by group
      _ = (a₂ * a₁) * (c ^ k₂ * c ^ k₁) := by rw [hA_ab a₁ ha₁ a₂ ha₂, ← zpow_add, add_comm, zpow_add]
      _ = a₂ * (a₁ * c ^ k₂) * c ^ k₁ := by group
      _ = a₂ * (c ^ k₂ * a₁) * c ^ k₁ := by rw [hc2 a₁ ha₁]
      _ = (a₂ * c ^ k₂) * (a₁ * c ^ k₁) := by group
  have hBA := hA_max B hB_norm hB_ab le_sup_left
  exact hc_notA (hBA ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers c))

/-- Existence of a maximal normal abelian subgroup in any finite group. -/
lemma exists_max_normal_abelian {G : Type} [Group G] [Finite G] :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ B : Subgroup G, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let isNA (F : Subgroup G) : Prop := F.Normal ∧ ∀ a ∈ F, ∀ b ∈ F, a * b = b * a
  let cands : Finset (Subgroup G) := Finset.univ.filter isNA
  have hbot : (⊥ : Subgroup G) ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Subgroup.normal_bot, fun a ha b hb => by
      rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image cands (fun F => Nat.card F) ⟨⊥, hbot⟩
  rcases (Finset.mem_filter.mp hAmem).2 with ⟨hAn, hAab⟩
  refine ⟨A, hAn, hAab, fun B hBn hBab hAB => ?_⟩
  have hBmem : B ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBn, hBab⟩
  have hle := hAmax B hBmem
  by_contra hne
  have hlt : A < B := lt_of_le_of_ne hAB (Ne.symm hne)
  have hlt_card : Nat.card A < Nat.card B := by
    have : Fintype.card A < Fintype.card B := Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
    simpa [Nat.card_eq_fintype_card] using this
  omega


end Gorenstein5410

end BerkovichOuterOrder
