import Conjectures.MathEncyclopedia.BerkovichOuterOrder.Derivations

/-!
# Section 3: The Centralizer of a Maximal Normal Elementary Abelian Subgroup

Original formalization of Section 3 of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (arXiv:2611.29482),
including Propositions 3.1 (`power`), 3.2 (`free`), and 3.4 (`structure`).
-/

namespace BerkovichOuterOrder

open scoped BigOperators Pointwise

lemma conj_pow_eq {G : Type} [Group G] (g x : G) : ∀ n : ℕ, (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih]; group

lemma conj_zpow_eq {G : Type} [Group G] (g x : G) (k : ℤ) : (g⁻¹ * x * g) ^ k = g⁻¹ * x ^ k * g := by
  cases k with
  | ofNat n => simpa using conj_pow_eq g x n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [conj_pow_eq]
    group

lemma mem_sup_normal {G : Type} [Group G] (N H : Subgroup G) [N.Normal] {x : G} :
    x ∈ N ⊔ H ↔ ∃ n ∈ N, ∃ h ∈ H, x = n * h := by
  let K : Subgroup G :=
    { carrier := {x : G | ∃ n ∈ N, ∃ h ∈ H, x = n * h}
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨n₁, hn₁, h₁, hh₁, rfl⟩ ⟨n₂, hn₂, h₂, hh₂, rfl⟩
        have hn₂' : h₁ * n₂ * h₁⁻¹ ∈ N := ‹N.Normal›.conj_mem n₂ hn₂ h₁
        exact ⟨n₁ * (h₁ * n₂ * h₁⁻¹), N.mul_mem hn₁ hn₂', h₁ * h₂, H.mul_mem hh₁ hh₂, by group⟩
      inv_mem' := by
        rintro _ ⟨n, hn, h, hh, rfl⟩
        have hn' : h⁻¹ * n⁻¹ * h ∈ N := by
          have := ‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hn) h⁻¹
          simpa [mul_assoc] using this
        exact ⟨h⁻¹ * n⁻¹ * h, hn', h⁻¹, H.inv_mem hh, by group⟩ }
  have hle : N ⊔ H ≤ K := sup_le
    (fun n hn => ⟨n, hn, 1, H.one_mem, (mul_one n).symm⟩)
    (fun h hh => ⟨1, N.one_mem, h, hh, (one_mul h).symm⟩)
  constructor
  · exact fun hx => hle hx
  · rintro ⟨n, hn, h, hh, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hh)

lemma orderOf_dvd_of_zpow_eq_one' {G : Type} [Group G] {g : G} {k : ℤ} (h : g ^ k = 1) :
    (orderOf g : ℤ) ∣ k := by
  have hnat : g ^ k.natAbs = 1 := by
    rcases Int.natAbs_eq k with hk | hk
    · rw [← zpow_natCast, ← hk]; exact h
    · have : (g ^ (k.natAbs : ℤ))⁻¹ = 1 := by rw [← zpow_neg, ← hk]; exact h
      rw [zpow_natCast, inv_eq_one] at this; exact this
  exact Int.natCast_dvd.mpr (orderOf_dvd_of_pow_eq_one hnat)

lemma pow_eq_one_of_orderOf_eq {G : Type} [Group G] {g : G} {n : ℕ} (h : orderOf g = n) :
    g ^ n = 1 := h ▸ pow_orderOf_eq_one g

/-- Quotient representative helper avoiding `Quotient.out` type inference issues on `P ⧸ H`. -/
noncomputable def qOut {G : Type} [Group G] (H : Subgroup G) (q : G ⧸ H) : G :=
  Classical.choose (QuotientGroup.mk_surjective q)

lemma qOut_mk {G : Type} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    ((qOut H q : G) : G ⧸ H) = q :=
  Classical.choose_spec (QuotientGroup.mk_surjective q)

/-! ### Elementary `p`-group Helpers: Trivial-Action `bVal` and Cyclic Criterion -/

section PGroupBasic

variable {p : ℕ}

/-- A finite nontrivial `p`-group has a nontrivial center. -/
lemma center_nontrivial_of_isPGroup [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) [Nontrivial S] :
    ∃ z : S, z ∈ Subgroup.center S ∧ z ≠ 1 := by
  have hnt := hS.center_nontrivial
  obtain ⟨⟨z, hz⟩, hne⟩ := exists_ne (1 : Subgroup.center S)
  exact ⟨z, hz, fun h => hne (Subtype.ext h)⟩

/-- A finite nontrivial `p`-group has a central element of order `p`. -/
lemma exists_central_order_p [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) [Nontrivial S] :
    ∃ z : S, z ∈ Subgroup.center S ∧ orderOf z = p := by
  obtain ⟨z, hz, hz1⟩ := center_nontrivial_of_isPGroup hS
  obtain ⟨k, hk⟩ := hS z
  have hord_dvd : orderOf z ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  have hp : p.Prime := Fact.out
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hj
    exact hz1 (orderOf_eq_one_iff.mp hj)
  refine ⟨z ^ (p ^ (j - 1)), Subgroup.pow_mem _ hz _, ?_⟩
  rw [orderOf_pow' z (pow_ne_zero _ hp.ne_zero), hj]
  have hdvd : p ^ (j - 1) ∣ p ^ j := pow_dvd_pow p (by omega)
  rw [Nat.gcd_eq_right hdvd]
  have hpow : p ^ j = p ^ (j - 1) * p := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  rw [hpow, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

/-- In a finite `p`-group, every proper subgroup is strictly contained in its normalizer. -/
lemma lt_normalizer_of_lt_top [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) {H : Subgroup S} (hH : H < ⊤) :
    H < Subgroup.normalizer (H : Set S) := by
  have hp : p.Prime := Fact.out
  have hH_le : H ≤ Subgroup.normalizer (H : Set S) := Subgroup.le_normalizer
  refine lt_of_le_of_ne hH_le (fun heq => ?_)
  -- H acts by left multiplication on S ⧸ H; fixed points correspond to normalizer / H!
  let _ : MulAction H (S ⧸ H) :=
    { smul := fun h x => h.1 • x
      one_smul := fun x => one_smul S x
      mul_smul := fun h₁ h₂ x => mul_smul h₁.1 h₂.1 x }
  have hH_p : IsPGroup p H := hS.to_subgroup H
  have hmod := hH_p.card_modEq_card_fixedPoints (S ⧸ H)
  have hcard_quot : p ∣ Nat.card (S ⧸ H) := by
    have hcard_S := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    obtain ⟨k, hk⟩ := hS.exists_card_eq
    obtain ⟨j, hj⟩ := hH_p.exists_card_eq
    rw [hk, hj] at hcard_S
    have hj_lt : j < k := by
      by_contra hge
      have hcard_le : Nat.card S ≤ Nat.card H := by rw [hk, hj]; exact Nat.pow_le_pow_right hp.pos (by omega)
      classical
      have : Fintype S := Fintype.ofFinite S
      have hlt_c : Fintype.card H < Fintype.card S := by
        simpa using Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hH)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_le
      omega
    have hq_eq : Nat.card (S ⧸ H) = p ^ (k - j) := by
      have hmul : p ^ k = p ^ (k - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
      rw [hmul] at hcard_S
      exact mul_right_cancel₀ (pow_ne_zero j hp.ne_zero) hcard_S.symm
    rw [hq_eq]
    exact dvd_pow_self p (by omega)
  have hbase_fix : baseCoset H ∈ MulAction.fixedPoints H (S ⧸ H) :=
    fun h => smul_baseCoset_of_mem H h.2
  have hpos_fix : 0 < Nat.card (MulAction.fixedPoints H (S ⧸ H)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨baseCoset H, hbase_fix⟩⟩, inferInstance⟩
  have hdvd_fix : p ∣ Nat.card (MulAction.fixedPoints H (S ⧸ H)) :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hcard_quot
  have hgt1 : 1 < Nat.card (MulAction.fixedPoints H (S ⧸ H)) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos_fix hdvd_fix)
  have : Nontrivial (MulAction.fixedPoints H (S ⧸ H)) :=
    (Finite.one_lt_card_iff_nontrivial).mp hgt1
  obtain ⟨⟨x, hx_fix⟩, hx_ne⟩ := exists_ne (⟨baseCoset H, hbase_fix⟩ : MulAction.fixedPoints H (S ⧸ H))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg_notH : g ∉ H := fun hgH => by
    apply hx_ne; apply Subtype.ext
    change QuotientGroup.mk (s := H) g = baseCoset H
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hgH)
  -- Since gH is fixed by H, g⁻¹ * h * g ∈ H for all h ∈ H!
  have hconj_in : ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
    intro h hh
    have h1 : QuotientGroup.mk (s := H) (h * g) = QuotientGroup.mk (s := H) g := hx_fix ⟨h, hh⟩
    have h2 : (h * g)⁻¹ * g ∈ H := QuotientGroup.eq.mp h1
    have h3 : g⁻¹ * h⁻¹ * g ∈ H := by simpa [mul_assoc] using h2
    have h4 := H.inv_mem h3
    simpa [mul_assoc] using h4
  -- Since H is finite, h ↦ g⁻¹ * h * g is a bijection H → H, so g * h * g⁻¹ ∈ H for all h ∈ H!
  have hconj_bij : Function.Bijective (fun h : H => (⟨g⁻¹ * h.1 * g, hconj_in h.1 h.2⟩ : H)) := by
    have hinj : Function.Injective (fun h : H => (⟨g⁻¹ * h.1 * g, hconj_in h.1 h.2⟩ : H)) := by
      intro a b hab
      have h1 : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congrArg Subtype.val hab
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hg_norm : g ∈ Subgroup.normalizer (H : Set S) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      obtain ⟨u, hu⟩ := hconj_bij.2 ⟨h, hh⟩
      have hu1 : g⁻¹ * u.1 * g = h := congrArg Subtype.val hu
      have h2 : g * h * g⁻¹ = u.1 := by rw [← hu1]; group
      rw [h2]; exact u.2
    · intro hh
      have h1 := hconj_in (g * h * g⁻¹) hh
      have h2 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      exact h2 ▸ h1
  exact hg_notH (heq ▸ hg_norm)

/-- Every maximal proper subgroup of a finite `p`-group is normal of index `p`,
    and hence is the kernel of a nonzero homomorphism `S →* Multiplicative (ZMod p)`. -/
lemma exists_hom_zmod_ker_eq_of_maximal [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) {M : Subgroup S} (hM_lt : M < ⊤)
    (hM_max : ∀ K : Subgroup S, M < K → K = ⊤) :
    M.Normal ∧ ∃ φ : S →* Multiplicative (ZMod p),
      (∀ x : S, φ x = 1 ↔ x ∈ M) ∧ Function.Surjective φ := by
  have hp : p.Prime := Fact.out
  have hnorm_eq : Subgroup.normalizer (M : Set S) = ⊤ :=
    hM_max (Subgroup.normalizer (M : Set S)) (lt_normalizer_of_lt_top hS hM_lt)
  have hM_norm : M.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm_eq
  refine ⟨hM_norm, ?_⟩
  have : M.Normal := hM_norm
  have hQ_p : IsPGroup p (S ⧸ M) := hS.to_quotient M
  have hQ_nt : Nontrivial (S ⧸ M) := by
    obtain ⟨x, hx⟩ : ∃ x : S, x ∉ M := by
      by_contra hall; push Not at hall
      exact hM_lt.ne (eq_top_iff.mpr fun x _ => hall x)
    exact ⟨⟨(x : S ⧸ M), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  obtain ⟨q, _, hq_ord⟩ := exists_central_order_p hQ_p
  let K : Subgroup S := (Subgroup.zpowers q).comap (QuotientGroup.mk' M)
  have hMK : M < K := by
    refine lt_of_le_of_ne (fun x hx => by
      change (x : S ⧸ M) ∈ Subgroup.zpowers q
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact Subgroup.one_mem _) (fun heq => ?_)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q
    have hxK : x ∈ K := by
      change (x : S ⧸ M) ∈ Subgroup.zpowers q
      rw [hx]; exact Subgroup.mem_zpowers q
    rw [← heq] at hxK
    have hq1 : q = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxK
    rw [hq1, orderOf_one] at hq_ord
    exact hp.ne_one hq_ord.symm
  have hK_top : K = ⊤ := hM_max K hMK
  have hQ_cyc : ∀ y : S ⧸ M, y ∈ Subgroup.zpowers q := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx : x ∈ K := hK_top ▸ Subgroup.mem_top x
    exact hx
  have hpow_surj : ∀ y : S ⧸ M, ∃ k : ZMod p, q ^ k.val = y := by
    intro y
    obtain ⟨n, hn⟩ := hQ_cyc y
    refine ⟨(n : ZMod p), ?_⟩
    have hqp : q ^ p = 1 := hq_ord ▸ pow_orderOf_eq_one q
    have hqpz : q ^ (p : ℤ) = 1 := by rw [zpow_natCast]; exact hqp
    have h1 : q ^ (n : ℤ) = q ^ ((n : ZMod p).val : ℤ) := by
      have hdvd : (p : ℤ) ∣ n - ((n : ZMod p).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨t, ht⟩ := hdvd
      have hn' : n = ((n : ZMod p).val : ℤ) + (p : ℤ) * t := by omega
      conv_lhs => rw [hn', zpow_add, zpow_mul, hqpz, one_zpow, mul_one]
    have hn' : q ^ n = y := hn
    rw [← hn', h1, zpow_natCast]
  have hpow_inj : ∀ a b : ZMod p, q ^ a.val = q ^ b.val → a = b := by
    intro a b hab
    have h1 : a.val = b.val := by
      have ha : a.val < p := a.val_lt
      have hb : b.val < p := b.val_lt
      wlog hle : a.val ≤ b.val generalizing a b
      · exact (this b a hab.symm hb ha (by omega)).symm
      have hsub : q ^ (b.val - a.val) = 1 := by
        have : q ^ a.val * q ^ (b.val - a.val) = q ^ a.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hab.symm
        exact mul_left_cancel this
      have hdvd : p ∣ b.val - a.val := by
        have hdvd' : orderOf q ∣ b.val - a.val := orderOf_dvd_of_pow_eq_one hsub
        rwa [hq_ord] at hdvd'
      have hlt : b.val - a.val < p := by omega
      have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    exact (ZMod.val_injective p) h1
  let eQ : (S ⧸ M) → ZMod p := fun y => Classical.choose (hpow_surj y)
  have heQ_spec : ∀ y : S ⧸ M, q ^ (eQ y).val = y := fun y => Classical.choose_spec (hpow_surj y)
  let φ : S →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (eQ (x : S ⧸ M))
      map_one' := by
        change Multiplicative.ofAdd (eQ 1) = Multiplicative.ofAdd 0
        apply congrArg Multiplicative.ofAdd
        apply hpow_inj
        rw [heQ_spec, ZMod.val_zero, pow_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (eQ ((x * y : S) : S ⧸ M)) =
          Multiplicative.ofAdd (eQ (x : S ⧸ M) + eQ (y : S ⧸ M))
        apply congrArg Multiplicative.ofAdd
        apply hpow_inj
        rw [heQ_spec, QuotientGroup.mk_mul]
        conv_lhs => rw [← heQ_spec (x : S ⧸ M), ← heQ_spec (y : S ⧸ M), ← pow_add]
        have hqp : q ^ p = 1 := hq_ord ▸ pow_orderOf_eq_one q
        have hmod : (eQ (x : S ⧸ M) + eQ (y : S ⧸ M)).val =
            ((eQ (x : S ⧸ M)).val + (eQ (y : S ⧸ M)).val) % p := ZMod.val_add _ _
        rw [hmod]
        have hdiv := Nat.div_add_mod ((eQ (x : S ⧸ M)).val + (eQ (y : S ⧸ M)).val) p
        conv_lhs => rw [← hdiv, pow_add, pow_mul, hqp, one_pow, one_mul] }
  refine ⟨φ, fun x => ?_, fun c => ?_⟩
  · constructor
    · intro h0
      have he0 : eQ (x : S ⧸ M) = 0 := congrArg Multiplicative.toAdd h0
      have hx1 : (x : S ⧸ M) = 1 := by rw [← heQ_spec (x : S ⧸ M), he0, ZMod.val_zero, pow_zero]
      exact (QuotientGroup.eq_one_iff x).mp hx1
    · intro hx
      change Multiplicative.ofAdd (eQ (x : S ⧸ M)) = Multiplicative.ofAdd 0
      apply congrArg Multiplicative.ofAdd
      apply hpow_inj
      rw [heQ_spec, (QuotientGroup.eq_one_iff x).mpr hx, ZMod.val_zero, pow_zero]
  · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (q ^ (Multiplicative.toAdd c).val)
    refine ⟨x, ?_⟩
    change Multiplicative.ofAdd (eQ (x : S ⧸ M)) = c
    have h1 : eQ (x : S ⧸ M) = Multiplicative.toAdd c := by
      apply hpow_inj; rw [heQ_spec, hx]
    rw [h1]; rfl

/-- Every proper subgroup of a finite group is contained in a maximal proper subgroup. -/
lemma exists_maximal_proper_subgroup {S : Type} [Group S] [Finite S]
    {K : Subgroup S} (hK : K < ⊤) :
    ∃ M : Subgroup S, K ≤ M ∧ M < ⊤ ∧ ∀ N : Subgroup S, M < N → N = ⊤ := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let cands : Finset (Subgroup S) := Finset.univ.filter (fun M => K ≤ M ∧ M < ⊤)
  have hne : cands.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hK⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cands (fun M => Nat.card M) hne
  rcases (Finset.mem_filter.mp hMmem).2 with ⟨hKM, hMlt⟩
  refine ⟨M, hKM, hMlt, fun N hMN => ?_⟩
  by_contra hNtop
  have hNlt : N < ⊤ := lt_top_iff_ne_top.mpr hNtop
  have hNmem : N ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKM.trans hMN.le, hNlt⟩
  have hle := hMmax N hNmem
  have hlt_card : Nat.card M < Nat.card N := by
    have : Fintype.card M < Fintype.card N := Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hMN)
    simpa [Nat.card_eq_fintype_card] using this
  omega

/-- The rank `d(S) = finrank (ZMod p) (Der (trivial p S (ZMod p)))`. -/
noncomputable def dRank (p : ℕ) (S : Type) [Group S] : ℕ :=
  Module.finrank (ZMod p) (Der (RightRep.trivial p S (ZMod p)))

/-- For a trivial action on `M`, `dim Der(S, M) = d(S) * dim M`,
    so `b_S(M) = (d(S) - 1) * dim M`. -/
lemma bVal_trivial [Fact p.Prime] {S : Type} [Group S] [Finite S]
    {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M] :
    bVal (RightRep.trivial p S M) =
      ((dRank p S : ℤ) - 1) * (Module.finrank (ZMod p) M : ℤ) := by
  classical
  let ι := Fin (Module.finrank (ZMod p) M)
  let B : Module.Basis ι (ZMod p) M := Module.finBasis (ZMod p) M
  let e : Der (RightRep.trivial p S M) ≃ₗ[ZMod p] (ι → Der (RightRep.trivial p S (ZMod p))) :=
    { toFun := fun d i => ⟨fun s => B.repr (d.1 s) i, fun g h => by
        dsimp only; rw [d.2 g h]; simp [RightRep.trivial]⟩
      invFun := fun f => ⟨fun s => ∑ i : ι, (f i).1 s • B i, fun g h => by
        dsimp only
        simp only [RightRep.trivial, LinearMap.id_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(f i).2 g h, add_smul]
        rfl⟩
      left_inv := fun d => by
        ext s
        simp [B.sum_repr (d.1 s)]
      right_inv := fun f => by
        ext i s
        simp [Finsupp.single_apply]
      map_add' := fun a b => by ext i s; simp
      map_smul' := fun c a => by ext i s; simp }
  have hdim : Module.finrank (ZMod p) (Der (RightRep.trivial p S M)) =
      Module.finrank (ZMod p) M * dRank p S := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rfl
  unfold bVal
  rw [hdim]
  push_cast
  ring

/-- A finite `p`-group with `dRank p S ≤ 1` is cyclic! (Elementary proof without Frattini.) -/
lemma isCyclic_of_dRank_le_one [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) (hd : dRank p S ≤ 1) : IsCyclic S := by
  classical
  by_contra hnc
  have hS_nt : Nontrivial S := by
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    exact hnc ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  have hbot_lt : (⊥ : Subgroup S) < ⊤ := bot_lt_top
  obtain ⟨M₁, _, hM₁_lt, hM₁_max⟩ := exists_maximal_proper_subgroup hbot_lt
  obtain ⟨_, φ₁, hφ₁_ker, _⟩ := exists_hom_zmod_ker_eq_of_maximal hS hM₁_lt hM₁_max
  obtain ⟨x, hx⟩ : ∃ x : S, x ∉ M₁ := by
    by_contra hall; push Not at hall
    exact hM₁_lt.ne (eq_top_iff.mpr fun s _ => hall s)
  have hzp_lt : Subgroup.zpowers x < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hnc
    refine ⟨⟨x, fun y => ?_⟩⟩
    have hy : y ∈ Subgroup.zpowers x := htop ▸ Subgroup.mem_top y
    exact hy
  obtain ⟨M₂, hM₂_ge, hM₂_lt, hM₂_max⟩ := exists_maximal_proper_subgroup hzp_lt
  obtain ⟨_, φ₂, hφ₂_ker, _⟩ := exists_hom_zmod_ker_eq_of_maximal hS hM₂_lt hM₂_max
  have hxM₂ : x ∈ M₂ := hM₂_ge (Subgroup.mem_zpowers x)
  -- Convert φ₁, φ₂ into elements of Der (trivial p S (ZMod p))
  let d₁ : Der (RightRep.trivial p S (ZMod p)) :=
    ⟨fun s => Multiplicative.toAdd (φ₁ s), fun g h => by
      change Multiplicative.toAdd (φ₁ (g * h)) =
        Multiplicative.toAdd (φ₁ g) + Multiplicative.toAdd (φ₁ h)
      rw [map_mul]; rfl⟩
  let d₂ : Der (RightRep.trivial p S (ZMod p)) :=
    ⟨fun s => Multiplicative.toAdd (φ₂ s), fun g h => by
      change Multiplicative.toAdd (φ₂ (g * h)) =
        Multiplicative.toAdd (φ₂ g) + Multiplicative.toAdd (φ₂ h)
      rw [map_mul]; rfl⟩
  -- Pick y ∈ M₁ \ M₂ (otherwise M₁ ≤ M₂, so M₁ = M₂ by maximality, contradicting x ∈ M₂ \ M₁)
  have hM₁_not_le : ¬ M₁ ≤ M₂ := by
    intro hle
    have hlt : M₁ < M₂ := lt_of_le_of_ne hle (fun heq => hx (heq ▸ hxM₂))
    exact hM₂_lt.ne (hM₁_max M₂ hlt)
  obtain ⟨y, hyM₁, hyM₂⟩ := SetLike.not_le_iff_exists.mp hM₁_not_le
  -- d₁, d₂ are linearly independent!
  have hli : LinearIndependent (ZMod p) ![d₁, d₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx_eval := congrArg (fun d : Der (RightRep.trivial p S (ZMod p)) => d.1 x) hc
    have hy_eval := congrArg (fun d : Der (RightRep.trivial p S (ZMod p)) => d.1 y) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hx_eval hy_eval
    have hd₁x : d₁.1 x ≠ 0 := fun h => hx ((hφ₁_ker x).mp (congrArg Multiplicative.ofAdd h))
    have hd₂x : d₂.1 x = 0 := congrArg Multiplicative.toAdd ((hφ₂_ker x).mpr hxM₂)
    have hd₁y : d₁.1 y = 0 := congrArg Multiplicative.toAdd ((hφ₁_ker y).mpr hyM₁)
    have hd₂y : d₂.1 y ≠ 0 := fun h => hyM₂ ((hφ₂_ker y).mp (congrArg Multiplicative.ofAdd h))
    rw [hd₂x, mul_zero, add_zero] at hx_eval
    rw [hd₁y, mul_zero, zero_add] at hy_eval
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hx_eval).resolve_right hd₁x
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hy_eval).resolve_right hd₂y
    fin_cases i
    · exact hc0
    · exact hc1
  have h2le : 2 ≤ dRank p S := by
    have := hli.fintype_card_le_finrank
    simpa [dRank] using this
  omega

/-- If `S` is a nontrivial finite `p`-group, then `1 ≤ dRank p S`. -/
lemma one_le_dRank_of_nontrivial [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) [Nontrivial S] : 1 ≤ dRank p S := by
  obtain ⟨M, _, hM_lt, hM_max⟩ := exists_maximal_proper_subgroup (bot_lt_top (α := Subgroup S))
  obtain ⟨_, φ, hφ_ker, _⟩ := exists_hom_zmod_ker_eq_of_maximal hS hM_lt hM_max
  let d : Der (RightRep.trivial p S (ZMod p)) :=
    ⟨fun s => Multiplicative.toAdd (φ s), fun g h => by
      change Multiplicative.toAdd (φ (g * h)) =
        Multiplicative.toAdd (φ g) + Multiplicative.toAdd (φ h)
      rw [map_mul]; rfl⟩
  have hd0 : d ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x : S, x ∉ M := by
      by_contra hall; push_neg at hall
      exact hM_lt.ne (eq_top_iff.mpr fun s _ => hall s)
    intro h0
    have h1 : Multiplicative.toAdd (φ x) = 0 :=
      congrArg (fun u : Der (RightRep.trivial p S (ZMod p)) => u.1 x) h0
    exact hx ((hφ_ker x).mp (congrArg Multiplicative.ofAdd h1))
  have hnt : Nontrivial (Der (RightRep.trivial p S (ZMod p))) := ⟨⟨d, 0, hd0⟩⟩
  exact Module.finrank_pos

/-- If `S` is a cyclic nontrivial `p`-group, then `dRank p S = 1`. -/
lemma dRank_eq_one_of_isCyclic [Fact p.Prime] {S : Type} [Group S] [Finite S]
    (hS : IsPGroup p S) [Nontrivial S] (hcyc : IsCyclic S) : dRank p S = 1 := by
  obtain ⟨g, hg⟩ := hcyc
  have h1 : 1 ≤ dRank p S := one_le_dRank_of_nontrivial hS
  -- Evaluation at g is injective on Der (trivial p S (ZMod p))
  let ev : Der (RightRep.trivial p S (ZMod p)) →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => d.1 g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro d₁ d₂ h
    ext s
    obtain ⟨k, rfl⟩ := hg s
    have hpow : ∀ d : Der (RightRep.trivial p S (ZMod p)), ∀ n : ℤ,
        d.1 (g ^ n) = (n : ZMod p) * d.1 g := by
      intro d n
      have hmul : ∀ a b : S, d.1 (a * b) = d.1 a + d.1 b := fun a b => d.2 a b
      have h1' : d.1 1 = 0 := der_one _ d.2
      have hnat : ∀ m : ℕ, d.1 (g ^ m) = (m : ZMod p) * d.1 g := by
        intro m
        induction m with
        | zero => simp [h1']
        | succ m ih => rw [pow_succ, hmul, ih]; push_cast; ring
      cases n with
      | ofNat m => simpa using hnat m
      | negSucc m =>
        have hinv : d.1 (g ^ (m + 1)) + d.1 ((g ^ (m + 1))⁻¹) = 0 := by
          rw [← hmul, mul_inv_cancel, h1']
        have hneg : d.1 (g ^ Int.negSucc m) = -d.1 (g ^ (m + 1)) := by
          rw [zpow_negSucc]
          exact eq_neg_of_add_eq_zero_right hinv
        rw [hneg, hnat (m + 1)]
        push_cast
        ring
    rw [hpow d₁ k, hpow d₂ k]
    exact congrArg ((k : ZMod p) * ·) h
  have hle : dRank p S ≤ 1 := by
    have := LinearMap.finrank_le_finrank_of_injective hev_inj
    simpa [dRank] using this
  omega

/-- If `π : S →* Q` is surjective onto an elementary abelian `p`-group `Q` of order `p ^ r`,
    then `r ≤ dRank p S`. -/
lemma dRank_ge_of_surj_elemAbelian [Fact p.Prime] {S Q : Type} [Group S] [Finite S]
    [Group Q] [Finite Q] (π : S →* Q) (hπ : Function.Surjective π)
    (hQ_comm : ∀ a b : Q, a * b = b * a) (hQ_exp : ∀ a : Q, a ^ p = 1) :
    Nat.card Q ≤ p ^ (dRank p S) := by
  classical
  let _ : CommGroup Q := { ‹Group Q› with mul_comm := hQ_comm }
  let _ : Module (ZMod p) (Additive Q) :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        have hp : p.Prime := Fact.out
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
  let emb : Module.Dual (ZMod p) (Additive Q) →ₗ[ZMod p] Der (RightRep.trivial p S (ZMod p)) :=
    { toFun := fun φ => ⟨fun s => φ (Additive.ofMul (π s)), fun g h => by
        change φ (Additive.ofMul (π (g * h))) = φ (Additive.ofMul (π g)) + φ (Additive.ofMul (π h))
        rw [map_mul]; exact map_add φ _ _⟩
      map_add' := fun a b => by ext s; rfl
      map_smul' := fun c a => by ext s; rfl }
  have hemb_inj : Function.Injective emb := by
    intro φ₁ φ₂ h
    ext q
    obtain ⟨s, hs⟩ := hπ (Additive.toMul q)
    have h1 := congrArg (fun d : Der (RightRep.trivial p S (ZMod p)) => d.1 s) h
    simpa [emb, hs] using h1
  have hle : Module.finrank (ZMod p) (Additive Q) ≤ dRank p S := by
    rw [← Subspace.dual_finrank_eq (K := ZMod p) (V := Additive Q)]
    exact LinearMap.finrank_le_finrank_of_injective hemb_inj
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (Additive Q) := Fintype.ofFinite _
  have hcardQ : Nat.card Q = p ^ Module.finrank (ZMod p) (Additive Q) := by
    have hM := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive Q)
    rw [ZMod.card] at hM
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Additive.ofMul, hM]
  rw [hcardQ]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle

end PGroupBasic

/-! ### Maximal Normal Elementary Abelian Subgroup Setup -/

section Setup

/-- A normal elementary abelian subgroup `E` of `P`, maximal by inclusion. -/
structure MaxElemAbelian (p : ℕ) (P : Type) [Group P] where
  E : Subgroup P
  hnorm : E.Normal
  hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a
  hexp : ∀ a ∈ E, a ^ p = 1
  hmax : ∀ F : Subgroup P, F.Normal → (∀ a ∈ F, ∀ b ∈ F, a * b = b * a) →
    (∀ a ∈ F, a ^ p = 1) → E ≤ F → F = E

/-- Existence of a maximal normal elementary abelian subgroup in any finite group. -/
lemma exists_max_elem_abelian (p : ℕ) (P : Type) [Group P] [Finite P] :
    Nonempty (MaxElemAbelian p P) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let isEA (F : Subgroup P) : Prop :=
    F.Normal ∧ (∀ a ∈ F, ∀ b ∈ F, a * b = b * a) ∧ (∀ a ∈ F, a ^ p = 1)
  let cands : Finset (Subgroup P) := Finset.univ.filter isEA
  have hbot : (⊥ : Subgroup P) ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.normal_bot, ?_, ?_⟩
    · intro a ha b hb; rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]
    · intro a ha; rw [Subgroup.mem_bot.mp ha, one_pow]
  obtain ⟨E, hEmem, hEmax⟩ := Finset.exists_max_image cands (fun F => Nat.card F) ⟨⊥, hbot⟩
  rcases (Finset.mem_filter.mp hEmem).2 with ⟨hnorm, hcomm, hexp⟩
  refine ⟨⟨E, hnorm, hcomm, hexp, fun F hFn hFc hFe hEF => ?_⟩⟩
  have hFmem : F ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFn, hFc, hFe⟩
  have hle := hEmax F hFmem
  by_contra hne
  have hlt : E < F := lt_of_le_of_ne hEF (Ne.symm hne)
  have hlt_card : Nat.card E < Nat.card F := by
    have : Fintype.card E < Fintype.card F := Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
    simpa [Nat.card_eq_fintype_card] using this
  omega

namespace MaxElemAbelian

variable {p : ℕ} {P : Type} [Group P] (S : MaxElemAbelian p P)

instance instENormal : S.E.Normal := S.hnorm

/-- Commutative group instance on `S.E`. -/
def commGroupE : CommGroup S.E :=
  { (inferInstance : Group S.E) with
    mul_comm := fun a b => Subtype.ext (S.hcomm a.1 a.2 b.1 b.2) }

/-- The additive carrier `EMod S = Additive S.E`, carrying an `𝔽_p`-vector space structure. -/
def EMod (S : MaxElemAbelian p P) : Type := Additive S.E

instance instAddCommGroupEMod : AddCommGroup (EMod S) :=
  @Additive.addCommGroup S.E S.commGroupE

instance instModuleEMod [Fact p.Prime] : Module (ZMod p) (EMod S) :=
  { smul := fun c x => c.val • x
    one_smul := fun x => by
      have hp : p.Prime := Fact.out
      change (1 : ZMod p).val • x = x
      rw [ZMod.val_one'' hp.ne_one, one_nsmul]
    mul_smul := fun a b x => by
      change (a * b).val • x = a.val • (b.val • x)
      rw [← mul_nsmul', ZMod.val_mul]
      have hpx : p • x = 0 := Subtype.ext (S.hexp _ (Additive.toMul x).2)
      have hdiv := Nat.div_add_mod (a.val * b.val) p
      conv_rhs => rw [← hdiv, add_nsmul, mul_comm p, mul_nsmul', hpx, smul_zero, zero_add]
    smul_zero := fun c => nsmul_zero c.val
    smul_add := fun c x y => nsmul_add x y c.val, add_smul := fun a b x => by
      change (a + b).val • x = a.val • x + b.val • x
      rw [← add_nsmul, ZMod.val_add]
      have hpx : p • x = 0 := Subtype.ext (S.hexp _ (Additive.toMul x).2)
      have hdiv := Nat.div_add_mod (a.val + b.val) p
      conv_rhs => rw [← hdiv, add_nsmul, mul_comm p, mul_nsmul', hpx, smul_zero, zero_add]
    zero_smul := fun x => by change (0 : ZMod p).val • x = 0; simp }

instance instFiniteEMod [Finite P] : Finite (EMod S) :=
  Finite.of_equiv S.E Additive.ofMul

/-- Conversion `S.E → EMod S`. -/
def toE (e : S.E) : EMod S := Additive.ofMul e

/-- Conversion `EMod S → S.E`. -/
def ofE (x : EMod S) : S.E := Additive.toMul x

@[simp] lemma toE_ofE (x : EMod S) : S.toE (S.ofE x) = x := rfl
@[simp] lemma ofE_toE (e : S.E) : S.ofE (S.toE e) = e := rfl
@[simp] lemma toE_one : S.toE 1 = 0 := rfl
@[simp] lemma ofE_zero : S.ofE 0 = 1 := rfl
@[simp] lemma toE_mul (a b : S.E) : S.toE (a * b) = S.toE a + S.toE b := rfl
@[simp] lemma ofE_add (a b : EMod S) : S.ofE (a + b) = S.ofE a * S.ofE b := rfl
@[simp] lemma toE_inv (a : S.E) : S.toE a⁻¹ = -S.toE a := rfl
@[simp] lemma ofE_neg (a : EMod S) : S.ofE (-a) = (S.ofE a)⁻¹ := rfl

lemma ofE_injective : Function.Injective S.ofE := fun _ _ h => h

/-- Standard subgroups from Section 3: `G = P/E`, `Z = Z(P)`, `V = E ∩ Z`, `D = C_P(E)`, `Y`. -/
abbrev G (S : MaxElemAbelian p P) : Type := P ⧸ S.E
def Z (S : MaxElemAbelian p P) : Subgroup P := Subgroup.center P
def V (S : MaxElemAbelian p P) : Subgroup P := S.Z ⊓ S.E
def D (S : MaxElemAbelian p P) : Subgroup P := Subgroup.centralizer (S.E : Set P)
def Y (S : MaxElemAbelian p P) : Subgroup P :=
  S.D ⊓ (Subgroup.center (P ⧸ S.E)).comap (QuotientGroup.mk' S.E)

lemma mem_Y_iff (y : P) :
    y ∈ S.Y ↔ (∀ e ∈ S.E, e * y = y * e) ∧ (∀ g : P, g⁻¹ * y⁻¹ * g * y ∈ S.E) := by
  simp only [Y, D, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Subgroup.mem_comap,
    QuotientGroup.mk'_apply, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨hD, hZ⟩
    refine ⟨hD, fun g => ?_⟩
    have hq : ((g * y : P) : P ⧸ S.E) = ((y * g : P) : P ⧸ S.E) := hZ (g : P ⧸ S.E)
    have hq' := QuotientGroup.eq.mp hq
    have hinv := S.E.inv_mem hq'
    simpa [mul_assoc] using hinv
  · rintro ⟨hD, hcomm⟩
    refine ⟨hD, fun q => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change ((g * y : P) : P ⧸ S.E) = ((y * g : P) : P ⧸ S.E)
    rw [QuotientGroup.eq]
    have hinv := S.E.inv_mem (hcomm g)
    simpa [mul_assoc] using hinv

lemma E_le_D : S.E ≤ S.D := fun e he x hx => S.hcomm x hx e he

lemma E_le_Y : S.E ≤ S.Y := by
  intro e he
  rw [S.mem_Y_iff]
  refine ⟨S.E_le_D he, fun g => ?_⟩
  have h1 : g⁻¹ * e⁻¹ * g ∈ S.E := by
    have := S.hnorm.conj_mem e⁻¹ (S.E.inv_mem he) g⁻¹
    simpa [mul_assoc] using this
  exact S.E.mul_mem h1 he

lemma Z_le_Y : S.Z ≤ S.Y := by
  intro z hz
  rw [S.mem_Y_iff]
  refine ⟨fun e _ => (Subgroup.mem_center_iff.mp hz e), fun g => ?_⟩
  have hgz : g * z = z * g := Subgroup.mem_center_iff.mp hz g
  have h1 : g⁻¹ * z⁻¹ * g * z = 1 := by
    calc g⁻¹ * z⁻¹ * g * z = g⁻¹ * z⁻¹ * (z * g) := by rw [mul_assoc (g⁻¹ * z⁻¹), hgz]
      _ = 1 := by group
  rw [h1]
  exact S.E.one_mem

lemma D_normal : S.D.Normal := by
  constructor
  intro d hd g
  rw [D, Subgroup.mem_centralizer_iff] at hd ⊢
  intro e he
  have hge : g⁻¹ * e * g ∈ S.E := by
    have := S.hnorm.conj_mem e he g⁻¹; simpa [mul_assoc] using this
  have hc := hd (g⁻¹ * e * g) hge
  calc e * (g * d * g⁻¹) = g * ((g⁻¹ * e * g) * d) * g⁻¹ := by group
    _ = g * (d * (g⁻¹ * e * g)) * g⁻¹ := by rw [hc]
    _ = (g * d * g⁻¹) * e := by group

lemma Y_normal : S.Y.Normal := by
  have : S.D.Normal := S.D_normal
  have : (Subgroup.center (P ⧸ S.E)).Normal :=
    ⟨fun z hz g => by rw [Subgroup.mem_center_iff.mp hz g]; group; exact hz⟩
  exact Subgroup.normal_inf_normal S.D _

/-- Every central element of order dividing `p` lies in `E` (by maximality of `E`). -/
lemma mem_E_of_mem_center_pow_eq_one {z : P} (hz : z ∈ S.Z) (hzp : z ^ p = 1) : z ∈ S.E := by
  let F : Subgroup P := S.E ⊔ Subgroup.zpowers z
  have hF_norm : F.Normal := by
    have hz_norm : (Subgroup.zpowers z).Normal := by
      constructor
      intro x hx g
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
      have hcomm : g * z ^ k * g⁻¹ = z ^ k := by
        have hz' : z ^ k ∈ Subgroup.center P := Subgroup.zpow_mem _ hz k
        have := Subgroup.mem_center_iff.mp hz' g
        calc g * z ^ k * g⁻¹ = z ^ k * g * g⁻¹ := by rw [this]
          _ = z ^ k := by group
      rw [hcomm]; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    exact Subgroup.sup_normal S.E (Subgroup.zpowers z)
  have hF_mem : ∀ x ∈ F, ∃ e ∈ S.E, ∃ k : ℤ, x = e * z ^ k := by
    intro x hx
    rcases (mem_sup_normal S.E (Subgroup.zpowers z)).mp hx with ⟨e, he, y, hy, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
    exact ⟨e, he, k, rfl⟩
  have hF_comm : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := by
    intro a ha b hb
    rcases hF_mem a ha with ⟨e₁, he₁, k₁, rfl⟩
    rcases hF_mem b hb with ⟨e₂, he₂, k₂, rfl⟩
    have hc1 : ∀ g : P, g * z ^ k₁ = z ^ k₁ * g :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz k₁)
    have hc2 : ∀ g : P, g * z ^ k₂ = z ^ k₂ * g :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz k₂)
    calc (e₁ * z ^ k₁) * (e₂ * z ^ k₂) = e₁ * (z ^ k₁ * e₂) * z ^ k₂ := by group
      _ = e₁ * (e₂ * z ^ k₁) * z ^ k₂ := by rw [hc1 e₂]
      _ = (e₁ * e₂) * (z ^ k₁ * z ^ k₂) := by group
      _ = (e₂ * e₁) * (z ^ k₂ * z ^ k₁) := by rw [S.hcomm e₁ he₁ e₂ he₂, hc1 (z ^ k₂)]
      _ = e₂ * (e₁ * z ^ k₂) * z ^ k₁ := by group
      _ = e₂ * (z ^ k₂ * e₁) * z ^ k₁ := by rw [hc2 e₁]
      _ = (e₂ * z ^ k₂) * (e₁ * z ^ k₁) := by group
  have hF_exp : ∀ a ∈ F, a ^ p = 1 := by
    intro a ha
    rcases hF_mem a ha with ⟨e, he, k, rfl⟩
    have hcomm_ez : Commute e (z ^ k) :=
      (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz k) e)
    rw [hcomm_ez.mul_pow, S.hexp e he, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, hzp, one_zpow]
  have hFE : F = S.E := S.hmax F hF_norm hF_comm hF_exp le_sup_left
  rw [← hFE]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)

/-- Conjugation right action of `G = P ⧸ E` on `EMod S`. -/
def conjActElem [Fact p.Prime] (g : P) : EMod S →ₗ[ZMod p] EMod S :=
  { toFun := fun x => S.toE ⟨g⁻¹ * (S.ofE x).1 * g, by
      have := S.hnorm.conj_mem (S.ofE x).1 (S.ofE x).2 g⁻¹
      simpa [mul_assoc] using this⟩
    map_add' := fun a b => by
      change S.toE _ = S.toE _ + S.toE _
      rw [← S.toE_mul]
      congr 1; ext; simp only [Subgroup.coe_mul, ofE_add]; group
    map_smul' := fun c a => by
      have hpow : g⁻¹ * (S.ofE a).1 ^ c.val * g = (g⁻¹ * (S.ofE a).1 * g) ^ c.val :=
        (conj_pow_eq g (S.ofE a).1 c.val).symm
      change S.toE (⟨g⁻¹ * (S.ofE (c • a)).1 * g, _⟩ : S.E) =
        c.val • S.toE (⟨g⁻¹ * (S.ofE a).1 * g, _⟩ : S.E)
      have hof : (S.ofE (c • a)).1 = (S.ofE a).1 ^ c.val := rfl
      have heq : (⟨g⁻¹ * (S.ofE (c • a)).1 * g, by
          have := S.hnorm.conj_mem (S.ofE (c • a)).1 (S.ofE (c • a)).2 g⁻¹
          simpa [mul_assoc] using this⟩ : S.E) =
        (⟨g⁻¹ * (S.ofE a).1 * g, by
          have := S.hnorm.conj_mem (S.ofE a).1 (S.ofE a).2 g⁻¹
          simpa [mul_assoc] using this⟩ : S.E) ^ c.val := by
        ext
        change g⁻¹ * (S.ofE (c • a)).1 * g = (g⁻¹ * (S.ofE a).1 * g) ^ c.val
        rw [hof, hpow]
      rw [heq]; rfl }

lemma conjActElem_eq_of_mk_eq [Fact p.Prime] {g₁ g₂ : P}
    (h : (g₁ : P ⧸ S.E) = (g₂ : P ⧸ S.E)) :
    S.conjActElem g₁ = S.conjActElem g₂ := by
  have hmem : g₁⁻¹ * g₂ ∈ S.E := QuotientGroup.eq.mp h
  ext x
  change S.toE _ = S.toE _
  congr 1; ext
  have hc := S.hcomm (S.ofE x).1 (S.ofE x).2 (g₁⁻¹ * g₂) hmem
  calc g₁⁻¹ * (S.ofE x).1 * g₁
      = (g₁⁻¹ * g₂) * (g₂⁻¹ * (S.ofE x).1 * g₂) * (g₁⁻¹ * g₂)⁻¹ := by group
    _ = g₂⁻¹ * (S.ofE x).1 * g₂ := by
        have h2 : g₂⁻¹ * (S.ofE x).1 * g₂ ∈ S.E := by
          have := S.hnorm.conj_mem (S.ofE x).1 (S.ofE x).2 g₂⁻¹; simpa [mul_assoc] using this
        have hc2 := S.hcomm (g₁⁻¹ * g₂) hmem (g₂⁻¹ * (S.ofE x).1 * g₂) h2
        rw [hc2]; group

/-- The right representation of `G = P ⧸ E` on `EMod S` by conjugation. -/
noncomputable def conjRep [Fact p.Prime] : RightRep p (P ⧸ S.E) (EMod S) where
  act q := S.conjActElem (qOut S.E q)
  act_one := by
    have hq : ((qOut S.E 1 : P) : P ⧸ S.E) = (1 : P ⧸ S.E) := qOut_mk S.E 1
    rw [S.conjActElem_eq_of_mk_eq hq]
    ext x; apply S.ofE_injective; ext; change 1⁻¹ * (S.ofE x).1 * 1 = (S.ofE x).1; group
  act_mul q₁ q₂ := by
    have h1 : ((qOut S.E q₁ : P) : P ⧸ S.E) = q₁ := qOut_mk S.E q₁
    have h2 : ((qOut S.E q₂ : P) : P ⧸ S.E) = q₂ := qOut_mk S.E q₂
    have h12 : ((qOut S.E (q₁ * q₂) : P) : P ⧸ S.E) = ((qOut S.E q₁ * qOut S.E q₂ : P) : P ⧸ S.E) := by
      rw [qOut_mk, QuotientGroup.mk_mul, h1, h2]
    rw [S.conjActElem_eq_of_mk_eq h12]
    ext x
    apply S.ofE_injective; ext
    change (qOut S.E q₁ * qOut S.E q₂)⁻¹ * (S.ofE x).1 * (qOut S.E q₁ * qOut S.E q₂) =
      (qOut S.E q₂)⁻¹ * ((qOut S.E q₁)⁻¹ * (S.ofE x).1 * qOut S.E q₁) * qOut S.E q₂
    group

lemma orderOf_zpow_dvd' {G : Type} [Group G] (g : G) (k : ℤ) : orderOf (g ^ k) ∣ orderOf g := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

lemma conjRep_act_mk [Fact p.Prime] (g : P) (x : EMod S) :
    S.conjRep.act (g : P ⧸ S.E) x =
      S.toE ⟨g⁻¹ * (S.ofE x).1 * g, by
        have := S.hnorm.conj_mem (S.ofE x).1 (S.ofE x).2 g⁻¹; simpa [mul_assoc] using this⟩ := by
  change S.conjActElem (qOut S.E (g : P ⧸ S.E)) x = S.conjActElem g x
  rw [S.conjActElem_eq_of_mk_eq (qOut_mk S.E (g : P ⧸ S.E))]

lemma mem_fixed_conjRep_iff [Fact p.Prime] (x : EMod S) :
    x ∈ S.conjRep.fixed ↔ (S.ofE x).1 ∈ S.Z := by
  rw [RightRep.mem_fixed, Z, Subgroup.mem_center_iff]
  constructor
  · intro hx g
    have h1 := hx (g : P ⧸ S.E)
    rw [S.conjRep_act_mk] at h1
    have h2 : g⁻¹ * (S.ofE x).1 * g = (S.ofE x).1 := congrArg (fun u => (S.ofE u).1) h1
    calc g * (S.ofE x).1 = g * (g⁻¹ * (S.ofE x).1 * g) := by rw [h2]
      _ = (S.ofE x).1 * g := by group
  · intro hx q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [S.conjRep_act_mk]
    apply congrArg S.toE; ext
    have hcomm : g * (S.ofE x).1 = (S.ofE x).1 * g := hx g
    calc g⁻¹ * (S.ofE x).1 * g = g⁻¹ * (g * (S.ofE x).1) := by rw [mul_assoc, ← hcomm]
      _ = (S.ofE x).1 := by group

lemma card_V_eq_card_fixed [Fact p.Prime] [Finite P] :
    Nat.card S.V = Nat.card S.conjRep.fixed := by
  refine Nat.card_congr
    { toFun := fun v => ⟨S.toE ⟨v.1, v.2.2⟩, (S.mem_fixed_conjRep_iff _).mpr v.2.1⟩
      invFun := fun x => ⟨(S.ofE x.1).1, (S.mem_fixed_conjRep_iff _).mp x.2, (S.ofE x.1).2⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun x => by ext; rfl }

lemma card_V_eq_pow [Fact p.Prime] [Finite P] :
    Nat.card S.V = p ^ Module.finrank (ZMod p) S.conjRep.fixed := by
  rw [S.card_V_eq_card_fixed]
  have : Fintype S.conjRep.fixed := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

/-- The stability automorphism subgroup `D_B(P)` for any normal subgroup `B` of `P`. -/
def stabAut (B : Subgroup P) [B.Normal] : Subgroup (MulAut P) where
  carrier := {α : MulAut P | (∀ b ∈ B, α b = b) ∧ (∀ g : P, g⁻¹ * α g ∈ B)}
  mul_mem' {α β} hα hβ := by
    refine ⟨fun b hb => by change α (β b) = b; rw [hβ.1 b hb, hα.1 b hb], fun g => ?_⟩
    change g⁻¹ * α (β g) ∈ B
    have h1 : g⁻¹ * α (β g) = (g⁻¹ * α g) * (g⁻¹ * β g) := by
      have hgb : g⁻¹ * β g ∈ B := hβ.2 g
      have hαβ : α (β g) = α g * (g⁻¹ * β g) := by
        calc α (β g) = α (g * (g⁻¹ * β g)) := by group
          _ = α g * α (g⁻¹ * β g) := map_mul α _ _
          _ = α g * (g⁻¹ * β g) := by rw [hα.1 _ hgb]
      rw [hαβ]; group
    rw [h1]
    exact B.mul_mem (hα.2 g) (hβ.2 g)
  one_mem' := ⟨fun _ _ => rfl, fun g => by simp [B.one_mem]⟩
  inv_mem' {α} hα := by
    refine ⟨fun b hb => ?_, fun g => ?_⟩
    · have h1 := congrArg α.symm (hα.1 b hb)
      simp only [MulEquiv.symm_apply_apply] at h1
      exact h1.symm
    · have h1 : α⁻¹ g = g * (g⁻¹ * α g)⁻¹ := by
        apply α.injective
        change α (α.symm g) = _
        rw [MulEquiv.apply_symm_apply, map_mul, map_inv, hα.1 _ (hα.2 g)]
        group
      change g⁻¹ * α⁻¹ g ∈ B
      rw [h1]
      have : g⁻¹ * (g * (g⁻¹ * α g)⁻¹) = (g⁻¹ * α g)⁻¹ := by group
      rw [this]
      exact B.inv_mem (hα.2 g)

/-- Saturation of `E`: every stability automorphism in `D_E(P)` is inner. -/
def IsSaturated : Prop :=
  stabAut S.E ≤ (MulAut.conj (G := P)).range

/-- If `E` is NOT saturated, then `P` immediately has a noninner automorphism of order `p`! -/
lemma exists_noninner_of_not_saturated [Fact p.Prime] (hunsat : ¬ S.IsSaturated) :
    ∃ α : MulAut P, α ∉ (MulAut.conj (G := P)).range ∧ orderOf α = p := by
  obtain ⟨α, hα_stab, hα_out⟩ := SetLike.not_le_iff_exists.mp hunsat
  refine ⟨α, hα_out, ?_⟩
  have hα_ne1 : α ≠ 1 := by
    intro h1
    apply hα_out
    rw [h1]
    exact ⟨1, map_one _⟩
  have hpow : α ^ p = 1 := by
    have hform := (iterate_aut_formula α S.E (fun e he => by rw [hα_stab.1 e he]; exact he)
      1 (fun e => by simp [hα_stab.1 e.1 e.2]) (fun _ => rfl) hα_stab.2).2 p
    ext g
    rw [hform g]
    simp [S.hexp _ (hα_stab.2 g)]
  have hp : p.Prime := Fact.out
  have hdvd : orderOf α ∣ p := orderOf_dvd_of_pow_eq_one hpow
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact absurd (orderOf_eq_one_iff.mp h1) hα_ne1
  · exact hp'

/-- Correspondence `D_E(P) ≃ Der(P/E, E)`. -/
noncomputable def stabAutEquivDer [Fact p.Prime] :
    stabAut S.E ≃ Der S.conjRep where
  toFun α :=
    ⟨fun q => S.toE ⟨(qOut S.E q)⁻¹ * α.1 (qOut S.E q), α.2.2 _⟩, by
      -- First prove the formula doesn't depend on coset representative!
      have hrep : ∀ g₁ g₂ : P, (g₁ : P ⧸ S.E) = (g₂ : P ⧸ S.E) →
          g₁⁻¹ * α.1 g₁ = g₂⁻¹ * α.1 g₂ := by
        intro g₁ g₂ hq
        have he : g₁⁻¹ * g₂ ∈ S.E := QuotientGroup.eq.mp hq
        have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        have hαg₂ : α.1 g₂ = α.1 g₁ * (g₁⁻¹ * g₂) := by
          conv_lhs => rw [hg₂]
          rw [map_mul, α.2.1 _ he]
        rw [hαg₂]
        have hc := S.hcomm (g₁⁻¹ * α.1 g₁) (α.2.2 g₁) (g₁⁻¹ * g₂) he
        calc g₁⁻¹ * α.1 g₁ = (g₁⁻¹ * g₂)⁻¹ * ((g₁⁻¹ * α.1 g₁) * (g₁⁻¹ * g₂)) := by
              rw [hc]; group
          _ = g₂⁻¹ * (α.1 g₁ * (g₁⁻¹ * g₂)) := by group
      intro q₁ q₂
      dsimp only
      have h12 : ((qOut S.E (q₁ * q₂) : P) : P ⧸ S.E) =
          ((qOut S.E q₁ * qOut S.E q₂ : P) : P ⧸ S.E) := by
        rw [qOut_mk, QuotientGroup.mk_mul, qOut_mk, qOut_mk]
      have heq := hrep (qOut S.E (q₁ * q₂)) (qOut S.E q₁ * qOut S.E q₂) h12
      have hact : S.conjRep.act q₂ (S.toE ⟨(qOut S.E q₁)⁻¹ * α.1 (qOut S.E q₁), α.2.2 _⟩) =
          S.toE ⟨(qOut S.E q₂)⁻¹ * ((qOut S.E q₁)⁻¹ * α.1 (qOut S.E q₁)) * qOut S.E q₂, by
            have := S.hnorm.conj_mem _ (α.2.2 (qOut S.E q₁)) (qOut S.E q₂)⁻¹
            simpa [mul_assoc] using this⟩ := by
        conv_lhs => rw [← qOut_mk S.E q₂]
        rw [S.conjRep_act_mk]; rfl
      change S.toE _ = S.conjRep.act q₂ _ + S.toE _
      rw [hact, ← S.toE_mul]
      apply congrArg S.toE; ext
      change (qOut S.E (q₁ * q₂))⁻¹ * α.1 (qOut S.E (q₁ * q₂)) =
        ((qOut S.E q₂)⁻¹ * ((qOut S.E q₁)⁻¹ * α.1 (qOut S.E q₁)) * qOut S.E q₂) *
        ((qOut S.E q₂)⁻¹ * α.1 (qOut S.E q₂))
      rw [heq, map_mul]
      group⟩
  invFun d :=
    let toF : P → P := fun g => g * (S.ofE (d.1 (g : P ⧸ S.E))).1
    have hmul : ∀ g h : P, toF (g * h) = toF g * toF h := by
      intro g h
      dsimp only [toF]
      rw [QuotientGroup.mk_mul, d.2, ofE_add, Subgroup.coe_mul, S.conjRep_act_mk]
      simp only [ofE_toE]
      group
    have hfixE : ∀ e ∈ S.E, toF e = e := by
      intro e he
      have he1 : (e : P ⧸ S.E) = 1 := (QuotientGroup.eq_one_iff e).mpr he
      simp only [toF, he1, der_one _ d.2, ofE_zero, Subgroup.coe_one, mul_one]
    have hbij : Function.Bijective toF := by
      refine ⟨fun a b hab => ?_, fun y => ?_⟩
      · have hq : (a : P ⧸ S.E) = (b : P ⧸ S.E) := by
          have ha : (toF a : P ⧸ S.E) = (a : P ⧸ S.E) := by
            simp only [toF, QuotientGroup.mk_mul,
              (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one]
          have hb : (toF b : P ⧸ S.E) = (b : P ⧸ S.E) := by
            simp only [toF, QuotientGroup.mk_mul,
              (QuotientGroup.eq_one_iff _).mpr (S.ofE _).2, mul_one]
          rw [← ha, hab, hb]
        simp only [toF, hq] at hab
        exact mul_right_cancel hab
      · refine ⟨y * (S.ofE (d.1 (y : P ⧸ S.E))).1⁻¹, ?_⟩
        have hq : ((y * (S.ofE (d.1 (y : P ⧸ S.E))).1⁻¹ : P) : P ⧸ S.E) = (y : P ⧸ S.E) := by
          rw [QuotientGroup.mk_mul,
            (QuotientGroup.eq_one_iff _).mpr (S.E.inv_mem (S.ofE _).2), mul_one]
        simp only [toF, hq]; group
    let homF : P →* P := { toFun := toF, map_one' := hfixE 1 S.E.one_mem, map_mul' := hmul }
    ⟨MulEquiv.ofBijective homF hbij, hfixE, fun g => by
      change g⁻¹ * toF g ∈ S.E
      simp only [toF, inv_mul_cancel_left]
      exact (S.ofE _).2⟩
  left_inv α := by
    ext g
    change g * ((qOut S.E (g : P ⧸ S.E))⁻¹ * α.1 (qOut S.E (g : P ⧸ S.E))) = α.1 g
    have he : g⁻¹ * qOut S.E (g : P ⧸ S.E) ∈ S.E :=
      QuotientGroup.eq.mp (qOut_mk S.E (g : P ⧸ S.E)).symm
    have hout : qOut S.E (g : P ⧸ S.E) = g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)) := by group
    have hαout : α.1 (qOut S.E (g : P ⧸ S.E)) = α.1 g * (g⁻¹ * qOut S.E (g : P ⧸ S.E)) := by
      conv_lhs => rw [hout]
      rw [map_mul, α.2.1 _ he]
    rw [hαout]
    have hc := S.hcomm (g⁻¹ * α.1 g) (α.2.2 g) (g⁻¹ * qOut S.E (g : P ⧸ S.E)) he
    calc g * ((qOut S.E (g : P ⧸ S.E))⁻¹ * (α.1 g * (g⁻¹ * qOut S.E (g : P ⧸ S.E))))
        = g * ((g⁻¹ * qOut S.E (g : P ⧸ S.E))⁻¹ * ((g⁻¹ * α.1 g) * (g⁻¹ * qOut S.E (g : P ⧸ S.E)))) := by
            group
      _ = g * (g⁻¹ * α.1 g) := by rw [hc]; group
      _ = α.1 g := by group
  right_inv d := by
    ext q
    change S.toE ⟨(qOut S.E q)⁻¹ * (qOut S.E q * (S.ofE (d.1 ((qOut S.E q : P) : P ⧸ S.E))).1), _⟩ = d.1 q
    have h1 : (⟨(qOut S.E q)⁻¹ * (qOut S.E q * (S.ofE (d.1 ((qOut S.E q : P) : P ⧸ S.E))).1), by
        rw [inv_mul_cancel_left]; exact (S.ofE _).2⟩ : S.E) = S.ofE (d.1 q) := by
      ext; simp [qOut_mk]
    rw [h1, S.toE_ofE]

/-! ### Proposition 3.1 (`power`) -/

/-- Proposition 3.1(a): `Y' ≤ V`, `Y^p ≤ Z`, and every element of `Y` of order dividing `p` lies in `E`. -/
lemma prop_power_basic :
    (∀ x ∈ S.Y, ∀ y ∈ S.Y, x⁻¹ * y⁻¹ * x * y ∈ S.V) ∧
    (∀ y ∈ S.Y, y ^ p ∈ S.Z) ∧
    (∀ y ∈ S.Y, y ^ p = 1 → y ∈ S.E) := by
  have hYpow : ∀ y ∈ S.Y, y ^ p ∈ S.Z := by
    intro y hy
    rw [Z, Subgroup.mem_center_iff]
    intro g
    rcases (S.mem_Y_iff y).mp hy with ⟨hD, hcomm⟩
    have hgy : g⁻¹ * y⁻¹ * g * y ∈ S.E := hcomm g
    have hcy : (g⁻¹ * y⁻¹ * g * y) * y = y * (g⁻¹ * y⁻¹ * g * y) := hD _ hgy
    -- Conjugation: y^g = y * c where c = y⁻¹ * g⁻¹ * y * g ∈ E commutes with y!
    have hconj : g⁻¹ * y * g = y * (y⁻¹ * g⁻¹ * y * g) := by group
    have hmem2 : y⁻¹ * g⁻¹ * y * g ∈ S.E := by
      have h1 := S.E.inv_mem (hcomm g⁻¹)
      have h2 := S.hnorm.conj_mem _ h1 y⁻¹
      have h3 : y⁻¹ * (g⁻¹⁻¹ * y⁻¹ * g⁻¹ * y)⁻¹ * y⁻¹⁻¹ = y⁻¹ * y⁻¹ * g * y * g⁻¹ * y := by group
      -- Simpler: (g⁻¹ * y⁻¹ * g * y)⁻¹ = y⁻¹ * g⁻¹ * y * g!
      have heq : (g⁻¹ * y⁻¹ * g * y)⁻¹ = y⁻¹ * g⁻¹ * y * g := by group
      rw [← heq]; exact S.E.inv_mem hgy
    have hcomm_yc : Commute y (y⁻¹ * g⁻¹ * y * g) := (hD _ hmem2).symm
    have hpow_conj : g⁻¹ * y ^ p * g = y ^ p := by
      calc g⁻¹ * y ^ p * g = (g⁻¹ * y * g) ^ p := (conj_pow_eq g y p).symm
        _ = (y * (y⁻¹ * g⁻¹ * y * g)) ^ p := by rw [hconj]
        _ = y ^ p * (y⁻¹ * g⁻¹ * y * g) ^ p := hcomm_yc.mul_pow p
        _ = y ^ p * 1 := by rw [S.hexp _ hmem2]
        _ = y ^ p := mul_one _
    calc g * y ^ p = g * (g⁻¹ * y ^ p * g) := by rw [hpow_conj]
      _ = y ^ p * g := by group
  have hYcomm : ∀ x ∈ S.Y, ∀ y ∈ S.Y, x⁻¹ * y⁻¹ * x * y ∈ S.V := by
    intro x hx y hy
    rcases (S.mem_Y_iff x).mp hx with ⟨hDx, hcx⟩
    rcases (S.mem_Y_iff y).mp hy with ⟨hDy, hcy⟩
    have hE : x⁻¹ * y⁻¹ * x * y ∈ S.E := hcy x
    refine ⟨?_, hE⟩
    change x⁻¹ * y⁻¹ * x * y ∈ Subgroup.center P
    rw [Subgroup.mem_center_iff]
    intro g
    -- g⁻¹ * x * g = x * e_x and g⁻¹ * y * g = y * e_y with e_x, e_y ∈ E ⊆ Z(Y)
    have hex : x⁻¹ * g⁻¹ * x * g ∈ S.E := by
      have : (g⁻¹ * x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x * g := by group
      rw [← this]; exact S.E.inv_mem (hcx g)
    have hey : y⁻¹ * g⁻¹ * y * g ∈ S.E := by
      have : (g⁻¹ * y⁻¹ * g * y)⁻¹ = y⁻¹ * g⁻¹ * y * g := by group
      rw [← this]; exact S.E.inv_mem (hcy g)
    set ex := x⁻¹ * g⁻¹ * x * g
    set ey := y⁻¹ * g⁻¹ * y * g
    have hxg : g⁻¹ * x * g = x * ex := by dsimp only [ex]; group
    have hyg : g⁻¹ * y * g = y * ey := by dsimp only [ey]; group
    have hcx_ex : ex * x = x * ex := hDx ex hex
    have hcx_ey : ey * x = x * ey := hDx ey hey
    have hcy_ex : ex * y = y * ex := hDy ex hex
    have hcy_ey : ey * y = y * ey := hDy ey hey
    have hce : ex * ey = ey * ex := S.hcomm ex hex ey hey
    have hconj_comm : g⁻¹ * (x⁻¹ * y⁻¹ * x * y) * g = x⁻¹ * y⁻¹ * x * y := by
      calc g⁻¹ * (x⁻¹ * y⁻¹ * x * y) * g
          = (g⁻¹ * x * g)⁻¹ * (g⁻¹ * y * g)⁻¹ * (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
        _ = (x * ex)⁻¹ * (y * ey)⁻¹ * (x * ex) * (y * ey) := by rw [hxg, hyg]
        _ = ex⁻¹ * x⁻¹ * ey⁻¹ * y⁻¹ * x * ex * y * ey := by group
        _ = ex⁻¹ * (x⁻¹ * ey⁻¹) * y⁻¹ * x * (ex * y) * ey := by group
        _ = ex⁻¹ * (ey⁻¹ * x⁻¹) * y⁻¹ * x * (y * ex) * ey := by
            have h1 : x⁻¹ * ey⁻¹ = ey⁻¹ * x⁻¹ := by
              calc x⁻¹ * ey⁻¹ = (ey * x)⁻¹ := by group
                _ = (x * ey)⁻¹ := by rw [hcx_ey]
                _ = ey⁻¹ * x⁻¹ := by group
            rw [h1, hcy_ex]
        _ = ex⁻¹ * ey⁻¹ * (x⁻¹ * y⁻¹ * x * y) * (ex * ey) := by group
        _ = (ex * ey)⁻¹ * (x⁻¹ * y⁻¹ * x * y) * (ex * ey) := by rw [hce]; group
        _ = x⁻¹ * y⁻¹ * x * y := by
            have hce' := S.hcomm (x⁻¹ * y⁻¹ * x * y) hE (ex * ey) (S.E.mul_mem hex hey)
            calc (ex * ey)⁻¹ * (x⁻¹ * y⁻¹ * x * y) * (ex * ey)
                = (ex * ey)⁻¹ * ((x⁻¹ * y⁻¹ * x * y) * (ex * ey)) := by group
              _ = (ex * ey)⁻¹ * ((ex * ey) * (x⁻¹ * y⁻¹ * x * y)) := by rw [hce']
              _ = x⁻¹ * y⁻¹ * x * y := by group
    calc g * (x⁻¹ * y⁻¹ * x * y) = g * (g⁻¹ * (x⁻¹ * y⁻¹ * x * y) * g) := by rw [hconj_comm]
      _ = (x⁻¹ * y⁻¹ * x * y) * g := by group
  have hYorder : ∀ y ∈ S.Y, y ^ p = 1 → y ∈ S.E := by
    intro y hy hyp
    rcases (S.mem_Y_iff y).mp hy with ⟨hDy, hcy⟩
    let F : Subgroup P := S.E ⊔ Subgroup.zpowers y
    have hF_mem : ∀ a ∈ F, ∃ e ∈ S.E, ∃ k : ℤ, a = e * y ^ k := by
      intro a ha
      rcases (mem_sup_normal S.E (Subgroup.zpowers y)).mp ha with ⟨e, he, u, hu, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
      exact ⟨e, he, k, rfl⟩
    have hF_norm : F.Normal := by
      constructor
      intro a ha g
      rcases hF_mem a ha with ⟨e, he, k, rfl⟩
      have hge : g * e * g⁻¹ ∈ S.E := S.hnorm.conj_mem e he g
      have hgy : g * y * g⁻¹ ∈ F := by
        have hc : (g⁻¹)⁻¹ * y⁻¹ * g⁻¹ * y ∈ S.E := hcy g⁻¹
        have hc' : g * y⁻¹ * g⁻¹ * y ∈ S.E := by simpa using hc
        have heq : g * y * g⁻¹ = (g * y⁻¹ * g⁻¹ * y)⁻¹ * y := by
          have h1 : (g * y⁻¹ * g⁻¹ * y)⁻¹ = y⁻¹ * g * y * g⁻¹ := by group
          have hinvE : y⁻¹ * g * y * g⁻¹ ∈ S.E := by rw [← h1]; exact S.E.inv_mem hc'
          have hcomm := hDy _ hinvE
          rw [h1, hcomm]; group
        rw [heq]
        exact F.mul_mem (Subgroup.mem_sup_left (S.E.inv_mem hc'))
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers y))
      have hgyk : g * y ^ k * g⁻¹ ∈ F := by
        have h1 : (g * y * g⁻¹) ^ k = g * y ^ k * g⁻¹ := by
          simpa using conj_zpow_eq g⁻¹ y k
        rw [← h1]
        exact F.zpow_mem hgy k
      have heq : g * (e * y ^ k) * g⁻¹ = (g * e * g⁻¹) * (g * y ^ k * g⁻¹) := by group
      rw [heq]
      exact F.mul_mem (Subgroup.mem_sup_left hge) hgyk
    have hF_comm : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := by
      intro a ha b hb
      rcases hF_mem a ha with ⟨e₁, he₁, k₁, rfl⟩
      rcases hF_mem b hb with ⟨e₂, he₂, k₂, rfl⟩
      have hcy1 : ∀ e ∈ S.E, e * y ^ k₁ = y ^ k₁ * e := fun e he =>
        (Commute.zpow_right (hDy e he) k₁)
      have hcy2 : ∀ e ∈ S.E, e * y ^ k₂ = y ^ k₂ * e := fun e he =>
        (Commute.zpow_right (hDy e he) k₂)
      calc (e₁ * y ^ k₁) * (e₂ * y ^ k₂) = e₁ * (y ^ k₁ * e₂) * y ^ k₂ := by group
        _ = e₁ * (e₂ * y ^ k₁) * y ^ k₂ := by rw [← hcy1 e₂ he₂]
        _ = (e₁ * e₂) * (y ^ k₁ * y ^ k₂) := by group
        _ = (e₂ * e₁) * (y ^ k₂ * y ^ k₁) := by
            rw [S.hcomm e₁ he₁ e₂ he₂, ← zpow_add, add_comm, zpow_add]
        _ = e₂ * (e₁ * y ^ k₂) * y ^ k₁ := by group
        _ = e₂ * (y ^ k₂ * e₁) * y ^ k₁ := by rw [hcy2 e₁ he₁]
        _ = (e₂ * y ^ k₂) * (e₁ * y ^ k₁) := by group
    have hF_exp : ∀ a ∈ F, a ^ p = 1 := by
      intro a ha
      rcases hF_mem a ha with ⟨e, he, k, rfl⟩
      have hc : Commute e (y ^ k) := Commute.zpow_right (hDy e he) k
      rw [hc.mul_pow, S.hexp e he, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast, hyp, one_zpow]
    have hFE : F = S.E := S.hmax F hF_norm hF_comm hF_exp le_sup_left
    rw [← hFE]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
  exact ⟨hYcomm, hYpow, hYorder⟩

/-- Conjugation by `y ∈ P` lies in `D_E(P)` iff `y ∈ Y`. -/
lemma conj_mem_stabAut_iff (y : P) :
    MulAut.conj y ∈ stabAut S.E ↔ y ∈ S.Y := by
  rw [S.mem_Y_iff]
  constructor
  · rintro ⟨hE, hP⟩
    refine ⟨fun e he => ?_, fun g => ?_⟩
    · have h1 : y * e * y⁻¹ = e := hE e he
      calc e * y = (y * e * y⁻¹) * y := by rw [h1]
        _ = y * e := by group
    · have h1 : g⁻¹ * (y * g * y⁻¹) ∈ S.E := hP g
      have h2 := S.hnorm.conj_mem _ (S.E.inv_mem h1) (g⁻¹ * y⁻¹ * g)
      -- Simpler: conjugate by y⁻¹: y⁻¹ * (g⁻¹ * y * g * y⁻¹) * y = y⁻¹ * g⁻¹ * y * g ∈ E, invert!
      have h3 : y⁻¹ * (g⁻¹ * (y * g * y⁻¹)) * y ∈ S.E := by
        have := S.hnorm.conj_mem _ h1 y⁻¹; simpa [mul_assoc] using this
      have h4 : (y⁻¹ * (g⁻¹ * (y * g * y⁻¹)) * y)⁻¹ = g⁻¹ * y⁻¹ * g * y := by group
      rw [← h4]; exact S.E.inv_mem h3
  · rintro ⟨hD, hcomm⟩
    refine ⟨fun e he => ?_, fun g => ?_⟩
    · change y * e * y⁻¹ = e
      rw [← hD e he]; group
    · change g⁻¹ * (y * g * y⁻¹) ∈ S.E
      have h1 : y * (g⁻¹ * y⁻¹ * g * y)⁻¹ * y⁻¹ = g⁻¹ * (y * g * y⁻¹) := by
        -- Wait: (g⁻¹ * y⁻¹ * g * y)⁻¹ = y⁻¹ * g⁻¹ * y * g, conjugating by y gives g⁻¹ * y * g * y⁻¹!
        group
      rw [← h1]
      exact S.hnorm.conj_mem _ (S.E.inv_mem (hcomm g)) y

/-- Proposition 3.1(b): Exact index formula for saturation:
    `IsSaturated ↔ p ^ (hVal conjRep) * Nat.card (E ⊔ Z) = Nat.card Y`. -/
lemma isSaturated_iff_card [Fact p.Prime] [Finite P] :
    S.IsSaturated ↔
      p ^ hVal S.conjRep * Nat.card (S.E ⊔ S.Z : Subgroup P) = Nat.card S.Y := by
  classical
  have : Fintype P := Fintype.ofFinite P
  -- |D_E(P)| = |Der(G, E)| = p^(hVal conjRep) * |E| / |V|
  have hcard_der : Nat.card (stabAut S.E) = p ^ Module.finrank (ZMod p) (Der S.conjRep) := by
    rw [Nat.card_congr S.stabAutEquivDer]
    have : Fintype (Der S.conjRep) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcard_E : Nat.card S.E = p ^ Module.finrank (ZMod p) (EMod S) := by
    have : Fintype (EMod S) := Fintype.ofFinite _
    have heq : Nat.card S.E = Nat.card (EMod S) :=
      Nat.card_congr { toFun := S.toE, invFun := S.ofE, left_inv := S.ofE_toE, right_inv := S.toE_ofE }
    rw [heq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcard_V : Nat.card S.V = p ^ Module.finrank (ZMod p) S.conjRep.fixed := S.card_V_eq_pow
  have hfin_le := finrank_sub_fixed_le_der S.conjRep
  have hder_mul_V : Nat.card (stabAut S.E) * Nat.card S.V = p ^ hVal S.conjRep * Nat.card S.E := by
    rw [hcard_der, hcard_V, hcard_E, ← pow_add, ← pow_add]
    congr 1; unfold hVal; omega
  -- |D_E(P) ∩ Inn(P)| * |Z| = |Y|
  let f : S.Y →* (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) :=
    { toFun := fun y => ⟨MulAut.conj y.1, (S.conj_mem_stabAut_iff y.1).mpr y.2, ⟨y.1, rfl⟩⟩
      map_one' := by ext g; simp
      map_mul' := fun a b => by ext g; simp [map_mul] }
  have hf_surj : Function.Surjective f := by
    rintro ⟨α, hαstab, ⟨y, rfl⟩⟩
    exact ⟨⟨y, (S.conj_mem_stabAut_iff y).mp hαstab⟩, rfl⟩
  have hf_ker : f.ker = S.Z.subgroupOf S.Y := by
    ext ⟨y, hy⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Z, Subgroup.mem_center_iff]
    constructor
    · intro h g
      have h1 : y * g * y⁻¹ = g := congrArg (fun u => u.1 g) h
      calc g * y = (y * g * y⁻¹) * y := by rw [h1]
        _ = y * g := by group
    · intro h
      ext g; change y * g * y⁻¹ = g; rw [← h g]; group
  have hcard_inner : Nat.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) *
      Nat.card S.Z = Nat.card S.Y := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    have hq : Nat.card (S.Y ⧸ f.ker) =
        Nat.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hk : Nat.card f.ker = Nat.card S.Z := by
      rw [hf_ker]
      exact Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun z => ⟨⟨z.1, S.Z_le_Y z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hq, hk] at h1
    exact h1.symm
  have hcard_EZ : Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V =
      Nat.card S.E * Nat.card S.Z := by
    have h2 : Nat.card (S.E ⊔ S.Z : Subgroup P) =
        Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.E.subgroupOf (S.E ⊔ S.Z)) *
        Nat.card (S.E.subgroupOf (S.E ⊔ S.Z)) :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup _
    have hEsub : Nat.card (S.E.subgroupOf (S.E ⊔ S.Z)) = Nat.card S.E :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun e => ⟨⟨e.1, Subgroup.mem_sup_left e.2⟩, e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hZquot : Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.E.subgroupOf (S.E ⊔ S.Z)) *
        Nat.card S.V = Nat.card S.Z := by
      let g : S.Z →* ((S.E ⊔ S.Z : Subgroup P) ⧸ S.E.subgroupOf (S.E ⊔ S.Z)) :=
        (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
      have hg_surj : Function.Surjective g := by
        intro q
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
        rcases (mem_sup_normal S.E S.Z).mp hx with ⟨e, he, z, hz, rfl⟩
        refine ⟨⟨z, hz⟩, ?_⟩
        change QuotientGroup.mk (s := S.E.subgroupOf (S.E ⊔ S.Z)) ⟨z, Subgroup.mem_sup_right hz⟩ =
          QuotientGroup.mk (s := S.E.subgroupOf (S.E ⊔ S.Z)) ⟨e * z, hx⟩
        rw [QuotientGroup.eq]
        change z⁻¹ * (e * z) ∈ S.E
        have := S.hnorm.conj_mem e he z⁻¹
        simpa [mul_assoc] using this
      have hg_ker : Nat.card g.ker = Nat.card S.V :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.1.2, by
              have hx := x.2
              rw [MonoidHom.mem_ker] at hx
              exact (QuotientGroup.eq_one_iff (N := S.E.subgroupOf (S.E ⊔ S.Z))
                ⟨x.1.1, Subgroup.mem_sup_right x.1.2⟩).mp hx⟩
            invFun := fun v => ⟨⟨v.1, v.2.1⟩, by
              rw [MonoidHom.mem_ker]
              exact (QuotientGroup.eq_one_iff (N := S.E.subgroupOf (S.E ⊔ S.Z))
                ⟨v.1, Subgroup.mem_sup_right v.2.1⟩).mpr v.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hZ := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
      have hZq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg_surj).toEquiv
      rw [hZq, hg_ker] at hZ
      exact hZ.symm
    calc Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V
        = (Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.E.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.E) *
            Nat.card S.V := by rw [h2, hEsub]
      _ = Nat.card S.E *
            (Nat.card ((S.E ⊔ S.Z : Subgroup P) ⧸ S.E.subgroupOf (S.E ⊔ S.Z)) * Nat.card S.V) := by ring
      _ = Nat.card S.E * Nat.card S.Z := by rw [hZquot]
  -- Combine all identities!
  have hpos_E : 0 < Nat.card S.E := Nat.card_pos
  have hpos_V : 0 < Nat.card S.V := Nat.card_pos
  have hpos_Z : 0 < Nat.card S.Z := Nat.card_pos
  have hsat_iff : S.IsSaturated ↔
      Nat.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) =
      Nat.card (stabAut S.E) := by
    have hle : (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) ≤ stabAut S.E :=
      inf_le_left
    constructor
    · intro hsat
      have heq : stabAut S.E ⊓ (MulAut.conj (G := P)).range = stabAut S.E :=
        inf_eq_left.mpr hsat
      rw [heq]
    · intro hcard
      have heq : stabAut S.E ⊓ (MulAut.conj (G := P)).range = stabAut S.E := by
        by_contra hne
        have hlt := lt_of_le_of_ne hle hne
        have : Fintype.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) <
            Fintype.card (stabAut S.E) := Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
        omega
      exact inf_eq_left.mp heq
  rw [hsat_iff]
  constructor
  · intro h
    have h1 : p ^ hVal S.conjRep * Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V * Nat.card S.Z =
        Nat.card S.Y * Nat.card S.V * Nat.card S.Z := by
      calc p ^ hVal S.conjRep * Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V * Nat.card S.Z
          = p ^ hVal S.conjRep * (Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V) * Nat.card S.Z := by ring
        _ = (p ^ hVal S.conjRep * Nat.card S.E) * Nat.card S.Z * Nat.card S.Z := by rw [hcard_EZ]; ring
        _ = (Nat.card (stabAut S.E) * Nat.card S.V) * Nat.card S.Z * Nat.card S.Z := by rw [← hder_mul_V]
        _ = (Nat.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) *
              Nat.card S.Z) * Nat.card S.V * Nat.card S.Z := by rw [h]; ring
        _ = Nat.card S.Y * Nat.card S.V * Nat.card S.Z := by rw [hcard_inner]
    have h2 := mul_right_cancel₀ hpos_Z.ne' h1
    exact mul_right_cancel₀ hpos_V.ne' h2
  · intro h
    have h1 : Nat.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) *
        (Nat.card S.Z * Nat.card S.V) =
        Nat.card (stabAut S.E) * (Nat.card S.Z * Nat.card S.V) := by
      calc Nat.card (stabAut S.E ⊓ (MulAut.conj (G := P)).range : Subgroup (MulAut P)) *
            (Nat.card S.Z * Nat.card S.V)
          = Nat.card S.Y * Nat.card S.V := by rw [← mul_assoc, hcard_inner]
        _ = p ^ hVal S.conjRep * (Nat.card (S.E ⊔ S.Z : Subgroup P) * Nat.card S.V) := by
            rw [← h]; ring
        _ = (p ^ hVal S.conjRep * Nat.card S.E) * Nat.card S.Z := by rw [hcard_EZ]; ring
        _ = Nat.card (stabAut S.E) * (Nat.card S.Z * Nat.card S.V) := by rw [← hder_mul_V]; ring
    exact mul_right_cancel₀ (mul_pos hpos_Z hpos_V).ne' h1

/-- Class-2 power formula: if `c = b⁻¹ * a⁻¹ * b * a` commutes with `a, b`, then
    `(a * b)^n = a^n * b^n * c^(n.choose 2)`. -/
lemma mul_pow_of_commutator_central {G : Type} [Group G] (a b : G)
    (ha : Commute a (b⁻¹ * a⁻¹ * b * a)) (hb : Commute b (b⁻¹ * a⁻¹ * b * a)) :
    ∀ n : ℕ, (a * b) ^ n = a ^ n * b ^ n * (b⁻¹ * a⁻¹ * b * a) ^ (n.choose 2) := by
  set c := b⁻¹ * a⁻¹ * b * a
  have hba : b * a = a * b * c := by dsimp only [c]; group
  have hba_pow : ∀ k : ℕ, b * a ^ k = a ^ k * b * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b * a ^ (k + 1) = (b * a ^ k) * a := by rw [pow_succ, mul_assoc]
        _ = a ^ k * b * c ^ k * a := by rw [ih]
        _ = a ^ k * (b * a) * c ^ k := by
            have hca : c ^ k * a = a * c ^ k := (ha.pow_right k).symm
            calc a ^ k * b * c ^ k * a = a ^ k * b * (c ^ k * a) := by group
              _ = a ^ k * b * (a * c ^ k) := by rw [hca]
              _ = a ^ k * (b * a) * c ^ k := by group
        _ = a ^ k * (a * b * c) * c ^ k := by rw [hba]
        _ = a ^ (k + 1) * b * c ^ (k + 1) := by rw [pow_succ, pow_succ']; group
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hbc : b * a ^ n = a ^ n * b * c ^ n := hba_pow n
    have hcb : Commute (b ^ n) (c ^ n) := (hb.pow_left n).pow_right n
    calc (a * b) ^ (n + 1)
        = (a * b) * (a * b) ^ n := pow_succ' (a * b) n
      _ = a * b * (a ^ n * b ^ n * c ^ n.choose 2) := by rw [ih]
      _ = a * (b * a ^ n) * b ^ n * c ^ n.choose 2 := by group
      _ = a * (a ^ n * b * c ^ n) * b ^ n * c ^ n.choose 2 := by rw [hbc]
      _ = (a * a ^ n) * b * (c ^ n * b ^ n) * c ^ n.choose 2 := by group
      _ = (a * a ^ n) * b * (b ^ n * c ^ n) * c ^ n.choose 2 := by rw [hcb.symm]
      _ = (a * a ^ n) * (b * b ^ n) * (c ^ n.choose 2 * c ^ n) := by
          have : c ^ n * c ^ n.choose 2 = c ^ n.choose 2 * c ^ n := by
            rw [← pow_add, add_comm, pow_add]
          calc (a * a ^ n) * b * (b ^ n * c ^ n) * c ^ n.choose 2
              = (a * a ^ n) * (b * b ^ n) * (c ^ n * c ^ n.choose 2) := by group
            _ = (a * a ^ n) * (b * b ^ n) * (c ^ n.choose 2 * c ^ n) := by rw [this]
      _ = a ^ (n + 1) * b ^ (n + 1) * c ^ ((n + 1).choose 2) := by
          rw [← pow_succ', ← pow_succ', ← pow_add, hch]

/-- Proposition 3.1(c): For odd `p` (or whenever `Y` is abelian), the `p`-th power map `Y →* Z`
    is a homomorphism with kernel `E`, and saturation implies `b_G(E) ≤ 0` with equality iff `Y^p = Z`. -/
lemma pow_hom_on_Y [Fact p.Prime] [Finite P]
    (hodd_or_ab : p ≠ 2 ∨ ∀ a ∈ S.Y, ∀ b ∈ S.Y, a * b = b * a) :
    ∃ f : S.Y →* S.Z, (∀ y : S.Y, (f y).1 = y.1 ^ p) ∧
      (∀ y : S.Y, f y = 1 ↔ y.1 ∈ S.E) ∧
      (S.IsSaturated → bVal S.conjRep ≤ 0 ∧
        (bVal S.conjRep = 0 ↔ Function.Surjective f)) := by
  have hp : p.Prime := Fact.out
  rcases S.prop_power_basic with ⟨hYcomm, hYpow, hYord⟩
  have hmul : ∀ a b : S.Y, (a.1 * b.1) ^ p = a.1 ^ p * b.1 ^ p := by
    intro a b
    rcases hodd_or_ab with hodd | hab
    · have hcV : b.1⁻¹ * a.1⁻¹ * b.1 * a.1 ∈ S.V := hYcomm b.1 b.2 a.1 a.2
      have hca : Commute a.1 (b.1⁻¹ * a.1⁻¹ * b.1 * a.1) :=
        Subgroup.mem_center_iff.mp hcV.1 a.1
      have hcb : Commute b.1 (b.1⁻¹ * a.1⁻¹ * b.1 * a.1) :=
        Subgroup.mem_center_iff.mp hcV.1 b.1
      rw [mul_pow_of_commutator_central a.1 b.1 hca hcb p]
      have hdvd : p ∣ p.choose 2 := by
        have h2 : 2 ∣ p - 1 := by
          rcases hp.eq_two_or_odd with rfl | h'
          · exact absurd rfl hodd
          · omega
        obtain ⟨k, hk⟩ := h2
        refine ⟨k, ?_⟩
        rw [Nat.choose_two_right, hk, ← mul_assoc, mul_comm p 2, mul_assoc,
          Nat.mul_div_right _ (by norm_num)]
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, pow_mul, S.hexp _ hcV.2, one_pow, mul_one]
    · exact (Commute.mul_pow (hab a.1 a.2 b.1 b.2) p)
  let f : S.Y →* S.Z :=
    { toFun := fun y => ⟨y.1 ^ p, hYpow y.1 y.2⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b => Subtype.ext (hmul a b) }
  have hker : ∀ y : S.Y, f y = 1 ↔ y.1 ∈ S.E := by
    intro y
    constructor
    · intro h; exact hYord y.1 y.2 (congrArg Subtype.val h)
    · intro hy; exact Subtype.ext (S.hexp y.1 hy)
  refine ⟨f, fun _ => rfl, hker, fun hsat => ?_⟩
  -- Compute |Y| / |E ⊔ Z| = |range f| / |Z^p|
  have hY_card : Nat.card S.Y = Nat.card f.range * Nat.card S.E := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
    have hk : Nat.card f.ker = Nat.card S.E :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, (hker x.1).mp x.2⟩
          invFun := fun e => ⟨⟨e.1, S.E_le_Y e.2⟩, (hker _).mpr e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hq, hk] at h1
    exact h1
  let fZ : S.Z →* S.Z :=
    { toFun := fun z => ⟨z.1 ^ p, Subgroup.pow_mem _ z.2 p⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b => Subtype.ext (Commute.mul_pow (Subgroup.mem_center_iff.mp b.2 a.1) p) }
  have hZ_card : Nat.card S.Z = Nat.card fZ.range * Nat.card S.V := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup fZ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange fZ).toEquiv
    have hk : Nat.card fZ.ker = Nat.card S.V :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.1.2, S.mem_E_of_mem_center_pow_eq_one x.1.2 (congrArg Subtype.val x.2)⟩
          invFun := fun v => ⟨⟨v.1, v.2.1⟩, Subtype.ext (S.hexp v.1 v.2.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hq, hk] at h1
    exact h1
  have hEZ_card : Nat.card (S.E ⊔ S.Z : Subgroup P) = Nat.card fZ.range * Nat.card S.E := by
    let fEZ : (S.E ⊔ S.Z : Subgroup P) →* S.Z := f.comp (Subgroup.inclusion (sup_le S.E_le_Y S.Z_le_Y))
    have hrange_eq : fEZ.range = fZ.range := by
      ext z
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        rcases (mem_sup_normal S.E S.Z).mp hx with ⟨e, he, w, hw, rfl⟩
        refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
        change w ^ p = (e * w) ^ p
        rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hw e) p, S.hexp e he, one_mul]
      · rintro ⟨⟨w, hw⟩, rfl⟩
        exact ⟨⟨w, Subgroup.mem_sup_right hw⟩, rfl⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup fEZ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange fEZ).toEquiv
    have hk : Nat.card fEZ.ker = Nat.card S.E :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, (hker ⟨x.1.1, _⟩).mp x.2⟩
          invFun := fun e => ⟨⟨e.1, Subgroup.mem_sup_left e.2⟩, (hker ⟨e.1, S.E_le_Y e.2⟩).mpr e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hq, hrange_eq, hk] at h1
    exact h1
  have hsat_eq := S.isSaturated_iff_card.mp hsat
  rw [hEZ_card, hY_card] at hsat_eq
  have hposE : 0 < Nat.card S.E := Nat.card_pos
  have hpow_eq : p ^ hVal S.conjRep * Nat.card fZ.range = Nat.card f.range := by
    have : (p ^ hVal S.conjRep * Nat.card fZ.range) * Nat.card S.E = Nat.card f.range * Nat.card S.E := by
      linarith
    exact mul_right_cancel₀ hposE.ne' this
  have hle_Z : Nat.card f.range ≤ Nat.card S.Z := by
    classical
    have : Fintype S.Z := Fintype.ofFinite _
    have : Fintype f.range := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpos_fZ : 0 < Nat.card fZ.range := Nat.card_pos
  have hV_pow : Nat.card S.V = p ^ Module.finrank (ZMod p) S.conjRep.fixed := S.card_V_eq_pow
  have hle_pow : p ^ hVal S.conjRep ≤ p ^ Module.finrank (ZMod p) S.conjRep.fixed := by
    rw [← hV_pow]
    have : p ^ hVal S.conjRep * Nat.card fZ.range ≤ Nat.card S.V * Nat.card fZ.range := by
      rw [hpow_eq, mul_comm (Nat.card S.V), ← hZ_card]; exact hle_Z
    exact Nat.le_of_mul_le_mul_right this hpos_fZ
  have hh_le : hVal S.conjRep ≤ Module.finrank (ZMod p) S.conjRep.fixed :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow
  have hcoe := hVal_coe S.conjRep
  refine ⟨by omega, ?_⟩
  constructor
  · intro hb0
    have hheq : hVal S.conjRep = Module.finrank (ZMod p) S.conjRep.fixed := by omega
    have hcard_eq : Nat.card f.range = Nat.card S.Z := by
      rw [← hpow_eq, hheq, ← hV_pow, mul_comm, ← hZ_card]
    intro z
    have htop : f.range = ⊤ := by
      classical
      have : Fintype S.Z := Fintype.ofFinite _
      by_contra hne
      have hlt : f.range < ⊤ := lt_top_iff_ne_top.mpr hne
      have hlt_c : Nat.card f.range < Nat.card S.Z := by
        have h1 : Fintype.card (f.range : Set S.Z) < Fintype.card (⊤ : Subgroup S.Z) :=
          Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
        have h2 : Fintype.card (⊤ : Subgroup S.Z) = Fintype.card S.Z :=
          Fintype.card_congr Subgroup.topEquiv.toEquiv
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have h3 : Fintype.card f.range = Fintype.card (f.range : Set S.Z) :=
          Fintype.card_congr (Equiv.refl _)
        omega
      omega
    have hz : z ∈ f.range := htop ▸ Subgroup.mem_top z
    exact hz
  · intro hsurj
    have htop : f.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
    have hcard_eq : Nat.card f.range = Nat.card S.Z := by
      rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hcard_eq, hZ_card, mul_comm (Nat.card fZ.range)] at hpow_eq
    have hp_eq : p ^ hVal S.conjRep = p ^ Module.finrank (ZMod p) S.conjRep.fixed := by
      rw [← hV_pow]
      exact mul_right_cancel₀ hpos_fZ.ne' hpow_eq
    have hheq := Nat.pow_right_injective hp.two_le hp_eq
    omega


end MaxElemAbelian

end Setup

end BerkovichOuterOrder
