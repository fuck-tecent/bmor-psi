import Conjectures.Goldbach.Ogp12SmallPrimes.Angular

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Complex Filter Topology Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardHeckeBoundary MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section

private lemma fin_commGroup_char_orthog {G : Type} [CommGroup G] [Fintype G]
    (e : G ≃* (G →* ℂ)) (g : G) :
    (∑ T : G, e T g) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hg : g = 1
  · subst hg; simp
  · rw [ite_eq_right hg]
    let : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite (G := G)⟩
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    let T₀ := e.symm ((Units.coeHom ℂ).comp χ)
    have hT₀ : e T₀ g ≠ 1 := by
      dsimp only [T₀]
      rw [MulEquiv.apply_symm_apply]
      exact fun he => hχ (Units.ext he)
    apply eq_zero_of_mul_eq_self_left hT₀
    rw [mul_sum]
    have h1 : (∑ T : G, e T₀ g * e T g) = ∑ T : G, e (T₀ * T) g :=
      sum_congr rfl fun T _ => by rw [map_mul, MonoidHom.mul_apply]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft T₀) _ _ (fun _ => rfl)

private lemma mulChar_indicator_unit {R : Type} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    (a : Rˣ) (x : R) :
    (∑ χ : MulChar R ℂ, (χ a)⁻¹ * χ x) =
      if x = (a : R) then (Fintype.card Rˣ : ℂ) else 0 := by
  let : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite (G := Rˣ)⟩
  let e : Rˣ ≃* (Rˣ →* ℂ) :=
    (MonoidHom.toHomUnitsMulEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Rˣ ℂ).some).symm
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have h1 : (∑ χ : MulChar R ℂ, (χ a)⁻¹ * χ (u : R)) =
        ∑ T : Rˣ, e T (a⁻¹ * u) := by
      refine Fintype.sum_equiv (MulChar.equivToUnitHom.trans
        (MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans e.symm.toEquiv)) _ _ fun χ => ?_
      have hχa : χ (a : R) * χ (a⁻¹ : Rˣ) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have hinv : (χ (a : R))⁻¹ = χ (a⁻¹ : Rˣ) := inv_eq_of_mul_eq_one_right hχa
      rw [hinv, ← map_mul, ← Units.val_mul]
      change χ ↑(a⁻¹ * u) = (e (e.symm (MonoidHom.toHomUnitsMulEquiv.symm (MulChar.equivToUnitHom χ)))) (a⁻¹ * u)
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [h1, fin_commGroup_char_orthog e (a⁻¹ * u)]
    have heq : a⁻¹ * u = 1 ↔ (u : R) = (a : R) := by
      rw [inv_mul_eq_one, eq_comm, Units.ext_iff]
    simp [heq]
  · have hne : x ≠ (a : R) := fun h => hx (h ▸ a.isUnit)
    rw [ite_eq_right hne]
    refine sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hx, mul_zero]

private lemma sum_units_char_zero {G : Type} [CommGroup G] [Fintype G]
    (f : G →* ℂ) :
    (∑ u : G, f u) = if ∀ u, f u = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hall : ∀ u, f u = 1
  · simp [hall]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    have hshift : (∑ u : G, f u) = ∑ u : G, f (v * u) := by
      symm
      exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
    have hmul : (∑ u : G, f (v * u)) = f v * ∑ u : G, f u := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => map_mul f v u
    rw [hmul] at hshift
    exact (mul_eq_zero.mp (by linear_combination -hshift : (f v - 1) * ∑ u : G, f u = 0)).resolve_left
      (sub_ne_zero.mpr hv)
private lemma lift_mulChar {K : Type} [Field K] [NumberField K]
    {d₁ d₂ : Ideal (𝓞 K)} (hdvd : d₁ ∣ d₂) (χ : MulChar (𝓞 K ⧸ d₁) ℂ) :
    ∃ χ' : MulChar (𝓞 K ⧸ d₂) ℂ, ∀ x : 𝓞 K,
      χ' (Ideal.Quotient.mk d₂ x) =
        if IsCoprime (spanI x) d₂ then χ (Ideal.Quotient.mk d₁ x) else 0 := by
  have hle : d₂ ≤ d₁ := Ideal.dvd_iff_le.mp hdvd
  let π : 𝓞 K ⧸ d₂ →+* 𝓞 K ⧸ d₁ := Ideal.Quotient.factor hle
  let χ' : MulChar (𝓞 K ⧸ d₂) ℂ := {
    toFun := fun y => if IsUnit y then χ (π y) else 0
    map_one' := by rw [ite_eq_left isUnit_one, map_one, map_one]
    map_mul' := fun y₁ y₂ => by
      by_cases h1 : IsUnit y₁ <;> by_cases h2 : IsUnit y₂
      · rw [ite_eq_left (h1.mul h2), ite_eq_left h1, ite_eq_left h2, map_mul, map_mul]
      · rw [ite_eq_right (fun h => h2 (IsUnit.mul_iff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h => h1 (IsUnit.mul_iff.mp h).1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun h => h1 (IsUnit.mul_iff.mp h).1), ite_eq_right h1, zero_mul]
    map_nonunit' := fun y hy => ite_eq_right hy
  }
  refine ⟨χ', fun x => ?_⟩
  by_cases hc : IsCoprime (spanI x) d₂
  · rw [ite_eq_left hc]
    have hu : IsUnit (Ideal.Quotient.mk d₂ x) := (unit_residue x).mpr hc
    change (if IsUnit (Ideal.Quotient.mk d₂ x) then χ (π (Ideal.Quotient.mk d₂ x)) else 0) = _
    rw [ite_eq_left hu]
    rfl
  · rw [ite_eq_right hc]
    have hnu : ¬ IsUnit (Ideal.Quotient.mk d₂ x) := by rwa [unit_residue]
    exact MulChar.map_nonunit χ' hnu

private lemma ideal_coprime_nat_iff {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    I.absNorm.Coprime k ↔ IsCoprime I (Ideal.span {(k : 𝓞 K)}) := by
  constructor
  · intro hc
    rw [← ideal_isRelPrime_iff_isCoprime]
    have hk0 : (Ideal.span {(k : 𝓞 K)}) ≠ 0 := by
      change Ideal.span {(k : 𝓞 K)} ≠ ⊥
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hk
    refine isRelPrime_of_coprime_absNorm hI hk0 ?_
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
    exact hc.pow_right _
  · intro hc
    by_contra hnot
    obtain ⟨p, hp, hpI, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hP_ex : ∃ P : Ideal (𝓞 K), Prime P ∧ P ∣ I ∧ p ∣ P.absNorm := by
      have heq : I = (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm
      rw [heq, map_multiset_prod] at hpI
      have hdvd_ms : ∀ s : Multiset ℕ, p ∣ s.prod → ∃ n ∈ s, p ∣ n := by
        intro s
        refine Multiset.induction_on s (fun h => absurd h (by simp [hp.ne_one])) ?_
        intro a s ih h
        rw [Multiset.prod_cons] at h
        rcases hp.dvd_mul.mp h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨n, hn, hpn⟩ := ih hs
          exact ⟨n, Multiset.mem_cons_of_mem hn, hpn⟩
      obtain ⟨n, hn, hpn⟩ := hdvd_ms _ hpI
      obtain ⟨P, hPI, rfl⟩ := Multiset.mem_map.mp hn
      exact ⟨P, UniqueFactorizationMonoid.prime_of_normalized_factor P hPI,
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPI, hpn⟩
    obtain ⟨P, hPp, hPI, hpP⟩ := hP_ex
    have hPmem : (p : 𝓞 K) ∈ P := by
      have hPprime : P.IsPrime := Ideal.isPrime_of_prime hPp
      have hmem : (P.absNorm : 𝓞 K) ∈ P := Ideal.absNorm_mem P
      have hPnorm_pos : 0 < P.absNorm := CMGold.absNorm_pos hPp.ne_zero
      have hprod_mem : ((P.absNorm.primeFactorsList.prod : ℕ) : 𝓞 K) ∈ P := by
        rwa [Nat.prod_primeFactorsList hPnorm_pos.ne']
      have hlist : ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → ((l.prod : ℕ) : 𝓞 K) ∈ P →
          ∃ q ∈ l, (q : 𝓞 K) ∈ P := by
        intro l
        induction l with
        | nil =>
          intro _ h1
          exfalso
          exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using h1) isUnit_one)
        | cons q t ih =>
          intro hl hmem'
          rw [List.prod_cons, Nat.cast_mul] at hmem'
          rcases hPprime.mem_or_mem hmem' with hq | ht
          · exact ⟨q, List.mem_cons_self .., hq⟩
          · obtain ⟨r, hr, hrP⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem q hx)) ht
            exact ⟨r, List.mem_cons_of_mem q hr, hrP⟩
      obtain ⟨q, hqmem, hqP⟩ := hlist P.absNorm.primeFactorsList
        (fun q hq => Nat.prime_of_mem_primeFactorsList hq) hprod_mem
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
      have hqdvd : P ∣ Ideal.span {(q : 𝓞 K)} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqP)
      have hqnorm : P.absNorm ∣ (Ideal.span {(q : 𝓞 K)}).absNorm := Ideal.absNorm.map_dvd hqdvd
      rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow,
        Int.natAbs_natCast] at hqnorm
      have hpq : p = q := by
        have := hpP.trans hqnorm
        exact (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow this)
      rwa [hpq]
    have hPk : P ∣ Ideal.span {(k : 𝓞 K)} := by
      obtain ⟨m, rfl⟩ := hpk
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
      exact P.mul_mem_right _ hPmem
    have htop := Ideal.isCoprime_iff_sup_eq.mp hc
    have hPle : I ⊔ Ideal.span {(k : 𝓞 K)} ≤ P :=
      sup_le (Ideal.dvd_iff_le.mp hPI) (Ideal.dvd_iff_le.mp hPk)
    rw [htop] at hPle
    exact (Ideal.isPrime_of_prime hPp).ne_top (top_unique hPle)

set_option maxHeartbeats 1200000 in
theorem residue_angular (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D)))
    (hJ : J ≠ 0) (E j : ℕ) (X : ℝ) (hX1 : 1 < X) (hl : 36 ≤ Real.log X)
    (hD : (D : ℝ) ≤ Real.log X ^ E) (hJX : (J.absNorm : ℝ) ≤ Real.log X ^ E)
    (hsave : AngularEstimate D X (E * 9) (2 * E + 1 + j)) :
      ∀ N : ℕ, (N : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ E →
      ∀ w₀ : 𝓞 (ImagQuad D), w₀ ∈ J →
      ‖∑ w ∈ (idealElemBall D J N).filter
          (fun w => Ideal.Quotient.mk (Ideal.span {(u : 𝓞 (ImagQuad D))}) w =
            Ideal.Quotient.mk (Ideal.span {(u : 𝓞 (ImagQuad D))}) w₀),
        (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * imagQuadMode D m (emb w)‖ ≤
        X / Real.log X ^ j := by
  let : Finite (𝓞 (ImagQuad D))ˣ := imagQuad_units_finite D
  let : Fintype (𝓞 (ImagQuad D))ˣ := Fintype.ofFinite _
  let : Finite (MaynardClassChar.Character (ImagQuad D)) :=
    Finite.of_equiv _ (MaynardClassChar.dual (ImagQuad D)).toEquiv
  let : Fintype (MaynardClassChar.Character (ImagQuad D)) := Fintype.ofFinite _
  let hUcard : ℝ := Fintype.card (𝓞 (ImagQuad D))ˣ
  intro N hNX u hu huX m hmX w₀ hw₀
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  have hl1 : 1 ≤ Real.log X := by linarith

  let d_u : Ideal (𝓞 (ImagQuad D)) := Ideal.span {(u : 𝓞 (ImagQuad D))}
  have hd_u0 : d_u ≠ 0 := by
    change Ideal.span {(u : 𝓞 (ImagQuad D))} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hu.ne'
  let d0 : Ideal (𝓞 (ImagQuad D)) := J ⊓ d_u
  have hd0_ne : d0 ≠ 0 := by
    have hmul_le : J * d_u ≤ d0 := le_inf Ideal.mul_le_left Ideal.mul_le_right
    intro h0
    rw [h0] at hmul_le
    exact mul_ne_zero hJ hd_u0 (le_bot_iff.mp hmul_le)
  have hJ_dvd_d0 : J ∣ d0 := Ideal.dvd_iff_le.mpr inf_le_left
  have hd0_norm_le : d0.absNorm ≤ J.absNorm * u ^ 2 := by
    have hd : d0 ∣ J * d_u := Ideal.dvd_iff_le.mpr (le_inf Ideal.mul_le_left Ideal.mul_le_right)
    have h1 := Nat.le_of_dvd (CMGold.absNorm_pos (mul_ne_zero hJ hd_u0)) (Ideal.absNorm.map_dvd hd)
    rw [map_mul] at h1
    dsimp only [d_u] at h1
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      NumberField.RingOfIntegers.rank (ImagQuad D), imagQuad_finrank D,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1

  let G : Ideal (𝓞 (ImagQuad D)) := spanI w₀ ⊔ d0
  have hG0 : G ≠ 0 := fun h => hd0_ne (le_bot_iff.mp (le_sup_right.trans_eq h))
  have hJ_dvd_G : J ∣ G := Ideal.dvd_iff_le.mpr (sup_le ((Ideal.span_singleton_le_iff_mem J).mpr hw₀) inf_le_left)
  have hG_dvd_d0 : G ∣ d0 := Ideal.dvd_iff_le.mpr le_sup_right
  let D_id : Ideal (𝓞 (ImagQuad D)) := idealDiv G J
  have hD_id0 : D_id ≠ 0 := idealDiv_ne_zero hG0 hJ_dvd_G
  have hG_eq : J * D_id = G := mul_idealDiv hJ_dvd_G
  let d' : Ideal (𝓞 (ImagQuad D)) := idealDiv d0 G
  have hd'0 : d' ≠ 0 := idealDiv_ne_zero hd0_ne hG_dvd_d0
  have hd0_eq : G * d' = d0 := mul_idealDiv hG_dvd_d0

  let S_w := (idealElemBall D J N).filter
    (fun w => Ideal.Quotient.mk d_u w = Ideal.Quotient.mk d_u w₀)

  by_cases hDsf : ¬ Squarefree D_id.absNorm
  · have hzero : ∑ w ∈ S_w, (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
        imagQuadMode D m (emb w) = 0 := by
      refine sum_eq_zero fun w hw => ?_
      have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hw_d0 : w - w₀ ∈ d0 :=
        ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
      have hw_G : w ∈ G := by
        have h1 : w - w₀ ∈ G := Ideal.mem_sup_right hw_d0
        have h2 : w₀ ∈ G := Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀)
        simpa only [sub_add_cancel] using G.add_mem h1 h2
      have hG_dvd_w : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
      have hnrm_dvd : J.absNorm * D_id.absNorm ∣ nrm w := by
        rw [← map_mul, hG_eq, ← absNorm_spanI]
        exact map_dvd Ideal.absNorm hG_dvd_w
      have hD_dvd : D_id.absNorm ∣ nrm w / J.absNorm := by
        obtain ⟨k, hk⟩ := hnrm_dvd
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hJ)]
        exact dvd_mul_right _ _
      have hnsq : ¬ Squarefree (nrm w / J.absNorm) := fun hsf => hDsf (hsf.squarefree_of_dvd hD_dvd)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_mul]
    rw [hzero, norm_zero]
    positivity
  push Not at hDsf

  let N' : ℕ := N / D_id.absNorm
  have hNX' : (N' : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.div_le_self N D_id.absNorm)).trans hNX
  let G' : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨G, mem_nonZeroDivisors_of_ne_zero hG0⟩
  obtain ⟨J₀, hJ₀_class, hJ₀_cop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 G')⁻¹ hd'0
  have hJ₀0 : J₀.val ≠ 0 := nonZeroDivisors.coe_ne_zero J₀
  have hJG_class : ClassGroup.mk0 (J₀ * G') = 1 := by
    rw [map_mul, hJ₀_class, inv_mul_cancel]
  obtain ⟨γ, hγ_eq⟩ := (ClassGroup.mk0_eq_one_iff (J₀ * G').property).mp hJG_class
  have hγ_span : spanI γ = J₀.val * G := hγ_eq.symm
  have hγ0 : γ ≠ 0 := by
    intro h0
    have hsp0 : spanI (0 : 𝓞 (ImagQuad D)) = 0 := by simp [spanI]
    rw [h0, hsp0] at hγ_span; exact mul_ne_zero hJ₀0 hG0 hγ_span.symm
  obtain ⟨β, hβ_mem, hβ0, hβ_sub⟩ : ∃ β : 𝓞 (ImagQuad D), β ∈ J₀.val ∧ β ≠ 0 ∧ β - 1 ∈ d' := by
    by_cases hd'1 : d' = ⊤
    · obtain ⟨β, hβm, hβne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ₀0
      exact ⟨β, hβm, hβne, hd'1 ▸ Submodule.mem_top⟩
    · obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := Submodule.mem_sup.mp
        (show (1 : 𝓞 (ImagQuad D)) ∈ J₀.val ⊔ d' by rw [Ideal.isCoprime_iff_sup_eq.mp hJ₀_cop]; exact Submodule.mem_top)
      have ha₁0 : a₁ ≠ 0 := by
        intro h0; rw [h0, zero_add] at hab
        exact hd'1 (Ideal.eq_top_of_isUnit_mem d' (hab ▸ hb₁) isUnit_one)
      refine ⟨a₁, ha₁, ha₁0, ?_⟩
      have : a₁ - 1 = -b₁ := eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hab, sub_self])
      rw [this]; exact d'.neg_mem hb₁
  have hJ₀_dvd_β : J₀.val ∣ spanI β := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J₀.val).mpr hβ_mem)
  let B : Ideal (𝓞 (ImagQuad D)) := idealDiv (spanI β) J₀.val
  have hB0 : B ≠ 0 := idealDiv_ne_zero (mt spanI_eq_zero.mp hβ0) hJ₀_dvd_β
  have hβ_span : spanI β = J₀.val * B := (mul_idealDiv hJ₀_dvd_β).symm
  have hβ_cop_d' : IsCoprime (spanI β) d' := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 (ImagQuad D)) = β - (β - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self β))
      (Ideal.mem_sup_right hβ_sub)
  have hB_cop_d' : IsCoprime B d' := hβ_cop_d'.of_isCoprime_of_dvd_left ⟨J₀.val, by rw [hβ_span, mul_comm]⟩

  have hβw₀_mem : β * w₀ ∈ spanI γ := by
    rw [hγ_span]
    exact Ideal.mul_mem_mul hβ_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
  obtain ⟨y₀, hy₀_eq⟩ := Ideal.mem_span_singleton.mp hβw₀_mem

  have hy₀_unit : IsUnit (Ideal.Quotient.mk d' y₀) := by
    rw [unit_residue]
    have hsup_G : spanI w₀ ⊔ d0 = G := rfl
    have hmul_sup : J₀.val * G * (spanI y₀ ⊔ d') = J₀.val * G := by
      rw [Ideal.mul_sup, ← hγ_span, ← spanI_mul, ← hy₀_eq, spanI_mul, hβ_span, hγ_span,
        mul_assoc J₀.val G d', hd0_eq]
      calc J₀.val * B * spanI w₀ ⊔ J₀.val * d0
          = J₀.val * (B * spanI w₀ ⊔ d0) := by rw [Ideal.mul_sup, mul_assoc]
        _ = J₀.val * G := by
          congr 1
          have hle1 : B * spanI w₀ ⊔ d0 ≤ G :=
            sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right
          have hle2 : G ≤ B * spanI w₀ ⊔ d0 := by

            calc G = G * ⊤ := (Ideal.mul_top G).symm
              _ = G * (B ⊔ d') := by rw [Ideal.isCoprime_iff_sup_eq.mp hB_cop_d']
              _ = G * B ⊔ G * d' := Ideal.mul_sup G B d'
              _ = B * (spanI w₀ ⊔ d0) ⊔ d0 := by rw [mul_comm G B, hd0_eq]
              _ = B * spanI w₀ ⊔ B * d0 ⊔ d0 := by rw [Ideal.mul_sup]
              _ ≤ B * spanI w₀ ⊔ d0 := sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right)) le_sup_right
          exact le_antisymm hle1 hle2
    have hcancel : spanI y₀ ⊔ d' = 1 := by
      have h1 : J₀.val * G * (spanI y₀ ⊔ d') = J₀.val * G * 1 := by rw [hmul_sup, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hJ₀0 hG0) h1
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.one_eq_top]
    exact hcancel
  let y₀_u : (𝓞 (ImagQuad D) ⧸ d')ˣ := hy₀_unit.unit

  let S_y := (idealElemBall D B N').filter
    (fun y => Ideal.Quotient.mk d' y = Ideal.Quotient.mk d' y₀)
  have hbij : ∃ (f : 𝓞 (ImagQuad D) → 𝓞 (ImagQuad D)),
      (∀ w ∈ S_w, β * w = γ * f w) ∧
      (∀ w ∈ S_w, f w ∈ S_y) ∧
      Set.InjOn f S_w ∧
      (∀ y ∈ S_y, ∃ w ∈ S_w, f w = y) := by
    have hex_y (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) : ∃ y, β * w = γ * y := by
      have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hw_d0 : w - w₀ ∈ d0 :=
        ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
      have hw_G : w ∈ G := by
        simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hw_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
      have hmem : β * w ∈ spanI γ := by rw [hγ_span]; exact Ideal.mul_mem_mul hβ_mem hw_G
      exact Ideal.mem_span_singleton.mp hmem
    let f : 𝓞 (ImagQuad D) → 𝓞 (ImagQuad D) := fun w =>
      if h : w ∈ S_w then Classical.choose (hex_y w h) else 0
    have hf_eq (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) : β * w = γ * f w := by
      simp only [f, dite_eq_left, hw]; exact Classical.choose_spec (hex_y w hw)
    have hf_maps (w : 𝓞 (ImagQuad D)) (hw : w ∈ S_w) : f w ∈ S_y := by
      have hrel := hf_eq w hw
      have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hw_d0 : w - w₀ ∈ d0 :=
        ⟨J.sub_mem hw_ball.2.1 hw₀, Ideal.Quotient.eq.mp (mem_filter.mp hw).2⟩
      have hw_G : w ∈ G := by
        simpa only [sub_add_cancel] using G.add_mem (Ideal.mem_sup_right hw_d0) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))
      have hfw0 : f w ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hrel; exact mul_ne_zero hβ0 hw_ball.1 hrel
      have hspan_rel : B * idealDiv (spanI w) G = spanI (f w) := by
        have h1 : J₀.val * G * spanI (f w) = J₀.val * G * (B * idealDiv (spanI w) G) := by
          rw [← hγ_span, ← spanI_mul, ← hrel, spanI_mul, hβ_span]
          have hG_dvd : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
          calc J₀.val * B * spanI w = J₀.val * B * (G * idealDiv (spanI w) G) := by rw [mul_idealDiv hG_dvd]
            _ = J₀.val * G * (B * idealDiv (spanI w) G) := by ring
            _ = spanI γ * (B * idealDiv (spanI w) G) := by rw [hγ_span]
        exact (mul_left_cancel₀ (mul_ne_zero hJ₀0 hG0) h1).symm
      have hfw_B : f w ∈ B := by
        have hle : spanI (f w) ≤ B := hspan_rel ▸ Ideal.mul_le_left
        exact (Ideal.span_singleton_le_iff_mem B).mp hle
      have hfw_nrm : nrm (f w) ≤ B.absNorm * N' := by
        rw [← absNorm_spanI, ← hspan_rel, map_mul]
        apply Nat.mul_le_mul_left
        have hG_dvd : G ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr hw_G)
        have hmul_norm : J.absNorm * (D_id.absNorm * (idealDiv (spanI w) G).absNorm) = nrm w := by
          rw [← mul_assoc, ← map_mul, hG_eq, ← map_mul, mul_idealDiv hG_dvd, absNorm_spanI]
        rw [Nat.le_div_iff_mul_le (CMGold.absNorm_pos hD_id0), mul_comm (idealDiv (spanI w) G).absNorm]
        exact Nat.le_of_mul_le_mul_left (by rw [hmul_norm]; exact hw_ball.2.2) (CMGold.absNorm_pos hJ)
      have hfw_cong : Ideal.Quotient.mk d' (f w) = Ideal.Quotient.mk d' y₀ := by
        rw [Ideal.Quotient.eq]
        have h1 : γ * (f w - y₀) = β * (w - w₀) := by linear_combination -(hrel) + hy₀_eq
        have h2 : γ * (f w - y₀) ∈ spanI γ * d' := by
          rw [h1, hγ_span, mul_assoc, hd0_eq]
          exact Ideal.mul_mem_mul hβ_mem hw_d0
        have h3 : spanI γ * spanI (f w - y₀) ≤ spanI γ * d' := by
          rw [← spanI_mul, spanI, Ideal.span_singleton_le_iff_mem]; exact h2
        have h4 : spanI (f w - y₀) ≤ d' := by
          rw [← Ideal.dvd_iff_le] at h3 ⊢
          exact (mul_dvd_mul_iff_left (mt spanI_eq_zero.mp hγ0)).mp h3
        exact (Ideal.span_singleton_le_iff_mem d').mp h4
      exact mem_filter.mpr ⟨(mem_idealElemBall D).mpr ⟨hfw0, hfw_B, hfw_nrm⟩, hfw_cong⟩
    have hf_inj : Set.InjOn f S_w := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := hf_eq w₁ hw₁
      have h2 := hf_eq w₂ hw₂
      rw [heq] at h1
      exact mul_left_cancel₀ hβ0 (h1.trans h2.symm)
    have hf_surj : ∀ y ∈ S_y, ∃ w ∈ S_w, f w = y := by
      intro y hy
      have hy_ball := (mem_idealElemBall D).mp (mem_filter.mp hy).1
      have hy_cong : y - y₀ ∈ d' := Ideal.Quotient.eq.mp (mem_filter.mp hy).2
      have hγy_mem : γ * y ∈ spanI β * G := by
        have h1 : spanI (γ * y) ≤ spanI β * G := by
          rw [spanI_mul, hγ_span, hβ_span]
          have hyB : spanI y ≤ B := (Ideal.span_singleton_le_iff_mem B).mpr hy_ball.2.1
          calc J₀.val * G * spanI y = J₀.val * spanI y * G := by ring
            _ ≤ J₀.val * B * G := Ideal.mul_mono (Ideal.mul_mono le_rfl hyB) le_rfl
        exact (Ideal.span_singleton_le_iff_mem _).mp h1
      obtain ⟨w, hw_eq⟩ := Ideal.mem_span_singleton.mp (Ideal.mul_le_left hγy_mem)

      have hw0' : w ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hw_eq; exact mul_ne_zero hγ0 hy_ball.1 hw_eq
      have hw_G : w ∈ G := by
        have h1 : spanI β * spanI w ≤ spanI β * G := by
          rw [← spanI_mul, ← hw_eq]; exact (Ideal.span_singleton_le_iff_mem _).mpr hγy_mem
        rw [← Ideal.dvd_iff_le] at h1
        have h2 := (mul_dvd_mul_iff_left (mt spanI_eq_zero.mp hβ0)).mp h1
        exact (Ideal.span_singleton_le_iff_mem G).mp (Ideal.dvd_iff_le.mp h2)
      have hw_J : w ∈ J := Ideal.dvd_iff_le.mp hJ_dvd_G hw_G
      have hw_d0 : w - w₀ ∈ d0 := by
        have h1 : β * (w - w₀) = γ * (y - y₀) := by linear_combination -hw_eq - hy₀_eq
        have h2 : spanI β * spanI (w - w₀) ≤ J₀.val * G * d' := by
          rw [← spanI_mul, h1, spanI_mul, hγ_span]
          exact Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem d').mpr hy_cong)
        rw [hβ_span, mul_assoc J₀.val B, mul_assoc J₀.val G] at h2
        rw [← Ideal.dvd_iff_le] at h2
        have h3 := (mul_dvd_mul_iff_left hJ₀0).mp h2

        by_cases hww₀ : w - w₀ = 0
        · rw [hww₀]; exact d0.zero_mem
        have hG_dvd_sub : G ∣ spanI (w - w₀) :=
          Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem G).mpr (G.sub_mem hw_G (Ideal.mem_sup_left (Ideal.mem_span_singleton_self w₀))))
        let L := idealDiv (spanI (w - w₀)) G
        have hL : spanI (w - w₀) = G * L := (mul_idealDiv hG_dvd_sub).symm
        rw [hL, mul_left_comm B G L] at h3
        have h4 : d' ∣ B * L := (mul_dvd_mul_iff_left hG0).mp h3
        have h5 : d' ∣ L := (ideal_isRelPrime_iff_isCoprime.mpr hB_cop_d'.symm).dvd_of_dvd_mul_left h4
        rw [← hd0_eq]
        apply (Ideal.span_singleton_le_iff_mem (G * d')).mp
        change spanI (w - w₀) ≤ G * d'
        rw [hL, ← Ideal.dvd_iff_le]
        exact mul_dvd_mul_left G h5
      have hw_nrm : nrm w ≤ J.absNorm * N := by
        have h1 : nrm γ * nrm y = nrm β * nrm w := by rw [← nrm_mul, ← nrm_mul, hw_eq]
        have hγn : nrm γ = J₀.val.absNorm * (J.absNorm * D_id.absNorm) := by
          rw [← absNorm_spanI, hγ_span, map_mul, ← hG_eq, map_mul]
        have hβn : nrm β = J₀.val.absNorm * B.absNorm := by
          rw [← absNorm_spanI, hβ_span, map_mul]
        rw [hγn, hβn] at h1
        have h2 : J.absNorm * D_id.absNorm * nrm y = B.absNorm * nrm w := by
          have : J₀.val.absNorm * (J.absNorm * D_id.absNorm * nrm y) =
              J₀.val.absNorm * (B.absNorm * nrm w) := by linear_combination h1
          exact Nat.mul_left_cancel (CMGold.absNorm_pos hJ₀0) this
        have h3 : B.absNorm * nrm w ≤ B.absNorm * (J.absNorm * N) := by
          rw [← h2]
          calc J.absNorm * D_id.absNorm * nrm y
              ≤ J.absNorm * D_id.absNorm * (B.absNorm * N') := Nat.mul_le_mul_left _ hy_ball.2.2
            _ = B.absNorm * (J.absNorm * (D_id.absNorm * N')) := by ring
            _ ≤ B.absNorm * (J.absNorm * N) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le N D_id.absNorm))
        exact Nat.le_of_mul_le_mul_left h3 (CMGold.absNorm_pos hB0)
      have hw_mem : w ∈ S_w := mem_filter.mpr
        ⟨(mem_idealElemBall D).mpr ⟨hw0', hw_J, hw_nrm⟩, Ideal.Quotient.eq.mpr hw_d0.2⟩
      exact ⟨w, hw_mem, mul_left_cancel₀ hγ0 ((hf_eq w hw_mem).symm.trans hw_eq.symm)⟩
    exact ⟨f, hf_eq, hf_maps, hf_inj, hf_surj⟩
  obtain ⟨f, hf_eq, hf_maps, hf_inj, hf_surj⟩ := hbij

  let c₀ : ℂ := imagQuadMode D m (emb γ) * (imagQuadMode D m (emb β))⁻¹
  have hc₀_norm : ‖c₀‖ = 1 := by
    rw [norm_mul, norm_inv, (imagQuadMode_good D m).norm _ (emb_ne_zero hγ0),
      (imagQuadMode_good D m).norm _ (emb_ne_zero hβ0), inv_one, mul_one]
  have hsum_Sy : (∑ w ∈ S_w, (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
      imagQuadMode D m (emb w)) =
      c₀ * (ArithmeticFunction.moebius D_id.absNorm : ℂ) *
        ∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y) := by
    rw [mul_assoc, mul_sum, mul_sum]
    refine sum_bij (fun w _ => f w) hf_maps hf_inj (fun y hy => by
      obtain ⟨w, hw, rfl⟩ := hf_surj y hy; exact ⟨w, hw, rfl⟩) (fun w hw => ?_)
    have hw_ball := (mem_idealElemBall D).mp (mem_filter.mp hw).1
    have hfw_ball := (mem_idealElemBall D).mp (mem_filter.mp (hf_maps w hw)).1
    have hrel := hf_eq w hw
    have hmode : imagQuadMode D m (emb w) = c₀ * imagQuadMode D m (emb (f w)) := by
      have h1 : imagQuadMode D m (emb β) * imagQuadMode D m (emb w) =
          imagQuadMode D m (emb γ) * imagQuadMode D m (emb (f w)) := by
        rw [← (imagQuadMode_good D m).mul (emb_ne_zero hβ0) (emb_ne_zero hw_ball.1),
          ← (imagQuadMode_good D m).mul (emb_ne_zero hγ0) (emb_ne_zero hfw_ball.1),
          ← emb_mul, ← emb_mul, hrel]
      have hβm0 : imagQuadMode D m (emb β) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [(imagQuadMode_good D m).norm _ (emb_ne_zero hβ0)]; norm_num)
      dsimp only [c₀]
      linear_combination (imagQuadMode D m (emb β))⁻¹ * h1 -
        (imagQuadMode D m (emb w)) * (inv_mul_cancel₀ hβm0)
    have hnrm_eq : nrm w / J.absNorm = D_id.absNorm * (nrm (f w) / B.absNorm) := by
      have h1 : nrm β * nrm w = nrm γ * nrm (f w) := by rw [← nrm_mul, ← nrm_mul, hrel]
      have hγn : nrm γ = J₀.val.absNorm * (J.absNorm * D_id.absNorm) := by
        rw [← absNorm_spanI, hγ_span, map_mul, ← hG_eq, map_mul]
      have hβn : nrm β = J₀.val.absNorm * B.absNorm := by
        rw [← absNorm_spanI, hβ_span, map_mul]
      rw [hβn, hγn] at h1
      have h2 : B.absNorm * nrm w = J.absNorm * D_id.absNorm * nrm (f w) := by
        have : J₀.val.absNorm * (B.absNorm * nrm w) =
            J₀.val.absNorm * (J.absNorm * D_id.absNorm * nrm (f w)) := by linear_combination h1
        exact Nat.mul_left_cancel (CMGold.absNorm_pos hJ₀0) this
      have hB_dvd : B.absNorm ∣ nrm (f w) := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hfw_ball.2.1))
      have hJ_dvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hw_ball.2.1))
      obtain ⟨kw, hkw⟩ := hJ_dvd
      obtain ⟨ky, hky⟩ := hB_dvd
      rw [hkw, hky, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hJ),
        Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hB0)]
      have h3 : (B.absNorm * J.absNorm) * kw = (B.absNorm * J.absNorm) * (D_id.absNorm * ky) := by
        rw [hkw, hky] at h2; linear_combination h2
      exact Nat.mul_left_cancel (Nat.mul_pos (CMGold.absNorm_pos hB0) (CMGold.absNorm_pos hJ)) h3
    rw [hmode, hnrm_eq]
    by_cases hcop : D_id.absNorm.Coprime (nrm (f w) / B.absNorm)
    · rw [ite_eq_left hcop, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        Int.cast_mul]
      ring
    · rw [ite_eq_right hcop, zero_mul, mul_zero, mul_zero]
      have hnsq : ¬ Squarefree (D_id.absNorm * (nrm (f w) / B.absNorm)) :=
        fun hsf => hcop (Nat.coprime_of_squarefree_mul hsf)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_mul]
  rw [hsum_Sy, norm_mul, norm_mul, hc₀_norm, one_mul, Complex.norm_intCast]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)).trans ?_

  let : Finite (𝓞 (ImagQuad D) ⧸ d') := Ring.HasFiniteQuotients.finiteQuotient hd'0
  let : Fintype (𝓞 (ImagQuad D) ⧸ d') := Fintype.ofFinite _
  let : NeZero (Monoid.exponent (𝓞 (ImagQuad D) ⧸ d')ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite (G := (𝓞 (ImagQuad D) ⧸ d')ˣ)⟩
  let e_d' : (𝓞 (ImagQuad D) ⧸ d')ˣ ≃* ((𝓞 (ImagQuad D) ⧸ d')ˣ →* ℂ) :=
    (MonoidHom.toHomUnitsMulEquiv.trans
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (𝓞 (ImagQuad D) ⧸ d')ˣ ℂ).some).symm
  let : Fintype (MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ) :=
    Fintype.ofEquiv (𝓞 (ImagQuad D) ⧸ d')ˣ
      (e_d'.toEquiv.trans (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans MulChar.equivToUnitHom.symm))
  let phi_d' : ℕ := Fintype.card (𝓞 (ImagQuad D) ⧸ d')ˣ
  have hphi_pos : (0 : ℝ) < phi_d' := Nat.cast_pos.mpr Fintype.card_pos
  have hexpand : (phi_d' : ℂ) * (∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
        then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
        imagQuadMode D m (emb y)) =
      ∑ χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ, (χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d'))⁻¹ *
        ∑ y ∈ idealElemBall D B N',
          (if D_id.absNorm.Coprime (nrm y / B.absNorm)
            then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y) := by
    have h1 : (phi_d' : ℂ) * (∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y)) =
        ∑ y ∈ idealElemBall D B N',
          (if Ideal.Quotient.mk d' y = (y₀_u : 𝓞 (ImagQuad D) ⧸ d') then (phi_d' : ℂ) else 0) *
          ((if D_id.absNorm.Coprime (nrm y / B.absNorm)
            then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
            imagQuadMode D m (emb y)) := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      change _ = (if Ideal.Quotient.mk d' y = Ideal.Quotient.mk d' y₀ then (phi_d' : ℂ) else 0) * _
      split_ifs <;> ring
    rw [h1]
    dsimp only [phi_d']
    simp_rw [← mulChar_indicator_unit y₀_u, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => by ring

  have hchi_bound (χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ) :
      ‖∑ y ∈ idealElemBall D B N',
          (if D_id.absNorm.Coprime (nrm y / B.absNorm)
            then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)‖ ≤
        hUcard * X / Real.log X ^ (2 * E + 1 + j) := by

    let uHom : (𝓞 (ImagQuad D))ˣ →* ℂ := {
      toFun := fun u => χ (Ideal.Quotient.mk d' (u : 𝓞 (ImagQuad D))) *
        imagQuadMode D m (emb (u : 𝓞 (ImagQuad D)))
      map_one' := by
        simp only [Units.val_one, map_one, emb_one]
        rw [imagQuadMode]
        simp
      map_mul' := fun u v => by
        simp only [Units.val_mul, map_mul, emb_mul]
        rw [(imagQuadMode_good D m).mul (emb_ne_zero u.ne_zero) (emb_ne_zero v.ne_zero)]
        ring
    }

    let mapI : 𝓞 (ImagQuad D) → Ideal (𝓞 (ImagQuad D)) := fun y => idealDiv (spanI y) B
    have hmaps : ∀ y ∈ idealElemBall D B N', mapI y ∈ idealBall (ImagQuad D) N' := by
      intro y hy
      have hyb := (mem_idealElemBall D).mp hy
      have hB_dvd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyb.2.1)
      rw [mem_idealBall]
      refine ⟨idealDiv_ne_zero (mt spanI_eq_zero.mp hyb.1) hB_dvd, ?_⟩
      have hn : B.absNorm * (mapI y).absNorm = nrm y := by
        rw [← map_mul, mul_idealDiv hB_dvd, absNorm_spanI]
      exact Nat.le_of_mul_le_mul_left (by rw [hn]; exact hyb.2.2) (CMGold.absNorm_pos hB0)
    rw [← sum_fiberwise_of_maps_to hmaps]
    by_cases hcompat : ∀ u : (𝓞 (ImagQuad D))ˣ, uHom u = 1
    ·
      let d_D : Ideal (𝓞 (ImagQuad D)) := Ideal.span {(D_id.absNorm : 𝓞 (ImagQuad D))}
      have hd_D0 : d_D ≠ 0 := by
        change Ideal.span {(D_id.absNorm : 𝓞 (ImagQuad D))} ≠ ⊥
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (CMGold.absNorm_pos hD_id0).ne'
      let d'' : Ideal (𝓞 (ImagQuad D)) := d' * d_D
      have hd''0 : d'' ≠ 0 := mul_ne_zero hd'0 hd_D0
      obtain ⟨χ'', hχ''⟩ := lift_mulChar (dvd_mul_right d' d_D) χ
      have hcompat'' : ∀ u : (𝓞 (ImagQuad D))ˣ,
          χ'' (Ideal.Quotient.mk d'' (u : 𝓞 (ImagQuad D))) *
            imagQuadMode D m (emb (u : 𝓞 (ImagQuad D))) = 1 := by
        intro u
        rw [hχ'' (u : 𝓞 (ImagQuad D)), ite_eq_left (by
          rw [spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top]
          exact isCoprime_one_left)]
        exact hcompat u
      obtain ⟨ξ, hξ⟩ := exists_angular_realizing χ (imagQuadMode_good D m) hcompat
      obtain ⟨ξ'', hξ''⟩ := exists_angular_realizing χ'' (imagQuadMode_good D m) hcompat''

      let ξ_res : Ideal (𝓞 (ImagQuad D)) →*₀ ℂ := {
        toFun := fun I => if IsCoprime I d_D then ξ I else 0
        map_zero' := by
          by_cases h : IsCoprime 0 d_D
          · rw [ite_eq_left h, map_zero]
          · rw [ite_eq_right h]
        map_one' := by rw [ite_eq_left isCoprime_one_left, map_one]
        map_mul' := fun I₁ I₂ => by
          by_cases h1 : IsCoprime I₁ d_D <;> by_cases h2 : IsCoprime I₂ d_D
          · simp [h1, h2, h1.mul_left h2, map_mul]
          · have h12 : ¬ IsCoprime (I₁ * I₂) d_D := fun h => h2 (IsCoprime.mul_left_iff.mp h).2
            simp [h1, h2, h12]
          · have h12 : ¬ IsCoprime (I₁ * I₂) d_D := fun h => h1 (IsCoprime.mul_left_iff.mp h).1
            simp [h1, h2, h12]
          · have h12 : ¬ IsCoprime (I₁ * I₂) d_D := fun h => h1 (IsCoprime.mul_left_iff.mp h).1
            simp [h1, h2, h12]
      }
      have hξ_res : AngularRealizes χ'' (imagQuadMode D m) ξ_res := by
        intro x hx
        change (if IsCoprime (spanI x) d_D then ξ (spanI x) else 0) = _
        rw [hξ x hx, hχ'' x]
        by_cases h1 : IsCoprime (spanI x) d'
        · by_cases h2 : IsCoprime (spanI x) d_D
          · rw [ite_eq_left h2, ite_eq_left (IsCoprime.mul_right h1 h2)]
          · have h12 : ¬ IsCoprime (spanI x) d'' := fun h => h2 (IsCoprime.mul_right_iff.mp h).2
            rw [ite_eq_right h2, ite_eq_right h12, zero_mul]
        · have h12 : ¬ IsCoprime (spanI x) d'' := fun h => h1 (IsCoprime.mul_right_iff.mp h).1
          have hχ0 : χ (Ideal.Quotient.mk d' x) = 0 :=
            MulChar.map_nonunit χ (by rwa [unit_residue])
          rw [ite_eq_right h12, hχ0, zero_mul, ite_self]
      let idealClass (I : Ideal (𝓞 (ImagQuad D))) : ClassGroup (𝓞 (ImagQuad D)) :=
        if h : I ≠ 0 then ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ else 1
      have idealClass_eq {I : Ideal (𝓞 (ImagQuad D))} (hI : I ≠ 0) :
          idealClass I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ :=
        dite_eq_left hI
      have hfiber_val (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
          (∑ y ∈ (idealElemBall D B N').filter (fun y => mapI y = I),
            (if D_id.absNorm.Coprime (nrm y / B.absNorm)
              then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
            χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)) =
          if idealClass I = (idealClass B)⁻¹ then
            (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
          else 0 := by
        have hI0 := (mem_idealBall.mp hI).1
        have hIN := (mem_idealBall.mp hI).2
        by_cases hcl : idealClass I = (idealClass B)⁻¹
        · rw [ite_eq_left hcl]
          let B0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hB0⟩
          let I0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
          have hBI1 : ClassGroup.mk0 (B0 * I0) = 1 := by
            rw [map_mul, ← idealClass_eq hB0, ← idealClass_eq hI0, hcl, mul_inv_cancel]
          obtain ⟨y₁, hy₁⟩ := (ClassGroup.mk0_eq_one_iff (B0 * I0).property).mp hBI1
          have hy₁_span : spanI y₁ = B * I := hy₁.symm
          have hy₁0 : y₁ ≠ 0 := by
            intro h0
            have hsp0 : spanI (0 : 𝓞 (ImagQuad D)) = 0 := by simp [spanI]
            rw [h0, hsp0] at hy₁_span; exact mul_ne_zero hB0 hI0 hy₁_span.symm
          have hset_eq : (idealElemBall D B N').filter (fun y => mapI y = I) =
              (univ : Finset (𝓞 (ImagQuad D))ˣ).image (fun u : (𝓞 (ImagQuad D))ˣ => y₁ * (u : 𝓞 (ImagQuad D))) := by
            ext y
            simp only [mem_filter, mem_idealElemBall D, mem_image, mem_univ, true_and]
            constructor
            · rintro ⟨⟨hy0, hyB, _⟩, hmap⟩
              have hB_dvd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyB)
              have hsp : spanI y = spanI y₁ := by
                rw [hy₁_span, ← hmap]; exact (mul_idealDiv hB_dvd).symm
              exact Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {y₁} = Ideal.span {y} from hsp.symm)
            · rintro ⟨u, rfl⟩
              have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
                rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
                  Ideal.mul_top, hy₁_span]
              refine ⟨⟨mul_ne_zero hy₁0 u.ne_zero, ?_, ?_⟩, ?_⟩
              · have hle : spanI (y₁ * (u : 𝓞 (ImagQuad D))) ≤ B := hsp ▸ Ideal.mul_le_left
                exact (Ideal.span_singleton_le_iff_mem B).mp hle
              · rw [← absNorm_spanI, hsp, map_mul]; exact Nat.mul_le_mul_left _ hIN
              · dsimp only [mapI]; rw [hsp, idealDiv_mul_right hB0]
          rw [hset_eq, sum_image (fun u₁ _ u₂ _ h => Units.ext (mul_left_cancel₀ hy₁0 h))]
          have hterm (u : (𝓞 (ImagQuad D))ˣ) :
              (if D_id.absNorm.Coprime (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm)
                then (ArithmeticFunction.moebius (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm) : ℂ) else 0) *
              χ (Ideal.Quotient.mk d' (y₁ * (u : 𝓞 (ImagQuad D)))) *
              imagQuadMode D m (emb (y₁ * (u : 𝓞 (ImagQuad D)))) =
              ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I := by
            have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
              rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
                Ideal.mul_top, hy₁_span]
            have hnrm_u : nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm = I.absNorm := by
              rw [← absNorm_spanI, hsp, map_mul, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hB0)]
            rw [hnrm_u, mul_assoc, ← hξ _ (mul_ne_zero hy₁0 u.ne_zero), hsp, map_mul]
            change _ = ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * (if IsCoprime I d_D then ξ I else 0)
            have hcop_iff : D_id.absNorm.Coprime I.absNorm ↔ IsCoprime I d_D := by
              rw [Nat.coprime_comm]
              exact ideal_coprime_nat_iff hI0 (CMGold.absNorm_pos hD_id0).ne'
            by_cases h1 : D_id.absNorm.Coprime I.absNorm
            · rw [ite_eq_left h1, ite_eq_left (hcop_iff.mp h1)]; ring
            · rw [ite_eq_right h1, ite_eq_right (mt hcop_iff.mpr h1)]; ring
          simp_rw [hterm]
          rw [sum_const, card_univ, nsmul_eq_mul]
          dsimp only [hUcard]
          push_cast
          ring
        · rw [ite_eq_right hcl]
          have hemp : (idealElemBall D B N').filter (fun y => mapI y = I) = ∅ := by
            ext y
            simp only [mem_filter, mem_idealElemBall D, notMem_empty, iff_false, not_and]
            rintro ⟨hy0, hyB, _⟩ hmap
            have hB_dvd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyB)
            have hsp : spanI y = B * I := by rw [← hmap]; exact (mul_idealDiv hB_dvd).symm
            let B0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hB0⟩
            let I0 : (Ideal (𝓞 (ImagQuad D)))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
            have h1 : ClassGroup.mk0 (B0 * I0) = 1 :=
              (ClassGroup.mk0_eq_one_iff (B0 * I0).property).mpr ⟨y, hsp.symm⟩
            rw [map_mul, ← idealClass_eq hB0, ← idealClass_eq hI0] at h1
            exact hcl (eq_inv_of_mul_eq_one_right h1)
          rw [hemp, sum_empty]
      rw [sum_congr rfl hfiber_val]

      let cB : ClassGroup (𝓞 (ImagQuad D)) := (idealClass B)⁻¹
      have hclass_expand : (∑ I ∈ idealBall (ImagQuad D) N',
            if idealClass I = cB then
              (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
            else 0) =
          (hUcard : ℂ) * ξ B / (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) *
            ∑ ρ : MaynardClassChar.Character (ImagQuad D),
              (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
                (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I := by
        have hcard_pos : (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        have hstep1 (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
            (if idealClass I = cB then (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) else 0) =
              ∑ ρ : MaynardClassChar.Character (ImagQuad D), (ρ cB)⁻¹ * ρ (idealClass I) := by
          have h1 : (∑ ρ : MaynardClassChar.Character (ImagQuad D), (ρ cB)⁻¹ * ρ (idealClass I)) =
              ∑ T : ClassGroup (𝓞 (ImagQuad D)),
                MaynardClassChar.dual (ImagQuad D) T (cB⁻¹ * idealClass I) := by
            refine Fintype.sum_equiv (MaynardClassChar.dual (ImagQuad D)).symm.toEquiv _ _ fun ρ => ?_
            change (ρ cB)⁻¹ * ρ (idealClass I) =
              MaynardClassChar.dual (ImagQuad D) ((MaynardClassChar.dual (ImagQuad D)).symm ρ) (cB⁻¹ * idealClass I)
            rw [MulEquiv.apply_symm_apply, map_mul]
            have hinv : (ρ cB)⁻¹ = ρ cB⁻¹ :=
              inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])
            rw [hinv]
          rw [h1, fin_commGroup_char_orthog (MaynardClassChar.dual (ImagQuad D)) (cB⁻¹ * idealClass I)]
          have heq : cB⁻¹ * idealClass I = 1 ↔ idealClass I = cB := by
            rw [inv_mul_eq_one, eq_comm]
          simp [heq]
        have hmul : (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) *
            (∑ I ∈ idealBall (ImagQuad D) N',
              if idealClass I = cB then
                (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
              else 0) =
            (hUcard : ℂ) * ξ B *
              ∑ ρ : MaynardClassChar.Character (ImagQuad D),
                (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
                  (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I := by
          rw [mul_sum]
          have h2 : (∑ I ∈ idealBall (ImagQuad D) N',
              (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℂ) *
                if idealClass I = cB then
                  (hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I
                else 0) =
              ∑ I ∈ idealBall (ImagQuad D) N',
                (∑ ρ : MaynardClassChar.Character (ImagQuad D), (ρ cB)⁻¹ * ρ (idealClass I)) *
                  ((hUcard : ℂ) * ξ B * (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ_res I) := by
            refine sum_congr rfl fun I hI => ?_
            rw [← hstep1 I hI]
            split_ifs <;> ring
          rw [h2]
          simp_rw [sum_mul]
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun I hI => ?_
          have hI0 := (mem_idealBall.mp hI).1
          change _ = (hUcard : ℂ) * ξ B * ((ρ cB)⁻¹ * ((ArithmeticFunction.moebius I.absNorm : ℂ) *
            (MaynardClassChar.idealTwist ρ I * ξ_res I)))
          rw [MaynardClassChar.idealTwist_apply ρ hI0]
          have hcl_eq : MaynardClassOrbit.idealClass I = idealClass I := by
            rw [MaynardClassOrbit.idealClass_eq hI0, idealClass_eq hI0]
          rw [hcl_eq]
          ring
        rw [div_mul_eq_mul_div, eq_div_iff hcard_pos, mul_comm]
        exact hmul
      rw [hclass_expand, norm_mul, norm_div, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ hUcard),
        Complex.norm_natCast]
      have hξB : ‖ξ B‖ ≤ 1 := hξ.norm_le hd'0 (imagQuadMode_good D m) B

      have hd''_norm : (d''.absNorm : ℝ) ≤ Real.log X ^ (E * 9) := by
        have hd''_le : d''.absNorm ≤ (J.absNorm * u ^ 2) ^ 3 := by
          have hd'_dvd : d' ∣ d0 := ⟨G, by rw [mul_comm, hd0_eq]⟩
          have hd'_le : d'.absNorm ≤ d0.absNorm := Nat.le_of_dvd (CMGold.absNorm_pos hd0_ne) (Ideal.absNorm.map_dvd hd'_dvd)
          have hD_dvd : D_id ∣ d0 := (dvd_mul_left D_id J).trans (hG_eq.symm ▸ hG_dvd_d0)
          have hD_le : D_id.absNorm ≤ d0.absNorm := Nat.le_of_dvd (CMGold.absNorm_pos hd0_ne) (Ideal.absNorm.map_dvd hD_dvd)
          have hdD_norm : d_D.absNorm = D_id.absNorm ^ 2 := by
            dsimp only [d_D]
            rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
              NumberField.RingOfIntegers.rank (ImagQuad D), imagQuad_finrank D,
              Int.natAbs_pow, Int.natAbs_natCast]
          calc d''.absNorm = d'.absNorm * d_D.absNorm := map_mul Ideal.absNorm d' d_D
            _ = d'.absNorm * D_id.absNorm ^ 2 := by rw [hdD_norm]
            _ ≤ d0.absNorm * d0.absNorm ^ 2 := Nat.mul_le_mul hd'_le (Nat.pow_le_pow_left hD_le 2)
            _ = d0.absNorm ^ 3 := by ring
            _ ≤ (J.absNorm * u ^ 2) ^ 3 := Nat.pow_le_pow_left hd0_norm_le 3
        have hcast : (d''.absNorm : ℝ) ≤ ((J.absNorm : ℝ) * (u : ℝ) ^ 2) ^ 3 := by
          exact_mod_cast hd''_le
        refine hcast.trans ?_
        calc
          _ ≤ (Real.log X ^ E * (Real.log X ^ E) ^ 2) ^ 3 := by gcongr
          _ = Real.log X ^ (E * 9) := by ring
      have hm_le : |(m : ℝ)| ≤ Real.log X ^ (E * 9) :=
        hmX.trans (pow_le_pow_right₀ hl1 (by omega))
      have hrho_bound (ρ : MaynardClassChar.Character (ImagQuad D)) :
          ‖(ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
            (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I‖ ≤
            X / Real.log X ^ (2 * E + 1 + j) := by
        have hρnorm : ‖(ρ cB)⁻¹‖ = 1 := by
          rw [norm_inv]
          have h1 : ‖ρ cB‖ = 1 := by
            have hpow := (pow_eq_one_iff_of_nonneg (norm_nonneg (ρ cB))
              (Fintype.card_pos (α := ClassGroup (𝓞 (ImagQuad D)))).ne').mp
            apply hpow
            rw [← norm_pow, ← map_pow, pow_card_eq_one, map_one, norm_one]
          rw [h1, inv_one]
        rw [norm_mul, hρnorm, one_mul]
        exact hsave N' hNX' d'' hd''0 hd''_norm χ'' m hm_le (MaynardClassChar.idealTwist ρ * ξ_res)
          (hξ_res.twist ρ)
      have hsum_rho : ‖∑ ρ : MaynardClassChar.Character (ImagQuad D),
            (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
              (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I‖ ≤
          (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) * (X / Real.log X ^ (2 * E + 1 + j)) := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun ρ _ => hrho_bound ρ)).trans ?_)
        rw [nsmul_eq_mul, card_univ]
        have hcard_dual : Fintype.card (MaynardClassChar.Character (ImagQuad D)) =
            Fintype.card (ClassGroup (𝓞 (ImagQuad D))) :=
          Fintype.card_congr (MaynardClassChar.dual (ImagQuad D)).symm.toEquiv
        rw [hcard_dual]
      have hcard_pos : (0 : ℝ) < Fintype.card (ClassGroup (𝓞 (ImagQuad D))) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc
        hUcard * ‖ξ B‖ / (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) *
            ‖∑ ρ : MaynardClassChar.Character (ImagQuad D),
              (ρ cB)⁻¹ * ∑ I ∈ idealBall (ImagQuad D) N',
                (ArithmeticFunction.moebius I.absNorm : ℂ) * (MaynardClassChar.idealTwist ρ * ξ_res) I‖
            ≤ hUcard * 1 / (Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) *
              ((Fintype.card (ClassGroup (𝓞 (ImagQuad D))) : ℝ) * (X / Real.log X ^ (2 * E + 1 + j))) := by
          gcongr
        _ = hUcard * X / Real.log X ^ (2 * E + 1 + j) := by field_simp
    ·
      push Not at hcompat
      have hzero_fiber (I : Ideal (𝓞 (ImagQuad D))) (hI : I ∈ idealBall (ImagQuad D) N') :
          (∑ y ∈ (idealElemBall D B N').filter (fun y => mapI y = I),
            (if D_id.absNorm.Coprime (nrm y / B.absNorm)
              then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
            χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)) = 0 := by
        rcases ((idealElemBall D B N').filter (fun y => mapI y = I)).eq_empty_or_nonempty with hemp | ⟨y₁, hy₁⟩
        · rw [hemp, sum_empty]
        have hy₁_ball := (mem_idealElemBall D).mp (mem_filter.mp hy₁).1
        have hB_dvd : B ∣ spanI y₁ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hy₁_ball.2.1)
        have hy₁_span : spanI y₁ = B * I := by
          rw [← (mem_filter.mp hy₁).2]; exact (mul_idealDiv hB_dvd).symm
        have hI0 := (mem_idealBall.mp hI).1
        have hIN := (mem_idealBall.mp hI).2
        have hset_eq : (idealElemBall D B N').filter (fun y => mapI y = I) =
            (univ : Finset (𝓞 (ImagQuad D))ˣ).image (fun u : (𝓞 (ImagQuad D))ˣ => y₁ * (u : 𝓞 (ImagQuad D))) := by
          ext y
          simp only [mem_filter, mem_idealElemBall D, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨⟨hy0, hyB, _⟩, hmap⟩
            have hBd : B ∣ spanI y := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem B).mpr hyB)
            have hsp : spanI y = spanI y₁ := by rw [hy₁_span, ← hmap]; exact (mul_idealDiv hBd).symm
            exact Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {y₁} = Ideal.span {y} from hsp.symm)
          · rintro ⟨u, rfl⟩
            have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
              rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
                Ideal.mul_top, hy₁_span]
            refine ⟨⟨mul_ne_zero hy₁_ball.1 u.ne_zero, ?_, ?_⟩, ?_⟩
            · have hle : spanI (y₁ * (u : 𝓞 (ImagQuad D))) ≤ B := hsp ▸ Ideal.mul_le_left
              exact (Ideal.span_singleton_le_iff_mem B).mp hle
            · rw [← absNorm_spanI, hsp, map_mul]; exact Nat.mul_le_mul_left _ hIN
            · dsimp only [mapI]; rw [hsp, idealDiv_mul_right hB0]
        rw [hset_eq, sum_image (fun u₁ _ u₂ _ h => Units.ext (mul_left_cancel₀ hy₁_ball.1 h))]
        have hfactor (u : (𝓞 (ImagQuad D))ˣ) :
            (if D_id.absNorm.Coprime (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm)
              then (ArithmeticFunction.moebius (nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm) : ℂ) else 0) *
            χ (Ideal.Quotient.mk d' (y₁ * (u : 𝓞 (ImagQuad D)))) *
            imagQuadMode D m (emb (y₁ * (u : 𝓞 (ImagQuad D)))) =
            ((if D_id.absNorm.Coprime I.absNorm then (ArithmeticFunction.moebius I.absNorm : ℂ) else 0) *
              χ (Ideal.Quotient.mk d' y₁) * imagQuadMode D m (emb y₁)) * uHom u := by
          have hsp : spanI (y₁ * (u : 𝓞 (ImagQuad D))) = B * I := by
            rw [spanI_mul, show spanI (u : 𝓞 (ImagQuad D)) = ⊤ from Ideal.span_singleton_eq_top.mpr u.isUnit,
              Ideal.mul_top, hy₁_span]
          have hnrm_u : nrm (y₁ * (u : 𝓞 (ImagQuad D))) / B.absNorm = I.absNorm := by
            rw [← absNorm_spanI, hsp, map_mul, Nat.mul_div_cancel_left _ (CMGold.absNorm_pos hB0)]
          rw [hnrm_u, map_mul, map_mul, emb_mul,
            (imagQuadMode_good D m).mul (emb_ne_zero hy₁_ball.1) (emb_ne_zero u.ne_zero)]
          change _ = _ * (χ (Ideal.Quotient.mk d' (u : 𝓞 (ImagQuad D))) * imagQuadMode D m (emb (u : 𝓞 (ImagQuad D))))
          ring
        simp_rw [hfactor, ← mul_sum]
        have hzero_u : (∑ u : (𝓞 (ImagQuad D))ˣ, uHom u) = 0 := by
          rw [sum_units_char_zero uHom, ite_eq_right (fun hall => let ⟨u, hu⟩ := hcompat; hu (hall u))]
        rw [hzero_u, mul_zero]
      rw [sum_eq_zero hzero_fiber, norm_zero]
      positivity

  have hcomb : (phi_d' : ℝ) * ‖∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
        then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
        imagQuadMode D m (emb y)‖ ≤
      (phi_d' : ℝ) * (hUcard * X / Real.log X ^ (2 * E + 1 + j)) := by
    have hlhs : (phi_d' : ℝ) * ‖∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y)‖ =
        ‖(phi_d' : ℂ) * ∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
          then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
          imagQuadMode D m (emb y)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hlhs, hexpand]
    refine (norm_sum_le _ _).trans ?_
    have hcard_chi : Fintype.card (MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ) = phi_d' :=
      Fintype.card_congr (MulChar.equivToUnitHom.trans
        (MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans e_d'.symm.toEquiv))
    calc
      ∑ χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ,
          ‖(χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d'))⁻¹ *
            ∑ y ∈ idealElemBall D B N',
              (if D_id.absNorm.Coprime (nrm y / B.absNorm)
                then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
              χ (Ideal.Quotient.mk d' y) * imagQuadMode D m (emb y)‖
          ≤ ∑ _χ : MulChar (𝓞 (ImagQuad D) ⧸ d') ℂ,
              (hUcard * X / Real.log X ^ (2 * E + 1 + j)) := by
        refine sum_le_sum fun χ _ => ?_
        have hχu : ‖(χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d'))⁻¹‖ = 1 := by
          rw [norm_inv]
          have h1 : ‖χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d')‖ = 1 := by
            have hpow := (pow_eq_one_iff_of_nonneg (norm_nonneg (χ (y₀_u : 𝓞 (ImagQuad D) ⧸ d')))
              (Fintype.card_pos (α := (𝓞 (ImagQuad D) ⧸ d')ˣ)).ne').mp
            apply hpow
            rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
              Units.val_one, map_one, norm_one]
          rw [h1, inv_one]
        rw [norm_mul, hχu, one_mul]
        exact hchi_bound χ
      _ = (phi_d' : ℝ) * (hUcard * X / Real.log X ^ (2 * E + 1 + j)) := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard_chi]
  have hmain_le : ‖∑ y ∈ S_y, (if D_id.absNorm.Coprime (nrm y / B.absNorm)
        then (ArithmeticFunction.moebius (nrm y / B.absNorm) : ℂ) else 0) *
        imagQuadMode D m (emb y)‖ ≤
      hUcard * X / Real.log X ^ (2 * E + 1 + j) :=
    le_of_mul_le_mul_left hcomb hphi_pos
  refine hmain_le.trans ?_
  have hunit : hUcard ≤ Real.log X ^ (2 * E + 1) := by
    refine (unit_count D).trans ?_
    rw [pow_succ' (Real.log X), mul_comm 2 E, pow_mul]
    exact mul_le_mul hl (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2) (sq_nonneg _) hl0.le
  rw [pow_add _ (2 * E + 1)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hunit hX0.le) (by positivity)).trans_eq ?_
  field_simp

theorem periodic_angular (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D)))
    (hJ : J ≠ 0) (E Jexp : ℕ) (X : ℝ) (hX1 : 1 < X) (hl : 36 ≤ Real.log X)
    (hD : (D : ℝ) ≤ Real.log X ^ E) (hJX : (J.absNorm : ℝ) ≤ Real.log X ^ E)
    (hsave : AngularEstimate D X (E * 9) (2 * E + 1 + (2 * E + Jexp))) :
      ∀ N : ℕ, (N : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ E →
      ∀ g : 𝓞 (ImagQuad D) → ℂ, PeriodicIdealWeight D u g →
      ‖∑ w ∈ idealElemBall D J N,
        (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
          imagQuadMode D m (emb w) * g w‖ ≤
        X / Real.log X ^ Jexp := by
  have hres := residue_angular D J hJ E (2 * E + Jexp) X hX1 hl hD hJX hsave
  intro N hNX u hu huX m hmX g hg
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  let d_u : Ideal (𝓞 (ImagQuad D)) := Ideal.span {(u : 𝓞 (ImagQuad D))}
  have hd_u0 : d_u ≠ 0 := by
    change Ideal.span {(u : 𝓞 (ImagQuad D))} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hu.ne'
  have : Finite (𝓞 (ImagQuad D) ⧸ d_u) := Ring.HasFiniteQuotients.finiteQuotient hd_u0
  let : Fintype (𝓞 (ImagQuad D) ⧸ d_u) := Fintype.ofFinite _
  have hcard_u : Fintype.card (𝓞 (ImagQuad D) ⧸ d_u) = u ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    change Submodule.cardQuot d_u = u ^ 2
    rw [← Ideal.absNorm_apply]
    dsimp only [d_u]
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      NumberField.RingOfIntegers.rank (ImagQuad D), imagQuad_finrank D,
      Int.natAbs_pow, Int.natAbs_natCast]
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (𝓞 (ImagQuad D) ⧸ d_u)))
    (g := Ideal.Quotient.mk d_u) (fun _ _ => mem_univ _)]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ c : 𝓞 (ImagQuad D) ⧸ d_u,
        ‖∑ w ∈ (idealElemBall D J N).filter (fun w => Ideal.Quotient.mk d_u w = c),
          (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
            imagQuadMode D m (emb w) * g w‖
        ≤ ∑ _c : 𝓞 (ImagQuad D) ⧸ d_u, X / Real.log X ^ (2 * E + Jexp) := by
      refine sum_le_sum fun c _ => ?_
      rcases ((idealElemBall D J N).filter (fun w => Ideal.Quotient.mk d_u w = c)).eq_empty_or_nonempty
        with hemp | ⟨w₀, hw₀⟩
      · rw [hemp, sum_empty, norm_zero]; positivity
      have hw₀_J : w₀ ∈ J := ((mem_idealElemBall D).mp (mem_filter.mp hw₀).1).2.1
      have hw₀_c : Ideal.Quotient.mk d_u w₀ = c := (mem_filter.mp hw₀).2
      have hconst : (∑ w ∈ (idealElemBall D J N).filter (fun w => Ideal.Quotient.mk d_u w = c),
            (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
              imagQuadMode D m (emb w) * g w) =
          (∑ w ∈ (idealElemBall D J N).filter
              (fun w => Ideal.Quotient.mk d_u w = Ideal.Quotient.mk d_u w₀),
            (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
              imagQuadMode D m (emb w)) * g w₀ := by
        rw [hw₀_c, sum_mul]
        refine sum_congr rfl fun w hw => ?_
        rw [hg.2 w w₀ ((mem_filter.mp hw).2.trans hw₀_c.symm)]
      rw [hconst, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.1 w₀)).trans
        (hres N hNX u hu huX m hmX w₀ hw₀_J)
    _ = (u : ℝ) ^ 2 * (X / Real.log X ^ (2 * E + Jexp)) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard_u, Nat.cast_pow]
    _ ≤ (Real.log X ^ E) ^ 2 * (X / Real.log X ^ (2 * E + Jexp)) := by gcongr
    _ = X / Real.log X ^ Jexp := by rw [← pow_mul, mul_comm E 2, pow_add]; field_simp

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
