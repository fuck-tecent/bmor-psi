import Mathlib

namespace Conjectures.OddPerfect.ZelinskyZ10Aux

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a t ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · rcases ih hpt with ⟨q, hqt, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

private lemma prod_primeFactors_eq_self {R : ℕ} (hR0 : R ≠ 0) (hsq : Squarefree R) :
    ∏ p ∈ R.primeFactors, p = R := by
  revert hR0 hsq
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro hR0 hsq
    by_cases hR1 : R = 1
    · subst hR1; simp
    · set p := R.minFac
      have hp : p.Prime := Nat.minFac_prime hR1
      have hdvd : p ∣ R := Nat.minFac_dvd R
      rcases hdvd with ⟨m, hm⟩
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hR0 hm
      have hp_not_dvd_m : ¬ p ∣ m := by
        intro hpm
        rcases hpm with ⟨k, hk⟩
        have hpp : p * p ∣ R := ⟨k, by rw [hm, hk]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hsq_m : Squarefree m := hsq.squarefree_of_dvd ⟨p, by rw [hm, mul_comm]⟩
      have hm_lt : m < R := by
        have hp2 : 2 ≤ p := hp.two_le
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        nlinarith
      have hpf : R.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        exact hp_not_dvd_m (Nat.mem_primeFactors.mp hmem).2.1
      rw [hpf, Finset.prod_insert hp_not_mem, ih m hm_lt hm0 hsq_m, ← hm]

private lemma coprime_of_disjoint_primes {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ q ∈ T, q.Prime) (hd : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p) (∏ q ∈ T, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hcop_p : Nat.Coprime p (∏ q ∈ T, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      rcases prime_dvd_finset_prod hp_prime T hdvd with ⟨q, hqT, hpq⟩
      have hq_prime : q.Prime := hT q hqT
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self p s) (heq ▸ hqT)
    have hcop_s : Nat.Coprime (∏ x ∈ s, x) (∏ q ∈ T, q) :=
      ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
        (Disjoint.mono_left (Finset.subset_insert p s) hd)
    exact hcop_p.mul_left hcop_s

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      have := coprime_of_disjoint_primes (S := {p}) (T := s)
        (fun x hx => by simp only [Finset.mem_singleton] at hx; exact hx ▸ hp_prime)
        hs_prime (Finset.disjoint_singleton_left.mpr hp)
      simpa using this
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_prime, ih hs_prime]

private lemma modEq_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {a b : ℕ} :
    (∀ p ∈ S, a ≡ b [MOD p]) → a ≡ b [MOD ∏ p ∈ S, p] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [Nat.modEq_one]
  | insert p s hp ih =>
    intro h
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      have := coprime_of_disjoint_primes (S := {p}) (T := s)
        (fun x hx => by simp only [Finset.mem_singleton] at hx; exact hx ▸ hp_prime)
        hs_prime (Finset.disjoint_singleton_left.mpr hp)
      simpa using this
    have hp_mod : a ≡ b [MOD p] := h p (Finset.mem_insert_self p s)
    have hs_mod : a ≡ b [MOD ∏ q ∈ s, q] :=
      ih hs_prime (fun q hq => h q (Finset.mem_insert_of_mem hq))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_mod, hs_mod⟩

private lemma pow_eq_one_of_dvd {x p E : ℕ} (hp : p.Prime) (hcop : Nat.Coprime x p)
    (hdvd : p - 1 ∣ E) : x ^ E ≡ 1 [MOD p] := by
  rcases hdvd with ⟨k, rfl⟩
  rw [pow_mul]
  have hflt : x ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient hcop
  simpa using hflt.pow k

private lemma pow_zmod_eq_one_of_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {x E : ℕ} (hcop : Nat.Coprime x (∏ p ∈ S, p))
    (hdvd : ∀ p ∈ S, p - 1 ∣ E) :
    (x : ZMod (∏ p ∈ S, p)) ^ E = 1 := by
  have hmod : x ^ E ≡ 1 [MOD ∏ p ∈ S, p] := by
    refine modEq_prod_primes hS fun p hp => ?_
    have hp_dvd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hp
    have hcop_xp : Nat.Coprime x p := hcop.coprime_dvd_right hp_dvd
    exact pow_eq_one_of_dvd (hS p hp) hcop_xp (hdvd p hp)
  have hcast : ((x ^ E : ℕ) : ZMod (∏ p ∈ S, p)) = ((1 : ℕ) : ZMod (∏ p ∈ S, p)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa using hcast

private lemma card_pass_eq_units_filter (N E : ℕ) [NeZero N] :
    ((Finset.range N).filter fun x => Nat.Coprime x N ∧ (x : ZMod N) ^ E = 1).card =
      (Finset.univ.filter fun u : (ZMod N)ˣ => u ^ E = 1).card := by
  classical
  refine Finset.card_bij (fun x hx => ZMod.unitOfCoprime x (Finset.mem_filter.mp hx).2.1) ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hx'.2.2
  · intro x hx y hy hxy
    have hx_lt : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy_lt : y < N := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hval := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N).val) hxy
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hval
    exact hval
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    refine ⟨(u : ZMod N).val, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_, ?_⟩
      · exact (ZMod.isUnit_iff_coprime (u : ZMod N).val N).mp (by
          rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      · rw [ZMod.natCast_zmod_val]
        have := congrArg (fun v : (ZMod N)ˣ => (v : ZMod N)) hu'.2
        simpa [Units.val_pow_eq_pow_val] using this
    · apply Units.ext
      simp [ZMod.coe_unitOfCoprime]

private lemma prod_pow_eq {α β : Type*} [Monoid α] [Monoid β] (x : α × β) (n : ℕ) :
    x ^ n = (x.1 ^ n, x.2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl

private lemma card_pass_eq_third (p m : ℕ) (hp : p.Prime) (hm0 : m ≠ 0)
    (hcop : Nat.Coprime p m)
    (hdvd_3 : p - 1 ∣ 3 * (p * m - 1))
    (hndvd : ¬ (p - 1) ∣ (p * m - 1))
    (hm_pow : ∀ y : ℕ, Nat.Coprime y m → (y : ZMod m) ^ (p * m - 1) = 1) :
    3 * ((Finset.range (p * m)).filter fun x =>
      Nat.Coprime x (p * m) ∧ (x : ZMod (p * m)) ^ (p * m - 1) = 1).card =
    (p * m).totient := by
  classical
  have : NeZero (p * m) := ⟨mul_ne_zero hp.ne_zero hm0⟩
  have : NeZero m := ⟨hm0⟩
  have : Fact p.Prime := ⟨hp⟩
  set N := p * m
  set E := N - 1
  rw [card_pass_eq_units_filter N E, ← ZMod.card_units_eq_totient N]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    have h1 : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    have h2 : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
    have h3 : Nat.card (Subgroup.zpowers g) = Fintype.card (ZMod p)ˣ := by
      rw [h1, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    have h4 : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient p, Nat.totient_prime hp]
    omega
  have hg_pow_3E : g ^ (3 * E) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hord_g]
    exact hdvd_3
  have hg_pow_E_ne : g ^ E ≠ 1 := by
    intro h1
    rw [← orderOf_dvd_iff_pow_eq_one, hord_g] at h1
    exact hndvd h1
  set e : ZMod N ≃+* ZMod p × ZMod m := ZMod.chineseRemainder hcop
  let G : (ZMod N)ˣ :=
    { val := e.symm ((g : ZMod p), (1 : ZMod m))
      inv := e.symm (((g⁻¹ : (ZMod p)ˣ) : ZMod p), (1 : ZMod m))
      val_inv := by
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, map_one]
        exact Prod.ext (Units.mul_inv g) (mul_one 1)
      inv_val := by
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, map_one]
        exact Prod.ext (Units.inv_mul g) (mul_one 1) }
  set ζ : (ZMod N)ˣ := G ^ E
  have he_G : e (G : ZMod N) = ((g : ZMod p), (1 : ZMod m)) := by
    simp [G]
  have he_ζ : e (ζ : ZMod N) = (((g ^ E : (ZMod p)ˣ) : ZMod p), (1 : ZMod m)) := by
    dsimp only [ζ]
    rw [Units.val_pow_eq_pow_val, map_pow, he_G, prod_pow_eq]
    exact Prod.ext (Units.val_pow_eq_pow_val g E).symm (one_pow E)
  have hζ3 : ζ ^ 3 = 1 := by
    apply Units.ext
    apply e.injective
    rw [Units.val_pow_eq_pow_val, map_pow, he_ζ, prod_pow_eq, Units.val_one, map_one]
    refine Prod.ext ?_ (one_pow 3)
    have : (((g ^ E : (ZMod p)ˣ) : ZMod p)) ^ 3 = (((g ^ (3 * E) : (ZMod p)ˣ) : ZMod p)) := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm E 3]
    rw [this, hg_pow_3E, Units.val_one]
    rfl
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hfe : e (ζ : ZMod N) = e (1 : ZMod N) := by rw [h1, Units.val_one]
    rw [he_ζ, map_one] at hfe
    have hf := congrArg Prod.fst hfe
    apply hg_pow_E_ne
    apply Units.ext
    simpa using hf
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := by
    intro h2
    have hmul : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ3]
    rw [h2, one_mul] at hmul
    exact hζ_ne1 hmul
  have hζ2_ne_ζ : ζ ^ 2 ≠ ζ := by
    intro h2
    have hmul : ζ * ζ = ζ * 1 := by simpa [pow_two] using h2
    exact hζ_ne1 (mul_left_cancel hmul)
  have hu_pow_cases : ∀ u : (ZMod N)ˣ, u ^ E = 1 ∨ u ^ E = ζ ∨ u ^ E = ζ ^ 2 := by
    intro u
    have hprod_mul : (e (u : ZMod N)).1 * (e ((u⁻¹ : (ZMod N)ˣ) : ZMod N)).1 = 1 := by
      have := congrArg Prod.fst (map_mul e (u : ZMod N) ((u⁻¹ : (ZMod N)ˣ) : ZMod N))
      rw [Units.mul_inv, map_one] at this
      exact this.symm
    have hprod_mul2 : (e (u : ZMod N)).2 * (e ((u⁻¹ : (ZMod N)ˣ) : ZMod N)).2 = 1 := by
      have := congrArg Prod.snd (map_mul e (u : ZMod N) ((u⁻¹ : (ZMod N)ˣ) : ZMod N))
      rw [Units.mul_inv, map_one] at this
      exact this.symm
    let up : (ZMod p)ˣ :=
      { val := (e (u : ZMod N)).1
        inv := (e ((u⁻¹ : (ZMod N)ˣ) : ZMod N)).1
        val_inv := hprod_mul
        inv_val := by rw [mul_comm]; exact hprod_mul }
    let um : (ZMod m)ˣ :=
      { val := (e (u : ZMod N)).2
        inv := (e ((u⁻¹ : (ZMod N)ˣ) : ZMod N)).2
        val_inv := hprod_mul2
        inv_val := by rw [mul_comm]; exact hprod_mul2 }
    have hum_pow : (e (u : ZMod N)).2 ^ E = 1 := by
      have hcop_um : Nat.Coprime (um : ZMod m).val m :=
        (ZMod.isUnit_iff_coprime (um : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact um.isUnit)
      have := hm_pow (um : ZMod m).val hcop_um
      simpa [ZMod.natCast_zmod_val, um] using this
    obtain ⟨k, hk⟩ := hg up
    have hge3 : (g ^ E) ^ 3 = 1 := by rw [← pow_mul, mul_comm E 3]; exact hg_pow_3E
    have hge_zpow : (g ^ E) ^ k = (g ^ E) ^ (k % 3).toNat := by
      have hdiv : k = 3 * (k / 3) + k % 3 := by omega
      have hmod_nn : 0 ≤ k % 3 := by omega
      have htoNat : ((k % 3).toNat : ℤ) = k % 3 := Int.toNat_of_nonneg hmod_nn
      calc (g ^ E) ^ k
          = (g ^ E) ^ (3 * (k / 3) + k % 3) := by rw [← hdiv]
        _ = ((g ^ E) ^ (3 : ℤ)) ^ (k / 3) * (g ^ E) ^ (k % 3) := by rw [zpow_add, zpow_mul]
        _ = (g ^ E) ^ (k % 3) := by
            rw [show (g ^ E) ^ (3 : ℤ) = (g ^ E) ^ (3 : ℕ) from zpow_natCast _ 3, hge3, one_zpow, one_mul]
        _ = (g ^ E) ^ ((k % 3).toNat : ℤ) := by rw [htoNat]
        _ = (g ^ E) ^ (k % 3).toNat := zpow_natCast _ _
    have hup_pow : up ^ E = (g ^ E) ^ (k % 3).toNat := by
      rw [← hk]
      have h1 : (g ^ k) ^ (E : ℤ) = (g ^ (E : ℤ)) ^ k := by
        rw [← zpow_mul, ← zpow_mul, mul_comm]
      simpa [zpow_natCast] using h1.trans hge_zpow
    have hrem_lt : (k % 3).toNat < 3 := by omega
    have he_uE : e ((u ^ E : (ZMod N)ˣ) : ZMod N) =
        ((((g ^ E) ^ (k % 3).toNat : (ZMod p)ˣ) : ZMod p), (1 : ZMod m)) := by
      rw [Units.val_pow_eq_pow_val, map_pow, prod_pow_eq]
      refine Prod.ext ?_ hum_pow
      have : (e (u : ZMod N)).1 ^ E = ((up ^ E : (ZMod p)ˣ) : ZMod p) := by
        simp [up, Units.val_pow_eq_pow_val]
      rw [this, hup_pow]
    have hcases : (k % 3).toNat = 0 ∨ (k % 3).toNat = 1 ∨ (k % 3).toNat = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · left
      apply Units.ext; apply e.injective
      rw [he_uE, h0, pow_zero, Units.val_one, Units.val_one, map_one]; rfl
    · right; left
      apply Units.ext; apply e.injective
      rw [he_uE, h1, pow_one, he_ζ]
    · right; right
      apply Units.ext; apply e.injective
      rw [he_uE, h2]
      symm
      rw [Units.val_pow_eq_pow_val, map_pow, he_ζ, prod_pow_eq]
      exact Prod.ext (Units.val_pow_eq_pow_val (g ^ E) 2).symm (one_pow 2)
  set T0 := Finset.univ.filter fun u : (ZMod N)ˣ => u ^ E = 1
  set T1 := Finset.univ.filter fun u : (ZMod N)ˣ => u ^ E = ζ
  set T2 := Finset.univ.filter fun u : (ZMod N)ˣ => u ^ E = ζ ^ 2
  have hT1_card : T0.card = T1.card := by
    refine Finset.card_bij (fun u _ => G * u) ?_ ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, hu', mul_one]
    · intro u _ v _ huv
      exact mul_left_cancel huv
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨G⁻¹ * v, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, inv_pow, hv']
      simp [ζ]
  have hT2_card : T0.card = T2.card := by
    refine Finset.card_bij (fun u _ => G ^ 2 * u) ?_ ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, hu', mul_one, ← pow_mul, mul_comm 2 E, pow_mul]
    · intro u _ v _ huv
      exact mul_left_cancel huv
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨(G ^ 2)⁻¹ * v, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, inv_pow, hv', ← pow_mul, mul_comm 2 E, pow_mul]
      simp [ζ]
  have hd01 : Disjoint T0 T1 := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    exact hζ_ne1 (e1.symm.trans e0)
  have hd01_2 : Disjoint (T0 ∪ T1) T2 := by
    rw [Finset.disjoint_left]
    intro u h01 h2
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact hζ2_ne1 (e2.symm.trans (Finset.mem_filter.mp h0).2)
    · exact hζ2_ne_ζ (e2.symm.trans (Finset.mem_filter.mp h1).2)
  have hunion : T0 ∪ T1 ∪ T2 = Finset.univ := by
    ext u
    simp only [T0, T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hu_pow_cases u with h0 | h1 | h2
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2
  have htot_card : Fintype.card (ZMod N)ˣ = T0.card + T1.card + T2.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint hd01]
  omega

lemma zelinskyZ10 :
    open scoped Classical in
    ∀ A : ℕ, 1 < A → Odd A → Squarefree A → ¬ 3 ∣ A →
     4*A.totient = 3*(A-1) →
     let J := A.primeFactors.filter fun p => p % 3 = 1
     let pass := (Finset.range A).filter fun x =>
       Nat.Coprime x A ∧ (x:ZMod A)^(A-1) = 1
     (∀ x : ℕ, Nat.Coprime x A → (x:ZMod A)^(3*(A-1)) = 1) ∧
     (J.card = 1 → 3*pass.card = A.totient) ∧
     (2 ≤ J.card → pass.card = A.totient) := by
  classical
  intro A hA1 _hodd hsq hndvd3 heq
  dsimp only
  set I := A.primeFactors
  set J := I.filter fun p => p % 3 = 1
  set pass := (Finset.range A).filter fun x => Nat.Coprime x A ∧ (x : ZMod A) ^ (A - 1) = 1
  have hA0 : A ≠ 0 := by omega
  have hI_prime : ∀ p ∈ I, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hprod_I : ∏ p ∈ I, p = A := prod_primeFactors_eq_self hA0 hsq
  have hphi_I : A.totient = ∏ p ∈ I, (p - 1) := by
    rw [← hprod_I, totient_prod_primes hI_prime]
  have hp_sub_dvd_phi : ∀ p ∈ I, p - 1 ∣ A.totient := by
    intro p hp
    rw [hphi_I]
    exact Finset.dvd_prod_of_mem (fun q => q - 1) hp
  have hp_sub_dvd_3E : ∀ p ∈ I, p - 1 ∣ 3 * (A - 1) := by
    intro p hp
    rw [← heq]
    exact dvd_mul_of_dvd_right (hp_sub_dvd_phi p hp) 4
  have hp_not_J_dvd : ∀ p ∈ I, p ∉ J → p - 1 ∣ A - 1 := by
    intro p hp hpJ
    have hp_prime : p.Prime := hI_prime p hp
    have hp_ne3 : p ≠ 3 := by
      intro h3
      exact hndvd3 (h3 ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have hmod_ne0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).mp h3p).symm
    have hmod_ne1 : p % 3 ≠ 1 := by
      intro h1
      exact hpJ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    have hmod2 : p % 3 = 2 := by omega
    have hcop3 : Nat.Coprime (p - 1) 3 := by
      have hp1 : 1 ≤ p := hp_prime.one_le
      have hnot3 : ¬ 3 ∣ p - 1 := by omega
      exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnot3).symm
    exact hcop3.dvd_of_dvd_mul_left (hp_sub_dvd_3E p hp)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ∀ x, Coprime x A → (x : ZMod A) ^ (3 * (A - 1)) = 1
    intro x hcop
    have h := pow_zmod_eq_one_of_squarefree hI_prime (by rwa [hprod_I]) hp_sub_dvd_3E
    rwa [hprod_I] at h
  · -- Part 2: J.card = 1 → 3 * pass.card = A.totient
    intro hJ1
    obtain ⟨p, hJp⟩ := Finset.card_eq_one.mp hJ1
    have hpJ : p ∈ J := by rw [hJp]; exact Finset.mem_singleton_self p
    have hpI : p ∈ I := (Finset.mem_filter.mp hpJ).1
    have hp_prime : p.Prime := hI_prime p hpI
    set m := ∏ q ∈ I.erase p, q
    have hA_pm : p * m = A := by
      calc p * m = ∏ q ∈ I, q := Finset.mul_prod_erase I id hpI
        _ = A := hprod_I
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hA_pm; omega
    have hcop_pm : Nat.Coprime p m := by
      have := coprime_of_disjoint_primes (S := {p}) (T := I.erase p)
        (fun x hx => by simp only [Finset.mem_singleton] at hx; exact hx ▸ hp_prime)
        (fun q hq => hI_prime q (Finset.mem_of_mem_erase hq))
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p I))
      simpa using this
    have hndvd_p : ¬ (p - 1) ∣ (A - 1) := by
      intro hdvd
      rcases hdvd with ⟨k, hk⟩
      have hphi_pm : A.totient = (p - 1) * m.totient := by
        rw [← hA_pm, Nat.totient_mul hcop_pm, Nat.totient_prime hp_prime]
      have h4m : 4 * m.totient = 3 * k := by
        have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
        have hmul : (p - 1) * (4 * m.totient) = (p - 1) * (3 * k) := by
          calc (p - 1) * (4 * m.totient) = 4 * ((p - 1) * m.totient) := by ring
            _ = 4 * A.totient := by rw [hphi_pm]
            _ = 3 * (A - 1) := heq
            _ = 3 * ((p - 1) * k) := by rw [hk]
            _ = (p - 1) * (3 * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp1_pos hmul
      have h3m : 3 ∣ m.totient := by
        have h3_4m : 3 ∣ 4 * m.totient := ⟨k, h4m⟩
        exact (by decide : Nat.Coprime 3 4).dvd_of_dvd_mul_left h3_4m
      have hm_phi : m.totient = ∏ q ∈ I.erase p, (q - 1) :=
        totient_prod_primes (fun q hq => hI_prime q (Finset.mem_of_mem_erase hq))
      rw [hm_phi] at h3m
      have h3_exists : ∃ q ∈ I.erase p, 3 ∣ q - 1 := by
        have hprime3 : Nat.Prime 3 := by decide
        have aux : ∀ s : Finset ℕ, 3 ∣ ∏ q ∈ s, (q - 1) → ∃ q ∈ s, 3 ∣ q - 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro h
            simp only [Finset.prod_empty] at h
            exact absurd (Nat.dvd_one.mp h) (by decide)
          | insert a t ha ih =>
            intro h
            rw [Finset.prod_insert ha] at h
            rcases hprime3.dvd_mul.mp h with h3a | h3t
            · exact ⟨a, Finset.mem_insert_self a t, h3a⟩
            · rcases ih h3t with ⟨q, hqt, h3q⟩
              exact ⟨q, Finset.mem_insert_of_mem hqt, h3q⟩
        exact aux (I.erase p) h3m
      rcases h3_exists with ⟨q, hq_er, h3q⟩
      have hqI : q ∈ I := Finset.mem_of_mem_erase hq_er
      have hq_ne_p : q ≠ p := Finset.ne_of_mem_erase hq_er
      have hq1 : 1 ≤ q := (hI_prime q hqI).one_le
      have hq_mod1 : q % 3 = 1 := by omega
      have hqJ : q ∈ J := Finset.mem_filter.mpr ⟨hqI, hq_mod1⟩
      rw [hJp, Finset.mem_singleton] at hqJ
      exact hq_ne_p hqJ
    have hm_pow : ∀ y : ℕ, Nat.Coprime y m → (y : ZMod m) ^ (A - 1) = 1 := by
      intro y hcopy
      have h := pow_zmod_eq_one_of_squarefree
        (fun q hq => hI_prime q (Finset.mem_of_mem_erase hq)) hcopy (fun q hq => by
          have hqI : q ∈ I := Finset.mem_of_mem_erase hq
          have hq_notJ : q ∉ J := by
            rw [hJp, Finset.mem_singleton]
            exact Finset.ne_of_mem_erase hq
          exact hp_not_J_dvd q hqI hq_notJ)
      exact h
    have hmain := card_pass_eq_third p m hp_prime hm0 hcop_pm
      (by rw [hA_pm]; exact hp_sub_dvd_3E p hpI)
      (by rw [hA_pm]; exact hndvd_p)
      (by rw [hA_pm]; exact hm_pow)
    rw [hA_pm] at hmain
    exact hmain
  · -- Part 3: 2 ≤ J.card → pass.card = A.totient
    intro hJ2
    have hall_dvd : ∀ p ∈ I, p - 1 ∣ A - 1 := by
      intro p hp
      by_cases hpJ : p ∈ J
      · have hJ1 : 1 < J.card := by omega
        obtain ⟨q, hqJ, hq_ne⟩ := Finset.exists_mem_ne hJ1 p
        have hqI : q ∈ I := (Finset.mem_filter.mp hqJ).1
        have hq_mod1 : q % 3 = 1 := (Finset.mem_filter.mp hqJ).2
        have hq1 : 1 ≤ q := (hI_prime q hqI).one_le
        have h3q : 3 ∣ q - 1 := by omega
        have hpair_dvd : (p - 1) * (q - 1) ∣ A.totient := by
          rw [hphi_I]
          have hq_er : q ∈ I.erase p := Finset.mem_erase.mpr ⟨hq_ne, hqI⟩
          rw [← Finset.mul_prod_erase I (fun r => r - 1) hp,
            ← Finset.mul_prod_erase (I.erase p) (fun r => r - 1) hq_er, ← mul_assoc]
          exact dvd_mul_right _ _
        have h3p_dvd : 3 * (p - 1) ∣ 3 * (A - 1) := by
          rw [← heq]
          have h1 : 3 * (p - 1) ∣ (p - 1) * (q - 1) := by
            rcases h3q with ⟨k, hk⟩
            exact ⟨k, by rw [hk]; ring⟩
          exact dvd_mul_of_dvd_right (dvd_trans h1 hpair_dvd) 4
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h3p_dvd
      · exact hp_not_J_dvd p hp hpJ
    have hpass_eq : pass = (Finset.range A).filter (fun x => Nat.Coprime x A) := by
      ext x
      simp only [pass, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨hx.1, hx.2.1⟩
      · intro hx
        refine ⟨hx.1, hx.2, ?_⟩
        have h := pow_zmod_eq_one_of_squarefree hI_prime (x := x) (by rw [hprod_I]; exact hx.2) hall_dvd
        rwa [hprod_I] at h
    rw [hpass_eq]
    have hcomm : ((Finset.range A).filter fun x => Nat.Coprime x A) =
        (Finset.range A).filter A.Coprime := by
      ext x
      simp only [Finset.mem_filter, Nat.coprime_comm]
    rw [hcomm]
    rfl

end Conjectures.OddPerfect.ZelinskyZ10Aux

theorem Conjectures.OddPerfect.ZelinskyZ10 : (open scoped Classical in
∀ A : ℕ, 1 < A → Odd A → Squarefree A → ¬ 3 ∣ A →
 4*A.totient = 3*(A-1) →
 let J := A.primeFactors.filter fun p => p % 3 = 1
 let pass := (Finset.range A).filter fun x =>
   Nat.Coprime x A ∧ (x:ZMod A)^(A-1) = 1
 (∀ x : ℕ, Nat.Coprime x A → (x:ZMod A)^(3*(A-1)) = 1) ∧
 (J.card = 1 → 3*pass.card = A.totient) ∧
 (2 ≤ J.card → pass.card = A.totient)) :=
  Conjectures.OddPerfect.ZelinskyZ10Aux.zelinskyZ10
