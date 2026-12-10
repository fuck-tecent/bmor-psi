import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.WeilLFunction

/-!
Goldbach community proof, distributed under Apache-2.0.
Source revision a072e191a07007f91e275db3e3d1749b639c61e7 in CGandGameEngineLearner/goldbach-proofs.
Original file lean/Conjectures/Goldbach/PostgrhPolyaVinogradovBurgessShortChars/WeilStepanovAux.lean.
The module header has been adapted to this proof package.
-/

/-!
# Stepanov–Schmidt Auxiliary Machinery (Reduction, Coset Partition, Hasse Derivatives, Linear Map)

Helper definitions and lemmas for `WeilStepanov.lean`:
1. `reduce_char_and_exp`: reduces `(χ, e)` by `g = gcd (orderOf χ) (A.gcd e)` and modulo `d' = orderOf χ / g`.
2. `galoisCharSum_le_of_coset_upper`: reduces bounding `galoisCharSum q (2 * k) χ' A e''` to an
   upper bound on each multiplicative coset `S c` in `GaloisField q (2 * k)`.
3. `hPow` / `pow_mul_hasseDeriv_pow`: polynomial identity `f ^ b * hasseDeriv b (f ^ (i * N)) = hPow * f ^ (i * N)`.
4. `stepanovPhi` / `stepanovP` / `exists_nonzero_stepanov_coeff`: linear-algebra existence of nonzero
   low-degree coefficients `g i j` annihilating all `stepanovP` equations up to order `< M`.
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Polynomial Finset BigOperators
open scoped Classical

local instance instFintypeGaloisFieldWS (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _

section Reduction

lemma mulChar_pow_apply_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) (u : (ZMod q)ˣ) : (χ ^ n) (u : ZMod q) = (χ (u : ZMod q)) ^ n := by
  induction n with
  | zero => simp [MulChar.one_apply u.isUnit]
  | succ n ih => rw [pow_succ, MulChar.mul_apply, ih, pow_succ]

lemma mulChar_map_pow_of_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 1 ≤ n) (x : ZMod q) : χ (x ^ n) = (χ x) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [pow_succ, map_mul, ih (by omega), pow_succ]

lemma mulChar_pow_apply_of_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 1 ≤ n) (x : ZMod q) : (χ ^ n) x = (χ x) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [pow_succ, MulChar.mul_apply, ih (by omega), pow_succ]

lemma orderOf_char_dvd_pred {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) : orderOf χ ∣ q - 1 := by
  have hpow : χ ^ (q - 1) = 1 := by
    ext u
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hu : u ^ (q - 1) = 1 := by
      rw [← hcard]
      exact @pow_card_eq_one (ZMod q)ˣ _ _ u
    have huZ : (u : ZMod q) ^ (q - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rw [mulChar_pow_apply_unit, ← mulChar_map_pow_of_pos χ (Nat.sub_pos_of_lt hq.one_lt), huZ,
      map_one, MulChar.one_apply u.isUnit]
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

lemma orderOf_pos_of_char {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) : 0 < orderOf χ :=
  Nat.pos_of_dvd_of_pos (orderOf_char_dvd_pred hq χ) (Nat.sub_pos_of_lt hq.one_lt)

lemma two_le_orderOf_of_ne_one {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : 2 ≤ orderOf χ := by
  have hpos : 0 < orderOf χ := orderOf_pos_of_char hq χ
  have hne1 : orderOf χ ≠ 1 := fun h1 => hχ (orderOf_eq_one_iff.mp h1)
  omega

lemma char_pow_eq_self_of_modEq {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q)
    (x : ZMod q) (hx : IsUnit x) {a b : ℕ} (ha : a = 0 ↔ b = 0)
    (hmod : a ≡ b [MOD orderOf χ']) : χ' (x ^ a) = χ' (x ^ b) := by
  by_cases ha0 : a = 0
  · rw [ha0, ha.mp ha0]
  have hb0 : b ≠ 0 := fun h => ha0 (ha.mpr h)
  rw [mulChar_map_pow_of_pos χ' (Nat.pos_of_ne_zero ha0),
    mulChar_map_pow_of_pos χ' (Nat.pos_of_ne_zero hb0)]
  obtain ⟨u, rfl⟩ := hx
  have hx_pow : (χ' (u : ZMod q)) ^ (orderOf χ') = 1 := by
    rw [← mulChar_pow_apply_unit χ' (orderOf χ') u, pow_orderOf_eq_one, MulChar.one_apply u.isUnit]
  rcases Nat.le_total a b with hle | hle
  · rcases (Nat.modEq_iff_dvd' hle).mp hmod with ⟨k, hk⟩
    have hb : b = a + orderOf χ' * k := by omega
    rw [hb, pow_add, pow_mul, hx_pow, one_pow, mul_one]
  · rcases (Nat.modEq_iff_dvd' hle).mp hmod.symm with ⟨k, hk⟩
    have ha_eq : a = b + orderOf χ' * k := by omega
    rw [ha_eq, pow_add, pow_mul, hx_pow, one_pow, mul_one]

theorem reduce_char_and_exp {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {A : Finset (ZMod q)} (_hA : A.Nonempty)
    (e : ZMod q → ℕ) (hnot : ¬ (∀ a ∈ A, orderOf χ ∣ e a)) :
    ∃ (χ' : DirichletCharacter ℂ q) (e'' : ZMod q → ℕ),
      2 ≤ orderOf χ' ∧
      orderOf χ' ∣ q - 1 ∧
      (∀ a ∈ A, e'' a ≤ orderOf χ') ∧
      Nat.gcd (orderOf χ') (A.gcd e'') = 1 ∧
      ¬ (∀ a ∈ A, orderOf χ' ∣ e'' a) ∧
      (∀ x : ZMod q, χ (∏ a ∈ A, (x - a) ^ e a) = χ' (∏ a ∈ A, (x - a) ^ e'' a)) := by
  let d := orderOf χ
  have hd_pos : 0 < d := orderOf_pos_of_char hq χ
  have hd_ge2 : 2 ≤ d := two_le_orderOf_of_ne_one hq hχ
  have hd_dvd_q : d ∣ q - 1 := orderOf_char_dvd_pred hq χ
  let g := Nat.gcd d (A.gcd e)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left _ _
  have hg_dvd_gcd : g ∣ A.gcd e := Nat.gcd_dvd_right _ _
  let d' := d / g
  have hd_eq : d' * g = d := Nat.div_mul_cancel hg_dvd_d
  let χ' := χ ^ g
  have hord' : orderOf χ' = d' := by
    change orderOf (χ ^ g) = d / g
    rw [orderOf_pow, Nat.gcd_eq_right hg_dvd_d]
  have hge1 : ∃ a₀ ∈ A, ¬ d ∣ e a₀ := by
    push Not at hnot
    exact hnot
  obtain ⟨a₀, ha₀, hna₀⟩ := hge1
  have hg_lt_d : g < d := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hd_pos hg_dvd_d) ?_
    intro heq
    apply hna₀
    rw [← heq]
    exact hg_dvd_gcd.trans (Finset.gcd_dvd ha₀)
  have hd'_ge2 : 2 ≤ d' := by
    have h0 : d' ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd_eq; omega
    have h1 : d' ≠ 1 := fun h1 => by rw [h1, one_mul] at hd_eq; omega
    omega
  have hd'_dvd_q : d' ∣ q - 1 := dvd_trans ⟨g, hd_eq.symm⟩ hd_dvd_q
  let e₁ : ZMod q → ℕ := fun a => e a / g
  have he₁_mul : ∀ a ∈ A, e₁ a * g = e a := fun a ha =>
    Nat.div_mul_cancel (hg_dvd_gcd.trans (Finset.gcd_dvd ha))
  let e'' : ZMod q → ℕ := fun a =>
    if e₁ a = 0 then 0 else if d' ∣ e₁ a then d' else e₁ a % d'
  have he''_le : ∀ a ∈ A, e'' a ≤ d' := by
    intro a _
    dsimp [e'']
    split_ifs with h0 hdvd
    · omega
    · exact le_rfl
    · exact (Nat.mod_lt _ (by omega)).le
  have he''_zero : ∀ a ∈ A, e'' a = 0 ↔ e₁ a = 0 := by
    intro a _
    dsimp [e'']
    split_ifs with h0 hdvd
    · simp [h0]
    · exact ⟨fun h => by omega, fun h => absurd h h0⟩
    · exact ⟨fun hmod0 => absurd (Nat.dvd_of_mod_eq_zero hmod0) hdvd, fun h => absurd h h0⟩
  have he''_mod : ∀ a ∈ A, e'' a ≡ e₁ a [MOD d'] := by
    intro a _
    dsimp [e'']
    split_ifs with h0 hdvd
    · rw [h0]
    · exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans (Nat.modEq_zero_iff_dvd.mpr hdvd).symm
    · exact Nat.mod_modEq _ _
  have hgcd_one : Nat.gcd d' (A.gcd e'') = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpd' : p ∣ d' := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp_e'' : p ∣ A.gcd e'' := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp_e₁ : ∀ a ∈ A, p ∣ e₁ a := by
      intro a ha
      have hpa : p ∣ e'' a := hp_e''.trans (Finset.gcd_dvd ha)
      dsimp [e''] at hpa
      split_ifs at hpa with h0 hdvd
      · rw [h0]; exact dvd_zero p
      · exact hpd'.trans hdvd
      · rw [← Nat.div_add_mod (e₁ a) d']
        exact Nat.dvd_add (dvd_mul_of_dvd_left hpd' _) hpa
    have hpg_d : p * g ∣ d := by rw [← hd_eq]; exact Nat.mul_dvd_mul_right hpd' g
    have hpg_e : p * g ∣ A.gcd e := by
      rw [Finset.dvd_gcd_iff]
      intro a ha
      rw [← he₁_mul a ha]
      exact Nat.mul_dvd_mul_right (hp_e₁ a ha) g
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos (Nat.dvd_gcd hpg_d hpg_e)
    have h2 : 2 ≤ p := hp.two_le
    nlinarith
  have hnot'' : ¬ (∀ a ∈ A, orderOf χ' ∣ e'' a) := by
    intro hall
    apply hna₀
    have ha0_div : d' ∣ e'' a₀ := by simpa [hord'] using hall a₀ ha₀
    have hdvd1 : d' ∣ e₁ a₀ := by
      have hm := (he''_mod a₀ ha₀).symm
      rw [Nat.ModEq] at hm
      exact Nat.dvd_of_mod_eq_zero (hm.trans (Nat.mod_eq_zero_of_dvd ha0_div))
    rw [← hd_eq, ← he₁_mul a₀ ha₀]
    exact Nat.mul_dvd_mul_right hdvd1 g
  refine ⟨χ', e'', hord' ▸ hd'_ge2, hord' ▸ hd'_dvd_q, ?_, hord' ▸ hgcd_one, hnot'', ?_⟩
  · intro a ha; rw [hord']; exact he''_le a ha
  · intro x
    have hprod_pow : (∏ a ∈ A, (x - a) ^ e a) = (∏ a ∈ A, (x - a) ^ e₁ a) ^ g := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a ha => by rw [← pow_mul, he₁_mul a ha]
    rw [hprod_pow, mulChar_map_pow_of_pos χ hg_pos, ← mulChar_pow_apply_of_pos χ hg_pos,
      map_prod, map_prod]
    refine Finset.prod_congr rfl fun a ha => ?_
    have : Fact q.Prime := ⟨hq⟩
    by_cases hxa : x - a = 0
    · by_cases he0 : e'' a = 0
      · rw [he0, (he''_zero a ha).mp he0]
      · have he10 : e₁ a ≠ 0 := fun h => he0 ((he''_zero a ha).mpr h)
        rw [hxa, zero_pow he10, zero_pow he0]
    · exact char_pow_eq_self_of_modEq χ' (x - a) (isUnit_iff_ne_zero.mpr hxa)
        (he''_zero a ha).symm (hord' ▸ (he''_mod a ha).symm)

end Reduction

section CosetPartition

lemma sub_dvd_pow_sub_one_nat (q n : ℕ) (hq : 1 ≤ q) : q - 1 ∣ q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq
    have h2 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq
    have hq_eq : q ^ (k + 1) - 1 = q * (q ^ k - 1) + (q - 1) := by
      zify [hq, h1, h2]
      rw [pow_succ']
      ring
    rw [hq_eq, hm]
    exact ⟨q * m + 1, by ring⟩

lemma mulChar_units_sum_eq_zero {G : Type*} [CommGroup G] [Fintype G]
    (ψ : G →* ℂˣ) (hψ : ∃ g₀ : G, ψ g₀ ≠ 1) : ∑ g : G, (ψ g : ℂ) = 0 := by
  obtain ⟨g₀, hg₀⟩ := hψ
  let S : ℂ := ∑ g : G, (ψ g : ℂ)
  have hmul : (ψ g₀ : ℂ) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    simp_rw [← Units.val_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g => rfl
  have hdiff : ((ψ g₀ : ℂ) - 1) * S = 0 := by linear_combination hmul
  have hne0 : (ψ g₀ : ℂ) - 1 ≠ 0 := fun h => hg₀ (Units.ext (sub_eq_zero.mp h))
  exact (mul_eq_zero.mp hdiff).resolve_left hne0

lemma galoisCharSum_le_of_coset_upper {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (hd'2 : 2 ≤ orderOf χ')
    (hd'_dvd : orderOf χ' ∣ q - 1) (A : Finset (ZMod q)) (e'' : ZMod q → ℕ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcoset : ∀ c : GaloisField q (2 * k), c ^ (orderOf χ') = 1 →
      ((Finset.univ.filter fun x : GaloisField q (2 * k) =>
        (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ≠ 0 ∧
        (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ^
          ((q ^ (2 * k) - 1) / orderOf χ') = c).card : ℝ) ≤
        ((q ^ (2 * k) : ℝ) / (orderOf χ' : ℝ)) + C₀ * (q : ℝ) ^ k) :
    ‖galoisCharSum q (2 * k) χ' A e''‖ ≤
      ((orderOf χ' : ℝ) ^ 2 * C₀ + (orderOf χ' : ℝ) * (A.card : ℝ)) * (q : ℝ) ^ k := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let R := q ^ k
  let d' := orderOf χ'
  let N := (Q - 1) / d'
  have hcardK : Fintype.card K = Q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (2 * k) (by omega)
  have hcardKu : Fintype.card Kˣ = Q - 1 := by rw [Fintype.card_units, hcardK]
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd.trans (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
  have hNd' : N * d' = Q - 1 := Nat.div_mul_cancel hd_dvd_Q
  let m₀ := (q - 1) / d'
  have hm₀d' : m₀ * d' = q - 1 := Nat.div_mul_cancel hd'_dvd
  let N₀ := (Q - 1) / (q - 1)
  have hN₀q : N₀ * (q - 1) = Q - 1 := Nat.div_mul_cancel (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
  have hN_eq : N = N₀ * m₀ := by
    have hmul : N * d' = (N₀ * m₀) * d' := by rw [hNd', mul_assoc, hm₀d', hN₀q]
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hnorm_formula : ∀ y : Kˣ,
      (algebraMap (ZMod q) K (Algebra.norm (ZMod q) (y : K))) = (y : K) ^ N₀ := by
    intro y
    have h1 := FiniteField.algebraMap_norm_eq_pow (K := ZMod q) (K' := K) (x := (y : K))
    rw [Nat.card_eq_fintype_card (α := ZMod q), ZMod.card,
      Nat.card_eq_fintype_card (α := K), hcardK] at h1
    exact h1
  let μ : Subgroup Kˣ := MonoidHom.ker (powMonoidHom d' : Kˣ →* Kˣ)
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_gK : orderOf gK = Q - 1 := by
    rw [← hcardKu, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hgK
  have hN_pow_mem : ∀ y : Kˣ, y ^ N ∈ μ := by
    intro y
    change (y ^ N) ^ d' = 1
    rw [← pow_mul, hNd', ← hcardKu]
    exact pow_card_eq_one
  have hsurj_N : ∀ c : μ, ∃ y : Kˣ, y ^ N = (c : Kˣ) := by
    intro ⟨c, hc⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgK c)
    have hmd : (gK ^ (m * (d' : ℤ)) : Kˣ) = 1 := by rw [zpow_mul, hm]; exact hc
    have hdvd_m : ((Q - 1 : ℕ) : ℤ) ∣ m * (d' : ℤ) := by
      rw [← hord_gK]; exact orderOf_dvd_iff_zpow_eq_one.mpr hmd
    have hNdvd_m : (N : ℤ) ∣ m := by
      rcases hdvd_m with ⟨t, ht⟩
      have hd'0 : (d' : ℤ) ≠ 0 := by positivity
      refine ⟨t, Int.eq_of_mul_eq_mul_right hd'0 ?_⟩
      calc
        m * (d' : ℤ) = ((Q - 1 : ℕ) : ℤ) * t := ht
        _ = (N : ℤ) * (d' : ℤ) * t := by rw [← hNd', Nat.cast_mul]
        _ = (N : ℤ) * t * (d' : ℤ) := by ring
    rcases hNdvd_m with ⟨s, rfl⟩
    refine ⟨gK ^ s, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm s (N : ℤ), hm]
  let normHom : Kˣ →* (ZMod q)ˣ := Units.map (Algebra.norm (ZMod q) : K →* ZMod q)
  have hχ_ker : ∀ y : Kˣ, y ^ N = 1 → (χ'.toUnitHom) (normHom y) = 1 := by
    intro y hyN
    have hu_pow : (normHom y) ^ m₀ = 1 := by
      ext
      apply (algebraMap (ZMod q) K).injective
      simp only [normHom, Units.val_pow_eq_pow_val, Units.coe_map,
        Units.val_one, map_pow, map_one, hnorm_formula, ← pow_mul, ← hN_eq]
      rw [← Units.val_pow_eq_pow_val, hyN, Units.val_one]
    obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hord_gZ : orderOf gZ = q - 1 := by
      have h1 := orderOf_eq_card_of_forall_mem_zpowers hgZ
      rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hgZ (normHom y))
    have htm : gZ ^ (t * (m₀ : ℤ)) = 1 := by rw [zpow_mul, ht, zpow_natCast]; exact hu_pow
    have hdvd_tm : ((q - 1 : ℕ) : ℤ) ∣ t * (m₀ : ℤ) := by
      rw [← hord_gZ]; exact orderOf_dvd_iff_zpow_eq_one.mpr htm
    have hdvd_t : (d' : ℤ) ∣ t := by
      rcases hdvd_tm with ⟨s, hs⟩
      have hm₀0 : (m₀ : ℤ) ≠ 0 := by
        have : 0 < m₀ := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hm₀d'; have := hq.two_le; omega
        exact_mod_cast this.ne'
      refine ⟨s, Int.eq_of_mul_eq_mul_right hm₀0 ?_⟩
      calc
        t * (m₀ : ℤ) = ((q - 1 : ℕ) : ℤ) * s := hs
        _ = (d' : ℤ) * (m₀ : ℤ) * s := by rw [← hm₀d', Nat.cast_mul]; ring
        _ = (d' : ℤ) * s * (m₀ : ℤ) := by ring
    rcases hdvd_t with ⟨s, rfl⟩
    rw [← ht]
    have hpow_gZ : (χ'.toUnitHom gZ) ^ d' = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
      rw [← mulChar_pow_apply_unit χ' d' gZ, pow_orderOf_eq_one, MulChar.one_apply gZ.isUnit]
    rw [zpow_mul, map_zpow, zpow_natCast, map_pow, hpow_gZ, one_zpow]
  let ψ_fun : μ → ℂˣ := fun c => (χ'.toUnitHom) (normHom (Classical.choose (hsurj_N c)))
  have hψ_well : ∀ (c : μ) (y : Kˣ), y ^ N = (c : Kˣ) →
      (χ'.toUnitHom) (normHom y) = ψ_fun c := by
    intro c y hy
    let y₀ := Classical.choose (hsurj_N c)
    have hy₀ : y₀ ^ N = (c : Kˣ) := Classical.choose_spec (hsurj_N c)
    have hqN : (y * y₀⁻¹) ^ N = 1 := by rw [mul_pow, hy, inv_pow, hy₀, mul_inv_cancel]
    have h1 := hχ_ker (y * y₀⁻¹) hqN
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h1
    exact h1
  let ψ : μ →* ℂˣ :=
    { toFun := ψ_fun
      map_one' := (hψ_well 1 1 (by simp)).symm.trans (by simp)
      map_mul' := fun c₁ c₂ => by
        let y₁ := Classical.choose (hsurj_N c₁)
        let y₂ := Classical.choose (hsurj_N c₂)
        have hy₁ : y₁ ^ N = (c₁ : Kˣ) := Classical.choose_spec (hsurj_N c₁)
        have hy₂ : y₂ ^ N = (c₂ : Kˣ) := Classical.choose_spec (hsurj_N c₂)
        have hm := hψ_well (c₁ * c₂) (y₁ * y₂) (by rw [mul_pow, hy₁, hy₂]; rfl)
        rw [← hm, map_mul, map_mul] }
  have hψ_nontriv : ∃ c₀ : μ, ψ c₀ ≠ 1 := by
    have hχ'_ne1 : χ' ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hd'2; omega
    have hu_ne : ∃ u : (ZMod q)ˣ, χ' (u : ZMod q) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ'_ne1
      ext u
      rw [hall u, MulChar.one_apply u.isUnit]
    obtain ⟨u, hu⟩ := hu_ne
    obtain ⟨y, hy⟩ := FiniteField.unitsMap_norm_surjective (ZMod q) K u
    refine ⟨⟨y ^ N, hN_pow_mem y⟩, ?_⟩
    change ψ_fun ⟨y ^ N, hN_pow_mem y⟩ ≠ 1
    rw [← hψ_well ⟨y ^ N, hN_pow_mem y⟩ y rfl]
    intro h1
    apply hu
    have h1' := congrArg Units.val h1
    simp only [MulChar.coe_toUnitHom, Units.val_one] at h1'
    have hy' : Algebra.norm (ZMod q) (y : K) = (u : ZMod q) := by
      simpa [normHom] using congrArg Units.val hy
    rwa [← hy']
  have hsum_ψ : ∑ c : μ, (ψ c : ℂ) = 0 := mulChar_units_sum_eq_zero ψ hψ_nontriv
  have hcard_μ : Fintype.card μ = d' := by
    have hle : Fintype.card μ ≤ d' := by
      have hinj : Function.Injective (fun c : μ => (c.1 : K)) := fun a b hab =>
        Subtype.ext (Units.ext hab)
      have hne0 : (X ^ d' - C (1 : K) : K[X]) ≠ 0 :=
        X_pow_sub_C_ne_zero (lt_of_lt_of_le (by norm_num) hd'2) (1 : K)
      have hmem : ∀ c : μ, (c.1 : K) ∈ (X ^ d' - C (1 : K) : K[X]).roots := by
        intro c
        rw [mem_roots hne0]
        have hc0 : (c : Kˣ) ^ d' = 1 := c.2
        have hc : (c.1 : K) ^ d' = 1 := by rw [← Units.val_pow_eq_pow_val, hc0, Units.val_one]
        simp [hc]
      have hcard_r := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset μ))
        (t := (X ^ d' - C (1 : K) : K[X]).roots.toFinset)
        (fun c : μ => (c.1 : K))
        (fun c _ => Multiset.mem_toFinset.mpr (hmem c)) (fun a _ b _ h => hinj h)
      have hroots_le : (X ^ d' - C (1 : K) : K[X]).roots.toFinset.card ≤ d' :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C]))
      simpa using hcard_r.trans hroots_le
    have hge : d' ≤ Fintype.card μ := by
      let z₀ : Kˣ := gK ^ N
      have hz₀ : z₀ ∈ μ := hN_pow_mem gK
      have hord_z₀ : orderOf z₀ = d' := by
        dsimp [z₀]
        rw [orderOf_pow, hord_gK, ← hNd', Nat.gcd_eq_right (dvd_mul_right N d')]
        have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hNd'
          have : 1 < q ^ (2 * k) := Nat.one_lt_pow (by omega) hq.one_lt
          omega
        rw [Nat.mul_div_cancel_left _ hN_pos]
      have hinj_z : Function.Injective (fun i : Fin d' => (⟨z₀ ^ (i : ℕ), pow_mem hz₀ _⟩ : μ)) := by
        intro i j hij
        have hij' : z₀ ^ (i : ℕ) = z₀ ^ (j : ℕ) := congrArg Subtype.val hij
        exact Fin.ext ((pow_injOn_Iio_orderOf (x := z₀)) (by simp [hord_z₀])
          (by simp [hord_z₀]) hij')
      simpa using Fintype.card_le_of_injective _ hinj_z
    exact le_antisymm hle hge
  let fval : K → K := fun x => ∏ a ∈ A, (x - algebraMap (ZMod q) K a) ^ e'' a
  let Sset : K → Finset K := fun c =>
    Finset.univ.filter fun x : K => fval x ≠ 0 ∧ (fval x) ^ N = c
  have hsum_gal : galoisCharSum q (2 * k) χ' A e'' =
      ∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ) := by
    unfold galoisCharSum
    have hnz : ∀ x : K, fval x = 0 → χ' (Algebra.norm (ZMod q) (fval x)) = 0 := by
      intro x hx
      rw [hx, Algebra.norm_zero]
      exact MulChar.map_nonunit _ not_isUnit_zero
    have hdecomp : (∑ x : K, χ' (Algebra.norm (ZMod q) (fval x))) =
        ∑ c : μ, ∑ x ∈ Sset (c.1 : K), χ' (Algebra.norm (ZMod q) (fval x)) := by
      rw [← Finset.sum_filter_ne_zero]
      have hpart : (Finset.univ.filter fun x : K => χ' (Algebra.norm (ZMod q) (fval x)) ≠ 0) ⊆
          Finset.univ.biUnion (fun c : μ => Sset (c.1 : K)) := by
        intro x hx
        have hfx : fval x ≠ 0 := fun h0 => (Finset.mem_filter.mp hx).2 (hnz x h0)
        let fxu : Kˣ := Units.mk0 (fval x) hfx
        exact Finset.mem_biUnion.mpr ⟨⟨fxu ^ N, hN_pow_mem fxu⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx, rfl⟩⟩
      rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (Units.ext (by
          rw [← (Finset.mem_filter.mp h1).2.2, ← (Finset.mem_filter.mp h2).2.2]))))]
      refine Finset.sum_subset_zero_on_sdiff hpart (fun x hx => ?_) (fun _ _ => rfl)
      rw [Finset.mem_sdiff, Finset.mem_filter] at hx
      by_contra hne
      exact hx.2 ⟨Finset.mem_univ x, hne⟩
    rw [hdecomp]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∀ x ∈ Sset (c.1 : K), χ' (Algebra.norm (ZMod q) (fval x)) = (ψ c : ℂ) := by
      intro x hx
      have hfx : fval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
      let y : Kˣ := Units.mk0 (fval x) hfx
      have hyN : y ^ N = (c : Kˣ) := Units.ext (Finset.mem_filter.mp hx).2.2
      have hψeq := hψ_well c y hyN
      have hLHS : χ' (Algebra.norm (ZMod q) (fval x)) = ((χ'.toUnitHom (normHom y) : ℂˣ) : ℂ) := by
        simp [normHom, y]
      rw [hLHS, hψeq]
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_card_lb : (Q : ℝ) - (A.card : ℝ) ≤ ∑ c : μ, ((Sset (c.1 : K)).card : ℝ) := by
    have hzero_sub : (Finset.univ.filter fun x : K => fval x = 0) ⊆
        A.image (algebraMap (ZMod q) K) := by
      intro x hx
      have h0 : fval x = 0 := (Finset.mem_filter.mp hx).2
      dsimp [fval] at h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨a, ha, hpow0⟩ := h0
      exact Finset.mem_image.mpr ⟨a, ha, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm⟩
    have hzero_le : (Finset.univ.filter fun x : K => fval x = 0).card ≤ A.card :=
      (Finset.card_le_card hzero_sub).trans Finset.card_image_le
    have hnz_eq : (Finset.univ.filter fun x : K => fval x ≠ 0) =
        Finset.univ.biUnion (fun c : μ => Sset (c.1 : K)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Sset]
      constructor
      · intro hfx
        exact ⟨⟨(Units.mk0 (fval x) hfx) ^ N, hN_pow_mem _⟩, hfx, by simp⟩
      · rintro ⟨_, hfx, _⟩
        exact hfx
    have hnz_card : (Finset.univ.filter fun x : K => fval x ≠ 0).card =
        ∑ c : μ, (Sset (c.1 : K)).card := by
      rw [hnz_eq, Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (Units.ext ((Finset.mem_filter.mp h1).2.2.symm.trans
          (Finset.mem_filter.mp h2).2.2)))
    have hadd : (Finset.univ.filter fun x : K => fval x ≠ 0).card +
        (Finset.univ.filter fun x : K => fval x = 0).card = Q := by
      rw [← hcardK]
      simpa [← Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun x : K => fval x ≠ 0)
    have hQ_le : Q ≤ ∑ c : μ, (Sset (c.1 : K)).card + A.card := by omega
    have hQ_leR : (Q : ℝ) ≤ ∑ c : μ, ((Sset (c.1 : K)).card : ℝ) + (A.card : ℝ) := by
      exact_mod_cast hQ_le
    linarith
  let u : μ → ℝ := fun c => (Q : ℝ) / (d' : ℝ) - ((Sset (c.1 : K)).card : ℝ)
  have hd'_posR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
  have hsum_u : ∑ c : μ, u c ≤ (A.card : ℝ) := by
    have h1 : ∑ _c : μ, (Q : ℝ) / (d' : ℝ) = (Q : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, hcard_μ, nsmul_eq_mul, mul_div_cancel₀ _ hd'_posR.ne']
    have h2 : ∑ c : μ, u c = (Q : ℝ) - ∑ c : μ, ((Sset (c.1 : K)).card : ℝ) := by
      dsimp [u]; rw [Finset.sum_sub_distrib, h1]
    linarith
  have hu_lb : ∀ c : μ, -(C₀ * (R : ℝ)) ≤ u c := by
    intro c
    have hc0 : (c : Kˣ) ^ d' = 1 := c.2
    have hc_pow : (c.1 : K) ^ d' = 1 := by rw [← Units.val_pow_eq_pow_val, hc0, Units.val_one]
    have hbd := hcoset (c.1 : K) hc_pow
    have hbd' : ((Sset (c.1 : K)).card : ℝ) ≤ (Q : ℝ) / (d' : ℝ) + C₀ * (R : ℝ) := by
      dsimp only [Sset, fval, N, Q, R, d']
      push_cast at hbd ⊢
      exact hbd
    dsimp [u]
    linarith
  have hu_abs : ∀ c₀ : μ, |u c₀| ≤ (d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ) := by
    intro c₀
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
    have hCR0 : 0 ≤ C₀ * (R : ℝ) := mul_nonneg hC₀ hR0
    have hd1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (by omega : 1 ≤ d')
    have hu_ub : u c₀ ≤ (A.card : ℝ) + ((d' : ℝ) - 1) * (C₀ * (R : ℝ)) := by
      have hsplit : ∑ c : μ, u c = u c₀ + ∑ c ∈ Finset.univ.erase c₀, u c := by
        rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ c₀)]
      have hcard_er : ((Finset.univ.erase c₀ : Finset μ).card : ℝ) = (d' : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, hcard_μ,
          Nat.cast_sub (by omega : 1 ≤ d'), Nat.cast_one]
      have herase_lb : -(((d' : ℝ) - 1) * (C₀ * (R : ℝ))) ≤
          ∑ c ∈ Finset.univ.erase c₀, u c := by
        have hle := Finset.sum_le_sum (s := Finset.univ.erase c₀) fun c _ => hu_lb c
        rw [Finset.sum_const, nsmul_eq_mul, hcard_er, mul_neg] at hle
        exact hle
      linarith
    rw [abs_le]
    have hCR_le : C₀ * (R : ℝ) ≤ (d' : ℝ) * C₀ * (R : ℝ) := by nlinarith
    have hCR1_le : ((d' : ℝ) - 1) * (C₀ * (R : ℝ)) ≤ (d' : ℝ) * C₀ * (R : ℝ) := by nlinarith
    constructor <;> linarith [hu_lb c₀]
  have hnorm_ψ : ∀ c : μ, ‖(ψ c : ℂ)‖ = 1 := by
    intro c
    have hc : c ^ d' = 1 := Subtype.ext c.2
    have h1 : (ψ c) ^ d' = 1 := by rw [← map_pow, hc, map_one]
    have hc_pow : (ψ c : ℂ) ^ d' = 1 := by
      calc
        (ψ c : ℂ) ^ d' = (((ψ c ^ d' : ℂˣ) : ℂ)) := (Units.val_pow_eq_pow_val _ _).symm
        _ = ((1 : ℂˣ) : ℂ) := by rw [h1]
        _ = 1 := Units.val_one
    have hnp : ‖(ψ c : ℂ)‖ ^ d' = 1 := by rw [← norm_pow, hc_pow, norm_one]
    have hnn : 0 ≤ ‖(ψ c : ℂ)‖ := norm_nonneg _
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have : ‖(ψ c : ℂ)‖ ^ d' < 1 := pow_lt_one₀ hnn hlt (by omega); linarith
    · have : 1 < ‖(ψ c : ℂ)‖ ^ d' := one_lt_pow₀ hgt (by omega); linarith
  have hdiff : galoisCharSum q (2 * k) χ' A e'' =
      ∑ c : μ, (ψ c : ℂ) * (((-u c : ℝ) : ℂ)) := by
    rw [hsum_gal]
    have hsub0 : (∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ)) -
        (((Q : ℝ) / (d' : ℝ) : ℝ) : ℂ) * ∑ c : μ, (ψ c : ℂ) =
        ∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ) := by
      rw [hsum_ψ, mul_zero, sub_zero]
    rw [← hsub0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp [u]; push_cast; ring
  rw [hdiff]
  have hnorm_le : ‖∑ c : μ, (ψ c : ℂ) * (((-u c : ℝ) : ℂ))‖ ≤
      ∑ _c : μ, ((d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, hnorm_ψ c, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hu_abs c
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.one_le_pow k q hq.pos
  calc
    ‖∑ c : μ, (ψ c : ℂ) * (((-u c : ℝ) : ℂ))‖
      ≤ ∑ _c : μ, ((d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ)) := hnorm_le
    _ = (d' : ℝ) * ((d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_μ, nsmul_eq_mul]
    _ = (d' : ℝ) ^ 2 * C₀ * (R : ℝ) + (d' : ℝ) * (A.card : ℝ) * 1 := by ring
    _ ≤ (d' : ℝ) ^ 2 * C₀ * (R : ℝ) + (d' : ℝ) * (A.card : ℝ) * (R : ℝ) := by gcongr
    _ = ((orderOf χ' : ℝ) ^ 2 * C₀ + (orderOf χ' : ℝ) * (A.card : ℝ)) * (q : ℝ) ^ k := by
        dsimp [d', R]; push_cast; ring

end CosetPartition

section HasseDerivBinomial

lemma choose_mul_pow_eq_zero {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]
    {Q j b : ℕ} (hQ : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m) (hb0 : 0 < b) (hbQ : b < Q) :
    (((j * Q).choose b : ℕ) : K) = 0 := by
  obtain ⟨m, _, rfl⟩ := hQ
  have hpow : (X + 1 : K[X]) ^ (j * q ^ m) = (X ^ (q ^ m) + 1 : K[X]) ^ j := by
    rw [mul_comm j (q ^ m), pow_mul, add_pow_char_pow, one_pow]
  have hLHS : ((X + 1 : K[X]) ^ (j * q ^ m)).coeff b = (((j * q ^ m).choose b : ℕ) : K) := by
    rw [add_pow]
    simp only [one_pow, mul_one, ← C_eq_natCast]
    rw [coeff_finset_sum', Finset.sum_eq_single b]
    · simp
    · intro r _ hrb
      rw [mul_comm, coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h => absurd h hrb.symm
    · intro hb_mem
      have hgt : j * q ^ m < b := by rw [Finset.mem_range] at hb_mem; omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  have hRHS : ((X ^ (q ^ m) + 1 : K[X]) ^ j).coeff b = 0 := by
    rw [add_pow]
    simp only [one_pow, mul_one, ← pow_mul, ← C_eq_natCast]
    rw [coeff_finset_sum']
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [mul_comm ((X : K[X]) ^ (q ^ m * r)), coeff_C_mul, coeff_X_pow]
    have hne : b ≠ q ^ m * r := by
      intro heq
      rcases eq_or_ne r 0 with rfl | hr
      · simp at heq; omega
      · have hle : q ^ m ≤ q ^ m * r := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr); omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero]
  rw [← hLHS, hpow, hRHS]

lemma hasseDeriv_X_pow_mul_Q {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]
    {Q j b : ℕ} (hQ : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m) (hbQ : b < Q) :
    hasseDeriv b ((X : K[X]) ^ (j * Q)) = if b = 0 then X ^ (j * Q) else 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hb0]
    have hmon : (X : K[X]) ^ (j * Q) = monomial (j * Q) 1 := by simp [monomial_one_right_eq_X_pow]
    rw [hmon, hasseDeriv_monomial]
    simp [choose_mul_pow_eq_zero q hQ (Nat.pos_of_ne_zero hb0) hbQ]

def taylorPoly {K : Type*} [Field K] (p : K[X]) : (K[X])[X] :=
  ∑ m ∈ Finset.range (p.natDegree + 1), C (hasseDeriv m p) * X ^ m

lemma coeff_taylorPoly {K : Type*} [Field K] (p : K[X]) (m : ℕ) :
    (taylorPoly p).coeff m = hasseDeriv m p := by
  unfold taylorPoly
  rw [coeff_finset_sum']
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm.symm]
    · intro hm_mem; exact absurd (Finset.mem_range.mpr hm) hm_mem
  · have hgt : p.natDegree < m := by omega
    rw [hasseDeriv_eq_zero_of_lt_natDegree p m hgt]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < p.natDegree + 1 := Finset.mem_range.mp hk
    have hkm : m ≠ k := by omega
    simp [hkm]

lemma taylorPoly_mul {K : Type*} [Field K] (p q : K[X]) :
    taylorPoly (p * q) = taylorPoly p * taylorPoly q := by
  ext m
  rw [coeff_taylorPoly, hasseDeriv_mul (k := m) p q, Polynomial.coeff_mul]
  simp only [coeff_taylorPoly]

lemma taylorPoly_one {K : Type*} [Field K] : taylorPoly (1 : K[X]) = 1 := by
  ext m
  rw [coeff_taylorPoly]
  cases m with
  | zero => simp
  | succ m =>
    rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp), coeff_one]
    simp

lemma taylorPoly_pow {K : Type*} [Field K] (f : K[X]) (n : ℕ) :
    taylorPoly (f ^ n) = (taylorPoly f) ^ n := by
  induction n with
  | zero => simp [taylorPoly_one]
  | succ n ih => rw [pow_succ, pow_succ, taylorPoly_mul, ih]

def taylorRemainder {K : Type*} [Field K] (f : K[X]) : (K[X])[X] :=
  ∑ m ∈ Finset.range f.natDegree, C (hasseDeriv (m + 1) f) * X ^ m

lemma taylorPoly_eq_C_add_X_mul {K : Type*} [Field K] (f : K[X]) :
    taylorPoly f = C f + X * taylorRemainder f := by
  unfold taylorPoly taylorRemainder
  rw [Finset.sum_range_succ', hasseDeriv_zero, pow_zero, mul_one, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ']
  ring

lemma coeff_taylorRemainder_natDegree_le {K : Type*} [Field K] (f : K[X]) (m : ℕ) :
    ((taylorRemainder f).coeff m).natDegree ≤ f.natDegree := by
  unfold taylorRemainder
  rw [coeff_finset_sum']
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ => ?_⟩
  dsimp only [Function.comp_def]
  rw [coeff_C_mul_X_pow]
  by_cases hkm : m = k
  · subst hkm; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    exact (natDegree_hasseDeriv_le f (m + 1)).trans (Nat.sub_le _ _)
  · rw [ite_eq_right_iff.mpr fun h => absurd h hkm, natDegree_zero]
    exact Nat.zero_le _

lemma coeff_pow_natDegree_le {K : Type*} [Field K] {U : (K[X])[X]} {E : ℕ}
    (hU : ∀ m : ℕ, (U.coeff m).natDegree ≤ E) (t s : ℕ) :
    ((U ^ t).coeff s).natDegree ≤ t * E := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero, ← C_1, coeff_C]
    split_ifs <;> simp
  | succ t ih =>
    rw [pow_succ, coeff_mul]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun ij _ => ?_⟩
    calc
      ((U ^ t).coeff ij.1 * U.coeff ij.2).natDegree
        ≤ ((U ^ t).coeff ij.1).natDegree + (U.coeff ij.2).natDegree := natDegree_mul_le
      _ ≤ t * E + E := Nat.add_le_add (ih ij.1) (hU ij.2)
      _ = (t + 1) * E := by ring

def hPow {K : Type*} [Field K] (i b N : ℕ) (f : K[X]) : K[X] :=
  if i = 0 then (if b = 0 then 1 else 0)
  else ∑ t ∈ Finset.range (b + 1),
    C (((i * N).choose t : ℕ) : K) * f ^ (b - t) * ((taylorRemainder f) ^ t).coeff (b - t)

lemma natDegree_hPow_le {K : Type*} [Field K] (i b N : ℕ) (f : K[X]) :
    (hPow i b N f).natDegree ≤ b * f.natDegree := by
  unfold hPow
  split_ifs with hi hb
  · simp
  · simp
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun t ht => ?_⟩
    have ht_le : t ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hU := coeff_taylorRemainder_natDegree_le f
    calc
      (C (((i * N).choose t : ℕ) : K) * f ^ (b - t) * ((taylorRemainder f) ^ t).coeff (b - t)).natDegree
        ≤ (C (((i * N).choose t : ℕ) : K) * f ^ (b - t)).natDegree +
            (((taylorRemainder f) ^ t).coeff (b - t)).natDegree := natDegree_mul_le
      _ ≤ ((C (((i * N).choose t : ℕ) : K)).natDegree + (f ^ (b - t)).natDegree) +
            t * f.natDegree :=
          Nat.add_le_add natDegree_mul_le (coeff_pow_natDegree_le hU t (b - t))
      _ ≤ (0 + (b - t) * f.natDegree) + t * f.natDegree := by
          gcongr
          · simp
          · exact natDegree_pow_le
      _ = b * f.natDegree := by rw [zero_add, ← add_mul, Nat.sub_add_cancel ht_le]

lemma pow_mul_hasseDeriv_pow {K : Type*} [Field K] (i b N : ℕ) (f : K[X]) (hb : b ≤ N) :
    f ^ b * hasseDeriv b (f ^ (i * N)) = hPow i b N f * f ^ (i * N) := by
  by_cases hi : i = 0
  · subst hi
    simp only [zero_mul, pow_zero, hPow, ite_true]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [hb0, ite_false, zero_mul]
      rw [hasseDeriv_eq_zero_of_lt_natDegree 1 b (by simp; omega), mul_zero]
  · have hb_le : b ≤ i * N := hb.trans (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hi))
    have hrew : hasseDeriv b (f ^ (i * N)) =
        ((X * taylorRemainder f + C f) ^ (i * N)).coeff b := by
      rw [add_comm, ← taylorPoly_eq_C_add_X_mul, ← taylorPoly_pow, coeff_taylorPoly]
    rw [hrew, add_pow, coeff_finset_sum']
    have hterm : ∀ t ∈ Finset.range (i * N + 1),
        ((X * taylorRemainder f) ^ t * (C f) ^ (i * N - t) *
          (((i * N).choose t : ℕ) : (K[X])[X])).coeff b =
        if t ≤ b then C (((i * N).choose t : ℕ) : K) * f ^ (i * N - t) *
          ((taylorRemainder f) ^ t).coeff (b - t) else 0 := by
      intro t _
      have hprod : (X * taylorRemainder f) ^ t * (C f) ^ (i * N - t) *
            (((i * N).choose t : ℕ) : (K[X])[X]) =
          C (C (((i * N).choose t : ℕ) : K) * f ^ (i * N - t)) *
            (X ^ t * (taylorRemainder f) ^ t) := by
        rw [← C_pow, ← C_eq_natCast, ← C_eq_natCast, map_natCast, C_mul, mul_pow]; ring
      rw [hprod, coeff_C_mul]
      split_ifs with htb
      · have hb_sub : ((X ^ t * (taylorRemainder f) ^ t : (K[X])[X])).coeff b =
            ((taylorRemainder f) ^ t).coeff (b - t) := by
          rw [mul_comm, coeff_mul_X_pow']; simp [htb]
        rw [hb_sub]
      · have hz : ((X ^ t * (taylorRemainder f) ^ t : (K[X])[X])).coeff b = 0 := by
          rw [mul_comm, coeff_mul_X_pow']; simp [htb]
        rw [hz, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hflt : (Finset.range (i * N + 1)).filter (fun t => t ≤ b) = Finset.range (b + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt, Finset.mul_sum]
    have hpow_unfold : hPow i b N f * f ^ (i * N) =
        ∑ t ∈ Finset.range (b + 1),
          C (((i * N).choose t : ℕ) : K) * f ^ (b - t) *
            ((taylorRemainder f) ^ t).coeff (b - t) * f ^ (i * N) := by
      simp [hPow, hi, Finset.sum_mul]
    rw [hpow_unfold]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_le : t ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hexp : b + (i * N - t) = (b - t) + i * N := by omega
    calc
      f ^ b * (C (((i * N).choose t : ℕ) : K) * f ^ (i * N - t) *
          ((taylorRemainder f) ^ t).coeff (b - t))
        = C (((i * N).choose t : ℕ) : K) * (f ^ b * f ^ (i * N - t)) *
            ((taylorRemainder f) ^ t).coeff (b - t) := by ring
      _ = C (((i * N).choose t : ℕ) : K) * f ^ (b + (i * N - t)) *
            ((taylorRemainder f) ^ t).coeff (b - t) := by rw [← pow_add]
      _ = C (((i * N).choose t : ℕ) : K) * f ^ ((b - t) + i * N) *
            ((taylorRemainder f) ^ t).coeff (b - t) := by rw [hexp]
      _ = C (((i * N).choose t : ℕ) : K) * f ^ (b - t) *
            ((taylorRemainder f) ^ t).coeff (b - t) * f ^ (i * N) := by
          rw [pow_add]; ring

end HasseDerivBinomial

section StepanovAuxiliary

def polyOfVec {K : Type*} [CommRing K] (D : ℕ) (v : Fin D → K) : K[X] :=
  ∑ t : Fin D, C (v t) * X ^ (t : ℕ)

lemma polyOfVec_natDegree_lt {K : Type*} [CommRing K] {D : ℕ} (hD : 0 < D)
    (v : Fin D → K) : (polyOfVec D v).natDegree < D := by
  unfold polyOfVec
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  exact ⟨hD, fun t _ => (natDegree_C_mul_X_pow_le (v t) (t : ℕ)).trans_lt t.2⟩

lemma coeff_polyOfVec {K : Type*} [CommRing K] (D : ℕ) (v : Fin D → K) (t : Fin D) :
    (polyOfVec D v).coeff (t : ℕ) = v t := by
  unfold polyOfVec
  rw [coeff_finset_sum', Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    have hne : (t : ℕ) ≠ (s : ℕ) := fun h => hst (Fin.ext h.symm)
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

lemma polyOfVec_add {K : Type*} [CommRing K] (D : ℕ) (v w : Fin D → K) :
    polyOfVec D (v + w) = polyOfVec D v + polyOfVec D w := by
  simp [polyOfVec, map_add, add_mul, Finset.sum_add_distrib]

lemma polyOfVec_smul {K : Type*} [CommRing K] (D : ℕ) (a : K) (v : Fin D → K) :
    polyOfVec D (a • v) = C a * polyOfVec D v := by
  simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

def stepanovPhi {K : Type*} [CommRing K] (d' J Q N : ℕ) (f : K[X])
    (g : Fin d' → Fin J → K[X]) : K[X] :=
  ∑ i : Fin d', ∑ j : Fin J, g i j * f ^ ((i : ℕ) * N) * X ^ ((j : ℕ) * Q)

def stepanovP {K : Type*} [Field K] (d' J N : ℕ) (f : K[X]) (c : K) (k : ℕ)
    (g : Fin d' → Fin J → K[X]) : K[X] :=
  ∑ i : Fin d', ∑ j : Fin J,
    C (c ^ (i : ℕ)) *
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ)

lemma natDegree_stepanovP_lt {K : Type*} [Field K] {d' J N D_g k : ℕ}
    (hD_g : 0 < D_g) (hJ : 0 < J) (f : K[X]) (c : K)
    (g : Fin d' → Fin J → K[X]) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    (stepanovP d' J N f c k g).natDegree < D_g + k * f.natDegree + J := by
  unfold stepanovP
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨by omega, fun i _ => ?_⟩
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨by omega, fun j _ => ?_⟩
  have hinner : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f).natDegree ≤
      (D_g - 1) + k * f.natDegree := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun ab hab => ?_⟩
    have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have h1 : (hasseDeriv ab.1 (g i j)).natDegree ≤ (g i j).natDegree :=
      (natDegree_hasseDeriv_le (g i j) ab.1).trans (Nat.sub_le _ _)
    have h1' : (hasseDeriv ab.1 (g i j)).natDegree ≤ D_g - 1 := by
      have := hg_deg i j; omega
    have h2 : (f ^ ab.1).natDegree ≤ ab.1 * f.natDegree := natDegree_pow_le
    have h3 : (hPow i.1 ab.2 N f).natDegree ≤ ab.2 * f.natDegree :=
      natDegree_hPow_le i.1 ab.2 N f
    calc
      (hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f).natDegree
        ≤ (hasseDeriv ab.1 (g i j) * f ^ ab.1).natDegree +
            (hPow i.1 ab.2 N f).natDegree := natDegree_mul_le
      _ ≤ (hasseDeriv ab.1 (g i j)).natDegree + (f ^ ab.1).natDegree +
            (hPow i.1 ab.2 N f).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ (D_g - 1) + ab.1 * f.natDegree + ab.2 * f.natDegree := by gcongr
      _ = (D_g - 1) + (ab.1 + ab.2) * f.natDegree := by ring
      _ = (D_g - 1) + k * f.natDegree := by rw [hab_eq]
  have hC : (C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f)).natDegree ≤
      (D_g - 1) + k * f.natDegree :=
    (natDegree_mul_le.trans (by simp [natDegree_C])).trans hinner
  have hj : ((X : K[X]) ^ (j : ℕ)).natDegree ≤ J - 1 := by
    refine (natDegree_X_pow_le (j : ℕ)).trans ?_
    have := j.2; omega
  calc
    (C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ)).natDegree
      ≤ (C (c ^ (i : ℕ)) * _).natDegree + ((X : K[X]) ^ (j : ℕ)).natDegree := natDegree_mul_le
    _ ≤ ((D_g - 1) + k * f.natDegree) + (J - 1) := Nat.add_le_add hC hj
    _ < D_g + k * f.natDegree + J := by omega

lemma stepanovP_eval_eq {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]
    {d' J Q N k : ℕ} (hQ : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m) (hkQ : k < Q) (hkN : k ≤ N)
    (f : K[X]) (c : K) (g : Fin d' → Fin J → K[X])
    {x : K} (hxQ : x ^ Q = x) (hfc : (f.eval x) ^ N = c) :
    (f.eval x) ^ k * (hasseDeriv k (stepanovPhi d' J Q N f g)).eval x =
      (stepanovP d' J N f c k g).eval x := by
  unfold stepanovPhi stepanovP
  rw [map_sum (hasseDeriv k), eval_finset_sum', Finset.mul_sum]
  conv_rhs => rw [eval_finset_sum']
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d')) = Finset.univ) fun i _ => ?_
  rw [map_sum (hasseDeriv k), eval_finset_sum', Finset.mul_sum]
  conv_rhs => rw [eval_finset_sum']
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin J)) = Finset.univ) fun j _ => ?_
  rw [hasseDeriv_mul]
  have hQ_terms : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv ab.1 (g i j * f ^ ((i : ℕ) * N)) * hasseDeriv ab.2 (X ^ ((j : ℕ) * Q)) =
      hasseDeriv k (g i j * f ^ ((i : ℕ) * N)) * X ^ ((j : ℕ) * Q) := by
    rw [Finset.sum_eq_single (k, 0)]
    · have h0 : hasseDeriv 0 ((X : K[X]) ^ ((j : ℕ) * Q)) = X ^ ((j : ℕ) * Q) := by simp
      rw [h0]
    · intro ab hab hne
      have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : ab.2 ≠ 0 := by intro h0; apply hne; ext <;> dsimp <;> omega
      rw [hasseDeriv_X_pow_mul_Q q hQ (by omega : ab.2 < Q)]
      simp [hb0]
    · intro hmem; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) hmem
  rw [hQ_terms, eval_mul, eval_pow, eval_X, mul_comm (j : ℕ) Q, pow_mul x Q (j : ℕ), hxQ]
  rw [hasseDeriv_mul]
  have hsum_eval : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      (f.eval x) ^ k * ((hasseDeriv ab.1 (g i j)).eval x *
        (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) =
      c ^ (i : ℕ) * ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        (hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 * (hPow i.1 ab.2 N f).eval x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hid := congrArg (eval x) (pow_mul_hasseDeriv_pow i.1 ab.2 N f (by omega))
    simp only [eval_mul, eval_pow] at hid
    have hfc_i : (f.eval x) ^ ((i : ℕ) * N) = c ^ (i : ℕ) := by rw [mul_comm, pow_mul, hfc]
    calc
      (f.eval x) ^ k * ((hasseDeriv ab.1 (g i j)).eval x *
          (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x)
        = (hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 *
            ((f.eval x) ^ ab.2 * (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) := by
            rw [← hab_eq, pow_add]; ring
      _ = (hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 *
            ((hPow i.1 ab.2 N f).eval x * (f.eval x) ^ ((i : ℕ) * N)) := by rw [hid]
      _ = c ^ (i : ℕ) * ((hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 *
            (hPow i.1 ab.2 N f).eval x) := by rw [hfc_i]; ring
  rw [eval_finset_sum', ← mul_assoc, Finset.mul_sum]
  have hL : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      (f.eval x) ^ k * (hasseDeriv ab.1 (g i j) * hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        (f.eval x) ^ k * ((hasseDeriv ab.1 (g i j)).eval x *
          (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) :=
    Finset.sum_congr rfl fun ab _ => by rw [eval_mul]
  rw [hL, hsum_eval]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_finset_sum']

lemma exists_nonzero_stepanov_coeff {K : Type*} [Field K]
    {d' J D_g M N : ℕ} (_hd' : 2 ≤ d') (_hM : 1 ≤ M) (hD_g : 0 < D_g) (hJ : 0 < J)
    (f : K[X]) (c : K) (hlt : M * (D_g + M * f.natDegree + J) < d' * J * D_g) :
    ∃ (g : Fin d' → Fin J → K[X]),
      (∃ i j, g i j ≠ 0) ∧
      (∀ i j, (g i j).natDegree < D_g) ∧
      (∀ k < M, stepanovP d' J N f c k g = 0) := by
  let V := (Fin d' × Fin J × Fin D_g) → K
  let W := (Fin M × Fin (D_g + M * f.natDegree + J)) → K
  let toPoly : V → Fin d' → Fin J → K[X] := fun v i j => polyOfVec D_g (fun t => v (i, j, t))
  have hP_add : ∀ k v₁ v₂,
      stepanovP d' J N f c k (toPoly (v₁ + v₂)) =
        stepanovP d' J N f c k (toPoly v₁) + stepanovP d' J N f c k (toPoly v₂) := by
    intro k v₁ v₂
    unfold stepanovP
    have hvec : ∀ i j, toPoly (v₁ + v₂) i j = toPoly v₁ i j + toPoly v₂ i j := by
      intro i j; exact polyOfVec_add D_g _ _
    simp only [hvec, map_add]
    have hterm : ∀ i : Fin d', ∀ j : Fin J,
        C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          (hasseDeriv ab.1 (toPoly v₁ i j) + hasseDeriv ab.1 (toPoly v₂ i j)) * f ^ ab.1 *
            hPow i.1 ab.2 N f) * X ^ (j : ℕ) =
        C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (toPoly v₁ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ) +
        C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (toPoly v₂ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ) := by
      intro i j
      have hs : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          (hasseDeriv ab.1 (toPoly v₁ i j) + hasseDeriv ab.1 (toPoly v₂ i j)) * f ^ ab.1 *
            hPow i.1 ab.2 N f =
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            hasseDeriv ab.1 (toPoly v₁ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) +
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            hasseDeriv ab.1 (toPoly v₂ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ab _ => by ring
      rw [hs]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hP_smul : ∀ k (a : K) v,
      stepanovP d' J N f c k (toPoly (a • v)) = C a * stepanovP d' J N f c k (toPoly v) := by
    intro k a v
    unfold stepanovP
    have hvec : ∀ i j, toPoly (a • v) i j = C a * toPoly v i j := by
      intro i j; exact polyOfVec_smul D_g a _
    have hhd : ∀ i j ab, hasseDeriv ab (C a * toPoly v i j) = C a * hasseDeriv ab (toPoly v i j) := by
      intro i j ab
      rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]
    simp_rw [hvec, hhd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        C a * hasseDeriv ab.1 (toPoly v i j) * f ^ ab.1 * hPow i.1 ab.2 N f =
        C a * ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (toPoly v i j) * f ^ ab.1 * hPow i.1 ab.2 N f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => by ring
    rw [hs]; ring
  let Lmap : V →ₗ[K] W :=
    { toFun := fun v p => (stepanovP d' J N f c p.1.1 (toPoly v)).coeff p.2.1
      map_add' := fun v₁ v₂ => by ext ⟨k, t⟩; rw [hP_add, coeff_add]; rfl
      map_smul' := fun a v => by ext ⟨k, t⟩; rw [hP_smul, coeff_C_mul]; rfl }
  have hV_dim : Module.finrank K V = d' * J * D_g := by
    simp [V, Fintype.card_prod, mul_assoc]
  have hW_dim : Module.finrank K W = M * (D_g + M * f.natDegree + J) := by
    simp [W, Fintype.card_prod]
  have hdim_lt : Module.finrank K W < Module.finrank K V := by rw [hV_dim, hW_dim]; exact hlt
  have hker : LinearMap.ker Lmap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim_lt
  obtain ⟨v, hv_ker, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨toPoly v, ?_, ?_, ?_⟩
  · have : ∃ p : Fin d' × Fin J × Fin D_g, v p ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne0 (funext h0)
    obtain ⟨⟨i, j, t⟩, ht⟩ := this
    refine ⟨i, j, fun h0 => ht ?_⟩
    have hc := congrArg (fun p : K[X] => p.coeff (t : ℕ)) h0
    simpa [toPoly, coeff_polyOfVec] using hc
  · intro i j; exact polyOfVec_natDegree_lt hD_g _
  · intro k hkM
    have hcoeff0 : ∀ t < D_g + M * f.natDegree + J,
        (stepanovP d' J N f c k (toPoly v)).coeff t = 0 := by
      intro t ht
      have hval := congrArg (fun f : W => f (⟨k, hkM⟩, ⟨t, ht⟩))
        (LinearMap.mem_ker.mp hv_ker)
      exact hval
    have hdeg : (stepanovP d' J N f c k (toPoly v)).natDegree < D_g + M * f.natDegree + J := by
      have hk_le : k * f.natDegree ≤ M * f.natDegree := Nat.mul_le_mul_right _ hkM.le
      exact (natDegree_stepanovP_lt hD_g hJ f c (toPoly v)
        (fun i j => polyOfVec_natDegree_lt hD_g _)).trans_le (by omega)
    ext t
    by_cases ht : t < D_g + M * f.natDegree + J
    · exact hcoeff0 t ht
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (by omega))

end StepanovAuxiliary

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
