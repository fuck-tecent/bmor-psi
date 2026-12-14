import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilStepanovAux

-- Adapted from Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilStepanovAux at af2b374ea3939cb0481e82509b46377a45d2a37a.
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset BigOperators
open scoped Classical
local instance instGF (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) := Fintype.ofFinite _

def gal (q k : ℕ) [NeZero q] [Fact q.Prime] (χ' : DirichletCharacter ℂ q)
    (A : Finset (GaloisField q k)) (e' : GaloisField q k → ℕ) : ℂ :=
  ∑ x : GaloisField q k, χ' (Algebra.norm (ZMod q) (∏ a ∈ A, (x-a) ^ e' a))

lemma gal_le_of_coset_upper {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (hd'2 : 2 ≤ orderOf χ')
    (hd'_dvd : orderOf χ' ∣ q - 1) (A : Finset (GaloisField q (2 * k))) (e'' : GaloisField q (2 * k) → ℕ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcoset : ∀ c : GaloisField q (2 * k), c ^ (orderOf χ') = 1 →
      ((Finset.univ.filter fun x : GaloisField q (2 * k) =>
        (∏ a ∈ A, (x - a) ^ e'' a) ≠ 0 ∧
        (∏ a ∈ A, (x - a) ^ e'' a) ^
          ((q ^ (2 * k) - 1) / orderOf χ') = c).card : ℝ) ≤
        ((q ^ (2 * k) : ℝ) / (orderOf χ' : ℝ)) + C₀ * (q : ℝ) ^ k) :
    ‖gal q (2 * k) χ' A e''‖ ≤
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
  let fval : K → K := fun x => ∏ a ∈ A, (x - a) ^ e'' a
  let Sset : K → Finset K := fun c =>
    Finset.univ.filter fun x : K => fval x ≠ 0 ∧ (fval x) ^ N = c
  have hsum_gal : gal q (2 * k) χ' A e'' =
      ∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ) := by
    unfold gal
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
        A.image id := by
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
  have hdiff : gal q (2 * k) χ' A e'' =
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

end
end FiWeil
