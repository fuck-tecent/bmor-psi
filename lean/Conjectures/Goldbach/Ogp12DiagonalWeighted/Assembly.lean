import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIAxis

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter
noncomputable section

def CoefficientSaving (a b : ℕ) (θ : ℝ) : Prop :=
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ q ∈ moduli X θ,
    |logCoeff a b (smallCut X θ) (largeCut X) q| +
      |mainCoeff a b (smallCut X θ) (largeCut X) q - normalizer a b q| ≤
        1 / Real.log X ^ j

private lemma roots_mul_coprime {a b m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : m.Coprime k) :
    roots a b (m * k) = roots a b m * roots a b k := by
  unfold roots
  rw [← card_product]
  refine card_bij (fun v _ => (v % m, v % k)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨_, hmod⟩ := mem_filter.mp hv
    have hdvd : m * k ∣ form a b 1 v := Nat.dvd_of_mod_eq_zero hmod
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk), ?_⟩⟩
    · have h1 : Nat.ModEq m (form a b 1 (v % m)) (form a b 1 v) := by
        unfold form
        exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left b ((Nat.mod_modEq v m).pow 2))
      exact Eq.trans h1 (Nat.mod_eq_zero_of_dvd (dvd_of_mul_right_dvd hdvd))
    · have h2 : Nat.ModEq k (form a b 1 (v % k)) (form a b 1 v) := by
        unfold form
        exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left b ((Nat.mod_modEq v k).pow 2))
      exact Eq.trans h2 (Nat.mod_eq_zero_of_dvd (dvd_of_mul_left_dvd hdvd))
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Prod.mk.injEq] at heq
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hv₁).1) (mem_range.mp (mem_filter.mp hv₂).1)
  · rintro ⟨u, w⟩ huw
    obtain ⟨hu, hw⟩ := mem_product.mp huw
    obtain ⟨hu_lt, hu_mod⟩ := mem_filter.mp hu
    obtain ⟨hw_lt, hw_mod⟩ := mem_filter.mp hw
    rw [mem_range] at hu_lt hw_lt
    let x := Nat.chineseRemainder hcop u w
    have hx_lt : x.val < m * k := Nat.chineseRemainder_lt_mul hcop u w hm.ne' hk.ne'
    have hxu : x.val % m = u := Eq.trans x.property.1 (Nat.mod_eq_of_lt hu_lt)
    have hxw : x.val % k = w := Eq.trans x.property.2 (Nat.mod_eq_of_lt hw_lt)
    have hxm : m ∣ form a b 1 x.val := by
      have h1 : Nat.ModEq m (form a b 1 x.val) (form a b 1 u) := by
        unfold form
        exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left b (x.property.1.pow 2))
      exact Nat.dvd_of_mod_eq_zero (Eq.trans h1 hu_mod)
    have hxk : k ∣ form a b 1 x.val := by
      have h2 : Nat.ModEq k (form a b 1 x.val) (form a b 1 w) := by
        unfold form
        exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left b (x.property.2.pow 2))
      exact Nat.dvd_of_mod_eq_zero (Eq.trans h2 hw_mod)
    refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr hx_lt,
      Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hxm hxk)⟩, Prod.ext hxu hxw⟩

private lemma roots_prime_pow_le {a b p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : p.Coprime (a * b)) (he : 1 ≤ e) :
    roots a b (p ^ e) ≤ 2 := by
  let S := (range (p ^ e)).filter fun v => form a b 1 v % p ^ e = 0
  change S.card ≤ 2
  by_cases hempty : S = ∅
  · simp [hempty]
  obtain ⟨v₁, hv₁⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨hv₁_lt, hv₁_mod⟩ := mem_filter.mp hv₁
  rw [mem_range] at hv₁_lt
  have hsub : S ⊆ {v₁, (p ^ e - v₁) % p ^ e} := by
    intro v₂ hv₂
    obtain ⟨hv₂_lt, hv₂_mod⟩ := mem_filter.mp hv₂
    rw [mem_range] at hv₂_lt
    have hd1 : (p ^ e : ℤ) ∣ (a : ℤ) + (b : ℤ) * (v₁ : ℤ) ^ 2 := by
      have := Nat.dvd_of_mod_eq_zero hv₁_mod
      unfold form at this
      simpa using Int.natCast_dvd_natCast.mpr this
    have hd2 : (p ^ e : ℤ) ∣ (a : ℤ) + (b : ℤ) * (v₂ : ℤ) ^ 2 := by
      have := Nat.dvd_of_mod_eq_zero hv₂_mod
      unfold form at this
      simpa using Int.natCast_dvd_natCast.mpr this
    have hdiff : (p ^ e : ℤ) ∣ (b : ℤ) * (((v₂ : ℤ) - (v₁ : ℤ)) * ((v₂ : ℤ) + (v₁ : ℤ))) := by
      have h := dvd_sub hd2 hd1
      convert h using 1
      ring
    have hcop_b : ((p ^ e : ℕ) : ℤ).gcd (b : ℤ) = 1 := by
      exact_mod_cast (hcop.coprime_mul_left_right).pow_left e
    have hprod : (p ^ e : ℤ) ∣ ((v₂ : ℤ) - (v₁ : ℤ)) * ((v₂ : ℤ) + (v₁ : ℤ)) := by
      have h' : IsCoprime (p ^ e : ℤ) (b : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_b)
      exact h'.dvd_of_dvd_mul_left hdiff
    have hnot_both : ¬ ((p : ℤ) ∣ ((v₂ : ℤ) - (v₁ : ℤ)) ∧ (p : ℤ) ∣ ((v₂ : ℤ) + (v₁ : ℤ))) := by
      rintro ⟨hsub_d, hadd_d⟩
      have h2v : (p : ℤ) ∣ 2 * (v₁ : ℤ) := by
        have h := dvd_sub hadd_d hsub_d
        convert h using 1
        ring
      have hp_nat : p ∣ 2 * v₁ := by exact_mod_cast h2v
      have hpv₁ : p ∣ v₁ := (hp.dvd_mul.mp hp_nat).resolve_left fun hp_dvd_2 =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2)
      have hp_f : p ∣ a + b * v₁ ^ 2 := (dvd_pow_self p (by omega : e ≠ 0)).trans
        (by simpa [form] using Nat.dvd_of_mod_eq_zero hv₁_mod)
      have hpa : p ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpv₁ (by decide : 2 ≠ 0)) b)).mp hp_f
      exact hp.ne_one (Nat.dvd_one.mp (hcop.coprime_mul_right_right ▸ Nat.dvd_gcd (dvd_refl p) hpa))
    have hpe_or : (p ^ e : ℤ) ∣ ((v₂ : ℤ) - (v₁ : ℤ)) ∨ (p ^ e : ℤ) ∣ ((v₂ : ℤ) + (v₁ : ℤ)) := by
      by_cases h1 : (p : ℤ) ∣ ((v₂ : ℤ) - (v₁ : ℤ))
      · left
        have h2 : ¬ (p : ℤ) ∣ ((v₂ : ℤ) + (v₁ : ℤ)) := fun h => hnot_both ⟨h1, h⟩
        have hcop_add : IsCoprime (p ^ e : ℤ) ((v₂ : ℤ) + (v₁ : ℤ)) := by
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact (hp_int.coprime_iff_not_dvd.mpr h2).pow_left
        exact hcop_add.dvd_of_dvd_mul_right hprod
      · right
        have hcop_sub : IsCoprime (p ^ e : ℤ) ((v₂ : ℤ) - (v₁ : ℤ)) := by
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact (hp_int.coprime_iff_not_dvd.mpr h1).pow_left
        exact hcop_sub.dvd_of_dvd_mul_left hprod
    rw [mem_insert, mem_singleton]
    rcases hpe_or with hsub_d | hadd_d
    · left
      have hmod : Nat.ModEq (p ^ e) v₁ v₂ :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using hsub_d))
      exact hmod.symm.eq_of_lt_of_lt hv₂_lt hv₁_lt
    · right
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hsum_dvd : p ^ e ∣ v₂ + v₁ := by exact_mod_cast hadd_d
      obtain ⟨k, hk⟩ := hsum_dvd
      have hk_le : k ≤ 1 := by nlinarith
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hv10 : v₁ = 0 := by omega
        have hv20 : v₂ = 0 := by omega
        simp [hv10, hv20]
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [mul_one] at hk
        have hv2_eq : v₂ = p ^ e - v₁ := by omega
        rw [hv2_eq, Nat.mod_eq_of_lt (by omega)]
  exact (card_le_card hsub).trans (card_le_two)

private lemma roots_le_divisors_card {a b n : ℕ} (hn : 1 ≤ n) (ho : Odd n)
    (hcop : n.Coprime (a * b)) :
    roots a b n ≤ n.divisors.card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      unfold roots
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let e := n.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ e
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) hpe_pos
      have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hcop_pm : (p ^ e).Coprime m := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hpm => ?_)
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpm
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hm_odd : Odd m := ho.of_dvd_nat (Nat.div_dvd_of_dvd hpe_dvd)
      have hm_cop : m.Coprime (a * b) := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpe_dvd)
      have hp2 : p ≠ 2 := fun h2 => by
        have : 2 ∣ n := h2 ▸ hp_dvd
        obtain ⟨k, hk⟩ := ho
        omega
      have hp_cop : p.Coprime (a * b) := hcop.coprime_dvd_left hp_dvd
      have hmul_div : (p ^ e * m).divisors.card = (p ^ e).divisors.card * m.divisors.card := by
        rw [hcop_pm.divisors_mul, card_map, card_attach, card_product]
      rw [hn_eq, roots_mul_coprime hpe_pos hm_pos hcop_pm, hmul_div]
      refine Nat.mul_le_mul ?_ (ih m hm_lt hm_pos hm_odd hm_cop)
      rw [Nat.divisors_prime_pow hp, card_map, card_range]
      exact (roots_prime_pow_le hp hp2 hp_cop he).trans (by omega)

lemma primitive_fiber_card {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (ho : Odd n) (hcop_ab : n.Coprime (a * b)) (S : Finset (ℕ × ℤ))
    (hS : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1.Coprime z.2.natAbs ∧ normSq a b z = n) :
    S.card ≤ 3 * n.divisors.card := by
  have : NeZero n := ⟨by omega⟩
  have hnb : n.Coprime b := hcop_ab.coprime_mul_left_right
  let f : ℕ × ℤ → ℕ := fun z => ((z.1 : ZMod n)⁻¹ * (z.2 : ZMod n)).val
  have hf_mem : ∀ z ∈ S, f z ∈ rootSet a b n := by
    intro z hz
    obtain ⟨_, hcop, hnorm⟩ := hS z hz
    have hu := axis_unit hnb hcop (by rw [hnorm])
    have he : residual n (f z) z = 0 := by
      rw [residual, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_self]
    refine (root_iff a b n (f z)).mpr ⟨ZMod.val_lt _, (hu.pow 2).mul_left_cancel ?_⟩
    rw [← root_equation he, mul_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hnorm])
  have hf_res : ∀ z ∈ S, residual n (f z) z = 0 := by
    intro z hz
    obtain ⟨_, hcop, hnorm⟩ := hS z hz
    have hu := axis_unit hnb hcop (by rw [hnorm])
    rw [residual, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_self]
  have hfiber : ∀ ν ∈ rootSet a b n, (S.filter fun z => f z = ν).card ≤ 3 := by
    intro ν _
    let F := S.filter fun z => f z = ν
    change F.card ≤ 3
    by_cases hempty : F = ∅
    · simp [hempty]
    obtain ⟨z₁, hz₁⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hz₁S : z₁ ∈ S := (mem_filter.mp hz₁).1
    obtain ⟨hu₁, hcop₁, hnorm₁⟩ := hS z₁ hz₁S
    have hres₁ : residual n ν z₁ = 0 := (mem_filter.mp hz₁).2 ▸ hf_res z₁ hz₁S
    have hnorm₁_int : (a : ℤ) * (z₁.1 : ℤ) ^ 2 + (b : ℤ) * z₁.2 ^ 2 = (n : ℤ) := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) hnorm₁
      rw [normSq_eq] at h
      push_cast at h
      rwa [sq_abs] at h
    let g : ℕ × ℤ → ℤ := fun z₂ => ((z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2) / (n : ℤ)
    have hdiv : ∀ z₂ ∈ F, (n : ℤ) ∣ ((z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2) := by
      intro z₂ hz₂
      have hz₂S : z₂ ∈ S := (mem_filter.mp hz₂).1
      have hres₂ : residual n ν z₂ = 0 := (mem_filter.mp hz₂).2 ▸ hf_res z₂ hz₂S
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : (z₁.2 : ZMod n) = (z₁.1 : ZMod n) * (ν : ZMod n) := sub_eq_zero.mp hres₁
      have h2 : (z₂.2 : ZMod n) = (z₂.1 : ZMod n) * (ν : ZMod n) := sub_eq_zero.mp hres₂
      push_cast
      rw [h1, h2]
      ring
    have hlag (z₂ : ℕ × ℤ) (hz₂ : z₂ ∈ F) :
        ((a : ℤ) * (z₁.1 : ℤ) * (z₂.1 : ℤ) + (b : ℤ) * z₁.2 * z₂.2) ^ 2 +
          (a : ℤ) * (b : ℤ) * (g z₂) ^ 2 * (n : ℤ) ^ 2 = (n : ℤ) ^ 2 := by
      have hz₂S : z₂ ∈ S := (mem_filter.mp hz₂).1
      obtain ⟨_, _, hnorm₂⟩ := hS z₂ hz₂S
      have hnorm₂_int : (a : ℤ) * (z₂.1 : ℤ) ^ 2 + (b : ℤ) * z₂.2 ^ 2 = (n : ℤ) := by
        have h := congrArg (fun t : ℕ => (t : ℤ)) hnorm₂
        rw [normSq_eq] at h
        push_cast at h
        rwa [sq_abs] at h
      have hgn : g z₂ * (n : ℤ) = (z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2 :=
        Int.ediv_mul_cancel (hdiv z₂ hz₂)
      have hid : ((a : ℤ) * (z₁.1 : ℤ) * (z₂.1 : ℤ) + (b : ℤ) * z₁.2 * z₂.2) ^ 2 +
          (a : ℤ) * (b : ℤ) * ((z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2) ^ 2 =
          ((a : ℤ) * (z₁.1 : ℤ) ^ 2 + (b : ℤ) * z₁.2 ^ 2) *
          ((a : ℤ) * (z₂.1 : ℤ) ^ 2 + (b : ℤ) * z₂.2 ^ 2) := by ring
      rw [hnorm₁_int, hnorm₂_int, ← hgn] at hid
      linarith [hid]
    have hmaps : Set.MapsTo g F ({-1, 0, 1} : Finset ℤ) := by
      intro z₂ hz₂
      have hl := hlag z₂ hz₂
      have ha1 : (1 : ℤ) ≤ a := by omega
      have hb1 : (1 : ℤ) ≤ b := by omega
      have hab1 : (1 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by nlinarith only [ha1, hb1]
      have hn2 : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
      have hmul1 : (g z₂) ^ 2 * (n : ℤ) ^ 2 ≤ (a : ℤ) * (b : ℤ) * (g z₂) ^ 2 * (n : ℤ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hab1 (by positivity : (0 : ℤ) ≤ (g z₂) ^ 2 * (n : ℤ) ^ 2)
        linarith only [h]
      have hmul2 : (g z₂) ^ 2 * (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
        linarith only [hl, hmul1, sq_nonneg ((a : ℤ) * (z₁.1 : ℤ) * (z₂.1 : ℤ) + (b : ℤ) * z₁.2 * z₂.2)]
      have hsq_le : (g z₂) ^ 2 ≤ 1 := by nlinarith only [hmul2, hn2]
      simp only [mem_coe, mem_insert, mem_singleton]
      have h1 : -1 ≤ g z₂ := by nlinarith only [hsq_le]
      have h2 : g z₂ ≤ 1 := by nlinarith only [hsq_le]
      omega
    have hinj : Set.InjOn g F := by
      intro z₂ hz₂ z₃ hz₃ heq
      have hgn₂ : g z₂ * (n : ℤ) = (z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2 :=
        Int.ediv_mul_cancel (hdiv z₂ hz₂)
      have hgn₃ : g z₃ * (n : ℤ) = (z₁.1 : ℤ) * z₃.2 - (z₃.1 : ℤ) * z₁.2 :=
        Int.ediv_mul_cancel (hdiv z₃ hz₃)
      by_cases hk0 : g z₂ = 0
      · have hzero (z : ℕ × ℤ) (hz : z ∈ F) (hgz : g z = 0) : z = z₁ := by
          have hzS : z ∈ S := (mem_filter.mp hz).1
          obtain ⟨huz, hcopz, _⟩ := hS z hzS
          have hgn : g z * (n : ℤ) = (z₁.1 : ℤ) * z.2 - (z.1 : ℤ) * z₁.2 :=
            Int.ediv_mul_cancel (hdiv z hz)
          rw [hgz, zero_mul] at hgn
          have heq_int : (z₁.1 : ℤ) * z.2 = (z.1 : ℤ) * z₁.2 := by linarith
          have heq_abs : z₁.1 * z.2.natAbs = z.1 * z₁.2.natAbs := by
            have := congrArg Int.natAbs heq_int
            simpa [Int.natAbs_mul] using this
          have hd1 : z₁.1 ∣ z.1 := hcop₁.dvd_of_dvd_mul_right ⟨z.2.natAbs, heq_abs.symm⟩
          have hd2 : z.1 ∣ z₁.1 := hcopz.dvd_of_dvd_mul_right ⟨z₁.2.natAbs, heq_abs⟩
          have hu_eq : z.1 = z₁.1 := Nat.dvd_antisymm hd2 hd1
          rw [hu_eq] at heq_int
          have hv_eq : z.2 = z₁.2 := mul_left_cancel₀ (by positivity : (z₁.1 : ℤ) ≠ 0) heq_int
          exact Prod.ext hu_eq hv_eq
        exact (hzero z₂ hz₂ hk0).trans (hzero z₃ hz₃ (heq ▸ hk0)).symm
      · have hsq_ge : 1 ≤ (g z₂) ^ 2 := by
          rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith only [h]
        have hdot (z : ℕ × ℤ) (hz : z ∈ F) (hgz : 1 ≤ (g z) ^ 2) :
            (a : ℤ) * (z₁.1 : ℤ) * (z.1 : ℤ) + (b : ℤ) * z₁.2 * z.2 = 0 := by
          have hl := hlag z hz
          have ha1 : (1 : ℤ) ≤ a := by omega
          have hb1 : (1 : ℤ) ≤ b := by omega
          have hab1 : (1 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by nlinarith only [ha1, hb1]
          have hmul1 : (1 : ℤ) ≤ (a : ℤ) * (b : ℤ) * (g z) ^ 2 := by nlinarith only [hab1, hgz]
          have hn2 : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
          have hmul2 : (n : ℤ) ^ 2 ≤ (a : ℤ) * (b : ℤ) * (g z) ^ 2 * (n : ℤ) ^ 2 := by
            nlinarith only [hmul1, hn2]
          have hsq0 : ((a : ℤ) * (z₁.1 : ℤ) * (z.1 : ℤ) + (b : ℤ) * z₁.2 * z.2) ^ 2 = 0 := by
            linarith only [hl, hmul2, sq_nonneg ((a : ℤ) * (z₁.1 : ℤ) * (z.1 : ℤ) + (b : ℤ) * z₁.2 * z.2)]
          exact sq_eq_zero_iff.mp hsq0
        have hdot2 := hdot z₂ hz₂ hsq_ge
        have hdot3 := hdot z₃ hz₃ (heq ▸ hsq_ge)
        have hcross : (z₁.1 : ℤ) * (z₂.2 - z₃.2) - ((z₂.1 : ℤ) - (z₃.1 : ℤ)) * z₁.2 = 0 := by
          rw [← heq] at hgn₃
          linarith only [hgn₂, hgn₃]
        have hdot_sub : (a : ℤ) * (z₁.1 : ℤ) * ((z₂.1 : ℤ) - (z₃.1 : ℤ)) +
            (b : ℤ) * z₁.2 * (z₂.2 - z₃.2) = 0 := by linarith only [hdot2, hdot3]
        have hdu_mul : ((a : ℤ) * (z₁.1 : ℤ) ^ 2 + (b : ℤ) * z₁.2 ^ 2) *
            ((z₂.1 : ℤ) - (z₃.1 : ℤ)) = 0 := by
          have h1 : (z₁.1 : ℤ) * ((a : ℤ) * (z₁.1 : ℤ) * ((z₂.1 : ℤ) - (z₃.1 : ℤ)) +
              (b : ℤ) * z₁.2 * (z₂.2 - z₃.2)) -
              (b : ℤ) * z₁.2 * ((z₁.1 : ℤ) * (z₂.2 - z₃.2) - ((z₂.1 : ℤ) - (z₃.1 : ℤ)) * z₁.2) = 0 := by
            rw [hdot_sub, hcross]; ring
          convert h1 using 1
          ring
        rw [hnorm₁_int] at hdu_mul
        have hdu : (z₂.1 : ℤ) - (z₃.1 : ℤ) = 0 :=
          (mul_eq_zero.mp hdu_mul).resolve_left (by positivity)
        have hu_eq : z₂.1 = z₃.1 := by omega
        rw [hdu, zero_mul, sub_zero] at hcross
        have hdv : z₂.2 - z₃.2 = 0 :=
          (mul_eq_zero.mp hcross).resolve_left (by positivity)
        exact Prod.ext hu_eq (sub_eq_zero.mp hdv)
    have hcard_le : F.card ≤ ({-1, 0, 1} : Finset ℤ).card :=
      card_le_card_of_injOn g hmaps hinj
    exact hcard_le.trans (by decide)
  calc
    S.card = ∑ ν ∈ rootSet a b n, (S.filter fun z => f z = ν).card :=
      card_eq_sum_card_fiberwise hf_mem
    _ ≤ ∑ _ν ∈ rootSet a b n, 3 := sum_le_sum hfiber
    _ = 3 * roots a b n := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ 3 * n.divisors.card := Nat.mul_le_mul_left 3 (roots_le_divisors_card hn ho hcop_ab)

lemma primitive_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (X : ℝ) (q c : ℕ) :
    ((primitivePairs a b X q c).card : ℝ) ≤
      3 * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c % q, tau n ^ 3 := by
  let S := primitivePairs a b X q c
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q
  have hm : ∀ z ∈ S, normSq a b z ∈ T := by
    intro z hz
    have hp := (mem_filter.mp (mem_filter.mp hz).1).1
    exact mem_filter.mpr ⟨normSq_mem ha hp, (mem_pairs.mp hp).2.2.2.2.2⟩
  calc
    _ = ∑ _z ∈ S, (1 : ℝ) := by simp [S]
    _ ≤ 3 * ∑ n ∈ T, tau n ^ 3 := by
      rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [sum_const, nsmul_eq_mul, mul_one]
      let F := S.filter fun z => normSq a b z = n
      change (F.card : ℝ) ≤ 3 * tau n ^ 3
      by_cases hempty : F = ∅
      · rw [hempty, card_empty, Nat.cast_zero]
        unfold tau; positivity
      obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨hz₀S, hnorm₀⟩ := mem_filter.mp hz₀
      obtain ⟨_, _, ho₀, hcop₀⟩ := mem_filter.mp hz₀S
      rw [hnorm₀] at ho₀ hcop₀
      have hF : F.card ≤ 3 * n.divisors.card := by
        refine primitive_fiber_card ha hb hn' ho₀ hcop₀ F fun z hz => ?_
        obtain ⟨hzS, hnorm⟩ := mem_filter.mp hz
        obtain ⟨hzR, hcop, _, _⟩ := mem_filter.mp hzS
        have hzP := (mem_filter.mp hzR).1
        exact ⟨(mem_pairs.mp hzP).1, hcop, hnorm⟩
      refine le_trans (b := 3 * tau n) ?_ ?_
      · unfold tau; exact_mod_cast hF
      · exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_tau hn') (by decide : 3 ≠ 0)) (by norm_num)

lemma count_primitive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X θ : ℝ}
    (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) :
    ∑ q ∈ unitModuli X θ c, ((primitivePairs a b X q (c q)).card : ℝ) ≤
      9 * X * (1 + Real.log X) ^ 64 := by
  have hx' : 0 < X := by linarith
  have hr : 1 ≤ ⌊X ^ θ⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow hx hθ)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum (fun q _ => primitive_card ha hb X q (c q))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ap_divisor_moment hr hr' hs c) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
    (by ring)

lemma axis_bounds {a b : ℕ} (ha : 0 < a) {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |axisSum a b X q c| ≤ ((primitivePairs a b X q c).card : ℝ) * Real.log X ^ 2 ∧
    |axisLogSum a b X q c| ≤ ((primitivePairs a b X q c).card : ℝ) * Real.log X ^ 2 := by
  have hcast (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |Real.log n| ≤ Real.log X := by
    obtain ⟨hn, hm⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    exact Real.log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith)))
  have hpair {z : ℕ × ℤ} (hz : z ∈ primitivePairs a b X q c) : z ∈ pairs a b X q c :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  rw [← nsmul_eq_mul, ← sum_const]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    exact (hcast z.1 (mem_Icc.mpr ⟨(mem_pairs.mp (hpair hz)).1, (mem_pairs.mp (hpair hz)).2.1⟩)).trans
      (by nlinarith)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [abs_mul, sq]
    exact mul_le_mul
      (hcast z.1 (mem_Icc.mpr ⟨(mem_pairs.mp (hpair hz)).1, (mem_pairs.mp (hpair hz)).2.1⟩))
      (hcast _ (normSq_mem ha (hpair hz))) (abs_nonneg _) (by linarith)

def scalarError (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  axisLogSum a b X q c * logCoeff a b (smallCut X θ) (largeCut X) q +
    axisSum a b X q c * (mainCoeff a b (smallCut X θ) (largeCut X) q - normalizer a b q)

theorem scalar_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : CoefficientSaving a b θ) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |scalarError a b X θ q (c q)| ≤ X / Real.log X ^ j := by
  intro j
  filter_upwards [eventually_gt_atTop 1, log_large (9 * 2 ^ 64), h (67 + j)] with X hx hl he
  intro c
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((primitivePairs a b X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha', hb'⟩ := axis_bounds ha hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
    _ ≤ 9 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := count_primitive ha hb hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 9 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

theorem first_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hh : ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |highSum a b X θ q (c q)| ≤ X / Real.log X ^ j)
    (hs : CoefficientSaving a b θ)
    (ha_ax : AxisSaving a b θ) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |firstSum a b X θ q (c q) - mainTerm a b X q (c q)| ≤
        X / Real.log X ^ j := by
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, hh (j + 1),
    scalar_estimate ha hb hθ hθ' hs (j + 1), ha_ax (j + 1)] with X hx hl hh' hs' ha'
  intro c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' c) (add_le_add (hs' c) (ha' c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [firstSum_modes ha hx hθ' (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (highSum a b X θ q (c q))
      (scalarError a b X θ q (c q) +
        (axisSum a b X q (c q) * normalizer a b q - mainTerm a b X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold scalarError; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
