import Conjectures.Goldbach.Ogp12DiagonalWeighted.Core

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter ArithmeticFunction Topology
noncomputable section

def powers (N : ℕ) : Finset ℕ := (Icc 1 N).filter fun n => IsPrimePow n ∧ ¬ n.Prime

private lemma pow_factorization_minFac_of_isPrimePow {m : ℕ} (hpp : IsPrimePow m) :
    m.minFac ^ m.factorization m.minFac = m := by
  obtain ⟨q, k, hq_pr, hk_pos, hqk⟩ := hpp
  have hq_nat : Nat.Prime q := Nat.prime_iff.mpr hq_pr
  have hm1 : m ≠ 1 := Nat.ne_of_gt (hqk ▸ one_lt_pow₀ hq_nat.one_lt hk_pos.ne')
  have hp_pr := Nat.minFac_prime hm1
  have hmin : m.minFac = q :=
    (Nat.prime_dvd_prime_iff_eq hp_pr hq_nat).mp
      (hp_pr.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hqk.symm.dvd))
  rw [hmin, ← hqk, hq_nat.factorization_pow]
  simp

private lemma proper_prime_power_card_le (X : ℕ) (hX : 2 ≤ X) :
    (powers X).card ≤ Nat.sqrt X * Nat.log 2 X := by
  set S := powers X
  let f : ℕ → ℕ × ℕ := fun m => (m.minFac, m.factorization m.minFac)
  have hsub : S.image f ⊆ (Icc 1 (Nat.sqrt X)) ×ˢ (Icc 1 (Nat.log 2 X)) := by
    intro pk hpk
    rw [mem_image] at hpk
    rcases hpk with ⟨m, hm, rfl⟩
    obtain ⟨hmI, hpp, hnotp⟩ := mem_filter.mp hm
    obtain ⟨_, hmX⟩ := mem_Icc.mp hmI
    have hm_ne1 : m ≠ 1 := fun h1 => by rw [h1] at hpp; exact not_isPrimePow_one hpp
    have hp_pr : m.minFac.Prime := Nat.minFac_prime hm_ne1
    obtain ⟨q, k, hq_pr, _, hqk⟩ := hpp
    have hq_nat : Nat.Prime q := Nat.prime_iff.mpr hq_pr
    have hmin_eq : m.minFac = q :=
      (Nat.prime_dvd_prime_iff_eq hp_pr hq_nat).mp
        (hp_pr.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hqk.symm.dvd))
    have hfac_eq : m.factorization m.minFac = k := by
      rw [hmin_eq, ← hqk, hq_nat.factorization_pow]
      simp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by
        by_cases hk0 : k = 0
        · rw [hk0, pow_zero] at hqk; exact absurd hqk.symm hm_ne1
        · omega
      rw [hk1, pow_one] at hqk
      exact hnotp (hqk ▸ hq_nat)
    have hq_sq : q ^ 2 ≤ X := by
      calc q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq_nat.pos hk2
        _ = m := hqk
        _ ≤ X := hmX
    have hq_sqrt : q ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by simpa [sq] using hq_sq)
    have h2k : 2 ^ k ≤ X := by
      calc 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_nat.two_le k
        _ = m := hqk
        _ ≤ X := hmX
    have hk_log : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h2k
    rw [mem_product, mem_Icc, mem_Icc]
    refine ⟨⟨hp_pr.one_le, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only [f]; rw [hmin_eq]; exact hq_sqrt
    · dsimp only [f]; rw [hfac_eq]; omega
    · dsimp only [f]; rw [hfac_eq]; exact hk_log
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁_eq := pow_factorization_minFac_of_isPrimePow (mem_filter.mp hm₁).2.1
    have hm₂_eq := pow_factorization_minFac_of_isPrimePow (mem_filter.mp hm₂).2.1
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [f] at h1 h2
    calc m₁ = m₁.minFac ^ m₁.factorization m₁.minFac := hm₁_eq.symm
      _ = m₂.minFac ^ m₂.factorization m₂.minFac := congrArg₂ (· ^ ·) h1 h2
      _ = m₂ := hm₂_eq
  calc S.card = (S.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ ((Icc 1 (Nat.sqrt X)) ×ˢ (Icc 1 (Nat.log 2 X))).card := card_le_card hsub
    _ = Nat.sqrt X * Nat.log 2 X := by
        rw [card_product, Nat.card_Icc, Nat.card_Icc]; simp

lemma powers_le {N : ℕ} {Y X : ℝ} (hn : 2 ≤ N) (hY : (N : ℝ) ≤ Y) (hX : Y ≤ X) :
    ((powers N).card : ℝ) ≤ Real.sqrt Y * (2 * Real.log X) := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    exact le_trans (by exact_mod_cast (by simpa only [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)) hY
  have hl : (Nat.log 2 N : ℝ) ≤ 2 * Real.log X := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ X := le_trans
      (by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)) (hY.trans hX)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  refine le_trans (b := (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) ?_ (by gcongr)
  exact_mod_cast proper_prime_power_card_le N hn

lemma sqrt_bounds {X : ℝ} (hx : 4 ≤ X) : 2 ≤ Real.sqrt X ∧ Real.sqrt X ≤ X := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  · nlinarith [Real.sq_sqrt (show 0 ≤ X by linarith)]

lemma log_large (a : ℝ) : ∀ᶠ X : ℝ in atTop, a ≤ Real.log X :=
  Real.tendsto_log_atTop.eventually (eventually_ge_atTop a)

lemma power_saving {b : ℝ} (hb : b < 1) (C : ℝ) (k j : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ k * X ^ b ≤ X / Real.log X ^ j := by
  have ht : Tendsto (fun X : ℝ => C * (Real.log X ^ (k + j) / X ^ (1 - b))) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_natCast] using (tendsto_const_nhds (x := C)).mul
      (isLittleO_log_rpow_rpow_atTop (↑(k + j)) (by linarith : 0 < 1 - b)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0, log_large 1, (tendsto_order.mp ht).2 1 zero_lt_one]
    with X hx hl he
  have hl' : 0 < Real.log X := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_add,
    Real.rpow_sub hx, Real.rpow_one, lt_div_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) he.le

theorem tau_mangoldt_le (n : ℕ) : tau n * vonMangoldt n ≤ 2 * Real.log n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [tau, Nat.divisors_prime_pow hp, card_map, card_range,
      vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))
    exact_mod_cast (show k + 1 ≤ 2 * k by omega)
  · rw [vonMangoldt_eq_zero_iff.mpr hn, mul_zero]
    rcases n.eq_zero_or_pos with rfl | hn'
    · simp
    · exact mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hn'))

lemma support_mass (a b : ℕ) (S : Finset (ℕ × ℤ)) :
    ∑ z ∈ S, weight a b z = ∑ z ∈ S with weight a b z ≠ 0, weight a b z := by
  symm
  exact sum_subset (filter_subset _ _) fun z hz he => by simpa [hz] using he

lemma powers_of_weight {a b : ℕ} {z : ℕ × ℤ} (hz : weight a b z ≠ 0) :
    IsPrimePow z.1 ∧ IsPrimePow (normSq a b z) := by
  simpa only [weight, mul_ne_zero_iff, vonMangoldt_ne_zero_iff] using hz

lemma mass_nonneg (a b : ℕ) (y : ℝ) (q c : ℕ) : 0 ≤ mass a b y q c :=
  sum_nonneg fun z _ => weight_nonneg a b z

lemma mem_moduli {X θ : ℝ} (hX : 1 ≤ X) {q : ℕ} :
    q ∈ moduli X θ ↔ 1 ≤ q ∧ (q : ℝ) ≤ X ^ θ := by
  have hX0 : 0 < X := by linarith
  rw [moduli, mem_Icc, Nat.le_floor_iff (by positivity)]

lemma weight_le {a b : ℕ} (ha : 0 < a) {X : ℝ} {q c : ℕ} (hX : 1 ≤ X)
    {z : ℕ × ℤ} (hz : z ∈ pairs a b X q c) :
    weight a b z ≤ Real.log X ^ 2 := by
  have hlog := Real.log_nonneg hX
  have hmem := mem_pairs.mp hz
  have hcast : ∀ n ∈ Icc 1 ⌊X⌋₊, vonMangoldt n ≤ Real.log X := by
    intro n hn
    exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))))
  rw [weight, sq]
  exact mul_le_mul (hcast _ (mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩))
    (hcast _ (normSq_mem ha hz)) vonMangoldt_nonneg hlog

lemma axis_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X)
    {z : ℕ × ℤ} {q c : ℕ} (hz : z ∈ pairs a b X q c) :
    z.1 ≤ ⌊Real.sqrt X⌋₊ ∧ z.2.natAbs ≤ ⌊Real.sqrt X⌋₊ := by
  have hn := (mem_pairs.mp hz).2.2.2.2.1
  rw [normSq_eq] at hn
  have h1 : z.1 ^ 2 ≤ ⌊X⌋₊ := by nlinarith
  have h2 : z.2.natAbs ^ 2 ≤ ⌊X⌋₊ := by nlinarith
  have hbound (n : ℕ) (he : n ^ 2 ≤ ⌊X⌋₊) : n ≤ ⌊Real.sqrt X⌋₊ := by
    apply Nat.le_floor
    rw [Real.le_sqrt (by positivity) (by linarith), ← Nat.cast_pow]
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))
  exact ⟨hbound _ h1, hbound _ h2⟩

private lemma two_mul_zmod_pow_two_eq_zero {k : ℕ} (hk : 1 ≤ k) {z : ZMod (2 ^ k)}
    (hz : (2 : ZMod (2 ^ k)) * z = 0) :
    z = 0 ∨ z = (2 ^ (k - 1) : ZMod (2 ^ k)) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hcast : ((2 * z.val : ℕ) : ZMod (2 ^ k)) = 0 := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
  have hdvd : 2 ^ k ∣ 2 * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hdvd2 : 2 * 2 ^ (k - 1) ∣ 2 * z.val := hk_eq ▸ hdvd
  have hdvd' : 2 ^ (k - 1) ∣ z.val := (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hdvd2
  obtain ⟨m, hm⟩ := hdvd'
  have hlt : z.val < 2 ^ k := ZMod.val_lt z
  have hm_lt : m < 2 := by
    rw [hm, hk_eq] at hlt
    have hpos : 0 < 2 ^ (k - 1) := by positivity
    nlinarith
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · left
    rw [← ZMod.natCast_zmod_val z, hm, mul_zero, Nat.cast_zero]
  · right
    rw [← ZMod.natCast_zmod_val z, hm, mul_one, Nat.cast_pow, Nat.cast_ofNat]

private lemma sq_roots_card_le {a b p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    (Finset.univ.filter fun r : ZMod (p ^ k) =>
      (a : ZMod (p ^ k)) * r ^ 2 + (b : ZMod (p ^ k)) = 0).card ≤ 4 := by
  set R := Finset.univ.filter fun r : ZMod (p ^ k) =>
    (a : ZMod (p ^ k)) * r ^ 2 + (b : ZMod (p ^ k)) = 0
  by_cases hR : R.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hR
    have hr₀_eq : (a : ZMod (p ^ k)) * r₀ ^ 2 + (b : ZMod (p ^ k)) = 0 := (mem_filter.mp hr₀).2
    have hr₀_ndvd : ¬ p ∣ r₀.val := by
      intro hd
      have h0 : ((a * r₀.val ^ 2 + b : ℕ) : ZMod (p ^ k)) = 0 := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hr₀_eq
      have hpk : p ^ k ∣ a * r₀.val ^ 2 + b := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hp_sum : p ∣ a * r₀.val ^ 2 + b := (dvd_pow_self p (by omega)).trans hpk
      have hp_term : p ∣ a * r₀.val ^ 2 := dvd_mul_of_dvd_right (dvd_pow hd (by decide)) a
      exact hb ((Nat.dvd_add_right hp_term).mp hp_sum)
    have ha_unit : IsUnit (a : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime a (p ^ k)).mpr ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right k)
    have hfactor : ∀ r ∈ R, (r - r₀) * (r + r₀) = 0 := by
      intro r hr
      have hr_eq : (a : ZMod (p ^ k)) * r ^ 2 + (b : ZMod (p ^ k)) = 0 := (mem_filter.mp hr).2
      have hmul : (a : ZMod (p ^ k)) * ((r - r₀) * (r + r₀)) = 0 := by
        calc
          (a : ZMod (p ^ k)) * ((r - r₀) * (r + r₀))
              = ((a : ZMod (p ^ k)) * r ^ 2 + (b : ZMod (p ^ k))) -
                  ((a : ZMod (p ^ k)) * r₀ ^ 2 + (b : ZMod (p ^ k))) := by ring
          _ = 0 - 0 := by rw [hr_eq, hr₀_eq]
          _ = 0 := sub_self 0
      exact ha_unit.mul_right_eq_zero.mp hmul
    by_cases hp2 : p = 2
    · subst hp2
      set t : ZMod (2 ^ k) := (2 ^ (k - 1) : ZMod (2 ^ k))
      have hsub : R ⊆ ({r₀, r₀ + t, -r₀, -r₀ + t} : Finset (ZMod (2 ^ k))) := by
        intro r hr
        have hmul := hfactor r hr
        set x : ℤ := (r.val : ℤ) - (r₀.val : ℤ)
        set y : ℤ := (r.val : ℤ) + (r₀.val : ℤ)
        have hxy_cast : ((x * y : ℤ) : ZMod (2 ^ k)) = 0 := by
          simpa [x, y, Int.cast_mul, Int.cast_sub, Int.cast_add, ZMod.natCast_zmod_val] using hmul
        have hxy_dvd : ((2 ^ k : ℕ) : ℤ) ∣ x * y :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) (2 ^ k)).mp hxy_cast
        have hnot4 : ¬ ((4 : ℤ) ∣ x ∧ (4 : ℤ) ∣ y) := by
          rintro ⟨hx4, hy4⟩
          have hdiff : (4 : ℤ) ∣ y - x := dvd_sub hy4 hx4
          have hyx : y - x = 2 * (r₀.val : ℤ) := by dsimp [x, y]; ring
          rw [hyx] at hdiff
          have h2 : (2 : ℤ) ∣ (r₀.val : ℤ) := by
            have : (2 : ℤ) * 2 ∣ (2 : ℤ) * (r₀.val : ℤ) := by simpa using hdiff
            exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp this
          exact hr₀_ndvd (Int.natCast_dvd_natCast.mp h2)
        have hpow_half : ∀ u v : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ u * v → ¬ (4 : ℤ) ∣ u →
            ((2 ^ k : ℕ) : ℤ) ∣ 2 * v := by
          intro u v huv hu4
          have hpow_eq : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
          rw [hpow_eq] at huv ⊢
          by_cases hu2 : (2 : ℤ) ∣ u
          · obtain ⟨u', rfl⟩ := hu2
            have hu'_odd : ¬ (2 : ℤ) ∣ u' := by
              intro h; exact hu4 (by obtain ⟨c, rfl⟩ := h; exact ⟨c, by ring⟩)
            have hcop : IsCoprime ((2 : ℤ) ^ (k - 1)) u' := by
              have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
              exact (hprime2.coprime_iff_not_dvd.mpr hu'_odd).pow_left
            have hk_eq : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
            rw [hk_eq, mul_assoc] at huv
            have h' : (2 : ℤ) ^ (k - 1) ∣ u' * v :=
              (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp huv
            have hv : (2 : ℤ) ^ (k - 1) ∣ v := hcop.dvd_of_dvd_mul_left h'
            rw [hk_eq]
            exact mul_dvd_mul_left 2 hv
          · have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
            have hcop : IsCoprime ((2 : ℤ) ^ k) u :=
              (hprime2.coprime_iff_not_dvd.mpr hu2).pow_left
            exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left huv) 2
        have h2cases : (2 : ZMod (2 ^ k)) * (r - r₀) = 0 ∨ (2 : ZMod (2 ^ k)) * (r + r₀) = 0 := by
          by_cases hx4 : (4 : ℤ) ∣ x
          · left
            have hy4 : ¬ (4 : ℤ) ∣ y := fun h => hnot4 ⟨hx4, h⟩
            have hd := hpow_half y x (by rwa [mul_comm]) hy4
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) (2 ^ k)).mpr hd
            simpa [x, Int.cast_mul, Int.cast_sub, ZMod.natCast_zmod_val] using h0
          · right
            have hd := hpow_half x y hxy_dvd hx4
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * y) (2 ^ k)).mpr hd
            simpa [y, Int.cast_mul, Int.cast_add, ZMod.natCast_zmod_val] using h0
        rcases h2cases with h | h
        · rcases two_mul_zmod_pow_two_eq_zero hk h with h0 | h1
          · have hr' : r = r₀ := sub_eq_zero.mp h0
            simp [hr']
          · have hr' : r = r₀ + t := eq_add_of_sub_eq' h1
            simp [hr']
        · rcases two_mul_zmod_pow_two_eq_zero hk h with h0 | h1
          · have hr' : r = -r₀ := eq_neg_of_add_eq_zero_left h0
            simp [hr']
          · have hr' : r = -r₀ + t := by
              calc
                r = (r + r₀) - r₀ := by ring
                _ = t - r₀ := by rw [h1]
                _ = -r₀ + t := by ring
            simp [hr']
      refine (card_le_card hsub).trans ?_
      exact (card_insert_le _ _).trans (by
        have h1 := card_insert_le (r₀ + t) ({-r₀, -r₀ + t} : Finset (ZMod (2 ^ k)))
        have h2 := card_insert_le (-r₀) ({-r₀ + t} : Finset (ZMod (2 ^ k)))
        simp only [card_singleton] at h2
        omega)
    · have hsub : R ⊆ ({r₀, -r₀} : Finset (ZMod (p ^ k))) := by
        intro r hr
        have hmul := hfactor r hr
        set x : ℤ := (r.val : ℤ) - (r₀.val : ℤ)
        set y : ℤ := (r.val : ℤ) + (r₀.val : ℤ)
        have hxy_cast : ((x * y : ℤ) : ZMod (p ^ k)) = 0 := by
          simpa [x, y, Int.cast_mul, Int.cast_sub, Int.cast_add, ZMod.natCast_zmod_val] using hmul
        have hxy_dvd : ((p ^ k : ℕ) : ℤ) ∣ x * y :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (x * y) (p ^ k)).mp hxy_cast
        have hprime_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hnot_both : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := by
          rintro ⟨hpx, hpy⟩
          have hdiff : (p : ℤ) ∣ y - x := dvd_sub hpy hpx
          have hyx : y - x = 2 * (r₀.val : ℤ) := by dsimp [x, y]; ring
          rw [hyx] at hdiff
          rcases hprime_p.dvd_or_dvd hdiff with h2 | hr0
          · have h2' : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
            have hge : 2 ≤ p := hp.two_le
            omega
          · exact hr₀_ndvd (Int.natCast_dvd_natCast.mp hr0)
        have hpow_eq : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; rfl
        rw [hpow_eq] at hxy_dvd
        by_cases hpx : (p : ℤ) ∣ x
        · have hpy : ¬ (p : ℤ) ∣ y := fun h => hnot_both ⟨hpx, h⟩
          have hcop : IsCoprime ((p : ℤ) ^ k) y := (hprime_p.coprime_iff_not_dvd.mpr hpy).pow_left
          have hx_dvd : ((p ^ k : ℕ) : ℤ) ∣ x := by
            rw [hpow_eq]; exact hcop.dvd_of_dvd_mul_right hxy_dvd
          have h0 : ((x : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd x (p ^ k)).mpr hx_dvd
          have hr' : r = r₀ := sub_eq_zero.mp (by
            simpa [x, Int.cast_sub, ZMod.natCast_zmod_val] using h0)
          simp [hr']
        · have hcop : IsCoprime ((p : ℤ) ^ k) x := (hprime_p.coprime_iff_not_dvd.mpr hpx).pow_left
          have hy_dvd : ((p ^ k : ℕ) : ℤ) ∣ y := by
            rw [hpow_eq]; exact hcop.dvd_of_dvd_mul_left hxy_dvd
          have h0 : ((y : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd y (p ^ k)).mpr hy_dvd
          have hr' : r = -r₀ := eq_neg_of_add_eq_zero_left (by
            simpa [y, Int.cast_add, ZMod.natCast_zmod_val] using h0)
          simp [hr']
      refine (card_le_card hsub).trans ?_
      exact (card_insert_le _ _).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, card_empty]
    omega

private lemma fiber_root_card_le {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (r : ZMod n) (S : Finset (ℕ × ℤ)) :
    (S.filter fun z => normSq a b z = n ∧ 0 < z.1 ∧ z.2 ≠ 0 ∧
      (z.1 : ZMod n) = r * (z.2 : ZMod n)).card ≤ 2 := by
  set T := S.filter fun z => normSq a b z = n ∧ 0 < z.1 ∧ z.2 ≠ 0 ∧
    (z.1 : ZMod n) = r * (z.2 : ZMod n)
  by_cases hT : T.Nonempty
  · obtain ⟨z₁, hz₁⟩ := hT
    obtain ⟨_, hnorm₁, hu₁, hv₁, hr₁⟩ := mem_filter.mp hz₁
    set z₁' : ℕ × ℤ := (z₁.2.natAbs, if 0 < z₁.2 then -(z₁.1 : ℤ) else (z₁.1 : ℤ))
    have hsub : T ⊆ ({z₁, z₁'} : Finset (ℕ × ℤ)) := by
      intro z₂ hz₂
      obtain ⟨_, hnorm₂, hu₂, hv₂, hr₂⟩ := mem_filter.mp hz₂
      have heq₁ : (a : ℤ) * (z₁.1 : ℤ) ^ 2 + (b : ℤ) * z₁.2 ^ 2 = (n : ℤ) := by
        have h : ((a * z₁.1 ^ 2 + b * z₁.2.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hnorm₁
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq] using h
      have heq₂ : (a : ℤ) * (z₂.1 : ℤ) ^ 2 + (b : ℤ) * z₂.2 ^ 2 = (n : ℤ) := by
        have h : ((a * z₂.1 ^ 2 + b * z₂.2.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hnorm₂
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq] using h
      have hdet_zmod : (((z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2 : ℤ) : ZMod n) = 0 := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hr₁, hr₂]
        ring
      have hdet_dvd : (n : ℤ) ∣ (z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hdet_zmod
      obtain ⟨t, ht⟩ := hdet_dvd
      have hbf : ((a : ℤ) * z₁.1 * z₂.1 + (b : ℤ) * z₁.2 * z₂.2) ^ 2 +
          (a : ℤ) * b * ((z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2) ^ 2 = (n : ℤ) ^ 2 := by
        calc
          ((a : ℤ) * z₁.1 * z₂.1 + (b : ℤ) * z₁.2 * z₂.2) ^ 2 +
              (a : ℤ) * b * ((z₁.1 : ℤ) * z₂.2 - (z₂.1 : ℤ) * z₁.2) ^ 2
              = ((a : ℤ) * (z₁.1 : ℤ) ^ 2 + (b : ℤ) * z₁.2 ^ 2) *
                  ((a : ℤ) * (z₂.1 : ℤ) ^ 2 + (b : ℤ) * z₂.2 ^ 2) := by ring
          _ = (n : ℤ) * (n : ℤ) := by rw [heq₁, heq₂]
          _ = (n : ℤ) ^ 2 := by ring
      rw [ht] at hbf
      have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have ha_pos : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
      have hb_pos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
      by_cases ht0 : t = 0
      · have hcross : (z₁.1 : ℤ) * z₂.2 = (z₂.1 : ℤ) * z₁.2 := by
          rw [ht0, mul_zero] at ht; linarith
        have hv_sq : (n : ℤ) * z₂.2 ^ 2 = (n : ℤ) * z₁.2 ^ 2 := by
          calc
            (n : ℤ) * z₂.2 ^ 2
                = ((a : ℤ) * (z₁.1 : ℤ) ^ 2 + (b : ℤ) * z₁.2 ^ 2) * z₂.2 ^ 2 := by rw [heq₁]
            _ = (a : ℤ) * ((z₁.1 : ℤ) * z₂.2) ^ 2 + (b : ℤ) * z₁.2 ^ 2 * z₂.2 ^ 2 := by ring
            _ = (a : ℤ) * ((z₂.1 : ℤ) * z₁.2) ^ 2 + (b : ℤ) * z₂.2 ^ 2 * z₁.2 ^ 2 := by
                rw [hcross]; ring
            _ = ((a : ℤ) * (z₂.1 : ℤ) ^ 2 + (b : ℤ) * z₂.2 ^ 2) * z₁.2 ^ 2 := by ring
            _ = (n : ℤ) * z₁.2 ^ 2 := by rw [heq₂]
        have hv_sq' : z₂.2 ^ 2 = z₁.2 ^ 2 := mul_left_cancel₀ hn_pos.ne' hv_sq
        have hu_sq : (a : ℤ) * (z₂.1 : ℤ) ^ 2 = (a : ℤ) * (z₁.1 : ℤ) ^ 2 := by
          rw [hv_sq'] at heq₂; linarith only [heq₁, heq₂]
        have hu_sq' : (z₂.1 : ℤ) ^ 2 = (z₁.1 : ℤ) ^ 2 := mul_left_cancel₀ ha_pos.ne' hu_sq
        have hu_eq : z₂.1 = z₁.1 := by nlinarith
        have hv_eq : z₂.2 = z₁.2 := by
          rw [hu_eq] at hcross
          exact mul_left_cancel₀ (Int.natCast_pos.mpr hu₁).ne' hcross
        have : z₂ = z₁ := Prod.ext hu_eq hv_eq
        simp [this]
      · have ht_sq : 1 ≤ t ^ 2 := by
          have : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
          omega
        have hab_le : (a : ℤ) * b * t ^ 2 ≤ 1 := by
          have h1 : (a : ℤ) * b * t ^ 2 * (n : ℤ) ^ 2 ≤ 1 * (n : ℤ) ^ 2 := by
            nlinarith [sq_nonneg ((a : ℤ) * z₁.1 * z₂.1 + (b : ℤ) * z₁.2 * z₂.2)]
          exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hn_pos)
        have ha1_ge : (1 : ℤ) ≤ a := by omega
        have hb1_ge : (1 : ℤ) ≤ b := by omega
        have hbt : 1 ≤ (b : ℤ) * t ^ 2 := one_le_mul_of_one_le_of_one_le hb1_ge ht_sq
        have ha1_int : (a : ℤ) = 1 := by
          have : (a : ℤ) * ((b : ℤ) * t ^ 2) ≤ 1 := by linarith only [hab_le]
          nlinarith only [ha1_ge, hbt, this]
        have hab_le' : (b : ℤ) * t ^ 2 ≤ 1 := by
          rw [ha1_int, one_mul] at hab_le; exact hab_le
        have hb1_int : (b : ℤ) = 1 := by nlinarith only [hb1_ge, ht_sq, hab_le']
        have ht1 : t ^ 2 = 1 := by nlinarith only [hb1_int, ht_sq, hab_le']
        have ha1 : a = 1 := Int.natCast_inj.mp ha1_int
        have hb1 : b = 1 := Int.natCast_inj.mp hb1_int
        have horth : (z₁.1 : ℤ) * z₂.1 + z₁.2 * z₂.2 = 0 := by
          have hsq0 : ((a : ℤ) * z₁.1 * z₂.1 + (b : ℤ) * z₁.2 * z₂.2) ^ 2 = 0 := by
            have hterm : (a : ℤ) * b * ((n : ℤ) * t) ^ 2 = (n : ℤ) ^ 2 := by
              rw [ha1_int, hb1_int]
              calc
                (1 : ℤ) * 1 * ((n : ℤ) * t) ^ 2 = (n : ℤ) ^ 2 * t ^ 2 := by ring
                _ = (n : ℤ) ^ 2 * 1 := by rw [ht1]
                _ = (n : ℤ) ^ 2 := by ring
            linarith only [hbf, hterm]
          have h0 := sq_eq_zero_iff.mp hsq0
          rw [ha1_int, hb1_int] at h0
          linarith only [h0]
        have hu2_sq : (z₂.1 : ℤ) ^ 2 * (n : ℤ) = z₁.2 ^ 2 * (n : ℤ) := by
          rw [ha1_int, hb1_int] at heq₁ heq₂
          calc
            (z₂.1 : ℤ) ^ 2 * (n : ℤ)
                = (z₂.1 : ℤ) ^ 2 * ((z₁.1 : ℤ) ^ 2 + z₁.2 ^ 2) := by
                    rw [← heq₁]; ring
            _ = ((z₁.1 : ℤ) * z₂.1) ^ 2 + (z₂.1 : ℤ) ^ 2 * z₁.2 ^ 2 := by ring
            _ = (-(z₁.2 * z₂.2)) ^ 2 + (z₂.1 : ℤ) ^ 2 * z₁.2 ^ 2 := by
                have : (z₁.1 : ℤ) * z₂.1 = -(z₁.2 * z₂.2) := by linarith only [horth]
                rw [this]
            _ = z₁.2 ^ 2 * ((z₂.1 : ℤ) ^ 2 + z₂.2 ^ 2) := by ring
            _ = z₁.2 ^ 2 * (n : ℤ) := by rw [← heq₂]; ring
        have hu2_sq' : (z₂.1 : ℤ) ^ 2 = z₁.2 ^ 2 := mul_right_cancel₀ hn_pos.ne' hu2_sq
        have hu2_eq : z₂.1 = z₁.2.natAbs := by
          have hnat : (z₂.1 : ℤ) ^ 2 = (z₁.2.natAbs : ℤ) ^ 2 := by
            rw [hu2_sq', Int.natAbs_sq]
          have hnat' : z₂.1 ^ 2 = z₁.2.natAbs ^ 2 := by exact_mod_cast hnat
          exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hnat'
        have hv2_eq : z₂.2 = if 0 < z₁.2 then -(z₁.1 : ℤ) else (z₁.1 : ℤ) := by
          split_ifs with hpos
          · have hval : (z₂.1 : ℤ) = z₁.2 := by rw [hu2_eq]; exact Int.natAbs_of_nonneg hpos.le
            rw [hval] at horth
            have : z₁.2 * ((z₁.1 : ℤ) + z₂.2) = 0 := by linarith only [horth]
            have := (mul_eq_zero.mp this).resolve_left hv₁
            linarith only [this]
          · have hneg : z₁.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv₁
            have hval : (z₂.1 : ℤ) = -z₁.2 := by rw [hu2_eq]; exact Int.ofNat_natAbs_of_nonpos hneg.le
            rw [hval] at horth
            have : z₁.2 * (z₂.2 - (z₁.1 : ℤ)) = 0 := by linarith only [horth]
            have := (mul_eq_zero.mp this).resolve_left hv₁
            linarith only [this]
        have : z₂ = z₁' := Prod.ext hu2_eq hv2_eq
        simp [this]
    refine (card_le_card hsub).trans ?_
    exact (card_insert_le _ _).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, card_empty]
    omega

theorem fiber_card_prime_pow_aux {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, ∀ (a b : ℕ), 0 < a → 0 < b → ∀ S : Finset (ℕ × ℤ),
      (S.filter fun z => normSq a b z = p ^ k).card ≤ 8 * (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b ha hb S
    by_cases hk0 : k = 0
    · subst hk0
      have hsub : (S.filter fun z => normSq a b z = 1) ⊆
          (Icc 0 1 ×ˢ Icc (-1 : ℤ) 1 : Finset (ℕ × ℤ)) := by
        intro z hz
        have hn := (mem_filter.mp hz).2
        rw [normSq_eq] at hn
        have hu : z.1 ≤ 1 := by nlinarith
        have hv : z.2.natAbs ≤ 1 := by nlinarith
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hu⟩, mem_Icc.mpr (by omega)⟩
      refine (card_le_card hsub).trans ?_
      rw [card_product]
      decide
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hpa : p ∣ a
      · by_cases hpb : p ∣ b
        · have hmap : (S.filter fun z => normSq a b z = p ^ k).card ≤
              (S.filter fun z => normSq (a / p) (b / p) z = p ^ (k - 1)).card := by
            refine card_le_card fun z hz => ?_
            obtain ⟨hzS, hnorm⟩ := mem_filter.mp hz
            refine mem_filter.mpr ⟨hzS, ?_⟩
            rw [normSq_eq] at hnorm ⊢
            have ha_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
            have hb_eq : p * (b / p) = b := Nat.mul_div_cancel' hpb
            have hk_eq : p ^ k = p * p ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
            have hmul : p * (a / p * z.1 ^ 2 + b / p * z.2.natAbs ^ 2) = p * p ^ (k - 1) := by
              calc
                p * (a / p * z.1 ^ 2 + b / p * z.2.natAbs ^ 2)
                    = (p * (a / p)) * z.1 ^ 2 + (p * (b / p)) * z.2.natAbs ^ 2 := by ring
                _ = a * z.1 ^ 2 + b * z.2.natAbs ^ 2 := by rw [ha_eq, hb_eq]
                _ = p ^ k := hnorm
                _ = p * p ^ (k - 1) := hk_eq
            exact mul_left_cancel₀ hp.ne_zero hmul
          have ha' : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp.pos
          have hb' : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb hpb) hp.pos
          exact hmap.trans ((ih (k - 1) (by omega) (a / p) (b / p) ha' hb' S).trans (by omega))
        · set S' := S.image fun z => (z.1, z.2 / (p : ℤ))
          have hcard : (S.filter fun z => normSq a b z = p ^ k).card ≤
              (S'.filter fun z => normSq (a / p) (b * p) z = p ^ (k - 1)).card := by
            refine card_le_card_of_injOn (fun z => (z.1, z.2 / (p : ℤ))) ?_ ?_
            · intro z hz
              obtain ⟨hzS, hnorm⟩ := mem_filter.mp hz
              have hpv_nat : p ∣ z.2.natAbs := by
                rw [normSq_eq] at hnorm
                have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                rw [← hnorm] at hpk
                have hbv : p ∣ b * z.2.natAbs ^ 2 :=
                  (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa _)).mp hpk
                exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hbv).resolve_left hpb)
              have hpv : (p : ℤ) ∣ z.2 := Int.natCast_dvd.mpr hpv_nat
              refine mem_filter.mpr ⟨mem_image.mpr ⟨z, hzS, rfl⟩, ?_⟩
              rw [normSq_eq] at hnorm ⊢
              have hv_eq : z.2.natAbs = p * (z.2 / (p : ℤ)).natAbs := by
                have h1 : z.2 = (p : ℤ) * (z.2 / (p : ℤ)) := (Int.mul_ediv_cancel' hpv).symm
                simpa [Int.natAbs_mul] using congrArg Int.natAbs h1
              have ha_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
              have hk_eq : p ^ k = p * p ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
              have hmul : p * (a / p * z.1 ^ 2 + b * p * (z.2 / (p : ℤ)).natAbs ^ 2) =
                  p * p ^ (k - 1) := by
                calc
                  p * (a / p * z.1 ^ 2 + b * p * (z.2 / (p : ℤ)).natAbs ^ 2)
                      = (p * (a / p)) * z.1 ^ 2 + b * (p * (z.2 / (p : ℤ)).natAbs) ^ 2 := by ring
                  _ = a * z.1 ^ 2 + b * z.2.natAbs ^ 2 := by rw [ha_eq, ← hv_eq]
                  _ = p ^ k := hnorm
                  _ = p * p ^ (k - 1) := hk_eq
              exact mul_left_cancel₀ hp.ne_zero hmul
            · intro z₁ hz₁ z₂ hz₂ heq
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              have hpv : ∀ z ∈ S.filter (fun z => normSq a b z = p ^ k), (p : ℤ) ∣ z.2 := by
                intro z hz
                have hnorm := (mem_filter.mp hz).2
                rw [normSq_eq] at hnorm
                have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                rw [← hnorm] at hpk
                have hbv : p ∣ b * z.2.natAbs ^ 2 :=
                  (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa _)).mp hpk
                exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hbv).resolve_left hpb))
              have h2' : z₁.2 = z₂.2 := by
                rw [← Int.mul_ediv_cancel' (hpv z₁ hz₁), ← Int.mul_ediv_cancel' (hpv z₂ hz₂), h2]
              exact Prod.ext h1 h2'
          have ha' : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp.pos
          have hb' : 0 < b * p := Nat.mul_pos hb hp.pos
          exact hcard.trans ((ih (k - 1) (by omega) (a / p) (b * p) ha' hb' S').trans (by omega))
      · by_cases hpb : p ∣ b
        · set S' := S.image fun z => (z.1 / p, z.2)
          have hcard : (S.filter fun z => normSq a b z = p ^ k).card ≤
              (S'.filter fun z => normSq (a * p) (b / p) z = p ^ (k - 1)).card := by
            refine card_le_card_of_injOn (fun z => (z.1 / p, z.2)) ?_ ?_
            · intro z hz
              obtain ⟨hzS, hnorm⟩ := mem_filter.mp hz
              have hpu : p ∣ z.1 := by
                rw [normSq_eq] at hnorm
                have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                rw [← hnorm] at hpk
                have hau : p ∣ a * z.1 ^ 2 :=
                  (Nat.dvd_add_left (dvd_mul_of_dvd_left hpb _)).mp hpk
                exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hau).resolve_left hpa)
              refine mem_filter.mpr ⟨mem_image.mpr ⟨z, hzS, rfl⟩, ?_⟩
              rw [normSq_eq] at hnorm ⊢
              have hu_eq : z.1 = p * (z.1 / p) := (Nat.mul_div_cancel' hpu).symm
              have hb_eq : p * (b / p) = b := Nat.mul_div_cancel' hpb
              have hk_eq : p ^ k = p * p ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
              have hmul : p * (a * p * (z.1 / p) ^ 2 + b / p * z.2.natAbs ^ 2) =
                  p * p ^ (k - 1) := by
                calc
                  p * (a * p * (z.1 / p) ^ 2 + b / p * z.2.natAbs ^ 2)
                      = a * (p * (z.1 / p)) ^ 2 + (p * (b / p)) * z.2.natAbs ^ 2 := by ring
                  _ = a * z.1 ^ 2 + b * z.2.natAbs ^ 2 := by rw [← hu_eq, hb_eq]
                  _ = p ^ k := hnorm
                  _ = p * p ^ (k - 1) := hk_eq
              exact mul_left_cancel₀ hp.ne_zero hmul
            · intro z₁ hz₁ z₂ hz₂ heq
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              have hpu : ∀ z ∈ S.filter (fun z => normSq a b z = p ^ k), p ∣ z.1 := by
                intro z hz
                have hnorm := (mem_filter.mp hz).2
                rw [normSq_eq] at hnorm
                have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                rw [← hnorm] at hpk
                have hau : p ∣ a * z.1 ^ 2 :=
                  (Nat.dvd_add_left (dvd_mul_of_dvd_left hpb _)).mp hpk
                exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hau).resolve_left hpa)
              have h1' : z₁.1 = z₂.1 := by
                rw [← Nat.mul_div_cancel' (hpu z₁ hz₁), ← Nat.mul_div_cancel' (hpu z₂ hz₂), h1]
              exact Prod.ext h1' h2
          have ha' : 0 < a * p := Nat.mul_pos ha hp.pos
          have hb' : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb hpb) hp.pos
          exact hcard.trans ((ih (k - 1) (by omega) (a * p) (b / p) ha' hb' S').trans (by omega))
        · set F := S.filter fun z => normSq a b z = p ^ k
          set Fdiv := F.filter fun z => p ∣ z.1
          set Fcop := F.filter fun z => ¬ p ∣ z.1
          have hsplit : F.card = Fdiv.card + Fcop.card := by
            rw [← card_filter_add_card_filter_not (fun z : ℕ × ℤ => p ∣ z.1)]
          have hcop_card : Fcop.card ≤ 8 := by
            have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
            set R := Finset.univ.filter fun r : ZMod (p ^ k) =>
              (a : ZMod (p ^ k)) * r ^ 2 + (b : ZMod (p ^ k)) = 0
            have hmaps : ∀ z ∈ Fcop,
                ((z.1 : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k))⁻¹) ∈ R := by
              intro z hz
              obtain ⟨hzF, hndvd⟩ := mem_filter.mp hz
              have hnorm := (mem_filter.mp hzF).2
              have hpv_ndvd : ¬ p ∣ z.2.natAbs := by
                intro hd
                rw [normSq_eq] at hnorm
                have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                rw [← hnorm] at hpk
                have hau : p ∣ a * z.1 ^ 2 :=
                  (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) b)).mp hpk
                exact hndvd (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hau).resolve_left hpa))
              have hv_unit : IsUnit (z.2 : ZMod (p ^ k)) := by
                have hcop_nat : z.2.natAbs.Coprime (p ^ k) :=
                  (hp.coprime_iff_not_dvd.mpr hpv_ndvd).symm.pow_right k
                have hu_nat : IsUnit (z.2.natAbs : ZMod (p ^ k)) :=
                  (ZMod.isUnit_iff_coprime _ _).mpr hcop_nat
                rcases Int.natAbs_eq z.2 with hpos | hneg
                · rw [hpos]; simpa using hu_nat
                · rw [hneg]; simpa using hu_nat.neg
              have hv_mul_inv : (z.2 : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k))⁻¹ = 1 :=
                ZMod.mul_inv_of_unit _ hv_unit
              have heq_zmod : (a : ZMod (p ^ k)) * (z.1 : ZMod (p ^ k)) ^ 2 +
                  (b : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k)) ^ 2 = 0 := by
                have h : ((a * z.1 ^ 2 + b * z.2.natAbs ^ 2 : ℕ) : ZMod (p ^ k)) = 0 := by
                  rw [← normSq_eq, hnorm, ZMod.natCast_self]
                have hvsq : ((z.2.natAbs ^ 2 : ℕ) : ZMod (p ^ k)) = (z.2 : ZMod (p ^ k)) ^ 2 := by
                  rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
                simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hvsq] using h
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              calc
                (a : ZMod (p ^ k)) * ((z.1 : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k))⁻¹) ^ 2 +
                    (b : ZMod (p ^ k))
                    = ((a : ZMod (p ^ k)) * (z.1 : ZMod (p ^ k)) ^ 2 +
                        (b : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k)) ^ 2) *
                        ((z.2 : ZMod (p ^ k))⁻¹) ^ 2 +
                        (b : ZMod (p ^ k)) * (1 - ((z.2 : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k))⁻¹) ^ 2) := by
                      ring
                _ = 0 * ((z.2 : ZMod (p ^ k))⁻¹) ^ 2 + (b : ZMod (p ^ k)) * (1 - 1 ^ 2) := by
                      rw [heq_zmod, hv_mul_inv]
                _ = 0 := by ring
            calc
              Fcop.card = ∑ r ∈ R, (Fcop.filter fun z =>
                  (z.1 : ZMod (p ^ k)) * (z.2 : ZMod (p ^ k))⁻¹ = r).card := by
                rw [← card_eq_sum_card_fiberwise hmaps]
              _ ≤ ∑ _r ∈ R, 2 := by
                refine sum_le_sum fun r _ => ?_
                refine (card_le_card ?_).trans (fiber_root_card_le ha hb (pow_pos hp.pos k) r S)
                intro z hz
                obtain ⟨hzC, hreq⟩ := mem_filter.mp hz
                obtain ⟨hzF, hndvd⟩ := mem_filter.mp hzC
                obtain ⟨hzS, hnorm⟩ := mem_filter.mp hzF
                have hu_pos : 0 < z.1 := Nat.pos_of_ne_zero fun h => hndvd (by simp [h])
                have hpv_ndvd : ¬ p ∣ z.2.natAbs := by
                  intro hd
                  rw [normSq_eq] at hnorm
                  have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                  rw [← hnorm] at hpk
                  have hau : p ∣ a * z.1 ^ 2 :=
                    (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) b)).mp hpk
                  exact hndvd (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hau).resolve_left hpa))
                have hv_ne : z.2 ≠ 0 := fun h => hpv_ndvd (by simp [h])
                have hv_unit : IsUnit (z.2 : ZMod (p ^ k)) := by
                  have hcop_nat : z.2.natAbs.Coprime (p ^ k) :=
                    (hp.coprime_iff_not_dvd.mpr hpv_ndvd).symm.pow_right k
                  have hu_nat : IsUnit (z.2.natAbs : ZMod (p ^ k)) :=
                    (ZMod.isUnit_iff_coprime _ _).mpr hcop_nat
                  rcases Int.natAbs_eq z.2 with hpos | hneg
                  · rw [hpos]; simpa using hu_nat
                  · rw [hneg]; simpa using hu_nat.neg
                have hrz : (z.1 : ZMod (p ^ k)) = r * (z.2 : ZMod (p ^ k)) := by
                  rw [← hreq, mul_assoc, ZMod.inv_mul_of_unit _ hv_unit, mul_one]
                exact mem_filter.mpr ⟨hzS, hnorm, hu_pos, hv_ne, hrz⟩
              _ = R.card * 2 := by rw [sum_const, smul_eq_mul]
              _ ≤ 4 * 2 := Nat.mul_le_mul_right 2 (sq_roots_card_le hp hk1 hpa hpb)
              _ = 8 := by norm_num
          have hdiv_card : Fdiv.card ≤ 8 * (k - 1) := by
            by_cases hk2 : k < 2
            · have hk_eq1 : k = 1 := by omega
              subst hk_eq1
              have hempty : Fdiv = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                intro z hz
                obtain ⟨hzF, hpu⟩ := mem_filter.mp hz
                have hnorm := (mem_filter.mp hzF).2
                rw [normSq_eq, pow_one] at hnorm
                have hbv : p ∣ b * z.2.natAbs ^ 2 := by
                  have h1 : p ∣ a * z.1 ^ 2 + b * z.2.natAbs ^ 2 := by rw [hnorm]
                  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpu (by decide)) a)).mp h1
                have hpv : p ∣ z.2.natAbs := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hbv).resolve_left hpb)
                have hp2 : p ^ 2 ∣ p := by
                  conv_rhs => rw [← hnorm]
                  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpu 2) a)
                    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpv 2) b)
                have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2
                nlinarith [hp.two_le]
              rw [hempty, card_empty]
            · have hk2' : 2 ≤ k := by omega
              set S' := S.image fun z => (z.1 / p, z.2 / (p : ℤ))
              have hcard : Fdiv.card ≤
                  (S'.filter fun z => normSq a b z = p ^ (k - 2)).card := by
                refine card_le_card_of_injOn (fun z => (z.1 / p, z.2 / (p : ℤ))) ?_ ?_
                · intro z hz
                  obtain ⟨hzF, hpu⟩ := mem_filter.mp hz
                  obtain ⟨hzS, hnorm⟩ := mem_filter.mp hzF
                  have hpv_nat : p ∣ z.2.natAbs := by
                    rw [normSq_eq] at hnorm
                    have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                    rw [← hnorm] at hpk
                    have hbv : p ∣ b * z.2.natAbs ^ 2 :=
                      (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpu (by decide)) a)).mp hpk
                    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hbv).resolve_left hpb)
                  have hpv : (p : ℤ) ∣ z.2 := Int.natCast_dvd.mpr hpv_nat
                  refine mem_filter.mpr ⟨mem_image.mpr ⟨z, hzS, rfl⟩, ?_⟩
                  rw [normSq_eq] at hnorm ⊢
                  have hu_eq : z.1 = p * (z.1 / p) := (Nat.mul_div_cancel' hpu).symm
                  have hv_eq : z.2.natAbs = p * (z.2 / (p : ℤ)).natAbs := by
                    have h1 : z.2 = (p : ℤ) * (z.2 / (p : ℤ)) := (Int.mul_ediv_cancel' hpv).symm
                    simpa [Int.natAbs_mul] using congrArg Int.natAbs h1
                  have hk_eq : p ^ k = p ^ 2 * p ^ (k - 2) := by
                    rw [← pow_add, Nat.add_sub_of_le hk2']
                  have hmul : p ^ 2 * (a * (z.1 / p) ^ 2 + b * (z.2 / (p : ℤ)).natAbs ^ 2) =
                      p ^ 2 * p ^ (k - 2) := by
                    calc
                      p ^ 2 * (a * (z.1 / p) ^ 2 + b * (z.2 / (p : ℤ)).natAbs ^ 2)
                          = a * (p * (z.1 / p)) ^ 2 + b * (p * (z.2 / (p : ℤ)).natAbs) ^ 2 := by ring
                      _ = a * z.1 ^ 2 + b * z.2.natAbs ^ 2 := by rw [← hu_eq, ← hv_eq]
                      _ = p ^ k := hnorm
                      _ = p ^ 2 * p ^ (k - 2) := hk_eq
                  exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) hmul
                · intro z₁ hz₁ z₂ hz₂ heq
                  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
                  have hpu₁ : p ∣ z₁.1 := (mem_filter.mp hz₁).2
                  have hpu₂ : p ∣ z₂.1 := (mem_filter.mp hz₂).2
                  have hpv : ∀ z ∈ Fdiv, (p : ℤ) ∣ z.2 := by
                    intro z hz
                    obtain ⟨hzF, hpu⟩ := mem_filter.mp hz
                    have hnorm := (mem_filter.mp hzF).2
                    rw [normSq_eq] at hnorm
                    have hpk : p ∣ p ^ k := dvd_pow_self p hk0
                    rw [← hnorm] at hpk
                    have hbv : p ∣ b * z.2.natAbs ^ 2 :=
                      (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpu (by decide)) a)).mp hpk
                    exact Int.natCast_dvd.mpr
                      (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hbv).resolve_left hpb))
                  have h1' : z₁.1 = z₂.1 := by
                    rw [← Nat.mul_div_cancel' hpu₁, ← Nat.mul_div_cancel' hpu₂, h1]
                  have h2' : z₁.2 = z₂.2 := by
                    rw [← Int.mul_ediv_cancel' (hpv z₁ hz₁), ← Int.mul_ediv_cancel' (hpv z₂ hz₂), h2]
                  exact Prod.ext h1' h2'
              exact hcard.trans ((ih (k - 2) (by omega) a b ha hb S').trans (by omega))
          omega

theorem fiber_card_prime_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (S : Finset (ℕ × ℤ)) {n : ℕ} (hn : IsPrimePow n) :
    (S.filter fun z => normSq a b z = n).card ≤ 8 * n.divisors.card := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  rw [Nat.divisors_prime_pow hp, card_map, card_range]
  exact fiber_card_prime_pow_aux hp k a b ha hb S

lemma fiber_mass_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hX : 1 ≤ X)
    (S : Finset (ℕ × ℤ)) {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊) :
    (∑ z ∈ S with normSq a b z = n, weight a b z) ≤ 16 * Real.log X ^ 2 := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hn
    have hlog := Real.log_nonneg hX
    have hm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hn' : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le (by linarith))
    have htau : tau n * vonMangoldt n ≤ 2 * Real.log n := tau_mangoldt_le n
    calc
      _ ≤ ∑ _z ∈ S with normSq a b _z = n, Real.log X * vonMangoldt n := by
        refine sum_le_sum fun z hz => ?_
        have hz' := (mem_filter.mp hz).2
        rw [weight, hz']
        refine mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans ?_) hm
        rcases z.1.eq_zero_or_pos with h | h
        · simpa only [h, Nat.cast_zero, Real.log_zero] using hlog
        apply Real.log_le_log (Nat.cast_pos.mpr h)
        exact le_trans (Nat.cast_le.mpr (by rw [normSq_eq] at hz'; nlinarith : z.1 ≤ n)) hn'
      _ ≤ (8 * tau n) * (Real.log X * vonMangoldt n) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold tau
        exact_mod_cast fiber_card_prime_pow ha hb S hpp
      _ = 8 * Real.log X * (tau n * vonMangoldt n) := by ring
      _ ≤ 8 * Real.log X * (2 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact htau.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr hn₁) hn') (by norm_num))
      _ = _ := by ring
  · have hzero : ∑ z ∈ S with normSq a b z = n, weight a b z = 0 := by
      refine sum_eq_zero fun z hz => ?_
      have hz' := (mem_filter.mp hz).2
      rw [weight, hz', vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
    rw [hzero]
    positivity

lemma mass_on_norms {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hX : 1 ≤ X)
    {S : Finset (ℕ × ℤ)} {T : Finset ℕ}
    (hT : T ⊆ Icc 1 ⌊X⌋₊) (h : ∀ z ∈ S, normSq a b z ∈ T) :
    (∑ z ∈ S, weight a b z) ≤ T.card * (16 * Real.log X ^ 2) := by
  rw [← sum_fiberwise_of_maps_to h (weight a b), ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun n hn => fiber_mass_le ha hb hX S (hT hn)

theorem nonunit_mass {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q c : ℕ}
    (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ Real.sqrt X) (hc : ¬ c.Coprime q) :
    mass a b X q c ≤ 48 * Real.log X ^ 3 * Real.sqrt X := by
  let T := Icc 1 q ∪ powers ⌊X⌋₊
  have hsb := sqrt_bounds hx
  have hq' := Nat.le_floor (hqx.trans hsb.2)
  have hT : T ⊆ Icc 1 ⌊X⌋₊ := union_subset (Icc_subset_Icc le_rfl hq') (filter_subset _ _)
  have hm : ∀ z ∈ (pairs a b X q c).filter (fun z => weight a b z ≠ 0), normSq a b z ∈ T := by
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    have hn := normSq_mem ha hz
    by_cases hp : (normSq a b z).Prime
    · have hd : normSq a b z ∣ q := by
        by_contra h
        have hh := hp.coprime_iff_not_dvd.mpr h
        have he : Nat.ModEq q (normSq a b z) c := (mem_pairs.mp hz).2.2.2.2.2
        exact hc (show c.gcd q = 1 by rw [← he.gcd_eq]; exact hh)
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, Nat.le_of_dvd hq hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, (powers_of_weight hw).2, hp⟩)
  have ht : (T.card : ℝ) ≤ 3 * Real.sqrt X * Real.log X := by
    have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
      (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
    refine (Nat.cast_le.mpr (card_union_le (Icc 1 q) (powers ⌊X⌋₊))).trans ?_
    rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel]
    nlinarith [Real.sqrt_nonneg X]
  rw [mass, support_mass]
  refine (mass_on_norms ha hb (by linarith) hT hm).trans ?_
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 16 * Real.log X ^ 2)).trans_eq (by ring)

def retained (a b : ℕ) (X : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  (pairs a b X q c).filter fun z => z.1.Prime ∧ X ^ (3 / 8 : ℝ) < (z.1 : ℝ)

def trimmed (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ retained a b X q c, weight a b z

lemma retained_subset (a b : ℕ) (X : ℝ) (q c : ℕ) :
    retained a b X q c ⊆ pairs a b X q c := filter_subset _ _

lemma trim_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    (((pairs a b X q c \ retained a b X q c).filter (fun z => weight a b z ≠ 0)).card : ℝ) ≤
      9 * Real.log X * X ^ (7 / 8 : ℝ) := by
  let R := ⌊Real.sqrt X⌋₊
  let U := Icc 1 ⌊X ^ (3 / 8 : ℝ)⌋₊ ∪ powers R
  let V := Icc (-(R : ℤ)) (R : ℤ)
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hsb := sqrt_bounds hx
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hsb.1)
  have hR' : (R : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
  have hs : ((pairs a b X q c \ retained a b X q c).filter (fun z => weight a b z ≠ 0)) ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    obtain ⟨hz, he⟩ := mem_sdiff.mp hz
    obtain ⟨hu, hv⟩ := axis_le ha hb hx hz
    change z.2.natAbs ≤ R at hv
    refine mem_product.mpr ⟨?_, mem_Icc.mpr (by omega)⟩
    by_cases hp : z.1.Prime
    · have hle : (z.1 : ℝ) ≤ X ^ (3 / 8 : ℝ) :=
        le_of_not_gt fun h => he (mem_filter.mpr ⟨hz, hp, h⟩)
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_pairs.mp hz).1, Nat.le_floor hle⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_pairs.mp hz).1, hu⟩, (powers_of_weight hn).1, hp⟩)
  have hV : (V.card : ℝ) ≤ 3 * Real.sqrt X := by
    have he : V.card = 2 * R + 1 := by unfold V; rw [Int.card_Icc]; omega
    rw [he]; push_cast; linarith [hsb.1]
  have hU : (U.card : ℝ) ≤ 3 * Real.log X * X ^ (3 / 8 : ℝ) := by
    have hp := powers_le hR hR' hsb.2
    have hsqr : Real.sqrt (Real.sqrt X) ≤ X ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hb' := hp.trans (mul_le_mul_of_nonneg_right hsqr (by positivity))
    have hw : 0 < X ^ (3 / 8 : ℝ) := by positivity
    refine (Nat.cast_le.mpr (card_union_le (Icc 1 ⌊X ^ (3 / 8 : ℝ)⌋₊) (powers R))).trans ?_
    rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel]
    nlinarith only [hb', Nat.floor_le hw.le, mul_nonneg (sub_nonneg.mpr hl) hw.le]
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul hU hV (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show (7 / 8 : ℝ) = 3 / 8 + 1 / 2 by norm_num, Real.rpow_add hx0]
  ring

theorem trim_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |mass a b X q c - trimmed a b X q c| ≤ 9 * Real.log X ^ 3 * X ^ (7 / 8 : ℝ) := by
  rw [mass, trimmed, ← sum_sdiff_eq_sub (retained_subset a b X q c),
    abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg a b z), support_mass]
  refine (sum_le_card_nsmul _ _ (Real.log X ^ 2) fun z hz =>
    weight_le ha (by linarith : 1 ≤ X) (mem_sdiff.mp (mem_filter.mp hz).1).1).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (trim_card ha hb hx hl q c) (sq_nonneg _)).trans_eq (by ring)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
