import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Sieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Transfer
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Phase

open Finset

namespace BilateralAnchor
noncomputable section

/- The CRT induction and truncation estimates here adapt bans_crt, joint_error
and density_costs from PrimeIndexedBilateralCommonAnchor/Sieve.lean.
The two wings are sifted at M and the common step is sifted only at R. -/

private def wingBans (X R p : ℕ) : Finset (ZMod p) :=
  if p ≤ 3 then {0}
  else if p ≤ R then {0, (X : ZMod p) * (6 : ZMod p)⁻¹, -(X : ZMod p) * (6 : ZMod p)⁻¹}
  else {(X : ZMod p) * (6 : ZMod p)⁻¹, -(X : ZMod p) * (6 : ZMod p)⁻¹}

private def wingRate (X R p : ℕ) : ℝ := ((wingBans X R p).card : ℝ) / p

private theorem wing_crt (bad : ∀ p : ℕ, Finset (ZMod p)) (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p)
    (m : ℕ) [NeZero m] (hm : m = ∏ p ∈ T, p) :
    ∃ R : Finset (ZMod m), R.card = ∏ p ∈ T, (bad p).card ∧
      ∀ x : ℕ, (x : ZMod m) ∈ R ↔ ∀ p ∈ T, (x : ZMod p) ∈ bad p := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty] at hm
    subst m
    exact ⟨univ, by simp, by simp only [mem_univ, notMem_empty, false_implies, implies_true]⟩
  | @insert p T hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have ht' (q : ℕ) (hq : q ∈ T) := ht q (mem_insert_of_mem hq)
    let d := ∏ q ∈ T, q
    have hc : Nat.Coprime p d := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp (ht' q hq)).mpr (fun he => hn (he.symm ▸ hq))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero d := ⟨(prod_pos fun q hq => (ht' q hq).pos).ne'⟩
    rw [prod_insert hn] at hm
    subst m
    obtain ⟨R,hr,hr'⟩ := ih ht' d rfl
    let e := ZMod.chineseRemainder hc
    refine ⟨univ.filter (fun x => e x ∈ bad p ×ˢ R), ?_, ?_⟩
    · rw [prod_insert hn, ← hr, ← card_product]
      apply card_equiv e.toEquiv
      intro z
      simp only [mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe]
      rfl
    · intro x
      simp only [mem_filter, mem_univ, true_and, map_natCast, mem_product,
        Prod.fst_natCast, Prod.snd_natCast, hr', forall_mem_insert]

private theorem ioc_residues (H m : ℕ) [NeZero m] (hH : 1 ≤ H) (R : Finset (ZMod m)) :
    |(((Ioc H (2*H)).filter fun u : ℕ => (u : ZMod m) ∈ R).card : ℝ) -
      (Ioc H (2*H)).card * ((R.card : ℝ) / m)| ≤ m := by
  let e := Equiv.subRight (2 : ZMod m)
  have he (u : ℕ) : (u : ZMod m) ∈ R.image e ↔ ((u + 2 : ℕ) : ZMod m) ∈ R := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    constructor
    · intro h
      obtain ⟨v, hv, h'⟩ := mem_image.mp h
      rw [← h']
      simpa [e] using hv
    · intro h
      exact mem_image.mpr ⟨(u : ZMod m) + 2, h, add_sub_cancel_right _ _⟩
  have hcard : (rows (3 * H - 2)).card = (Ioc H (2 * H)).card := by
    rw [rows, Nat.card_Icc, Nat.card_Ioc]
    omega
  have hf : ((rows (3 * H - 2)).filter fun u : ℕ => (u : ZMod m) ∈ R.image e).card =
      ((Ioc H (2 * H)).filter fun u : ℕ => (u : ZMod m) ∈ R).card := by
    refine card_bij (fun u _ => u + 2) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu', hu''⟩ := mem_filter.mp hu
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu'
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, (he u).mp hu''⟩
    · intro u _ v _ huv
      omega
    · intro u hu
      obtain ⟨hu', hu''⟩ := mem_filter.mp hu
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu'
      have h : u - 2 + 2 = u := by omega
      exact ⟨u - 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        (he _).mpr (by rwa [h])⟩, h⟩
  have h := rows_mod (3 * H - 2) m (R.image e)
  rw [hf, hcard, card_image_of_injective R e.injective] at h
  exact h

private theorem wing_error (X H M R k : ℕ) (hH : 1 ≤ H) (hM : 3 ≤ M) :
    ∀ T ∈ (primesTo M).powerset, T.card ≤ k →
    |(((Ioc H (2 * H)).filter fun v : ℕ => ∀ p ∈ T, (v : ZMod p) ∈ wingBans X R p).card : ℝ) -
      (Ioc H (2 * H)).card * ∏ p ∈ T, wingRate X R p| ≤ (M : ℝ)^k := by
  intro T ht htk
  have hsub := mem_powerset.mp ht
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := (mem_filter.mp (hsub h)).2
  let m := ∏ p ∈ T, p
  have hm : m ≤ M ^ k := by
    calc
      _ ≤ ∏ _p ∈ T, M := prod_le_prod (fun p h => (mem_Icc.mp (mem_filter.mp (hsub h)).1).2)
      _ = M ^ T.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) htk
  let _ : NeZero m := ⟨(prod_pos fun p h => (hp p h).pos).ne'⟩
  obtain ⟨A, hA, he⟩ := wing_crt (wingBans X R) T hp m rfl
  have h := ioc_residues H m hH A
  simp_rw [he, hA] at h
  refine le_trans ?_ (show (m : ℝ) ≤ (M : ℝ) ^ k by exact_mod_cast hm)
  simpa only [wingRate, prod_div_distrib, m, Nat.cast_prod] using h

private theorem wing_card (X R p : ℕ) : (wingBans X R p).card ≤ 3 := by
  unfold wingBans
  have hp : ({(X : ZMod p) * (6 : ZMod p)⁻¹, -(X : ZMod p) * (6 : ZMod p)⁻¹} :
      Finset (ZMod p)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  split
  · simp
  split
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right hp 1)
  · exact hp.trans (by decide)

private theorem wing_six {p : ℕ} [Fact p.Prime] (h : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (6 : ZMod p) ≠ 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
  have h₃ : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega)
  exact ⟨h₂, by rw [show (6 : ZMod p) = 2 * 3 by ring]; exact mul_ne_zero h₂ h₃⟩

private theorem wing_comparison (X R p : ℕ) (hp : Nat.Prime p) (hr : 3 ≤ R) :
    (1 - badRate 0 1 p) * ((p : ℝ) / (p - 1 : ℝ)) ≤
      (1 - wingRate X R p) * (if p ≤ R then (p : ℝ) / (p - 1 : ℝ) else 1) := by
  by_cases h : p ≤ 3
  · have hc : (bans 0 1 p).card = 1 := by
      have := hp.two_le
      interval_cases p <;> decide
    rw [badRate, hc, wingRate, wingBans, ite_eq_left h, card_singleton,
      ite_eq_left (h.trans hr)]
  have h5 : 5 ≤ p := by
    by_contra! h'
    have he : p = 4 := by omega
    subst p
    norm_num at hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₂, h₆⟩ := wing_six h5
  have hne : -(6 : ZMod p) ≠ 6 := by
    intro he
    apply mul_ne_zero h₂ h₆
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact he
  have hcard : (bans 0 1 p).card = 3 := by
    simp only [bans, Nat.cast_zero, Nat.cast_one, mul_one, zero_sub, zero_add]
    rw [card_insert_of_notMem (by simp [Ne.symm h₆, Ne.symm (neg_ne_zero.mpr h₆)]),
      card_insert_of_notMem (by simp [hne]), card_singleton]
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have h0 : 0 < (p : ℝ) := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  unfold badRate wingRate
  rw [hcard, Nat.cast_ofNat]
  split
  next =>
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (div_le_div_of_nonneg_right
        (by exact_mod_cast wing_card X R p) h0.le)) (by positivity)
  next hn =>
    have hc : (wingBans X R p).card ≤ 2 := by
      rw [wingBans, ite_eq_right h, ite_eq_right hn]
      exact (card_insert_le _ _).trans (by simp)
    rw [mul_one]
    calc
      _ ≤ 1 - 2 / (p : ℝ) := by field_simp; linarith
      _ ≤ _ := sub_le_sub le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hc) h0.le)

private theorem wing_factor (X M R : ℕ) (hM : 3 ≤ M) (hr : 3 ≤ R) (hrm : R ≤ M) :
    27 / 16 ≤ scaleM R * scaleM M ^ 2 * ∏ p ∈ primesTo M, (1 - wingRate X R p) := by
  let f := fun p : ℕ => (p : ℝ) / (p - 1 : ℝ)
  have hr' : scaleM R = ∏ p ∈ primesTo M, if p ≤ R then f p else 1 := by
    rw [← prod_filter]
    have he : (primesTo M).filter (fun p => p ≤ R) = primesTo R := by
      ext p
      simp only [primesTo, mem_filter, mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩, fun h =>
        ⟨⟨⟨h.1.1,h.1.2.trans hrm⟩,h.2⟩,h.1.2⟩⟩
    rw [he]; rfl
  refine (fixed_step_factor 0 1 M (by decide) hM).trans ?_
  rw [hr', scaleM, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have hpr := (mem_filter.mp hp).2
    let _ : NeZero p := ⟨hpr.ne_zero⟩
    have hpos : 0 < (p : ℝ) - 1 := by
      have h : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      linarith
    have hrate : badRate 0 1 p ≤ 1 :=
      (div_le_one (by exact_mod_cast hpr.pos : (0 : ℝ) < p)).mpr
        (by exact_mod_cast (card_le_univ (bans 0 1 p)).trans_eq (ZMod.card p))
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hrate)
  · intro p hp
    have h := wing_comparison X R p (mem_filter.mp hp).2 hr
    unfold f
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((p : ℝ) / (p - 1 : ℝ)))]

private theorem wing_valid (X R v p : ℕ) (hp : p.Prime)
    (h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (hx : 6 * v ≤ X) (hg : (v : ZMod p) ∉ wingBans X R p) :
    (p ≤ R → (v : ZMod p) ≠ 0) ∧
    ((X - 6 * v : ℕ) : ZMod p) ≠ 0 ∧ ((X + 6 * v : ℕ) : ZMod p) ≠ 0 := by
  rw [Nat.cast_sub hx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  unfold wingBans at hg
  split at hg
  next h =>
    have h6 : (6 : ZMod p) = 0 := by have := hp.two_le; interval_cases p <;> decide
    have hpX : (X : ZMod p) ≠ 0 := by
      have := hp.two_le
      interval_cases p
      · exact h2
      · exact h3
    rw [h6, zero_mul, sub_zero, add_zero]
    exact ⟨fun _ => fun h => hg (mem_singleton.mpr h), hpX, hpX⟩
  next h =>
    have h5 : 5 ≤ p := by
      by_contra! h'
      have he : p = 4 := by omega
      subst p
      norm_num at hp
    let _ : Fact p.Prime := ⟨hp⟩
    have h6 := (wing_six h5).2
    have hgt : (p ≤ R → (v : ZMod p) ≠ 0) ∧
        (v : ZMod p) ≠ (X : ZMod p) * (6 : ZMod p)⁻¹ ∧
        (v : ZMod p) ≠ -(X : ZMod p) * (6 : ZMod p)⁻¹ := by
      split at hg
      next => simp only [mem_insert, mem_singleton, not_or] at hg; exact ⟨fun _ => hg.1, hg.2⟩
      next hn =>
        simp only [mem_insert, mem_singleton, not_or] at hg
        exact ⟨fun h => (hn h).elim, hg⟩
    refine ⟨hgt.1, ?_, ?_⟩
    · intro he
      apply hgt.2.1
      rw [← div_eq_mul_inv, eq_div_iff h6, mul_comm]
      exact (sub_eq_zero.mp he).symm
    · intro he
      apply hgt.2.2
      rw [← div_eq_mul_inv, eq_div_iff h6, mul_comm]
      exact (neg_eq_iff_add_eq_zero.mpr he).symm

private theorem wing_count (X H M R : ℕ) (hs : SieveSize H M) (hr : 3 ≤ R)
    (hrm : R ≤ M) :
    (H : ℝ) / 2 ≤ (scaleM R * scaleM M ^ 2) *
      (((Ioc H (2 * H)).filter fun v : ℕ =>
        ∀ p ∈ primesTo M, (v : ZMod p) ∉ wingBans X R p).card : ℝ) := by
  obtain ⟨hM, k, ho, h₁, h₂⟩ := hs
  let A := scaleM R * scaleM M ^ 2
  have hR' := scaleM_bound R hr
  have hM' := scaleM_bound M hM
  have hR0 := zero_le_one.trans hR'.1
  have hM0 := zero_le_one.trans hM'.1
  have hA : 0 ≤ A := mul_nonneg hR0 (sq_nonneg _)
  have hA' : A ≤ (M : ℝ)^3 := by
    rw [show (M : ℝ)^3 = M * (M : ℝ)^2 by ring]
    exact mul_le_mul (hR'.2.trans (by exact_mod_cast hrm))
      (pow_le_pow_left₀ hM0 hM'.2 2) (sq_nonneg _) (Nat.cast_nonneg _)
  have hH : 1 ≤ H := by
    have h : (1 : ℝ) ≤ (M : ℝ)^(2*k+3) :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ M by omega))
    exact_mod_cast (by linarith only [h, h₂] : (1 : ℝ) ≤ H)
  have hb (p : ℕ) (_hp : p ∈ primesTo M) :
      0 ≤ wingRate X R p ∧ wingRate X R p ≤ 3 / p := by
    unfold wingRate
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (by exact_mod_cast wing_card X R p) (Nat.cast_nonneg _)⟩
  have ht := sieve_trunc (primesTo M) (Ioc H (2 * H))
    (fun p v => (v : ZMod p) ∈ wingBans X R p) (wingRate X R) k ho
    (fun p hp => (hb p hp).1) ((M : ℝ)^k) (by positivity) (wing_error X H M R k hH hM)
  have hc : A * ((∏ p ∈ primesTo M, (1 + 2 * wingRate X R p)) / 2^k) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ A * (M : ℝ)^6 := mul_le_mul_of_nonneg_left (tail_bound M hM _ hb) hA
      _ ≤ (M : ℝ)^3 * (M : ℝ)^6 := mul_le_mul_of_nonneg_right hA' (by positivity)
      _ = (M : ℝ)^9 := by ring
      _ ≤ _ := by linarith
  have he : A * (((primesTo M).powerset.filter fun T => T.card ≤ k).card * (M : ℝ)^k) ≤
      (H : ℝ) / 16 := by
    have hd : ((((primesTo M).powerset.filter fun T => T.card ≤ k).card : ℕ) : ℝ) ≤
        (M : ℝ)^k := by exact_mod_cast subset_bound M k hM
    calc
      _ ≤ (M : ℝ)^3 * ((M : ℝ)^k * (M : ℝ)^k) := mul_le_mul hA'
        (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity) (by positivity)
      _ = (M : ℝ)^(2*k+3) := by rw [two_mul, pow_add, pow_add, mul_comm]
      _ ≤ _ := by linarith
  have hmain : 27 / 16 ≤ A * ∏ p ∈ primesTo M, (1 - wingRate X R p) :=
    wing_factor X M R hM hr hrm
  rw [Nat.card_Ioc, show 2 * H - H = H by omega] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hA)
  linarith only [mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (α := ℝ) H),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) H), he,
    Nat.cast_nonneg (α := ℝ) H]

/-- Sift the step and both symmetric endpoints. The center need only avoid
the prime divisors of the coefficient six. -/
theorem wing_sieve (X H M R : ℕ) (hX : 12 * H ≤ X) (h2 : (X : ZMod 2) ≠ 0)
    (h3 : (X : ZMod 3) ≠ 0) (hs : SieveSize H M) (hr : 3 ≤ R) (hrm : R ≤ M) :
    (H : ℝ) / 2 ≤ ∑ v ∈ Ioc H (2 * H),
      roughWeight R v * roughWeight M (X - 6 * v) * roughWeight M (X + 6 * v) := by
  let G := (Ioc H (2 * H)).filter fun v : ℕ =>
    ∀ p ∈ primesTo M, (v : ZMod p) ∉ wingBans X R p
  let f := fun v => roughWeight R v * roughWeight M (X - 6 * v) * roughWeight M (X + 6 * v)
  have hn (v : ℕ) : 0 ≤ f v :=
    mul_nonneg (mul_nonneg (roughWeight_nonneg hr _) (roughWeight_nonneg hs.1 _))
      (roughWeight_nonneg hs.1 _)
  have he (v : ℕ) (hv : v ∈ G) : f v = scaleM R * scaleM M ^ 2 := by
    obtain ⟨hv', hg⟩ := mem_filter.mp hv
    have hx : 6 * v ≤ X := by have := (mem_Ioc.mp hv').2; omega
    have hgood (p : ℕ) (hp : p ∈ primesTo M) :=
      wing_valid X R v p (mem_filter.mp hp).2 h2 h3 hx (hg p hp)
    have hstep (p : ℕ) (hp : p ∈ primesTo R) : (v : ZMod p) ≠ 0 := by
      obtain ⟨ht, hpr⟩ := mem_filter.mp hp
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      exact (hgood p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans hrm⟩, hpr⟩)).1 hu
    unfold f roughWeight
    rw [ite_eq_left hstep, ite_eq_left (fun p hp => (hgood p hp).2.1),
      ite_eq_left (fun p hp => (hgood p hp).2.2)]
    ring
  refine (wing_count X H M R hs hr hrm).trans ?_
  calc
    _ = ∑ v ∈ G, f v := by
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ Ioc H (2 * H), f v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hn v)

end
end BilateralAnchor

namespace BilateralAnchor

open Filter Finset

private theorem wing_ap_small {C c : ℝ} (hc : 0 < C) (hms : WindowMS C) (hc' : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ 50 * H N →
      (∑ t ∈ range (N / H N + 1), apCost N L 6 (arcWidth N) t) ≤ c / 4 * N := by
  let V := max 1 (4 / c)
  filter_upwards [eventually_height, scale_bounds, scale_tendsto.eventually_ge_atTop 1000,
    scale_tendsto.eventually_ge_atTop (130 * Real.sqrt C), scale_tendsto.eventually_ge_atTop V]
    with N hn hb ht hC hv
  intro L hL
  let T := arcScale N
  obtain ⟨hn, hn2, hh⟩ := hn
  obtain ⟨_, hj, hj', hx, hx', _, _, _, _, _, hH, hs, hjt, hq⟩ := hb
  have hV : 1 ≤ V := le_max_left _ _
  have ht' : 1 ≤ T := by linarith only [ht]
  have hhn : (H N : ℝ) ≤ N := by exact_mod_cast (show H N ≤ N by omega)
  have hd : (6 : ℝ) ≤ T^4 :=
    (by linarith only [ht] : (6 : ℝ) ≤ T).trans (le_self_pow₀ ht' (by decide))
  have hcost := sum_apCost N L 6 (arcWidth N) hL hh hn2 (by omega) hj hj' C hc hms
  push_cast only [Nat.cast_ofNat] at hcost
  have hpay := pay_packet ht hhn hH (by norm_num : (0 : ℝ) ≤ 6) hd (by positivity) hq
    hx hx' (Nat.cast_pos.mpr hj) hjt hs hC hV hv
  have hfactor : 4 / c ≤ V * (6 + 65 * (H N : ℝ) * (T^8 / H N)) :=
    (le_max_right _ _ : 4 / c ≤ V).trans (le_mul_of_one_le_right (by linarith only [hV])
      (by linarith only [show 0 ≤ 65 * (H N : ℝ) * (T^8 / H N) by positivity]))
  have htotal := (mul_le_mul hfactor hcost
    (sum_nonneg fun t _ => apCost_nonneg _ _ _ _ _) ((by positivity : 0 ≤ 4 / c).trans hfactor)).trans hpay
  rw [div_mul_eq_mul_div, div_le_iff₀ hc'] at htotal
  linarith only [htotal, mul_nonneg hc'.le (Nat.cast_nonneg (α := ℝ) N)]

private noncomputable def reflectedRows (N t : ℕ) : Finset ℕ :=
  Icc (N - (t * H N + H N) + 1) (N - t * H N)

private theorem reflected_mem {N t u : ℕ} (hh : 1 ≤ H N)
    (ht : N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3)
    (hu : u ∈ reflectedRows N t) :
    u ∈ rows N ∧ (N - u) / H N = t := by
  rw [add_mul, one_mul] at ht
  obtain ⟨hl, hr⟩ := mem_Icc.mp hu
  have h₁ : t ≤ (N - u) / H N := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have h₂ : (N - u) / H N < t + 1 := (Nat.div_lt_iff_lt_mul hh).mpr (by
    rw [add_mul, one_mul]; omega)
  exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private theorem reflected_lower {N L t j y : ℕ} (hn : 2 ≤ N) (hj : 1 ≤ j)
    (ht : (t + 1) * H N + 2 ≤ 2 * N / 3) (hy : y < 6) (hy' : y.Coprime 6) :
    (H N : ℝ) / 2 - apCost N L 6 j t ≤
      ∑ u ∈ reflectedRows N t with u % 6 = y, w u := by
  rw [add_mul, one_mul] at ht
  have hcard : (reflectedRows N t).card = H N := by
    rw [reflectedRows, Nat.card_Icc]
    omega
  have hsub : reflectedRows N t ⊆ windows N L t := by
    intro u hu
    obtain ⟨hl,hr⟩ := mem_Icc.mp hu
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hr⟩)
  have ha := apCost_spec N L 6 j t 6 y _ _ hn hj (mem_Icc.mpr ⟨by decide, le_rfl⟩) hy hy' hsub
  unfold reflectedRows at hcard ⊢
  rw [hcard, show Nat.totient 6 = 2 by decide, Nat.cast_ofNat] at ha
  linarith only [(abs_le.mp ha).1]

/-- One reduced class modulo six on each selected block gives prime mass
whose reflected centers are coprime to six. -/
theorem wing_mass {C : ℝ} (hc : 0 < C) (hms : WindowMS C) {c : ℝ} (hc' : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : ℕ, 25 * H N < L → L ≤ 50 * H N →
      ∀ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N →
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) →
        ∃ a : ℕ → ℝ, (∀ u, 0 ≤ a u ∧ a u ≤ w u) ∧
          (∀ u ∈ rows N, a u ≠ 0 → (N - u) / H N ∈ S ∧
            ((N - u : ℕ) : ZMod 2) ≠ 0 ∧ ((N - u : ℕ) : ZMod 3) ≠ 0) ∧
          c / 4 * (N : ℝ) ≤ ∑ u ∈ rows N, a u := by
  filter_upwards [eventually_height, scale_bounds, wing_ap_small hc hms hc'] with N hn hb hs
  intro he L _ hL S hS hsize hblocks
  obtain ⟨_, hn2, hh⟩ := hn
  let y := if N % 3 = 1 then 5 else 1
  have hy : y < 6 := by unfold y; split <;> decide
  have hy' : y.Coprime 6 := by unfold y; split <;> decide
  let U := fun t => (reflectedRows N t).filter fun u => u % 6 = y
  let A := S.biUnion U
  have hmem (t : ℕ) (ht : t ∈ S) (u : ℕ) (hu : u ∈ U t) :=
    reflected_mem hh (hblocks t ht) (mem_filter.mp hu).1
  have hsub : A ⊆ rows N := by
    intro u hu
    obtain ⟨t, ht, hut⟩ := mem_biUnion.mp hu
    exact (hmem t ht u hut).1
  have hdis : (S : Set ℕ).PairwiseDisjoint U := by
    intro t ht t' ht' hne
    refine disjoint_left.mpr fun u hu hu' => hne ?_
    exact (hmem t ht u hu).2.symm.trans (hmem t' ht' u hu').2
  let a := fun u => if u ∈ A then w u else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro u
    unfold a
    split <;> simp [w_nonneg]
  · intro u hu ha
    have huA : u ∈ A := by by_contra h; exact ha (ite_eq_right h)
    obtain ⟨t, ht, hut⟩ := mem_biUnion.mp huA
    refine ⟨(hmem t ht u hut).2.symm ▸ ht, ?_⟩
    obtain ⟨m, hm⟩ := he
    have hmod : u % 6 = y := (mem_filter.mp hut).2
    have hu' := (mem_Icc.mp hu).2
    simp only [Ne, ZMod.natCast_eq_zero_iff]
    unfold y at hmod
    split at hmod <;> constructor <;> omega
  · have hbound : (∑ t ∈ S, apCost N L 6 (arcWidth N) t) ≤ c / 4 * N :=
      (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => apCost_nonneg _ _ _ _ _).trans (hs L hL)
    have hsum : (∑ u ∈ rows N, a u) = ∑ t ∈ S, ∑ u ∈ U t, w u := by
      rw [← sum_biUnion hdis, ← sum_subset hsub (fun u _ hu => show a u = 0 from ite_eq_right hu)]
      exact sum_congr rfl fun u hu => ite_eq_left hu
    rw [hsum]
    refine le_trans ?_ (sum_le_sum fun t ht =>
      reflected_lower (L := L) hn2 hb.2.1 (hblocks t ht).2 hy hy')
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [hbound, hsize]

end BilateralAnchor

namespace BilateralAnchor

open Filter Finset

private theorem wing_log_top : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem wing_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  linarith

private theorem wing_exp {N : ℕ} (hn : 2 * H N + 1 ≤ N) :
    expCut N ≤ ⌊Real.exp ((Real.log N)^(1 / 10 : ℝ))⌋₊ :=
  Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_natCast_nonneg _)
    (Real.log_le_log (by positivity) (by exact_mod_cast hn)) (by norm_num)))

/-- Use half the truncation depth of the long-variable sieve to fit inside
the shorter interval of length `H N`. -/
theorem wing_sizes :
    ∀ᶠ N : ℕ in atTop, SieveSize (H N) (longCut N) ∧ expCut N ≤ longCut N := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp wing_log_top
  filter_upwards [eventually_height, expCut_three, wing_log_top.eventually_ge_atTop 6400,
    ht.eventually_ge_atTop 40] with N hn hr hlog hpow
  obtain ⟨hn, hn2, _⟩ := hn
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log N := by linarith
  have hcut : expCut N ≤ longCut N := by
    refine (wing_exp (by omega)).trans (Nat.floor_mono (Real.exp_le_exp.mpr ?_))
    rw [le_div_iff₀ (by norm_num), Real.sqrt_eq_rpow]
    calc
      _ ≤ (Real.log N) ^ (1 / 10 : ℝ) * (Real.log N) ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
  have hM := hr.trans hcut
  have hm : (0 : ℝ) < longCut N := Nat.cast_pos.mpr (by omega)
  let X := Real.sqrt (Real.log N)
  let k := 2 * ⌊X / 2⌋₊ + 1
  have hX : 80 ≤ X := (Real.le_sqrt (by norm_num) hl.le).mpr (by norm_num; exact hlog)
  have hXsq : X^2 = Real.log N := Real.sq_sqrt hl.le
  have hMlog : Real.log (longCut N) ≤ X / 40 :=
    (Real.log_le_log hm (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hklo : X ≤ (k : ℝ) + 1 := by
    unfold k
    push_cast
    linarith only [Nat.lt_floor_add_one (X / 2)]
  have hkhi : ((2*k+3 : ℕ) : ℝ) ≤ 3 * X := by
    unfold k
    push_cast
    linarith only [hX, Nat.floor_le (show 0 ≤ X / 2 by linarith)]
  refine ⟨⟨hM, k, ⟨⌊X / 2⌋₊, rfl⟩, ?_, ?_⟩, hcut⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hklo, hX, hMlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      mul_le_mul_of_nonneg_left wing_log_two (Nat.cast_nonneg (α := ℝ) k)]
  · suffices 16 * (longCut N)^(2*k+3) ≤ H N by exact_mod_cast this
    apply Nat.le_floor
    push_cast
    change _ ≤ (N : ℝ) ^ (1 / 10 : ℝ)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hN]
    calc
      _ ≤ Real.log 16 + (3 * X) * (X / 40) := by
        apply add_le_add_right
        exact (mul_le_mul_of_nonneg_left hMlog (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hkhi (by positivity))
      _ ≤ _ := by
        linarith only [hlog, hXsq, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]

theorem wing_trunc :
    ∀ᶠ N : ℕ in atTop,
      let k := 8 * ⌊(Real.log N)^(1 / 10 : ℝ)⌋₊
      (Real.log N)^4 * (∑ v ∈ Ioc (H N) (2 * H N),
        |roughWeight (expCut N) v - truncWeight (expCut N) k v|) ≤ (H N : ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp wing_log_top
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [eventually_height, expCut_three, wing_log_top.eventually_ge_atTop 1,
    ht.eventually_ge_atTop 100, wing_log_top.eventually hsmall] with N hn hr hx hy hsm
  let X := Real.log N
  let Y := X ^ (1 / 10 : ℝ)
  let k := 8 * ⌊Y⌋₊
  change 1 ≤ X at hx
  change 100 ≤ Y at hy
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have hr' : (0 : ℝ) < expCut N := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log X ≤ 1 / 10 * Y := by
    change ‖Real.log X‖ ≤ 1 / 10 * ‖Y‖ at hsm
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hx),
      Real.norm_of_nonneg (by linarith only [hy] : 0 ≤ Y)] using hsm
  have hlogr : Real.log (expCut N) ≤ Y := by
    have hb := wing_exp (N := N) (by have := hn.1; omega)
    have hb' : (expCut N : ℝ) ≤ (⌊Real.exp Y⌋₊ : ℝ) := by exact_mod_cast hb
    exact (Real.log_le_log hr' (hb'.trans (Nat.floor_le (Real.exp_pos _).le))).trans_eq (Real.log_exp _)
  have hk : 8 * Y < (k : ℝ) + 8 := by
    unfold k
    push_cast
    linarith only [Nat.lt_floor_add_one Y]
  have hsave : 2 * (expCut N : ℝ)^3 * X^4 ≤ (2 : ℝ)^k := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hlogr, hlog, hk, hy, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_of_nonneg_left wing_log_two (Nat.cast_nonneg (α := ℝ) k)]
  refine (mul_le_mul_of_nonneg_left (trunc_error (expCut N) k (H N) hr)
    (show 0 ≤ X^4 by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ = (H N : ℝ) * (2 * (expCut N : ℝ)^3 * X^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsave (Nat.cast_nonneg _)

end BilateralAnchor
