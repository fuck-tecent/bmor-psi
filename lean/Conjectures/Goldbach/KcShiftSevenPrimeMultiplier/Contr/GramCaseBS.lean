import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.GramCaseAS
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr.ShortRect

/-! Case B of Lemma C.4 in Appendix C. -/

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC Classical KcThm16.LatticeStrip KcThm16.ShortRect

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-! ## Section 1: Elementary numeric & interval-covering helpers for Case B -/

private theorem sqrt3_gt_three_halves : (3 : ℝ) / 2 < Real.sqrt 3 := by
  have h1 : ((3 : ℝ) / 2) ^ 2 < (Real.sqrt 3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

private theorem two_pow_900_rpow_ge {Y : ℝ} (hY : (2 : ℝ) ^ (900 : ℕ) ≤ Y) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} (hm : (m : ℝ) ≤ 900 * a) : (2 : ℝ) ^ m ≤ Y ^ a := by
  calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    _ ≤ (2 : ℝ) ^ (900 * a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    _ = ((2 : ℝ) ^ ((900 : ℕ) : ℝ)) ^ a := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    _ = ((2 : ℝ) ^ (900 : ℕ)) ^ a := by rw [Real.rpow_natCast]
    _ ≤ Y ^ a := Real.rpow_le_rpow (by positivity) hY ha

private theorem four_rpow_13_100_le_two : (4 : ℝ) ^ ((13 : ℝ) / 100) ≤ 2 := by
  have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (show (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) by norm_num) (by norm_num : (0 : ℝ) ≤ 13 / 100)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
  exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq
    (Real.rpow_one 2))

private theorem sixteen_rpow_small_le_two {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ (1 : ℝ) / 4) :
    (16 : ℝ) ^ e ≤ 2 := by
  have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16)
    (show (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num) he0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
  exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; linarith)).trans_eq
    (Real.rpow_one 2))

/-- Covering an integer finset `S` whose elements satisfy `a ≤ x ≤ b` by blocks of width `L ≥ 1`. -/
private theorem cover_by_blocks {α : Type*} (S : Finset α) (fst : α → ℤ) {a b : ℤ} {L : ℕ}
    (hL : 1 ≤ L) (hS : ∀ x ∈ S, a ≤ fst x ∧ fst x ≤ b) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ t : ℕ, ((S.filter fun x =>
        a + (t : ℤ) * (L : ℤ) ≤ fst x ∧ fst x ≤ a + (t : ℤ) * (L : ℤ) + (L : ℤ)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ (1 + max 0 ((b : ℝ) - (a : ℝ)) / (L : ℝ)) * B := by
  by_cases hSe : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hSe
    have hab : a ≤ b := (hS x₀ hx₀).1.trans (hS x₀ hx₀).2
    let K : ℕ := (b - a).toNat / L + 1
    let blk : ℕ → Finset α := fun t =>
      S.filter fun x => a + (t : ℤ) * (L : ℤ) ≤ fst x ∧ fst x ≤ a + (t : ℤ) * (L : ℤ) + (L : ℤ)
    have hcov : S ⊆ (Finset.range K).biUnion blk := by
      intro x hx
      obtain ⟨hax, hxb⟩ := hS x hx
      let t : ℕ := (fst x - a).toNat / L
      have htK : t < K := by
        dsimp only [t, K]
        have hle : (fst x - a).toNat ≤ (b - a).toNat := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htK, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
      · have h1 : t * L ≤ (fst x - a).toNat := Nat.div_mul_le_self _ L
        have h1Z : (t : ℤ) * (L : ℤ) ≤ fst x - a := by omega
        omega
      · have h2 : (fst x - a).toNat < (t + 1) * L := by
          have := Nat.lt_div_mul_add (a := (fst x - a).toNat) (b := L) (by omega)
          dsimp only [t]; linarith
        have h2Z : ((fst x - a).toNat : ℤ) < (((t + 1) * L : ℕ) : ℤ) := by exact_mod_cast h2
        push_cast at h2Z
        have hto : ((fst x - a).toNat : ℤ) = fst x - a := Int.toNat_of_nonneg (by omega)
        linarith only [h2Z, hto]
    have hcard_nat : S.card ≤ ∑ t ∈ Finset.range K, (blk t).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hcard_R : (S.card : ℝ) ≤ (K : ℝ) * B := by
      calc (S.card : ℝ) ≤ ∑ t ∈ Finset.range K, ((blk t).card : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ∑ _t ∈ Finset.range K, B := Finset.sum_le_sum fun t _ => hblock t
        _ = (K : ℝ) * B := by simp
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hK_le : (K : ℝ) ≤ 1 + max 0 ((b : ℝ) - (a : ℝ)) / (L : ℝ) := by
      rw [max_eq_right (by exact_mod_cast sub_nonneg.mpr hab : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ))]
      have hdiv : (((b - a).toNat / L : ℕ) : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (L : ℝ) := by
        rw [le_div_iff₀ hLpos]
        have h1 : (b - a).toNat / L * L ≤ (b - a).toNat := Nat.div_mul_le_self _ L
        have h2 : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
        have h3 : (((b - a).toNat / L * L : ℕ) : ℤ) ≤ b - a := by omega
        have h3R : ((((b - a).toNat / L * L : ℕ) : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := Int.cast_le.mpr h3
        push_cast at h3R; exact h3R
      dsimp only [K]; push_cast; linarith
    exact hcard_R.trans (mul_le_mul_of_nonneg_right hK_le hB)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSe, Finset.card_empty, Nat.cast_zero]; positivity

/-! ## Section 2: Per-slice short-rectangle bound in Case B (Section C.7) -/

set_option maxHeartbeats 1600000 in
/-- For a fixed non-exceptional slice `(s, ξ)` in Case B, apply `ShortRect.short_rect_congruences`
to blocks of length `⌊Q^(1/250)⌋₊` covering `I_{s,ξ}`. -/
private theorem gram_diff_top_slice_le
    (n : P.Memory) (r : ↥P.states × ℕ) (b' e p_e p' q : ℕ) (c : ℤ) (s : ℕ) (ξ : ℤ)
    (hH : 4 ≤ P.H) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (Q₀ : ℕ) (C_sr : ℝ) (hC_sr : 0 < C_sr)
    (hSR : ∀ (Q : ℕ), Q₀ ≤ Q → Squarefree Q →
      ∀ (S : Finset (ℤ × ℤ)),
        (∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b) →
        (∃ n₀ : ℤ, ∀ a ∈ S, (n₀ : ℝ) ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ (n₀ : ℝ) + (Q : ℝ) ^ ((1 : ℝ) / 250)) →
        (∃ y₀ : ℤ, ∀ a ∈ S, (y₀ : ℝ) ≤ (a.2 : ℝ) ∧ (a.2 : ℝ) ≤ (y₀ : ℝ) + (Q : ℝ) ^ ((87 : ℝ) / 100)) →
        (∀ ℓ ∈ Q.primeFactors,
          ∃ a₁ a₀ b₁ b₀ : ℤ,
            (¬ ((ℓ : ℤ) ∣ a₁ ∧ (ℓ : ℤ) ∣ a₀ ∧ (ℓ : ℤ) ∣ b₁ ∧ (ℓ : ℤ) ∣ b₀)) ∧
            ∀ z ∈ S, (ℓ : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) →
        (∃ p ∈ Q.primeFactors, 2 * (Q : ℝ) ^ ((1 : ℝ) / 250) < (p : ℝ) ∧
          ∃ a₁ a₀ b₁ b₀ : ℤ,
            ¬ ((p : ℤ) ∣ a₁) ∧
            ¬ ((p : ℤ) ∣ (a₁ * b₀ - a₀ * b₁)) ∧
            ∀ z ∈ S, (p : ℤ) ∣ ((a₁ * z.1 + a₀) * z.2 - (b₁ * z.1 + b₀))) →
        (S.card : ℝ) ≤ C_sr * (Q : ℝ) ^ ((1 : ℝ) / 4000))
    (hYbig : (2 : ℝ) ^ (900 : ℕ) ≤ (P.Y : ℝ)) (hQ₀Y : Q₀ ≤ P.Y)
    (G : Finset (↥P.states × (↥P.states × ℕ)))
    (hGdef : G = (P.gramPairs n r).filter fun cr' =>
      cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e)
    (he_pos : 0 < e) (hge_eq : (r.2 / e) * e = r.2)
    (hg_eq_of : ∀ cr' ∈ G, r.2.gcd cr'.2.2 = r.2 / e)
    (hpe_prime : p_e.Prime) (hpe_dvd_e : p_e ∣ e) (hpe_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (p_e : ℝ))
    (hp'_prime : p'.Prime) (hp'_dvd_b' : p' ∣ b') (hp'_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (p' : ℝ))
    (hcop_qc : Nat.Coprime q c.natAbs)
    (hq_lo : (3 : ℝ) / 8 * (P.Y : ℝ) ^ ((49 : ℝ) / 100) ≤ (q : ℝ))
    (hq_hi : (q : ℝ) ≤ (8 : ℝ) / 3 * (P.Y : ℝ) ^ ((51 : ℝ) / 100))
    (hqa_c : |(q : ℝ) * ((r.2 : ℝ) * rrel P.r r.1.val.1) - (c : ℝ)| ≤
      (8 : ℝ) / 3 * (P.Y : ℝ) ^ (-(49 : ℝ) / 100))
    (hpe_ndvd_c : ¬ ((p_e : ℤ) ∣ c))
    (hnot_exc1 : ¬ ((p_e : ℤ) ∣ ξ + c * ((r.1.val.2 / r.2 : ℕ) : ℤ)))
    (hnot_exc2 : ¬ ((p' : ℤ) ∣ ξ))
    (V_slice : Finset (ℕ × ℕ × ℤ))
    (hV_sub : V_slice ⊆ (G.image fun cr' =>
        (cr'.2.2 / (r.2 / e), (cr'.1.val.2 / cr'.2.2) / e, coord r.1.val.1 cr'.1.val.1)).filter
      fun t => t.2.1 = s ∧ (q : ℤ) * t.2.2 + c * ((t.1 : ℤ) * (t.2.1 : ℤ) - ((r.1.val.2 / r.2 : ℕ) : ℤ)) = ξ)
    (e'₀ : ℕ) (x₀ : ℤ)
    (hbase : (q : ℤ) * x₀ + c * ((e'₀ : ℤ) * (s : ℤ) - ((r.1.val.2 / r.2 : ℕ) : ℤ)) = ξ)
    (I_sξ : Finset ℤ)
    (hI_mem : ∀ t ∈ V_slice, (((t.1 : ℤ) - (e'₀ : ℤ)) / ((q / q.gcd s : ℕ) : ℤ)) ∈ I_sξ)
    (hI_conv : ∀ x ∈ I_sξ, ∀ y ∈ I_sξ, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ I_sξ) :
    (V_slice.card : ℝ) ≤
      (1 + 2 * (I_sξ.card : ℝ) / ((e * p' : ℕ) : ℝ) ^ ((1 : ℝ) / 250)) *
        (C_sr * ((e * p' : ℕ) : ℝ) ^ ((1 : ℝ) / 4000)) := by
  by_cases hVe : V_slice.Nonempty
  · set w : Point := r.1.val.1
    set d : ℕ := r.2
    set b : ℕ := r.1.val.2 / d
    set g : ℕ := d / e
    set Q : ℕ := e * p'
    set κ : ℕ := q.gcd s
    set q₁ : ℕ := q / κ
    set s₁ : ℕ := s / κ
    have hs : 0 < P.s := by linarith [sc.sRange.1]
    have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hw_prim := (P.state_props r.1.property).1
    have hws := P.wbox_tau_mem (P.state_props r.1.property).2.2.1
    have hq_pos : 0 < q := by
      have h1 : (1 : ℝ) < (q : ℝ) := by
        have hY49 : (2 : ℝ) ^ (4 : ℕ) ≤ (P.Y : ℝ) ^ ((49 : ℝ) / 100) :=
          two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
        norm_num at hY49; linarith
      exact_mod_cast (by linarith : (0 : ℝ) < (q : ℝ))
    have hκ_pos : 0 < κ := Nat.gcd_pos_of_pos_left s hq_pos
    have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q s)) hκ_pos
    have hq₁_ne : (q₁ : ℤ) ≠ 0 := by exact_mod_cast (by omega : q₁ ≠ 0)
    have hκq₁ : κ * q₁ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q s)
    have hκs₁ : κ * s₁ = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right q s)
    have hcop_q₁s₁ : Nat.Coprime q₁ s₁ := Nat.coprime_div_gcd_div_gcd hκ_pos
    have hcop_q₁c : Nat.Coprime q₁ c.natAbs := hcop_qc.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q s))
    -- Pick one witness per triple t ∈ V_slice
    let tripleOf : ↥P.states × (↥P.states × ℕ) → ℕ × ℕ × ℤ :=
      fun cr' => (cr'.2.2 / g, (cr'.1.val.2 / cr'.2.2) / e, coord w cr'.1.val.1)
    have hwit_ex : ∀ t : ℕ × ℕ × ℤ, t ∈ V_slice → ∃ cr' ∈ G, tripleOf cr' = t := by
      intro t ht
      obtain ⟨cr', hcr', htr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hV_sub ht)).1
      exact ⟨cr', hcr', htr⟩
    obtain ⟨t₀, ht₀⟩ := hVe
    obtain ⟨cr₀, hcr₀G, htr₀⟩ := hwit_ex t₀ ht₀
    obtain ⟨hcr₀m, hne0, hb'0, he0⟩ := Finset.mem_filter.mp (hGdef ▸ hcr₀G)
    obtain ⟨_, hlr0, hlr0'⟩ := P.mem_gramPairs.mp hcr₀m
    have hfr0' := P.rowColLive_data hH hlr0'
    have hd0 := P.diff_shared_data hH hs hlr0 hlr0' hne0
    have hgeq0 := hg_eq_of cr₀ hcr₀G
    have he_sqf : Squarefree e := he0 ▸ hd0.hsq_e
    have he_le4Y : e ≤ 4 * P.Y := by
      have h1 : e ∣ cr₀.1.val.2 / cr₀.2.2 := he0 ▸ hd0.he_dvd_a'
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0'.ha_mem).1).2
      have h3 : 0 < cr₀.1.val.2 / cr₀.2.2 := Nat.pos_of_ne_zero fun h => by
        have hv : cr₀.1.val.2 = (cr₀.1.val.2 / cr₀.2.2) * cr₀.2.2 := hfr0'.hv_eq
        rw [h, zero_mul] at hv; exact (P.state_props cr₀.1.property).2.1 hv
      exact (Nat.le_of_dvd h3 h1).trans h2
    have hp'_le4Y : p' ≤ 4 * P.Y := by
      have h2 : b' ≤ 4 * P.Y := hb'0 ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0'.hb_mem).1).2
      have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h => by
        have hu : cr₀.2.1.val.2 = b' * cr₀.2.2 := hb'0 ▸ hfr0'.hu_eq
        rw [h, zero_mul] at hu; exact (P.state_props cr₀.2.1.property).2.1 hu
      exact (Nat.le_of_dvd hb'_pos hp'_dvd_b').trans h2
    have hcop_eb' : Nat.Coprime e b' := by have := hd0.hcop_eb'; rwa [he0, hb'0] at this
    have hcop_ep' : Nat.Coprime e p' := hcop_eb'.coprime_dvd_right hp'_dvd_b'
    have hQ_sqf : Squarefree Q := Nat.squarefree_mul_iff.mpr ⟨hcop_ep', he_sqf, hp'_prime.squarefree⟩
    have hQ_ne0 : Q ≠ 0 := hQ_sqf.ne_zero
    have he_gt_Y34 : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (e : ℝ) :=
      hpe_gt.trans_le (by exact_mod_cast Nat.le_of_dvd he_pos hpe_dvd_e)
    have hQ_gt_Y32 : (P.Y : ℝ) ^ ((3 : ℝ) / 2) < (Q : ℝ) := by
      have hmul : (P.Y : ℝ) ^ ((3 : ℝ) / 4) * (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (e : ℝ) * (p' : ℝ) :=
        mul_lt_mul'' he_gt_Y34 hp'_gt (by positivity) (by positivity)
      rw [← Real.rpow_add hYpos, show (3 : ℝ) / 4 + 3 / 4 = 3 / 2 by norm_num] at hmul
      simpa [Q] using hmul
    have hQ_le_16Y2 : (Q : ℝ) ≤ 16 * (P.Y : ℝ) ^ (2 : ℕ) := by
      have h1 : (e : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast he_le4Y
      have h2 : (p' : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast hp'_le4Y
      have hQeq : (Q : ℝ) = (e : ℝ) * (p' : ℝ) := by simp [Q]
      nlinarith only [hQeq, h1, h2, Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) p']
    have hQ₀_le_Q : Q₀ ≤ Q := by
      have hY_le_Q : (P.Y : ℝ) ≤ (Q : ℝ) := by
        have h1 : (P.Y : ℝ) ^ (1 : ℝ) ≤ (P.Y : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        rw [Real.rpow_one] at h1; linarith only [h1, hQ_gt_Y32]
      exact hQ₀Y.trans (by exact_mod_cast hY_le_Q)
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQ_250_ge2 : (2 : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := by
      have h1 : (P.Y : ℝ) ^ ((3 : ℝ) / 500) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := by
        calc (P.Y : ℝ) ^ ((3 : ℝ) / 500) = ((P.Y : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 250) := by
              rw [← Real.rpow_mul hYpos.le, show ((3 : ℝ) / 2) * ((1 : ℝ) / 250) = (3 : ℝ) / 500 by norm_num]
          _ ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := Real.rpow_le_rpow (by positivity) hQ_gt_Y32.le (by norm_num)
      have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (P.Y : ℝ) ^ ((3 : ℝ) / 500) :=
        two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
      simp only [pow_one] at h2; linarith only [h1, h2]
    -- Key divisibility / non-divisibility facts for p_e and p'
    have hcop_es : Nat.Coprime e s := by
      have h1 := hd0.hcop_es
      have hs0 : (cr₀.1.val.2 / cr₀.2.2) / e = s := by
        have h2 := (Finset.mem_filter.mp (hV_sub ht₀)).2.1
        have h3 := congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr₀
        dsimp only [tripleOf] at h3; rw [h3, h2]
      rwa [he0, hs0] at h1
    have hpe_ndvd_s₁ : ¬ p_e ∣ s₁ := fun h =>
      hpe_prime.not_dvd_one (hcop_es ▸ Nat.dvd_gcd hpe_dvd_e (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q s))))
    have hpe_ndvd_b' : ¬ p_e ∣ b' := fun h =>
      hpe_prime.not_dvd_one (hcop_eb' ▸ Nat.dvd_gcd hpe_dvd_e h)
    have hq_lt_p' : q < p' := by
      have hY24 : (2 : ℝ) ^ (2 : ℕ) ≤ (P.Y : ℝ) ^ ((24 : ℝ) / 100) :=
        two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
      have hmul : (8 : ℝ) / 3 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) ≤ (P.Y : ℝ) ^ ((3 : ℝ) / 4) := by
        have h1 : (P.Y : ℝ) ^ ((24 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) = (P.Y : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hYpos, show (24 : ℝ) / 100 + (51 : ℝ) / 100 = (3 : ℝ) / 4 by norm_num]
        norm_num at hY24
        nlinarith only [hY24, h1, Real.rpow_pos_of_pos hYpos ((51 : ℝ) / 100)]
      exact_mod_cast (hq_hi.trans_lt (hmul.trans_lt hp'_gt))
    have hp'_ndvd_q : ¬ p' ∣ q := fun h => by have := Nat.le_of_dvd hq_pos h; omega
    have hp'_ndvd_q₁ : ¬ p' ∣ q₁ := fun h => hp'_ndvd_q (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q s)))
    have hp'_ndvd_e : ¬ p' ∣ e := fun h => hp'_prime.not_dvd_one (hcop_ep' ▸ Nat.dvd_gcd h dvd_rfl)
    have hp'_ndvd_g : ¬ p' ∣ g := by
      have hg_dvd : r.2.gcd cr₀.2.2 ∣ cr₀.1.val.2 := by
        rw [hd0.hc'_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      have hcop_b'g : Nat.Coprime b' g := by
        have h1 := hfr0'.hcop_bv.coprime_dvd_right hg_dvd
        rwa [hb'0, show r.2.gcd cr₀.2.2 = g from hgeq0] at h1
      exact fun h => hp'_prime.not_dvd_one (hcop_b'g ▸ Nat.dvd_gcd hp'_dvd_b' h)
    have hp'_ndvd_s : ¬ p' ∣ s := by
      have hs0 : (cr₀.1.val.2 / cr₀.2.2) / e = s := by
        have h2 := (Finset.mem_filter.mp (hV_sub ht₀)).2.1
        have h3 := congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr₀
        dsimp only [tripleOf] at h3; rw [h3, h2]
      have hs_dvd : s ∣ cr₀.1.val.2 := by
        rw [hd0.hc'_eq, show r.2 / r.2.gcd cr₀.2.2 = e from he0, hs0]
        exact dvd_mul_left _ _
      have hcop_b's : Nat.Coprime b' s := by
        have h1 := hfr0'.hcop_bv.coprime_dvd_right hs_dvd
        rwa [hb'0] at h1
      exact fun h => hp'_prime.not_dvd_one (hcop_b's ▸ Nat.dvd_gcd hp'_dvd_b' h)
    -- Fixed projective line at p'
    let : Fact p'.Prime := ⟨hp'_prime⟩
    let l' : Option (ZMod p') := line p' cr₀.2.1.val.1
    have hline_all : ∀ cr' ∈ G, line p' cr'.2.1.val.1 = l' := by
      intro cr' hcr'
      obtain ⟨hcr'm, _, hb'e, _⟩ := Finset.mem_filter.mp (hGdef ▸ hcr')
      have hfr' := P.rowColLive_data hH (P.mem_gramPairs.mp hcr'm).2.2
      have hp'_mem : p' ∈ b'.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp'_prime, hp'_dvd_b', by
          intro h0; have := hp'_gt; rw [h0] at hp'_dvd_b'
          have hu : cr₀.2.1.val.2 = b' * cr₀.2.2 := hb'0 ▸ hfr0'.hu_eq
          rw [h0, zero_mul] at hu; exact (P.state_props cr₀.2.1.property).2.1 hu⟩
      have h1 := (hfr'.hlines p' (hb'e.symm ▸ hp'_mem)).1
      have h0 := (hfr0'.hlines p' (hb'0.symm ▸ hp'_mem)).1
      exact Option.some.inj (h1.symm.trans h0)
    let γ₁ : ℤ := frameGamma1 w p' l'
    let γ₂ : ℤ := frameGamma2 w g p' l'
    let γ₃ : ℤ := (q : ℤ) * (e : ℤ) * γ₂ - c * γ₁
    have hγ_nz : ¬ ((p' : ℤ) ∣ γ₁ ∧ (p' : ℤ) ∣ γ₂) :=
      frameGamma_not_both_dvd hp'_prime hw_prim hp'_ndvd_g l'
    -- Define the parameterization (n_of t, υ_of t) on V_slice
    let wit : (ℕ × ℕ × ℤ) → ↥P.states × (↥P.states × ℕ) :=
      fun t => if h : t ∈ V_slice then Classical.choose (hwit_ex t h) else cr₀
    have hwit_spec : ∀ t (ht : t ∈ V_slice), wit t ∈ G ∧ tripleOf (wit t) = t := by
      intro t ht; simp only [wit, dif_pos ht]; exact Classical.choose_spec (hwit_ex t ht)
    let n_of : (ℕ × ℕ × ℤ) → ℤ := fun t => ((t.1 : ℤ) - (e'₀ : ℤ)) / (q₁ : ℤ)
    let υ_of : (ℕ × ℕ × ℤ) → ℤ := fun t =>
      (q : ℤ) * (e : ℤ) * coord w (wit t).2.1.val.1 + c * (det w (wit t).2.1.val.1 / (g : ℤ))
    have hparam : ∀ t ∈ V_slice,
        (t.1 : ℤ) = (e'₀ : ℤ) + (q₁ : ℤ) * n_of t ∧
        t.2.2 = x₀ - c * (s₁ : ℤ) * n_of t := by
      intro t ht
      obtain ⟨hs_eq, hξ_eq⟩ := (Finset.mem_filter.mp (hV_sub ht)).2
      rw [hs_eq] at hξ_eq
      have hdiff : (q : ℤ) * (t.2.2 - x₀) + c * (s : ℤ) * ((t.1 : ℤ) - (e'₀ : ℤ)) = 0 := by
        linear_combination hξ_eq - hbase
      have hκZ : (κ : ℤ) ≠ 0 := by exact_mod_cast hκ_pos.ne'
      have hqZ : (q : ℤ) = (κ : ℤ) * (q₁ : ℤ) := by exact_mod_cast hκq₁.symm
      have hsZ : (s : ℤ) = (κ : ℤ) * (s₁ : ℤ) := by exact_mod_cast hκs₁.symm
      have hdiff1 : (q₁ : ℤ) * (t.2.2 - x₀) + (c * (s₁ : ℤ)) * ((t.1 : ℤ) - (e'₀ : ℤ)) = 0 := by
        apply mul_left_cancel₀ hκZ; rw [mul_zero]; rw [hqZ, hsZ] at hdiff; linear_combination hdiff
      have hcopZ : IsCoprime (q₁ : ℤ) (c * (s₁ : ℤ)) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have hc : Nat.Coprime q₁ (c.natAbs * s₁) := hcop_q₁c.mul_right hcop_q₁s₁
        simpa [Int.gcd, Int.natAbs_mul] using hc
      have hdvd : (q₁ : ℤ) ∣ (t.1 : ℤ) - (e'₀ : ℤ) :=
        hcopZ.dvd_of_dvd_mul_left ⟨-(t.2.2 - x₀), by linear_combination hdiff1⟩
      have he'_eq : (t.1 : ℤ) = (e'₀ : ℤ) + (q₁ : ℤ) * n_of t := by
        have := Int.mul_ediv_cancel' hdvd; dsimp only [n_of]; linarith only [this]
      have hx_eq : t.2.2 = x₀ - c * (s₁ : ℤ) * n_of t := by
        apply mul_left_cancel₀ hq₁_ne
        rw [he'_eq] at hdiff1; linear_combination hdiff1
      exact ⟨he'_eq, hx_eq⟩
    -- Bounds on υ_of t
    have hυ_bound : ∀ t ∈ V_slice, |(υ_of t : ℝ)| ≤ 430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
      intro t ht
      obtain ⟨hcrG, _⟩ := hwit_spec t ht
      obtain ⟨hcrm, hne, _, he_eq⟩ := Finset.mem_filter.mp (hGdef ▸ hcrG)
      obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcrm
      have hd' := P.diff_shared_data hH hs hlr hlr' hne
      have hgeq := hg_eq_of (wit t) hcrG
      have hgd : (g : ℤ) ∣ det w (wit t).2.1.val.1 := hgeq ▸ hd'.hgd_wz
      have hzs := P.wbox_tau_mem (P.state_props (wit t).2.1.property).2.2.1
      have htz_eq := (frame_tau_ratio hs hw_prim hws hzs hgd).1
      have htz_bd := (frame_tau_ratio hs hw_prim hws hzs hgd).2
      have hu_lt : |((det w (wit t).2.1.val.1 / (g : ℤ) : ℤ) : ℝ)| ≤ 144 * (e : ℝ) * (P.Y : ℝ) := by
        have hult := hd'.hu_lt
        have her : r.2 / r.2.gcd (wit t).2.2 = e := he_eq
        have hgr : r.2.gcd (wit t).2.2 = g := hgeq
        rw [her, hgr] at hult; exact_mod_cast hult.le
      have hd_geR : (d : ℝ) = (g : ℝ) * (e : ℝ) := by exact_mod_cast hge_eq.symm
      set uR : ℝ := ((det w (wit t).2.1.val.1 / (g : ℤ) : ℤ) : ℝ)
      set jR : ℝ := (coord w (wit t).2.1.val.1 : ℝ)
      set τz : ℝ := tau P.r (wit t).2.1.val.1 / tau P.r w
      have hυR : (υ_of t : ℝ) = (q : ℝ) * (e : ℝ) * τz -
          ((q : ℝ) * ((d : ℝ) * rrel P.r w) - (c : ℝ)) * uR := by
        have h1 : (e : ℝ) * τz = (e : ℝ) * jR + uR * ((d : ℝ) * rrel P.r w) := by
          rw [← htz_eq, hd_geR]; ring
        have hcast : (υ_of t : ℝ) = (q : ℝ) * (e : ℝ) * jR + (c : ℝ) * uR := by
          dsimp only [υ_of, jR, uR]; push_cast; ring
        rw [hcast]; linear_combination -(q : ℝ) * h1
      have hτz_nn : 0 ≤ τz := by linarith only [htz_bd.1, htz_eq]
      have hτz_le16 : τz ≤ 16 := by linarith only [htz_bd.2, htz_eq]
      have hpow : (P.Y : ℝ) ^ (-(49 : ℝ) / 100) * (P.Y : ℝ) = (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        conv_lhs => rhs; rw [← Real.rpow_one (P.Y : ℝ)]
        rw [← Real.rpow_add hYpos, show -(49 : ℝ) / 100 + 1 = (51 : ℝ) / 100 by norm_num]
      have hterm1 : |(q : ℝ) * (e : ℝ) * τz| ≤ (128 : ℝ) / 3 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        rw [abs_of_nonneg (by positivity)]
        have : (q : ℝ) * (e : ℝ) * τz ≤ ((8 : ℝ) / 3 * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) * (e : ℝ) * 16 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq_hi (Nat.cast_nonneg e)) hτz_le16 hτz_nn (by positivity)
        linarith only [this]
      have hterm2 : |((q : ℝ) * ((d : ℝ) * rrel P.r w) - (c : ℝ)) * uR| ≤
          384 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        rw [abs_mul]
        calc _ ≤ ((8 : ℝ) / 3 * (P.Y : ℝ) ^ (-(49 : ℝ) / 100)) * (144 * (e : ℝ) * (P.Y : ℝ)) :=
              mul_le_mul hqa_c hu_lt (abs_nonneg _) (by positivity)
          _ = 384 * (e : ℝ) * ((P.Y : ℝ) ^ (-(49 : ℝ) / 100) * (P.Y : ℝ)) := by ring
          _ = 384 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by rw [hpow]
      have htri : |(υ_of t : ℝ)| ≤ |(q : ℝ) * (e : ℝ) * τz| +
          |((q : ℝ) * ((d : ℝ) * rrel P.r w) - (c : ℝ)) * uR| := by
        rw [hυR]; exact abs_sub _ _
      have : 0 ≤ (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by positivity
      linarith only [htri, hterm1, hterm2, this]
    -- Verify 860 * e * Y^0.51 + 1 ≤ Q^(87/100)
    have hυ_span : 860 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) + 1 ≤ (Q : ℝ) ^ ((87 : ℝ) / 100) := by
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
      have hQ87 : (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((261 : ℝ) / 400) ≤ (Q : ℝ) ^ ((87 : ℝ) / 100) := by
        have hQ_ge : (e : ℝ) * (P.Y : ℝ) ^ ((3 : ℝ) / 4) ≤ (Q : ℝ) := by
          have : (Q : ℝ) = (e : ℝ) * (p' : ℝ) := by simp [Q]
          rw [this]; exact mul_le_mul_of_nonneg_left hp'_gt.le he_nn
        calc (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((261 : ℝ) / 400)
            = (e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((3 : ℝ) / 4)) ^ ((87 : ℝ) / 100) := by
              rw [← Real.rpow_mul hYpos.le, show ((3 : ℝ) / 4) * ((87 : ℝ) / 100) = (261 : ℝ) / 400 by norm_num]
          _ = ((e : ℝ) * (P.Y : ℝ) ^ ((3 : ℝ) / 4)) ^ ((87 : ℝ) / 100) :=
              (Real.mul_rpow he_nn (by positivity)).symm
          _ ≤ (Q : ℝ) ^ ((87 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hQ_ge (by norm_num)
      have he13 : (e : ℝ) ≤ 2 * (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((13 : ℝ) / 100) := by
        have h1 : (e : ℝ) ^ ((13 : ℝ) / 100) ≤ (4 * (P.Y : ℝ)) ^ ((13 : ℝ) / 100) :=
          Real.rpow_le_rpow he_nn (by exact_mod_cast he_le4Y) (by norm_num)
        rw [Real.mul_rpow (by norm_num) hYpos.le] at h1
        have h2 : (e : ℝ) ^ ((13 : ℝ) / 100) ≤ 2 * (P.Y : ℝ) ^ ((13 : ℝ) / 100) :=
          h1.trans (mul_le_mul_of_nonneg_right four_rpow_13_100_le_two (by positivity))
        have hsplit : (e : ℝ) = (e : ℝ) ^ ((87 : ℝ) / 100) * (e : ℝ) ^ ((13 : ℝ) / 100) := by
          rw [← Real.rpow_add he_posR]; norm_num
        calc (e : ℝ) = (e : ℝ) ^ ((87 : ℝ) / 100) * (e : ℝ) ^ ((13 : ℝ) / 100) := hsplit
          _ ≤ (e : ℝ) ^ ((87 : ℝ) / 100) * (2 * (P.Y : ℝ) ^ ((13 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((13 : ℝ) / 100) := by ring
      have hY_gap : (2048 : ℝ) ≤ (P.Y : ℝ) ^ ((1 : ℝ) / 80) := by
        have h := two_pow_900_rpow_ge hYbig (by norm_num : (0 : ℝ) ≤ 1 / 80) (m := 11) (by norm_num)
        norm_num at h; exact h
      have h1 : (1 : ℝ) ≤ (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
        have hY51 : (1 : ℝ) ≤ (P.Y : ℝ) ^ ((51 : ℝ) / 100) := Real.one_le_rpow hY1 (by norm_num)
        nlinarith only [he1, hY51]
      have hpow2 : (P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) * (P.Y : ℝ) ^ ((1 : ℝ) / 80) =
          (P.Y : ℝ) ^ ((261 : ℝ) / 400) := by
        rw [← Real.rpow_add hYpos, ← Real.rpow_add hYpos,
          show (13 : ℝ) / 100 + (51 : ℝ) / 100 + (1 : ℝ) / 80 = (261 : ℝ) / 400 by norm_num]
      have hstep : 861 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) ≤
          (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((261 : ℝ) / 400) := by
        have hprod : 861 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) ≤
            1722 * (e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) := by
          have hm := mul_le_mul_of_nonneg_right he13 (by positivity : (0 : ℝ) ≤ (P.Y : ℝ) ^ ((51 : ℝ) / 100))
          have hr : (2 * (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((13 : ℝ) / 100)) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) =
              2 * (e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) := by ring
          linarith only [hm, hr]
        have hpos_m : 0 ≤ (e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) := by
          positivity
        have hmul2 : 1722 * (e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) ≤
            ((e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))) *
              (P.Y : ℝ) ^ ((1 : ℝ) / 80) := by
          calc 1722 * (e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))
              = ((e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))) * 1722 := by ring
            _ ≤ ((e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))) *
                  (P.Y : ℝ) ^ ((1 : ℝ) / 80) :=
                mul_le_mul_of_nonneg_left (by linarith only [hY_gap]) hpos_m
        have hrw : ((e : ℝ) ^ ((87 : ℝ) / 100) * ((P.Y : ℝ) ^ ((13 : ℝ) / 100) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))) *
            (P.Y : ℝ) ^ ((1 : ℝ) / 80) = (e : ℝ) ^ ((87 : ℝ) / 100) * (P.Y : ℝ) ^ ((261 : ℝ) / 400) := by
          rw [← hpow2]; ring
        linarith only [hprod, hmul2, hrw]
      linarith only [h1, hstep, hQ87]
    -- Verify 2 * Q^(1/250) < p_e
    have hpe_big : 2 * (Q : ℝ) ^ ((1 : ℝ) / 250) < (p_e : ℝ) := by
      have hQ_bd : (Q : ℝ) ^ ((1 : ℝ) / 250) ≤ 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 125) := by
        calc (Q : ℝ) ^ ((1 : ℝ) / 250)
            ≤ (16 * (P.Y : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 250) :=
              Real.rpow_le_rpow hQpos.le hQ_le_16Y2 (by norm_num)
          _ = (16 : ℝ) ^ ((1 : ℝ) / 250) * ((P.Y : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 250) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 * ((P.Y : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 250) :=
              mul_le_mul_of_nonneg_right (sixteen_rpow_small_le_two (by norm_num) (by norm_num)) (by positivity)
          _ = 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 125) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
                show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 250) = (1 : ℝ) / 125 by norm_num]
      have h4 : (4 : ℝ) * (P.Y : ℝ) ^ ((1 : ℝ) / 125) ≤ (P.Y : ℝ) ^ ((3 : ℝ) / 4) := by
        have hY_g : (2 : ℝ) ^ (2 : ℕ) ≤ (P.Y : ℝ) ^ ((3 : ℝ) / 4 - (1 : ℝ) / 125) :=
          two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
        have hadd : (P.Y : ℝ) ^ ((3 : ℝ) / 4 - (1 : ℝ) / 125) * (P.Y : ℝ) ^ ((1 : ℝ) / 125) =
            (P.Y : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hYpos, show ((3 : ℝ) / 4 - (1 : ℝ) / 125) + (1 : ℝ) / 125 = (3 : ℝ) / 4 by ring]
        norm_num at hY_g
        nlinarith only [hY_g, hadd, Real.rpow_pos_of_pos hYpos ((1 : ℝ) / 125)]
      linarith only [hQ_bd, h4, hpe_gt]
    -- Check congruences for every ℓ ∈ Q.primeFactors and special prime p_e
    have hcong_e : ∀ ℓ ∈ e.primeFactors,
        (¬ ((ℓ : ℤ) ∣ (-c * (s₁ : ℤ)) ∧ (ℓ : ℤ) ∣ x₀ ∧
            (ℓ : ℤ) ∣ (c * (b' : ℤ) * (q₁ : ℤ)) ∧ (ℓ : ℤ) ∣ (c * (b' : ℤ) * (e'₀ : ℤ)))) ∧
        ∀ t ∈ V_slice, (ℓ : ℤ) ∣
          (((-c * (s₁ : ℤ)) * n_of t + x₀) * υ_of t -
            ((c * (b' : ℤ) * (q₁ : ℤ)) * n_of t + c * (b' : ℤ) * (e'₀ : ℤ))) := by
      intro ℓ hℓ
      have hℓ_pr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_dvd_e : ℓ ∣ e := Nat.dvd_of_mem_primeFactors hℓ
      constructor
      · rintro ⟨h1, h2, _, _⟩
        have hx_eq := (hparam t₀ ht₀).2
        have hℓ_x : (ℓ : ℤ) ∣ t₀.2.2 := by
          rw [hx_eq]
          have : x₀ - c * (s₁ : ℤ) * n_of t₀ = (-c * (s₁ : ℤ)) * n_of t₀ + x₀ := by ring
          rw [this]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
        have hcop_x : Nat.Coprime t₀.2.2.natAbs e := by
          have := hd0.hcop_xe
          have hx0 : coord w cr₀.1.val.1 = t₀.2.2 := congrArg (fun u : ℕ × ℕ × ℤ => u.2.2) htr₀
          rwa [he0, hx0] at this
        exact hℓ_pr.not_dvd_one (hcop_x ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hℓ_x) hℓ_dvd_e)
      · intro t ht
        obtain ⟨he'p, hxp⟩ := hparam t ht
        obtain ⟨hcrG, htr⟩ := hwit_spec t ht
        obtain ⟨hcrm, hne, hb'e, hee⟩ := Finset.mem_filter.mp (hGdef ▸ hcrG)
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcrm
        have hd' := P.diff_shared_data hH hs hlr hlr' hne
        have hgeq := hg_eq_of (wit t) hcrG
        have hC19 := hd'.hC19
        have he't : (wit t).2.2 / g = t.1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr
        have hst : ((wit t).1.val.2 / (wit t).2.2) / e = s :=
          (congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr).trans (Finset.mem_filter.mp (hV_sub ht)).2.1
        have hxt : coord w (wit t).1.val.1 = t.2.2 := congrArg (fun u : ℕ × ℕ × ℤ => u.2.2) htr
        have heer : r.2 / r.2.gcd (wit t).2.2 = e := hee
        have hgr : r.2.gcd (wit t).2.2 = g := hgeq
        rw [heer, hgr, he't, hst, hxt, hb'e] at hC19
        have heq_poly : ((-c * (s₁ : ℤ)) * n_of t + x₀) * υ_of t -
            ((c * (b' : ℤ) * (q₁ : ℤ)) * n_of t + c * (b' : ℤ) * (e'₀ : ℤ)) =
            (e : ℤ) * (t.2.2 * (q : ℤ) * coord w (wit t).2.1.val.1 +
              c * (coord w (wit t).2.1.val.1 * ((t.1 : ℤ) * (s : ℤ) - (b : ℤ)) - (t.1 : ℤ) * (s : ℤ))) := by
          have h1 : (-c * (s₁ : ℤ)) * n_of t + x₀ = t.2.2 := by linarith [hxp]
          have h2 : (c * (b' : ℤ) * (q₁ : ℤ)) * n_of t + c * (b' : ℤ) * (e'₀ : ℤ) =
              c * (b' : ℤ) * (t.1 : ℤ) := by linear_combination c * (b' : ℤ) * he'p.symm
          rw [h1, h2]; dsimp only [υ_of, b, w]
          linear_combination -c * hC19
        rw [heq_poly]
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hℓ_dvd_e) _
    have hcong_p' :
        (¬ ((p' : ℤ) ∣ (γ₃ * (s : ℤ) * (q₁ : ℤ)) ∧
            (p' : ℤ) ∣ (γ₁ * ξ + γ₃ * ((e'₀ : ℤ) * (s : ℤ) - (b : ℤ))) ∧
            (p' : ℤ) ∣ (γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (q₁ : ℤ)) ∧
            (p' : ℤ) ∣ (γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (e'₀ : ℤ)))) ∧
        ∀ t ∈ V_slice, (p' : ℤ) ∣
          (((γ₃ * (s : ℤ) * (q₁ : ℤ)) * n_of t + (γ₁ * ξ + γ₃ * ((e'₀ : ℤ) * (s : ℤ) - (b : ℤ)))) *
            υ_of t -
            ((γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (q₁ : ℤ)) * n_of t +
              γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (e'₀ : ℤ))) := by
      have hp'Z := Nat.prime_iff_prime_int.mp hp'_prime
      constructor
      · rintro ⟨ha₁, ha₀, _, _⟩
        have hnd_s : ¬ ((p' : ℤ) ∣ (s : ℤ)) := fun h => hp'_ndvd_s (Int.ofNat_dvd.mp h)
        have hnd_q₁ : ¬ ((p' : ℤ) ∣ (q₁ : ℤ)) := fun h => hp'_ndvd_q₁ (Int.ofNat_dvd.mp h)
        have hnd_q : ¬ ((p' : ℤ) ∣ (q : ℤ)) := fun h => hp'_ndvd_q (Int.ofNat_dvd.mp h)
        have hnd_e : ¬ ((p' : ℤ) ∣ (e : ℤ)) := fun h => hp'_ndvd_e (Int.ofNat_dvd.mp h)
        have hγ3 : (p' : ℤ) ∣ γ₃ :=
          (hp'Z.dvd_or_dvd ((hp'Z.dvd_or_dvd ha₁).resolve_right hnd_q₁)).resolve_right hnd_s
        have hγ1ξ : (p' : ℤ) ∣ γ₁ * ξ := by
          have := dvd_sub ha₀ (dvd_mul_of_dvd_left hγ3 ((e'₀ : ℤ) * (s : ℤ) - (b : ℤ)))
          simpa using this
        have hγ1 : (p' : ℤ) ∣ γ₁ := (hp'Z.dvd_or_dvd hγ1ξ).resolve_right hnot_exc2
        have hqeγ2 : (p' : ℤ) ∣ (q : ℤ) * (e : ℤ) * γ₂ := by
          have : (q : ℤ) * (e : ℤ) * γ₂ = γ₃ + c * γ₁ := by dsimp only [γ₃]; ring
          rw [this]; exact dvd_add hγ3 (dvd_mul_of_dvd_right hγ1 c)
        have hγ2 : (p' : ℤ) ∣ γ₂ :=
          (hp'Z.dvd_or_dvd hqeγ2).resolve_left (fun h =>
            (hp'Z.dvd_or_dvd h).elim hnd_q hnd_e)
        exact hγ_nz ⟨hγ1, hγ2⟩
      · intro t ht
        obtain ⟨he'p, _⟩ := hparam t ht
        obtain ⟨hcrG, htr⟩ := hwit_spec t ht
        obtain ⟨hcrm, hne, hb'e, hee⟩ := Finset.mem_filter.mp (hGdef ▸ hcrG)
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcrm
        have hd' := P.diff_shared_data hH hs hlr hlr' hne
        have hgeq := hg_eq_of (wit t) hcrG
        have hC19 := hd'.hC19
        have he't : (wit t).2.2 / g = t.1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr
        have hst : ((wit t).1.val.2 / (wit t).2.2) / e = s :=
          (congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr).trans (Finset.mem_filter.mp (hV_sub ht)).2.1
        have hxt : coord w (wit t).1.val.1 = t.2.2 := congrArg (fun u : ℕ × ℕ × ℤ => u.2.2) htr
        have heer : r.2 / r.2.gcd (wit t).2.2 = e := hee
        have hgr : r.2.gcd (wit t).2.2 = g := hgeq
        rw [heer, hgr, he't, hst, hxt, hb'e] at hC19
        have hξt : (q : ℤ) * t.2.2 + c * ((t.1 : ℤ) * (s : ℤ) - (b : ℤ)) = ξ := by
          have h := (Finset.mem_filter.mp (hV_sub ht)).2
          rw [h.1] at h; exact h.2
        have hgd : (g : ℤ) ∣ det w (wit t).2.1.val.1 := hgr ▸ hd'.hgd_wz
        have hγ_dvd : (p' : ℤ) ∣ γ₁ * coord w (wit t).2.1.val.1 +
            γ₂ * (det w (wit t).2.1.val.1 / (g : ℤ)) :=
          frameGamma_dvd hw_prim hgd (hline_all (wit t) hcrG)
        have hγυ : (p' : ℤ) ∣ γ₁ * υ_of t + γ₃ * (det w (wit t).2.1.val.1 / (g : ℤ)) := by
          have : γ₁ * υ_of t + γ₃ * (det w (wit t).2.1.val.1 / (g : ℤ)) =
              (q : ℤ) * (e : ℤ) * (γ₁ * coord w (wit t).2.1.val.1 +
                γ₂ * (det w (wit t).2.1.val.1 / (g : ℤ))) := by dsimp only [υ_of, γ₃]; ring
          rw [this]; exact dvd_mul_of_dvd_right hγ_dvd _
        have hC32 : υ_of t * ((t.1 : ℤ) * (s : ℤ) - (b : ℤ)) -
            ξ * (det w (wit t).2.1.val.1 / (g : ℤ)) =
            (q : ℤ) * (t.1 : ℤ) * ((e : ℤ) * (s : ℤ) - (b' : ℤ)) := by
          dsimp only [υ_of, b, w]
          linear_combination (q : ℤ) * hC19 + (det r.1.val.1 (wit t).2.1.val.1 / (g : ℤ)) * hξt
        have hpoly : ((γ₃ * (s : ℤ) * (q₁ : ℤ)) * n_of t +
            (γ₁ * ξ + γ₃ * ((e'₀ : ℤ) * (s : ℤ) - (b : ℤ)))) * υ_of t -
            ((γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (q₁ : ℤ)) * n_of t +
              γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (e'₀ : ℤ)) =
            ξ * (γ₁ * υ_of t + γ₃ * (det w (wit t).2.1.val.1 / (g : ℤ))) -
              γ₃ * (q : ℤ) * (t.1 : ℤ) * (b' : ℤ) := by
          linear_combination γ₃ * hC32 +
            (γ₃ * (s : ℤ) * υ_of t - γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ)) * he'p.symm
        rw [hpoly]
        exact dvd_sub (dvd_mul_of_dvd_right hγυ ξ)
          (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hp'_dvd_b') _)
    -- Special prime p_e non-degeneracy
    have hpe_special :
        ¬ ((p_e : ℤ) ∣ (-c * (s₁ : ℤ))) ∧
        ¬ ((p_e : ℤ) ∣ ((-c * (s₁ : ℤ)) * (c * (b' : ℤ) * (e'₀ : ℤ)) -
          x₀ * (c * (b' : ℤ) * (q₁ : ℤ)))) := by
      have hpeZ := Nat.prime_iff_prime_int.mp hpe_prime
      have hnd_s₁ : ¬ ((p_e : ℤ) ∣ (s₁ : ℤ)) := fun h => hpe_ndvd_s₁ (Int.ofNat_dvd.mp h)
      have hnd_b' : ¬ ((p_e : ℤ) ∣ (b' : ℤ)) := fun h => hpe_ndvd_b' (Int.ofNat_dvd.mp h)
      refine ⟨fun h => (hpeZ.dvd_or_dvd h).elim (fun hc => hpe_ndvd_c (dvd_neg.mp hc)) hnd_s₁, ?_⟩
      intro hd
      have hmul : (p_e : ℤ) ∣ -c * (b' : ℤ) * (ξ + c * (b : ℤ)) := by
        have hqZ : (q : ℤ) = (κ : ℤ) * (q₁ : ℤ) := by exact_mod_cast hκq₁.symm
        have hsZ : (s : ℤ) = (κ : ℤ) * (s₁ : ℤ) := by exact_mod_cast hκs₁.symm
        have hid : -c * (b' : ℤ) * (ξ + c * (b : ℤ)) =
            (κ : ℤ) * ((-c * (s₁ : ℤ)) * (c * (b' : ℤ) * (e'₀ : ℤ)) -
              x₀ * (c * (b' : ℤ) * (q₁ : ℤ))) := by
          linear_combination c * (b' : ℤ) * hbase - c * (b' : ℤ) * x₀ * hqZ -
            c * c * (b' : ℤ) * (e'₀ : ℤ) * hsZ
        rw [hid]; exact dvd_mul_of_dvd_right hd _
      exact ((hpeZ.dvd_or_dvd hmul).elim
        (fun h => (hpeZ.dvd_or_dvd h).elim (fun hc => hpe_ndvd_c (dvd_neg.mp hc)) hnd_b') hnot_exc1)
    -- Cover V_slice by blocks of length L = ⌊Q^(1/250)⌋₊ inside [min I_sξ, max I_sξ]
    have hIe : I_sξ.Nonempty := ⟨n_of t₀, hI_mem t₀ ht₀⟩
    let aI : ℤ := I_sξ.min' hIe
    let bI : ℤ := I_sξ.max' hIe
    let L : ℕ := ⌊(Q : ℝ) ^ ((1 : ℝ) / 250)⌋₊
    have hL_ge1 : 1 ≤ L := by
      have : 2 ≤ L := Nat.le_floor hQ_250_ge2; omega
    have hL_le : (L : ℝ) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := Nat.floor_le (by positivity)
    have hL_ge_half : (Q : ℝ) ^ ((1 : ℝ) / 250) / 2 ≤ (L : ℝ) := by
      have := Nat.lt_floor_add_one ((Q : ℝ) ^ ((1 : ℝ) / 250))
      dsimp only [L]; linarith only [this, hQ_250_ge2]
    have hI_len : max 0 ((bI : ℝ) - (aI : ℝ)) ≤ (I_sξ.card : ℝ) := by
      have hsub : Finset.Icc aI bI ⊆ I_sξ := fun z hz =>
        hI_conv aI (I_sξ.min'_mem hIe) bI (I_sξ.max'_mem hIe) z
          (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2
      have hcard := Finset.card_le_card hsub
      rw [Int.card_Icc] at hcard
      have hab : aI ≤ bI := I_sξ.min'_le bI (I_sξ.max'_mem hIe)
      have htoNat : ((bI + 1 - aI).toNat : ℤ) = bI + 1 - aI := Int.toNat_of_nonneg (by omega)
      have hle : (bI : ℝ) - (aI : ℝ) + 1 ≤ (I_sξ.card : ℝ) := by
        have : bI + 1 - aI ≤ (I_sξ.card : ℤ) := by omega
        exact_mod_cast (by linarith only [this] : bI - aI + 1 ≤ (I_sξ.card : ℤ))
      rw [max_eq_right (by exact_mod_cast sub_nonneg.mpr hab : (0 : ℝ) ≤ (bI : ℝ) - (aI : ℝ))]
      linarith only [hle]
    have hcov := cover_by_blocks V_slice n_of (a := aI) (b := bI) (L := L) hL_ge1
      (fun t ht => ⟨I_sξ.min'_le _ (hI_mem t ht), I_sξ.le_max' _ (hI_mem t ht)⟩)
      (B := C_sr * (Q : ℝ) ^ ((1 : ℝ) / 4000)) (by positivity) ?_
    · have hdiv_le : max 0 ((bI : ℝ) - (aI : ℝ)) / (L : ℝ) ≤
          2 * (I_sξ.card : ℝ) / (Q : ℝ) ^ ((1 : ℝ) / 250) := by
        calc max 0 ((bI : ℝ) - (aI : ℝ)) / (L : ℝ)
            ≤ (I_sξ.card : ℝ) / ((Q : ℝ) ^ ((1 : ℝ) / 250) / 2) :=
              div_le_div₀ (Nat.cast_nonneg _) hI_len (by positivity) hL_ge_half
          _ = 2 * (I_sξ.card : ℝ) / (Q : ℝ) ^ ((1 : ℝ) / 250) := by ring
      exact hcov.trans (mul_le_mul_of_nonneg_right (by linarith only [hdiv_le]) (by positivity))
    · intro idx
      set Blk := V_slice.filter fun t =>
        aI + (idx : ℤ) * (L : ℤ) ≤ n_of t ∧ n_of t ≤ aI + (idx : ℤ) * (L : ℤ) + (L : ℤ)
      let S : Finset (ℤ × ℤ) := Blk.image fun t => (n_of t, υ_of t)
      have hinj_n : Set.InjOn (fun t : ℕ × ℕ × ℤ => (n_of t, υ_of t)) (Blk : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hn_eq : n_of t₁ = n_of t₂ := congrArg Prod.fst heq
        have ht₁V := (Finset.mem_filter.mp ht₁).1; have ht₂V := (Finset.mem_filter.mp ht₂).1
        obtain ⟨he'1, hx1⟩ := hparam t₁ ht₁V; obtain ⟨he'2, hx2⟩ := hparam t₂ ht₂V
        have hs1 := (Finset.mem_filter.mp (hV_sub ht₁V)).2.1
        have hs2 := (Finset.mem_filter.mp (hV_sub ht₂V)).2.1
        have ht1_eq : t₁.1 = t₂.1 := by
          exact_mod_cast (show (t₁.1 : ℤ) = (t₂.1 : ℤ) by rw [he'1, he'2, hn_eq])
        exact Prod.ext ht1_eq (Prod.ext (hs1.trans hs2.symm) (hx1.trans (by rw [hn_eq, ← hx2])))
      rw [← Finset.card_image_of_injOn hinj_n]
      refine hSR Q hQ₀_le_Q hQ_sqf S ?_ ?_ ?_ ?_ ?_
      · intro a ha b_pt hb hab
        obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hb
        have ht₁V := (Finset.mem_filter.mp ht₁).1; have ht₂V := (Finset.mem_filter.mp ht₂).1
        obtain ⟨he'1, hx1⟩ := hparam t₁ ht₁V; obtain ⟨he'2, hx2⟩ := hparam t₂ ht₂V
        have hs1 := (Finset.mem_filter.mp (hV_sub ht₁V)).2.1
        have hs2 := (Finset.mem_filter.mp (hV_sub ht₂V)).2.1
        dsimp only at hab
        have ht1_eq : t₁.1 = t₂.1 := by
          exact_mod_cast (show (t₁.1 : ℤ) = (t₂.1 : ℤ) by rw [he'1, he'2, hab])
        have ht_eq : t₁ = t₂ :=
          Prod.ext ht1_eq (Prod.ext (hs1.trans hs2.symm) (hx1.trans (by rw [hab, ← hx2])))
        rw [ht_eq]
      · refine ⟨aI + (idx : ℤ) * (L : ℤ), fun z hz => ?_⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp ht).2
        have hloR : ((aI + (idx : ℤ) * (L : ℤ) : ℤ) : ℝ) ≤ (n_of t : ℝ) := by exact_mod_cast hlo
        have hhiR : (n_of t : ℝ) ≤ ((aI + (idx : ℤ) * (L : ℤ) : ℤ) : ℝ) + (L : ℝ) := by
          have : (n_of t : ℝ) ≤ ((aI + (idx : ℤ) * (L : ℤ) + (L : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
          push_cast at this ⊢; linarith only [this]
        exact ⟨hloR, hhiR.trans (by linarith only [hL_le])⟩
      · refine ⟨⌊-(430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))⌋, fun z hz => ?_⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        have hbd := abs_le.mp (hυ_bound t (Finset.mem_filter.mp ht).1)
        have hfl_le : (⌊-(430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))⌋ : ℝ) ≤
            -(430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) := Int.floor_le _
        have hfl_gt : -(430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) - 1 <
            (⌊-(430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100))⌋ : ℝ) := by
          linarith only [Int.lt_floor_add_one (-(430 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)))]
        exact ⟨by linarith only [hfl_le, hbd.1], by linarith only [hfl_gt, hbd.2, hυ_span]⟩
      · intro ℓ hℓ
        have hℓ_dvd : ℓ ∣ e * p' := Nat.dvd_of_mem_primeFactors hℓ
        have hℓ_pr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
        rcases hℓ_pr.dvd_mul.mp hℓ_dvd with hℓe | hℓp'
        · have hℓ_mem : ℓ ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓe, he_pos.ne'⟩
          obtain ⟨hnz, hdvd⟩ := hcong_e ℓ hℓ_mem
          refine ⟨-c * (s₁ : ℤ), x₀, c * (b' : ℤ) * (q₁ : ℤ), c * (b' : ℤ) * (e'₀ : ℤ), hnz, ?_⟩
          intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          exact hdvd t (Finset.mem_filter.mp ht).1
        · have hℓ_eq : ℓ = p' := (hp'_prime.eq_one_or_self_of_dvd ℓ hℓp').resolve_left hℓ_pr.ne_one
          subst hℓ_eq
          refine ⟨γ₃ * (s : ℤ) * (q₁ : ℤ), γ₁ * ξ + γ₃ * ((e'₀ : ℤ) * (s : ℤ) - (b : ℤ)),
            γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (q₁ : ℤ),
            γ₃ * (q : ℤ) * (e : ℤ) * (s : ℤ) * (e'₀ : ℤ), hcong_p'.1, ?_⟩
          intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          exact hcong_p'.2 t (Finset.mem_filter.mp ht).1
      · have hpe_memQ : p_e ∈ Q.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpe_prime, hpe_dvd_e.trans (dvd_mul_right e p'), hQ_ne0⟩
        have hpe_mem_e : p_e ∈ e.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpe_prime, hpe_dvd_e, he_pos.ne'⟩
        refine ⟨p_e, hpe_memQ, hpe_big, -c * (s₁ : ℤ), x₀,
          c * (b' : ℤ) * (q₁ : ℤ), c * (b' : ℤ) * (e'₀ : ℤ), hpe_special.1, hpe_special.2, ?_⟩
        intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        exact (hcong_e p_e hpe_mem_e).2 t (Finset.mem_filter.mp ht).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hVe, Finset.card_empty, Nat.cast_zero]; positivity

/-! ## Section 3: Lemma C.4, Case B (largest interval changed) -/

private def caseB_I_of (e q b : ℕ) (c : ℤ) (α : ℝ) (e'₀ : ℕ) (sξ : ℕ × ℤ) : Finset ℤ :=
  let q₁ := q / q.gcd sξ.1
  (Finset.Icc (-(2 * (e : ℤ) + 1)) (2 * (e : ℤ) + 1)).filter fun m =>
    (e : ℝ) < 2 * ((e'₀ : ℝ) + (q₁ : ℝ) * (m : ℝ)) ∧
    (e'₀ : ℝ) + (q₁ : ℝ) * (m : ℝ) < 2 * (e : ℝ) ∧
    (q : ℝ) / 16 ≤ (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) *
      (((e'₀ : ℝ) + (q₁ : ℝ) * (m : ℝ)) * (sξ.1 : ℝ) - (b : ℝ)) ∧
    (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) *
      (((e'₀ : ℝ) + (q₁ : ℝ) * (m : ℝ)) * (sξ.1 : ℝ) - (b : ℝ)) ≤ 16 * (q : ℝ)

private theorem caseB_I_conv (e q b : ℕ) (c : ℤ) (α : ℝ) (e'₀ : ℕ) (sξ : ℕ × ℤ) :
    ∀ x ∈ caseB_I_of e q b c α e'₀ sξ, ∀ y ∈ caseB_I_of e q b c α e'₀ sξ,
      ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ caseB_I_of e q b c α e'₀ sξ := by
  intro x hx y hy z hxz hzy
  unfold caseB_I_of at hx hy ⊢
  obtain ⟨hxI, hx1, hx2, hx3, hx4⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyI, hy1, hy2, hy3, hy4⟩ := Finset.mem_filter.mp hy
  have hxR : (x : ℝ) ≤ (z : ℝ) := by exact_mod_cast hxz
  have hyR : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hzy
  have hq₁nn : (0 : ℝ) ≤ ((q / q.gcd sξ.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have haff : ∀ (A B : ℝ), A * (x : ℝ) + B ≤ A * (z : ℝ) + B ∧ A * (z : ℝ) + B ≤ A * (y : ℝ) + B ∨
      A * (y : ℝ) + B ≤ A * (z : ℝ) + B ∧ A * (z : ℝ) + B ≤ A * (x : ℝ) + B := by
    intro A B
    rcases le_total 0 A with hA | hA
    · exact Or.inl ⟨by nlinarith only [hA, hxR], by nlinarith only [hA, hyR]⟩
    · exact Or.inr ⟨by nlinarith only [hA, hyR], by nlinarith only [hA, hxR]⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxI).1.trans hxz,
    hzy.trans (Finset.mem_Icc.mp hyI).2⟩, by nlinarith only [hx1, hq₁nn, hxR],
    by nlinarith only [hy2, hq₁nn, hyR], ?_, ?_⟩
  · set A : ℝ := ((q : ℝ) * α - (c : ℝ)) * ((q / q.gcd sξ.1 : ℕ) : ℝ) * (sξ.1 : ℝ)
    set B : ℝ := (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) * ((e'₀ : ℝ) * (sξ.1 : ℝ) - (b : ℝ))
    have hlin : ∀ m : ℤ, (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) *
        (((e'₀ : ℝ) + ((q / q.gcd sξ.1 : ℕ) : ℝ) * (m : ℝ)) * (sξ.1 : ℝ) - (b : ℝ)) =
        A * (m : ℝ) + B := fun m => by dsimp only [A, B]; ring
    rw [hlin z]; rw [hlin x] at hx3; rw [hlin y] at hy3
    rcases haff A B with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith only [hx3, h1]
    · linarith only [hy3, h1]
  · set A : ℝ := ((q : ℝ) * α - (c : ℝ)) * ((q / q.gcd sξ.1 : ℕ) : ℝ) * (sξ.1 : ℝ)
    set B : ℝ := (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) * ((e'₀ : ℝ) * (sξ.1 : ℝ) - (b : ℝ))
    have hlin : ∀ m : ℤ, (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) *
        (((e'₀ : ℝ) + ((q / q.gcd sξ.1 : ℕ) : ℝ) * (m : ℝ)) * (sξ.1 : ℝ) - (b : ℝ)) =
        A * (m : ℝ) + B := fun m => by dsimp only [A, B]; ring
    rw [hlin z]; rw [hlin x] at hx4; rw [hlin y] at hy4
    rcases haff A B with ⟨_, h2⟩ | ⟨_, h2⟩
    · linarith only [hy4, h2]
    · linarith only [hx4, h2]

private theorem caseB_I_card_le (Y e q b : ℕ) (c : ℤ) (α : ℝ) (e'₀ : ℕ) (sξ : ℕ × ℤ)
    (hYpos : (0 : ℝ) < (Y : ℝ)) (hY1 : (1 : ℝ) ≤ (Y : ℝ)) (he_pos : 0 < e) (hq_pos : 0 < q)
    (hq_lo : (3 : ℝ) / 8 * (Y : ℝ) ^ ((49 : ℝ) / 100) ≤ (q : ℝ))
    (hs1 : 1 ≤ sξ.1) (hs_div : sξ.1 ≤ 4 * Y / e) :
    ((caseB_I_of e q b c α e'₀ sξ).card : ℝ) ≤ 23 * (Y : ℝ) ^ ((51 : ℝ) / 100) := by
  have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  set κ := q.gcd sξ.1; set q₁ := q / κ
  have hκ_pos : 0 < κ := Nat.gcd_pos_of_pos_left sξ.1 hq_pos
  have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q sξ.1)) hκ_pos
  let fI : ℤ → ℤ := fun m => (e'₀ : ℤ) + (q₁ : ℤ) * m
  have hinj : Set.InjOn fI (caseB_I_of e q b c α e'₀ sξ : Set ℤ) := fun m₁ _ m₂ _ h => by
    have : (q₁ : ℤ) * m₁ = (q₁ : ℤ) * m₂ := by dsimp only [fI] at h; omega
    exact mul_left_cancel₀ (by exact_mod_cast (by omega : q₁ ≠ 0)) this
  rw [← Finset.card_image_of_injOn hinj]
  have hcc := card_Icc_cong_le (a := 0) (b := 2 * (e : ℤ)) (q := q₁) hq₁_pos
    ((caseB_I_of e q b c α e'₀ sξ).image fI) ?_ ?_
  · have hq₁_R : (q₁ : ℝ) = (q : ℝ) / (κ : ℝ) :=
      Nat.cast_div (Nat.gcd_dvd_left q sξ.1) (by exact_mod_cast hκ_pos.ne')
    have hκ_le_s : (κ : ℝ) ≤ (sξ.1 : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < sξ.1) (Nat.gcd_dvd_right q sξ.1)
    have hes_le4Y : (e : ℝ) * (sξ.1 : ℝ) ≤ 4 * (Y : ℝ) := by
      have h2 : sξ.1 * e ≤ 4 * Y := (Nat.le_div_iff_mul_le he_pos).mp hs_div
      exact_mod_cast (by rw [Nat.mul_comm]; exact h2 : e * sξ.1 ≤ 4 * Y)
    have hcast : ((2 * (e : ℤ) : ℤ) : ℝ) = 2 * (e : ℝ) := by push_cast; ring
    rw [hcast, Int.cast_zero, sub_zero, max_eq_right (by positivity), hq₁_R, div_div_eq_mul_div] at hcc
    have hfrac : 2 * (e : ℝ) * (κ : ℝ) / (q : ℝ) ≤ 22 * (Y : ℝ) ^ ((51 : ℝ) / 100) := by
      have hnum : 2 * (e : ℝ) * (κ : ℝ) ≤ 8 * (Y : ℝ) := by
        nlinarith only [hκ_le_s, hes_le4Y, he_posR]
      have hpow : (Y : ℝ) / (Y : ℝ) ^ ((49 : ℝ) / 100) = (Y : ℝ) ^ ((51 : ℝ) / 100) := by
        symm
        rw [show (51 : ℝ) / 100 = 1 - (49 : ℝ) / 100 by norm_num, Real.rpow_sub hYpos, Real.rpow_one]
      calc 2 * (e : ℝ) * (κ : ℝ) / (q : ℝ)
          ≤ (8 * (Y : ℝ)) / ((3 : ℝ) / 8 * (Y : ℝ) ^ ((49 : ℝ) / 100)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hq_lo
        _ = (64 : ℝ) / 3 * ((Y : ℝ) / (Y : ℝ) ^ ((49 : ℝ) / 100)) := by ring
        _ = (64 : ℝ) / 3 * (Y : ℝ) ^ ((51 : ℝ) / 100) := by rw [hpow]
        _ ≤ 22 * (Y : ℝ) ^ ((51 : ℝ) / 100) := by
            have hnn : 0 ≤ (Y : ℝ) ^ ((51 : ℝ) / 100) := by positivity
            linarith only [hnn]
    have hY51 : (1 : ℝ) ≤ (Y : ℝ) ^ ((51 : ℝ) / 100) := Real.one_le_rpow hY1 (by norm_num)
    linarith only [hcc, hfrac, hY51]
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    unfold caseB_I_of at hm
    obtain ⟨_, h1, h2, _, _⟩ := Finset.mem_filter.mp hm
    have h1' : (0 : ℝ) < (fI m : ℝ) := by
      dsimp only [fI]; push_cast; linarith only [h1, he_posR]
    have h2' : (fI m : ℝ) < 2 * (e : ℝ) := by dsimp only [fI]; push_cast; exact h2
    exact ⟨by exact_mod_cast h1'.le, by exact_mod_cast h2'.le⟩
  · intro x hx y hy
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨m₁ - m₂, by dsimp only [fI]; ring⟩

private theorem caseB_I_sum_le (Y e q b : ℕ) (c : ℤ) (α : ℝ) (SXi : Finset (ℕ × ℤ))
    (baseT : (ℕ × ℤ) → ℕ × ℕ × ℤ)
    (he_pos : 0 < e) (hq_pos : 0 < q)
    (hSXi_s : ∀ sξ ∈ SXi, 1 ≤ sξ.1 ∧ sξ.1 ≤ 4 * Y / e)
    (hbase_eq : ∀ sξ ∈ SXi,
      (q : ℤ) * (baseT sξ).2.2 + c * (((baseT sξ).1 : ℤ) * (sξ.1 : ℤ) - (b : ℤ)) = sξ.2) :
    (∑ sξ ∈ SXi, ((caseB_I_of e q b c α (baseT sξ).1 sξ).card : ℝ)) ≤ 136 * (Y : ℝ) := by
  have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let I_of : (ℕ × ℤ) → Finset ℤ := fun sξ => caseB_I_of e q b c α (baseT sξ).1 sξ
  let pairs := SXi.sigma I_of
  have hcard_eq : (∑ sξ ∈ SXi, (I_of sξ).card) = pairs.card := (Finset.card_sigma SXi I_of).symm
  have hsum_cast : (∑ sξ ∈ SXi, ((I_of sξ).card : ℝ)) = (pairs.card : ℝ) := by
    rw [← Nat.cast_sum, hcard_eq]
  change (∑ sξ ∈ SXi, ((I_of sξ).card : ℝ)) ≤ 136 * (Y : ℝ)
  rw [hsum_cast]
  let toTriple : (sξ : ℕ × ℤ) × ℤ → ℕ × ℕ × ℤ := fun p =>
    let s := p.1.1
    let κ := q.gcd s
    let q₁ := q / κ
    let s₁ := s / κ
    let e' := ((baseT p.1).1 : ℤ) + (q₁ : ℤ) * p.2
    let x := (baseT p.1).2.2 - c * (s₁ : ℤ) * p.2
    (s, e'.toNat, x)
  have hinj_T : Set.InjOn toTriple (pairs : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hp₁S, hp₁I⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hp₂S, hp₂I⟩ := Finset.mem_sigma.mp hp₂
    dsimp only [I_of] at hp₁I hp₂I
    unfold caseB_I_of at hp₁I hp₂I
    have hs_eq : p₁.1.1 = p₂.1.1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) heq
    have he'_nat : (((baseT p₁.1).1 : ℤ) + ((q / q.gcd p₁.1.1 : ℕ) : ℤ) * p₁.2).toNat =
        (((baseT p₂.1).1 : ℤ) + ((q / q.gcd p₂.1.1 : ℕ) : ℤ) * p₂.2).toNat :=
      congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) heq
    have hx_eq : (baseT p₁.1).2.2 - c * ((p₁.1.1 / q.gcd p₁.1.1 : ℕ) : ℤ) * p₁.2 =
        (baseT p₂.1).2.2 - c * ((p₂.1.1 / q.gcd p₂.1.1 : ℕ) : ℤ) * p₂.2 :=
      congrArg (fun u : ℕ × ℕ × ℤ => u.2.2) heq
    have he'1_pos : 0 ≤ ((baseT p₁.1).1 : ℤ) + ((q / q.gcd p₁.1.1 : ℕ) : ℤ) * p₁.2 := by
      have h1 := (Finset.mem_filter.mp hp₁I).2.1
      have hR : (0 : ℝ) ≤ ((((baseT p₁.1).1 : ℤ) + ((q / q.gcd p₁.1.1 : ℕ) : ℤ) * p₁.2 : ℤ) : ℝ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; linarith only [h1, he_posR]
      exact_mod_cast hR
    have he'2_pos : 0 ≤ ((baseT p₂.1).1 : ℤ) + ((q / q.gcd p₂.1.1 : ℕ) : ℤ) * p₂.2 := by
      have h1 := (Finset.mem_filter.mp hp₂I).2.1
      have hR : (0 : ℝ) ≤ ((((baseT p₂.1).1 : ℤ) + ((q / q.gcd p₂.1.1 : ℕ) : ℤ) * p₂.2 : ℤ) : ℝ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; linarith only [h1, he_posR]
      exact_mod_cast hR
    have he'_eq : ((baseT p₁.1).1 : ℤ) + ((q / q.gcd p₁.1.1 : ℕ) : ℤ) * p₁.2 =
        ((baseT p₂.1).1 : ℤ) + ((q / q.gcd p₂.1.1 : ℕ) : ℤ) * p₂.2 := by omega
    have hξ_id : ∀ p ∈ pairs,
        (q : ℤ) * ((baseT p.1).2.2 - c * ((p.1.1 / q.gcd p.1.1 : ℕ) : ℤ) * p.2) +
        c * ((((baseT p.1).1 : ℤ) + ((q / q.gcd p.1.1 : ℕ) : ℤ) * p.2) * (p.1.1 : ℤ) - (b : ℤ)) =
        p.1.2 := by
      intro p hp
      have hbase' := hbase_eq p.1 (Finset.mem_sigma.mp hp).1
      have hqs : (q : ℤ) * ((p.1.1 / q.gcd p.1.1 : ℕ) : ℤ) =
          ((q / q.gcd p.1.1 : ℕ) : ℤ) * (p.1.1 : ℤ) := by
        have h1 : q * (p.1.1 / q.gcd p.1.1) = (q / q.gcd p.1.1) * p.1.1 := by
          have hκ := Nat.gcd_pos_of_pos_left p.1.1 hq_pos
          have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left q p.1.1)
          have hb := Nat.mul_div_cancel' (Nat.gcd_dvd_right q p.1.1)
          have : q.gcd p.1.1 * (q * (p.1.1 / q.gcd p.1.1)) =
              q.gcd p.1.1 * ((q / q.gcd p.1.1) * p.1.1) := by
            calc _ = q * (q.gcd p.1.1 * (p.1.1 / q.gcd p.1.1)) := by ring
              _ = q * p.1.1 := by rw [hb]
              _ = (q.gcd p.1.1 * (q / q.gcd p.1.1)) * p.1.1 := by rw [ha]
              _ = _ := by ring
          exact Nat.eq_of_mul_eq_mul_left hκ this
        exact_mod_cast h1
      linear_combination hbase' - c * p.2 * hqs
    have hξ_eq : p₁.1.2 = p₂.1.2 := by
      rw [← hξ_id p₁ hp₁, ← hξ_id p₂ hp₂, hx_eq, he'_eq, hs_eq]
    have h1_eq : p₁.1 = p₂.1 := Prod.ext hs_eq hξ_eq
    have hq₁_ne : ((q / q.gcd p₁.1.1 : ℕ) : ℤ) ≠ 0 := by
      have hκ := Nat.gcd_pos_of_pos_left p₁.1.1 hq_pos
      have := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q p₁.1.1)) hκ
      exact_mod_cast (by omega : q / q.gcd p₁.1.1 ≠ 0)
    rw [h1_eq] at he'_eq
    have hq₁_ne' : ((q / q.gcd p₂.1.1 : ℕ) : ℤ) ≠ 0 := by rwa [← hs_eq]
    have hmul_eq : ((q / q.gcd p₂.1.1 : ℕ) : ℤ) * p₁.2 = ((q / q.gcd p₂.1.1 : ℕ) : ℤ) * p₂.2 := by
      linarith only [he'_eq]
    have hm_eq : p₁.2 = p₂.2 := mul_left_cancel₀ hq₁_ne' hmul_eq
    exact Sigma.ext h1_eq (heq_of_eq hm_eq)
  let Timg := pairs.image toTriple
  rw [← Finset.card_image_of_injOn hinj_T]
  let SE_box : Finset (ℕ × ℕ) := Finset.Icc 1 (4 * Y / e) ×ˢ Finset.Icc 1 (2 * e)
  have hmaps_se : ∀ u ∈ Timg, (u.1, u.2.1) ∈ SE_box := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpS, hpI⟩ := Finset.mem_sigma.mp hp
    dsimp only [I_of] at hpI; unfold caseB_I_of at hpI
    have hsb := hSXi_s p.1 hpS
    obtain ⟨_, h1, h2, _, _⟩ := Finset.mem_filter.mp hpI
    set e'Z : ℤ := ((baseT p.1).1 : ℤ) + ((q / q.gcd p.1.1 : ℕ) : ℤ) * p.2
    have he'Z_pos : 0 < e'Z := by
      have h0 : (0 : ℝ) < (e'Z : ℝ) := by
        dsimp only [e'Z]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        linarith only [h1, he_posR]
      exact_mod_cast h0
    have he'Z_lt : e'Z < 2 * (e : ℤ) := by
      have h0 : (e'Z : ℝ) < 2 * (e : ℝ) := by
        dsimp only [e'Z]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; exact h2
      exact_mod_cast h0
    dsimp only [toTriple]
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hsb.1, hsb.2⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hfib_se := Finset.sum_fiberwise_of_maps_to
    (g := fun u : ℕ × ℕ × ℤ => (u.1, u.2.1)) (s := Timg) (t := SE_box) hmaps_se (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_se
  have hper_se : ∀ se ∈ SE_box, ((Timg.filter fun u => (u.1, u.2.1) = se).card : ℝ) ≤ 17 := by
    intro se _
    set Fx := Timg.filter fun u => (u.1, u.2.1) = se
    let Xset : Finset ℤ := Fx.image fun u => u.2.2
    have hX_eq : Fx.card = Xset.card :=
      (Finset.card_image_of_injOn fun a ha b_pt hb hab => by
        have haF := (Finset.mem_filter.mp ha).2; have hbF := (Finset.mem_filter.mp hb).2
        have heq := haF.trans hbF.symm
        exact Prod.ext (Prod.ext_iff.mp heq).1 (Prod.ext (Prod.ext_iff.mp heq).2 hab)).symm
    rw [hX_eq]
    have hint := card_real_interval_le (L := (1 : ℝ) / 16 - ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) * α)
      (U := 16 - ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) * α) Xset ?_
    · have : 16 - ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) * α -
          ((1 : ℝ) / 16 - ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) * α) = 255 / 16 := by ring
      rw [this, max_eq_right (by norm_num)] at hint; linarith only [hint]
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨huT, huse⟩ := Finset.mem_filter.mp hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huT
      obtain ⟨hpS, hpI⟩ := Finset.mem_sigma.mp hp
      dsimp only [I_of] at hpI; unfold caseB_I_of at hpI
      obtain ⟨_, h1, _, hqlo, hqhi⟩ := Finset.mem_filter.mp hpI
      have hs_e : p.1.1 = se.1 := (Prod.ext_iff.mp huse).1
      have he'_e : (((baseT p.1).1 : ℤ) + ((q / q.gcd p.1.1 : ℕ) : ℤ) * p.2).toNat = se.2 :=
        (Prod.ext_iff.mp huse).2
      set e'Z : ℤ := ((baseT p.1).1 : ℤ) + ((q / q.gcd p.1.1 : ℕ) : ℤ) * p.2
      have he'Z_nn : 0 ≤ e'Z := by
        have h0 : (0 : ℝ) ≤ (e'Z : ℝ) := by
          dsimp only [e'Z]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
          linarith only [h1, he_posR]
        exact_mod_cast h0
      have he'R : (e'Z : ℝ) = (se.2 : ℝ) := by
        have : (e'Z.toNat : ℤ) = e'Z := Int.toNat_of_nonneg he'Z_nn
        rw [he'_e] at this; exact_mod_cast this.symm
      have hqs : (q : ℤ) * ((p.1.1 / q.gcd p.1.1 : ℕ) : ℤ) =
          ((q / q.gcd p.1.1 : ℕ) : ℤ) * (p.1.1 : ℤ) := by
        have hκ := Nat.gcd_pos_of_pos_left p.1.1 hq_pos
        have h1' : q * (p.1.1 / q.gcd p.1.1) = (q / q.gcd p.1.1) * p.1.1 := by
          apply Nat.eq_of_mul_eq_mul_left hκ
          calc _ = q * (q.gcd p.1.1 * (p.1.1 / q.gcd p.1.1)) := by ring
            _ = q * p.1.1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right q p.1.1)]
            _ = (q.gcd p.1.1 * (q / q.gcd p.1.1)) * p.1.1 := by
                rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q p.1.1)]
            _ = _ := by ring
        exact_mod_cast h1'
      have hξ_id : (p.1.2 : ℝ) = (q : ℝ) * ((toTriple p).2.2 : ℝ) +
          (c : ℝ) * ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) := by
        have hbase' := hbase_eq p.1 hpS
        have hZ : p.1.2 = (q : ℤ) * ((baseT p.1).2.2 - c * ((p.1.1 / q.gcd p.1.1 : ℕ) : ℤ) * p.2) +
            c * (e'Z * (p.1.1 : ℤ) - (b : ℤ)) := by
          dsimp only [e'Z]; linear_combination -hbase' + c * p.2 * hqs
        have hR : (p.1.2 : ℝ) = (q : ℝ) * ((toTriple p).2.2 : ℝ) +
            (c : ℝ) * ((e'Z : ℝ) * (p.1.1 : ℝ) - (b : ℝ)) := by
          dsimp only [toTriple]; exact_mod_cast hZ
        rwa [he'R, hs_e] at hR
      have he'R' : ((baseT p.1).1 : ℝ) + ((q / q.gcd p.1.1 : ℕ) : ℝ) * (p.2 : ℝ) = (se.2 : ℝ) := by
        rw [← he'R]; dsimp only [e'Z]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [he'R', hs_e, hξ_id] at hqlo hqhi
      have hsimp : (q : ℝ) * ((toTriple p).2.2 : ℝ) + (c : ℝ) * ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) +
          ((q : ℝ) * α - (c : ℝ)) * ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) =
          (q : ℝ) * (((toTriple p).2.2 : ℝ) + ((se.2 : ℝ) * (se.1 : ℝ) - (b : ℝ)) * α) := by ring
      rw [hsimp] at hqlo hqhi
      constructor <;> nlinarith only [hqlo, hqhi, hq_posR]
  rw [← hfib_se, Nat.cast_sum]
  calc ∑ se ∈ SE_box, ((Timg.filter fun u => (u.1, u.2.1) = se).card : ℝ)
      ≤ ∑ _se ∈ SE_box, (17 : ℝ) := Finset.sum_le_sum hper_se
    _ = (SE_box.card : ℝ) * 17 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (Y : ℝ) / (e : ℝ)) * (2 * (e : ℝ)) * 17 := by
        have hSE : (SE_box.card : ℝ) = ((4 * Y / e : ℕ) : ℝ) * (2 * (e : ℝ)) := by
          dsimp only [SE_box]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
          push_cast; ring
        have hdiv : ((4 * Y / e : ℕ) : ℝ) ≤ 4 * (Y : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_posR]; exact_mod_cast Nat.div_mul_le_self (4 * Y) e
        rw [hSE]; nlinarith only [hdiv, he_posR]
    _ = 136 * (Y : ℝ) := by field_simp [he_posR.ne']; ring

private theorem caseB_SXi_exc_cards (Y b p_e p' : ℕ) (c : ℤ) (SXi : Finset (ℕ × ℤ))
    (hYpos : (0 : ℝ) < (Y : ℝ)) (hYbig : (2 : ℝ) ^ (900 : ℕ) ≤ (Y : ℝ))
    (hpe_gt : (Y : ℝ) ^ ((3 : ℝ) / 4) < (p_e : ℝ)) (hp'_gt : (Y : ℝ) ^ ((3 : ℝ) / 4) < (p' : ℝ))
    (hSXi_bd : ∀ sξ ∈ SXi,
      1 ≤ sξ.1 ∧ (sξ.1 : ℝ) < 4 * (Y : ℝ) ^ ((1 : ℝ) / 4) ∧
      |(sξ.2 : ℝ)| ≤ 51 * (Y : ℝ) ^ ((51 : ℝ) / 100)) :
    (SXi.card : ℝ) ≤ 412 * (Y : ℝ) ^ ((76 : ℝ) / 100) ∧
    ((SXi.filter fun sξ => (p_e : ℤ) ∣ sξ.2 + c * (b : ℤ) ∨ (p' : ℤ) ∣ sξ.2).card : ℝ) ≤
      8 * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
  let Sbox := Finset.Icc 1 ⌊4 * (Y : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  have hSbox : (Sbox.card : ℝ) ≤ 4 * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [Sbox]; rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  constructor
  · let Xibox := Finset.Icc (-(⌊51 * (Y : ℝ) ^ ((51 : ℝ) / 100)⌋ + 1))
      (⌊51 * (Y : ℝ) ^ ((51 : ℝ) / 100)⌋ + 1)
    have hsub : SXi ⊆ Sbox ×ˢ Xibox := by
      intro sξ hsξ
      obtain ⟨h1, h2, h4⟩ := hSXi_bd sξ hsξ
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2.le⟩,
        Finset.mem_Icc.mpr ?_⟩
      have hfl := Int.lt_floor_add_one (51 * (Y : ℝ) ^ ((51 : ℝ) / 100))
      have hab := abs_le.mp h4
      constructor
      · have : ((-(⌊51 * (Y : ℝ) ^ ((51 : ℝ) / 100)⌋ + 1) : ℤ) : ℝ) ≤ (sξ.2 : ℝ) := by
          push_cast; linarith only [hab.1, hfl]
        exact_mod_cast this
      · have : (sξ.2 : ℝ) ≤ ((⌊51 * (Y : ℝ) ^ ((51 : ℝ) / 100)⌋ + 1 : ℤ) : ℝ) := by
          push_cast; linarith only [hab.2, hfl]
        exact_mod_cast this
    have hXibox : (Xibox.card : ℝ) ≤ 103 * (Y : ℝ) ^ ((51 : ℝ) / 100) := by
      dsimp only [Xibox]; rw [Int.card_Icc]
      set M : ℤ := ⌊51 * (Y : ℝ) ^ ((51 : ℝ) / 100)⌋
      have hM_nn : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
      have hM_le : (M : ℝ) ≤ 51 * (Y : ℝ) ^ ((51 : ℝ) / 100) := Int.floor_le _
      have htoNat : ((M + 1 + 1 - -(M + 1)).toNat : ℝ) = 2 * (M : ℝ) + 3 := by
        have : ((M + 1 + 1 - -(M + 1)).toNat : ℤ) = 2 * M + 3 := by omega
        exact_mod_cast this
      have hY51 : (3 : ℝ) ≤ (Y : ℝ) ^ ((51 : ℝ) / 100) := by
        have h := two_pow_900_rpow_ge hYbig (by norm_num : (0 : ℝ) ≤ 51 / 100) (m := 2) (by norm_num)
        norm_num at h; linarith only [h]
      rw [htoNat]; linarith only [hM_le, hY51]
    calc (SXi.card : ℝ) ≤ ((Sbox ×ˢ Xibox).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (Sbox.card : ℝ) * (Xibox.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
      _ ≤ (4 * (Y : ℝ) ^ ((1 : ℝ) / 4)) * (103 * (Y : ℝ) ^ ((51 : ℝ) / 100)) :=
          mul_le_mul hSbox hXibox (Nat.cast_nonneg _) (by positivity)
      _ = 412 * ((Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((51 : ℝ) / 100)) := by ring
      _ = 412 * (Y : ℝ) ^ ((76 : ℝ) / 100) := by
          rw [← Real.rpow_add hYpos, show (1 : ℝ) / 4 + (51 : ℝ) / 100 = (76 : ℝ) / 100 by norm_num]
  · set Exc := SXi.filter fun sξ => (p_e : ℤ) ∣ sξ.2 + c * (b : ℤ) ∨ (p' : ℤ) ∣ sξ.2
    have hmaps_s : ∀ sξ ∈ Exc, sξ.1 ∈ Sbox := fun sξ hsξ => by
      have hbd := hSXi_bd sξ (Finset.mem_filter.mp hsξ).1
      exact Finset.mem_Icc.mpr ⟨hbd.1, Nat.le_floor hbd.2.1.le⟩
    have hfib_s := Finset.sum_fiberwise_of_maps_to
      (g := Prod.fst) (s := Exc) (t := Sbox) hmaps_s (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_s
    have h102 : 102 * (Y : ℝ) ^ ((51 : ℝ) / 100) < (Y : ℝ) ^ ((3 : ℝ) / 4) := by
      have hY24 : (2 : ℝ) ^ (7 : ℕ) ≤ (Y : ℝ) ^ ((24 : ℝ) / 100) :=
        two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
      have hadd : (Y : ℝ) ^ ((24 : ℝ) / 100) * (Y : ℝ) ^ ((51 : ℝ) / 100) =
          (Y : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hYpos, show (24 : ℝ) / 100 + (51 : ℝ) / 100 = (3 : ℝ) / 4 by norm_num]
      norm_num at hY24
      nlinarith only [hY24, hadd, Real.rpow_pos_of_pos hYpos ((51 : ℝ) / 100)]
    have hper_s : ∀ s ∈ Sbox, (Exc.filter fun sξ => sξ.1 = s).card ≤ 2 := by
      intro s _
      set Fs := Exc.filter fun sξ => sξ.1 = s
      set F1 := Fs.filter fun sξ => (p_e : ℤ) ∣ sξ.2 + c * (b : ℤ)
      set F2 := Fs.filter fun sξ => (p' : ℤ) ∣ sξ.2
      have hsub : Fs ⊆ F1 ∪ F2 := fun sξ hsξ => by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hsξ).1).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsξ, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsξ, h2⟩)
      have hF1 : F1.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
        obtain ⟨hxFs, hx1⟩ := Finset.mem_filter.mp hx; obtain ⟨hyFs, hy1⟩ := Finset.mem_filter.mp hy
        have hdvd : (p_e : ℤ) ∣ x.2 - y.2 := by
          have : x.2 - y.2 = (x.2 + c * (b : ℤ)) - (y.2 + c * (b : ℤ)) := by ring
          rw [this]; exact dvd_sub hx1 hy1
        have hxbd := (hSXi_bd x (Finset.mem_filter.mp (Finset.mem_filter.mp hxFs).1).1).2.2
        have hybd := (hSXi_bd y (Finset.mem_filter.mp (Finset.mem_filter.mp hyFs).1).1).2.2
        have hdiff_lt : |((x.2 - y.2 : ℤ) : ℝ)| < (p_e : ℝ) := by
          push_cast; linarith only [abs_sub (x.2 : ℝ) (y.2 : ℝ), hxbd, hybd, h102, hpe_gt]
        have hxy2 : x.2 = y.2 := by
          by_contra hne
          have habs_dvd : (p_e : ℤ) ∣ |x.2 - y.2| := by
            obtain ⟨k, hk⟩ := hdvd
            rcases abs_choice (x.2 - y.2) with h | h
            · exact ⟨k, h.trans hk⟩
            · exact ⟨-k, by rw [h, hk]; ring⟩
          have hle : (p_e : ℤ) ≤ |x.2 - y.2| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) habs_dvd
          have hleR : (p_e : ℝ) ≤ |((x.2 - y.2 : ℤ) : ℝ)| := by exact_mod_cast hle
          linarith only [hleR, hdiff_lt]
        exact Prod.ext ((Finset.mem_filter.mp hxFs).2.trans (Finset.mem_filter.mp hyFs).2.symm) hxy2
      have hF2 : F2.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
        obtain ⟨hxFs, hx2⟩ := Finset.mem_filter.mp hx; obtain ⟨hyFs, hy2⟩ := Finset.mem_filter.mp hy
        have hdvd : (p' : ℤ) ∣ x.2 - y.2 := dvd_sub hx2 hy2
        have hxbd := (hSXi_bd x (Finset.mem_filter.mp (Finset.mem_filter.mp hxFs).1).1).2.2
        have hybd := (hSXi_bd y (Finset.mem_filter.mp (Finset.mem_filter.mp hyFs).1).1).2.2
        have hdiff_lt : |((x.2 - y.2 : ℤ) : ℝ)| < (p' : ℝ) := by
          push_cast; linarith only [abs_sub (x.2 : ℝ) (y.2 : ℝ), hxbd, hybd, h102, hp'_gt]
        have hxy2 : x.2 = y.2 := by
          by_contra hne
          have habs_dvd : (p' : ℤ) ∣ |x.2 - y.2| := by
            obtain ⟨k, hk⟩ := hdvd
            rcases abs_choice (x.2 - y.2) with h | h
            · exact ⟨k, h.trans hk⟩
            · exact ⟨-k, by rw [h, hk]; ring⟩
          have hle : (p' : ℤ) ≤ |x.2 - y.2| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) habs_dvd
          have hleR : (p' : ℝ) ≤ |((x.2 - y.2 : ℤ) : ℝ)| := by exact_mod_cast hle
          linarith only [hleR, hdiff_lt]
        exact Prod.ext ((Finset.mem_filter.mp hxFs).2.trans (Finset.mem_filter.mp hyFs).2.symm) hxy2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le F1 F2).trans (by omega))
    have hcard_nat : Exc.card ≤ 2 * Sbox.card := by
      rw [← hfib_s]
      calc ∑ s ∈ Sbox, (Exc.filter fun sξ => sξ.1 = s).card
          ≤ ∑ _s ∈ Sbox, 2 := Finset.sum_le_sum hper_s
        _ = 2 * Sbox.card := by simp [mul_comm]
    have hcardR : (Exc.card : ℝ) ≤ 2 * (Sbox.card : ℝ) := by exact_mod_cast hcard_nat
    linarith only [hcardR, hSbox]

private theorem caseB_Vsl_le_I (q b : ℕ) (c : ℤ) (sξ : ℕ × ℤ) (Vsl : Finset (ℕ × ℕ × ℤ))
    (bT : ℕ × ℕ × ℤ) (I_sξ : Finset ℤ)
    (hq_pos : 0 < q) (hcop_qc : q.Coprime c.natAbs)
    (hVsl : ∀ t ∈ Vsl, t.2.1 = sξ.1 ∧ (q : ℤ) * t.2.2 + c * ((t.1 : ℤ) * (t.2.1 : ℤ) - (b : ℤ)) = sξ.2)
    (hb : bT.2.1 = sξ.1 ∧ (q : ℤ) * bT.2.2 + c * ((bT.1 : ℤ) * (bT.2.1 : ℤ) - (b : ℤ)) = sξ.2)
    (hI_mem : ∀ t ∈ Vsl, ((t.1 : ℤ) - (bT.1 : ℤ)) / ((q / q.gcd sξ.1 : ℕ) : ℤ) ∈ I_sξ) :
    Vsl.card ≤ I_sξ.card := by
  let n_of : ℕ × ℕ × ℤ → ℤ := fun t => ((t.1 : ℤ) - (bT.1 : ℤ)) / ((q / q.gcd sξ.1 : ℕ) : ℤ)
  refine Finset.card_le_card_of_injOn n_of hI_mem ?_
  intro t₁ ht₁ t₂ ht₂ hn_eq
  obtain ⟨hs1, hξ1⟩ := hVsl t₁ ht₁; obtain ⟨hs2, hξ2⟩ := hVsl t₂ ht₂
  set κ := q.gcd sξ.1; set q₁ := q / κ; set s₁ := sξ.1 / κ
  have hκ_pos : 0 < κ := Nat.gcd_pos_of_pos_left sξ.1 hq_pos
  have hcopZ : IsCoprime (q₁ : ℤ) (c * (s₁ : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc := (hcop_qc.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q sξ.1))).mul_right
      (Nat.coprime_div_gcd_div_gcd hκ_pos)
    simpa [Int.gcd, Int.natAbs_mul] using hc
  have hdvd_of : ∀ t ∈ Vsl, (q₁ : ℤ) ∣ (t.1 : ℤ) - (bT.1 : ℤ) := fun t ht => by
    obtain ⟨hts, htξ⟩ := hVsl t ht
    have hdiff : (q : ℤ) * (t.2.2 - bT.2.2) + c * (sξ.1 : ℤ) * ((t.1 : ℤ) - (bT.1 : ℤ)) = 0 := by
      rw [hts] at htξ; have hbb := hb.2; rw [hb.1] at hbb; linear_combination htξ - hbb
    have hqZ : (q : ℤ) = (κ : ℤ) * (q₁ : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left q sξ.1)).symm
    have hsZ : (sξ.1 : ℤ) = (κ : ℤ) * (s₁ : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right q sξ.1)).symm
    have hdiff1 : (q₁ : ℤ) * (t.2.2 - bT.2.2) + (c * (s₁ : ℤ)) * ((t.1 : ℤ) - (bT.1 : ℤ)) = 0 := by
      apply mul_left_cancel₀ (by exact_mod_cast hκ_pos.ne' : (κ : ℤ) ≠ 0)
      rw [mul_zero]; rw [hqZ, hsZ] at hdiff; linear_combination hdiff
    exact hcopZ.dvd_of_dvd_mul_left ⟨-(t.2.2 - bT.2.2), by linear_combination hdiff1⟩
  have he'1 : (t₁.1 : ℤ) - (bT.1 : ℤ) = (q₁ : ℤ) * n_of t₁ := (Int.mul_ediv_cancel' (hdvd_of t₁ ht₁)).symm
  have he'2 : (t₂.1 : ℤ) - (bT.1 : ℤ) = (q₁ : ℤ) * n_of t₂ := (Int.mul_ediv_cancel' (hdvd_of t₂ ht₂)).symm
  have ht1_eq : t₁.1 = t₂.1 := by
    exact_mod_cast (show (t₁.1 : ℤ) = (t₂.1 : ℤ) by rw [hn_eq] at he'1; linarith only [he'1, he'2])
  have hx_eq : t₁.2.2 = t₂.2.2 := by
    rw [hs1, ht1_eq] at hξ1; rw [hs2] at hξ2
    exact mul_left_cancel₀ (by exact_mod_cast hq_pos.ne' : (q : ℤ) ≠ 0) (by linear_combination hξ1 - hξ2)
  exact Prod.ext ht1_eq (Prod.ext (hs1.trans hs2.symm) hx_eq)

set_option maxHeartbeats 1200000 in
/-- Lemma C.4, Case B (Section C.7): there exist absolute constants `Y₀ ≥ 10^6` and `C_B > 0`
such that whenever `P.Y ≥ Y₀` and `e`, `b'` each have a prime `> Y^(3/4)`,
the pairs `(v, r') ∈ gramPairs n r` with `d' ≠ d`, departing product `b'`, and `d / gcd(d, d') = e`
number at most `C_B * Y^(199/200)`. -/
theorem gram_diff_top_exists :
    ∃ Y₀ : ℕ, 10 ^ 6 ≤ Y₀ ∧ ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (P : SMP) (n : P.Memory) (r : ↥P.states × ℕ) (b' e p_e p' : ℕ),
        4 ≤ P.H →
        ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
        Y₀ ≤ P.Y →
        p_e.Prime → p_e ∣ e → (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (p_e : ℝ) →
        p'.Prime → p' ∣ b' → (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (p' : ℝ) →
        (((P.gramPairs n r).filter fun cr' =>
            cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e).card : ℝ) ≤
          C_B * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
  obtain ⟨Q₀, _, C_sr, hC_sr, hSR⟩ := short_rect_congruences ((1 : ℝ) / 4000) (by norm_num)
  refine ⟨max Q₀ (2 ^ 900), ?_, 33 * (200 + 1500 * C_sr), by positivity, ?_⟩
  · have h1 : 10 ^ 6 ≤ 2 ^ 20 := by norm_num
    exact h1.trans ((Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 900)).trans (le_max_right _ _))
  intro P n r b' e p_e p' hH sc hY₀ hpe_pr hpe_dvd hpe_gt hp'_pr hp'_dvd hp'_gt
  set G := (P.gramPairs n r).filter fun cr' =>
    cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e with hGdef
  by_cases hGe : G.Nonempty
  · obtain ⟨cr₀, hcr₀⟩ := hGe
    obtain ⟨hcr₀m, hne0, hb'0, he0⟩ := Finset.mem_filter.mp hcr₀
    obtain ⟨_, hlr0, hlr0'⟩ := P.mem_gramPairs.mp hcr₀m
    have hs : 0 < P.s := by linarith [sc.sRange.1]
    have hfr0 := P.rowColLive_data hH hlr0
    have hfr0' := P.rowColLive_data hH hlr0'
    have hd0 := P.diff_shared_data hH hs hlr0 hlr0' hne0
    set w : Point := r.1.val.1
    set d : ℕ := r.2
    set b : ℕ := r.1.val.2 / d
    set g : ℕ := d / e
    have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hYbig : (2 : ℝ) ^ (900 : ℕ) ≤ (P.Y : ℝ) := by
      exact_mod_cast (le_max_right Q₀ (2 ^ 900)).trans hY₀
    have hQ₀Y : Q₀ ≤ P.Y := (le_max_left Q₀ (2 ^ 900)).trans hY₀
    have hw_prim := (P.state_props r.1.property).1
    have hws := P.wbox_tau_mem (P.state_props r.1.property).2.2.1
    have he_gt1 : 1 < e := he0 ▸ hd0.he_gt1
    have he_pos : 0 < e := by omega
    have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hge_eq : g * e = d := Nat.div_mul_cancel (he0 ▸ hd0.he_dvd_d)
    have hg_eq_of : ∀ cr' ∈ G, d.gcd cr'.2.2 = g := by
      intro cr' hcr'
      obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp hcr'
      obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
      have h1 : d.gcd cr'.2.2 * e = d := by
        rw [← he']; exact (P.diff_shared_data hH hs hlr hlr' hne').hd_eq.symm
      exact Nat.eq_of_mul_eq_mul_right he_pos (h1.trans hge_eq.symm)
    -- Step 1: Rational approximation (C.30) via LatticeStrip.rational_approx_C30
    set α : ℝ := (d : ℝ) * rrel P.r w
    have hG1sharp := P.rowColLive_G1sharp hH hlr0
    have hY16 : (16 : ℝ) ≤ (P.Y : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (P.Y : ℝ) ^ (1 : ℝ) :=
        two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h1; norm_num at h1; exact_mod_cast h1
    obtain ⟨q, c, hcop_qc, hq_lo_raw, hq_hi_raw, hqa_c_raw, hpe_ndvd_c⟩ :=
      rational_approx_C30 (P.Y : ℝ) hY16 α p_e hpe_pr fun l hl1 hlle => by
        have h := hG1sharp l (Finset.mem_Icc.mpr ⟨hl1, Nat.le_floor hlle⟩)
        simpa only [distInt, α, mul_assoc] using h
    have hsq3 := sqrt3_gt_three_halves
    have hq_lo : (3 : ℝ) / 8 * (P.Y : ℝ) ^ ((49 : ℝ) / 100) ≤ (q : ℝ) := by
      have : (3 : ℝ) / 8 ≤ Real.sqrt 3 / 4 := by linarith only [hsq3]
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans hq_lo_raw
    have hq_hi : (q : ℝ) ≤ (8 : ℝ) / 3 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
      have h1 : 4 / Real.sqrt 3 ≤ (8 : ℝ) / 3 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith only [hsq3]
      exact hq_hi_raw.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    have hqa_c : |(q : ℝ) * α - (c : ℝ)| ≤ (8 : ℝ) / 3 * (P.Y : ℝ) ^ (-(49 : ℝ) / 100) := by
      have h1 : 4 / Real.sqrt 3 ≤ (8 : ℝ) / 3 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith only [hsq3]
      exact hqa_c_raw.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    have hq_pos : 0 < q := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (P.Y : ℝ) ^ ((49 : ℝ) / 100) :=
        two_pow_900_rpow_ge hYbig (by norm_num) (by norm_num)
      norm_num at h1; exact_mod_cast (by linarith only [h1, hq_lo] : (0 : ℝ) < (q : ℝ))
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    -- Step 2: Map G → V with fiber size ≤ 33
    let tripleOf : ↥P.states × (↥P.states × ℕ) → ℕ × ℕ × ℤ :=
      fun cr' => (cr'.2.2 / g, (cr'.1.val.2 / cr'.2.2) / e, coord w cr'.1.val.1)
    let V : Finset (ℕ × ℕ × ℤ) := G.image tripleOf
    have hG_le_33V : G.card ≤ 33 * V.card := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (g := tripleOf) (s := G) (t := V) (fun cr' h => Finset.mem_image_of_mem _ h) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]
      calc ∑ t ∈ V, (G.filter fun cr' => tripleOf cr' = t).card
          ≤ ∑ _t ∈ V, 33 := Finset.sum_le_sum fun t _ => by
            set F := G.filter fun cr' => tripleOf cr' = t
            by_cases hFe : F.Nonempty
            · obtain ⟨cr₁, hcr₁⟩ := hFe
              obtain ⟨hcr₁G, htr₁⟩ := Finset.mem_filter.mp hcr₁
              obtain ⟨hcr₁m, hne₁, hb'₁, he₁⟩ := Finset.mem_filter.mp (hGdef ▸ hcr₁G)
              obtain ⟨_, hlr₁, hlr₁'⟩ := P.mem_gramPairs.mp hcr₁m
              have hd₁ := P.diff_shared_data hH hs hlr₁ hlr₁' hne₁
              have hgeq₁ := hg_eq_of cr₁ hcr₁G
              have hinj_z : Set.InjOn (fun cr' : ↥P.states × (↥P.states × ℕ) => cr'.2.1.val.1) (F : Set _) := by
                intro a ha b_pt hb hza
                obtain ⟨haG, hat⟩ := Finset.mem_filter.mp ha
                obtain ⟨hbG, hbt⟩ := Finset.mem_filter.mp hb
                obtain ⟨ham, hane, hab', hae⟩ := Finset.mem_filter.mp (hGdef ▸ haG)
                obtain ⟨hbm, hbne, hbb', hbe⟩ := Finset.mem_filter.mp (hGdef ▸ hbG)
                have htr_eq : tripleOf a = tripleOf b_pt := hat.trans hbt.symm
                refine P.diff_shared_inj_zes hH hs (hGdef ▸ haG) (hGdef ▸ hbG) ?_
                dsimp only
                have hfst : a.2.2 / g = b_pt.2.2 / g := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr_eq
                have hsnd : (a.1.val.2 / a.2.2) / e = (b_pt.1.val.2 / b_pt.2.2) / e :=
                  congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr_eq
                refine Prod.ext hza (Prod.ext ?_ hsnd)
                change a.2.2 / d.gcd a.2.2 = b_pt.2.2 / d.gcd b_pt.2.2
                rw [hg_eq_of a haG, hg_eq_of b_pt hbG]; exact hfst
              rw [← Finset.card_image_of_injOn hinj_z]
              have hv_all : ∀ cr' ∈ F, cr'.1 = cr₁.1 ∧ cr'.2.2 = cr₁.2.2 ∧
                  det cr₁.1.val.1 cr'.2.1.val.1 = (cr₁.2.1.val.2 : ℤ) - (cr₁.1.val.2 : ℤ) := by
                intro cr' hcr'
                obtain ⟨hcr'G, htr'⟩ := Finset.mem_filter.mp hcr'
                obtain ⟨hcr'm, hne', hb'e, hee⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
                obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
                have hd' := P.diff_shared_data hH hs hlr hlr' hne'
                have hgeq' := hg_eq_of cr' hcr'G
                have htr_eq : tripleOf cr' = tripleOf cr₁ := htr'.trans htr₁.symm
                have he'eq : cr'.2.2 / g = cr₁.2.2 / g := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr_eq
                have hseq : (cr'.1.val.2 / cr'.2.2) / e = (cr₁.1.val.2 / cr₁.2.2) / e :=
                  congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr_eq
                have hxeq : coord w cr'.1.val.1 = coord w cr₁.1.val.1 :=
                  congrArg (fun u : ℕ × ℕ × ℤ => u.2.2) htr_eq
                have hd'_eq : cr'.2.2 = cr₁.2.2 := by
                  rw [hd'.hd'_eq, hd₁.hd'_eq, hgeq', hgeq₁, he'eq]
                have hc'_eq : cr'.1.val.2 = cr₁.1.val.2 := by
                  have h1 := hd'.hc'_eq; have h2 := hd₁.hc'_eq
                  have heer : r.2 / r.2.gcd cr'.2.2 = e := hee
                  have hgr : r.2.gcd cr'.2.2 = g := hgeq'
                  have he1r : r.2 / r.2.gcd cr₁.2.2 = e := he₁
                  have hg1r : r.2.gcd cr₁.2.2 = g := hgeq₁
                  rw [heer, hgr] at h1; rw [he1r, hg1r] at h2
                  rw [h1, h2, he'eq, hseq]
                have hdet_eq : det w cr'.1.val.1 = det w cr₁.1.val.1 := by
                  have e1 := hlr.2.2.1; have e2 := hlr₁.2.2.1; unfold rawDet at e1 e2; rw [e1, e2, hc'_eq]
                have hv_eq : cr'.1 = cr₁.1 :=
                  Subtype.ext (Prod.ext (coord_injective hw_prim hxeq hdet_eq) hc'_eq)
                have hu'_eq : cr'.2.1.val.2 = cr₁.2.1.val.2 := by
                  rw [(P.rowColLive_data hH hlr').hu_eq, (P.rowColLive_data hH hlr₁').hu_eq,
                    hb'e, hb'₁, hd'_eq]
                have hdet_vz : det cr₁.1.val.1 cr'.2.1.val.1 = (cr₁.2.1.val.2 : ℤ) - (cr₁.1.val.2 : ℤ) := by
                  have h1 := hlr'.2.2.1; unfold rawDet at h1; unfold det at h1 ⊢
                  rw [hv_eq, hu'_eq] at h1; linarith only [h1]
                exact ⟨hv_eq, hd'_eq, hdet_vz⟩
              refine det_fiber_card (j := (cr₁.2.1.val.2 : ℤ) - (cr₁.1.val.2 : ℤ)) hs
                (P.state_props cr₁.1.property).1 (P.wbox_tau_mem (P.state_props cr₁.1.property).2.2.1) _ ?_
              intro z hz
              obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hz
              exact ⟨P.wbox_tau_mem (P.state_props cr'.2.1.property).2.2.1, (hv_all cr' hcr').2.2⟩
            · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]; simp
        _ = 33 * V.card := by simp [mul_comm]
    -- Step 3: Slice V by (s, ξ)
    let ξ_of : (ℕ × ℕ × ℤ) → ℤ := fun t => (q : ℤ) * t.2.2 + c * ((t.1 : ℤ) * (t.2.1 : ℤ) - (b : ℤ))
    have hV_bounds : ∀ t ∈ V,
        1 ≤ t.2.1 ∧ (t.2.1 : ℝ) < 4 * (P.Y : ℝ) ^ ((1 : ℝ) / 4) ∧
        t.2.1 ≤ 4 * P.Y / e ∧
        |(ξ_of t : ℝ)| ≤ 51 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
      intro t ht
      obtain ⟨cr', hcr'G, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
      obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
      have hfr := P.rowColLive_data hH hlr
      have hd' := P.diff_shared_data hH hs hlr hlr' hne'
      have hgeq := hg_eq_of cr' hcr'G
      have he'r : r.2 / r.2.gcd cr'.2.2 = e := he'
      have hgr : r.2.gcd cr'.2.2 = g := hgeq
      set e' : ℕ := cr'.2.2 / g
      set s : ℕ := (cr'.1.val.2 / cr'.2.2) / e
      set x : ℤ := coord w cr'.1.val.1
      have hes : e * s ≤ 4 * P.Y := by have := hd'.hes_le; rwa [he'r] at this
      have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by
        have ha' : cr'.1.val.2 / cr'.2.2 = e * s := by have := hd'.ha'_eq; rwa [he'r] at this
        have hv := (P.rowColLive_data hH hlr').hv_eq
        rw [ha', h0, mul_zero, zero_mul] at hv; exact (P.state_props cr'.1.property).2.1 hv
      have hs_div : s ≤ 4 * P.Y / e := (Nat.le_div_iff_mul_le he_pos).mpr (by rw [Nat.mul_comm]; exact hes)
      have he_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (e : ℝ) :=
        hpe_gt.trans_le (by exact_mod_cast Nat.le_of_dvd he_pos hpe_dvd)
      have hs_lt : (s : ℝ) < 4 * (P.Y : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (e : ℝ) * (s : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast hes
        have h2 : (P.Y : ℝ) ^ ((3 : ℝ) / 4) * (s : ℝ) < 4 * (P.Y : ℝ) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right he_gt (by exact_mod_cast hs_pos)) h1
        have hpow : (P.Y : ℝ) ^ ((3 : ℝ) / 4) * (P.Y : ℝ) ^ ((1 : ℝ) / 4) = (P.Y : ℝ) := by
          rw [← Real.rpow_add hYpos]; norm_num
        nlinarith only [h2, hpow, Real.rpow_pos_of_pos hYpos ((3 : ℝ) / 4)]
      have hvs := P.wbox_tau_mem (P.state_props cr'.1.property).2.2.1
      have hgd_wv : (g : ℤ) ∣ det w cr'.1.val.1 := hgr ▸ hd'.hgd_wv
      have htv_eq := (frame_tau_ratio hs hw_prim hws hvs hgd_wv).1
      have htv_bd := (frame_tau_ratio hs hw_prim hws hvs hgd_wv).2
      have hy_eq : det w cr'.1.val.1 / (g : ℤ) = (e : ℤ) * ((e' : ℤ) * (s : ℤ) - (b : ℤ)) := by
        have := hd'.hy_eq; rwa [he'r, hgr] at this
      have hd_geR : (d : ℝ) = (g : ℝ) * (e : ℝ) := by exact_mod_cast hge_eq.symm
      set τv : ℝ := tau P.r cr'.1.val.1 / tau P.r w
      have htv_lin : τv = (x : ℝ) + ((e' : ℝ) * (s : ℝ) - (b : ℝ)) * α := by
        rw [← htv_eq, hy_eq]; dsimp only [α, x]; rw [hd_geR]; push_cast; ring
      have hξR : (ξ_of (e', s, x) : ℝ) = (q : ℝ) * τv -
          ((q : ℝ) * α - (c : ℝ)) * ((e' : ℝ) * (s : ℝ) - (b : ℝ)) := by
        dsimp only [ξ_of]; push_cast; linear_combination -(q : ℝ) * htv_lin
      have hab_le : |(e' : ℝ) * (s : ℝ) - (b : ℝ)| ≤ 3 * (P.Y : ℝ) := by
        have ha_eq : cr'.1.val.2 / d = e' * s := by have := hd'.ha_eq; rwa [he'r, hgr] at this
        have haI : P.Y ≤ e' * s ∧ e' * s ≤ 4 * P.Y := by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.ha_mem).1; rwa [ha_eq] at this
        have hbI : P.Y ≤ b ∧ b ≤ 4 * P.Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.hb_mem).1
        have : |((e' * s : ℕ) : ℝ) - (b : ℝ)| ≤ 3 * (P.Y : ℝ) := by
          rw [abs_le]
          constructor
          · exact_mod_cast (by omega : -(3 * (P.Y : ℤ)) ≤ ((e' * s : ℕ) : ℤ) - (b : ℤ))
          · exact_mod_cast (by omega : ((e' * s : ℕ) : ℤ) - (b : ℤ) ≤ 3 * (P.Y : ℤ))
        simpa [Nat.cast_mul] using this
      have hpow : (P.Y : ℝ) ^ (-(49 : ℝ) / 100) * (P.Y : ℝ) = (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        conv_lhs => rhs; rw [← Real.rpow_one (P.Y : ℝ)]
        rw [← Real.rpow_add hYpos, show -(49 : ℝ) / 100 + 1 = (51 : ℝ) / 100 by norm_num]
      have hτv_nn : 0 ≤ τv := by linarith only [htv_bd.1, htv_eq]
      have hτv_le16 : τv ≤ 16 := by linarith only [htv_bd.2, htv_eq]
      have h1 : |(q : ℝ) * τv| ≤ (128 : ℝ) / 3 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        rw [abs_of_nonneg (by positivity)]
        have := mul_le_mul hq_hi hτv_le16 hτv_nn (by positivity); linarith only [this]
      have h2 : |((q : ℝ) * α - (c : ℝ)) * ((e' : ℝ) * (s : ℝ) - (b : ℝ))| ≤
          8 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
        rw [abs_mul]
        calc _ ≤ ((8 : ℝ) / 3 * (P.Y : ℝ) ^ (-(49 : ℝ) / 100)) * (3 * (P.Y : ℝ)) :=
              mul_le_mul hqa_c hab_le (abs_nonneg _) (by positivity)
          _ = 8 * ((P.Y : ℝ) ^ (-(49 : ℝ) / 100) * (P.Y : ℝ)) := by ring
          _ = 8 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by rw [hpow]
      have htri : |(ξ_of (e', s, x) : ℝ)| ≤ |(q : ℝ) * τv| +
          |((q : ℝ) * α - (c : ℝ)) * ((e' : ℝ) * (s : ℝ) - (b : ℝ))| := by
        rw [hξR]; exact abs_sub _ _
      exact ⟨hs_pos, hs_lt, hs_div,
        by linarith only [htri, h1, h2, Real.rpow_pos_of_pos hYpos ((51 : ℝ) / 100)]⟩
    -- Build slice index set SXi and base solution + interval I_sξ for each (s, ξ) ∈ SXi
    let SXi : Finset (ℕ × ℤ) := V.image fun t => (t.2.1, ξ_of t)
    let Vsl : (ℕ × ℤ) → Finset (ℕ × ℕ × ℤ) := fun sξ =>
      V.filter fun t => t.2.1 = sξ.1 ∧ ξ_of t = sξ.2
    have hVsl_ne : ∀ sξ ∈ SXi, (Vsl sξ).Nonempty := by
      intro sξ hsξ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hsξ
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩
    let baseT : (ℕ × ℤ) → ℕ × ℕ × ℤ := fun sξ =>
      if h : sξ ∈ SXi then (hVsl_ne sξ h).choose else (1, 1, 0)
    have hbase_mem : ∀ sξ ∈ SXi, baseT sξ ∈ Vsl sξ := by
      intro sξ hsξ; simp only [baseT, dif_pos hsξ]; exact (hVsl_ne sξ hsξ).choose_spec
    let I_of : (ℕ × ℤ) → Finset ℤ := fun sξ => caseB_I_of e q b c α (baseT sξ).1 sξ
    -- Properties of I_of sξ: convexity, membership of n_of t, size bound (C.33), sum bound (C.34)
    have hI_conv : ∀ sξ, ∀ x ∈ I_of sξ, ∀ y ∈ I_of sξ, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ I_of sξ :=
      fun sξ => caseB_I_conv e q b c α (baseT sξ).1 sξ
    have hI_mem : ∀ sξ ∈ SXi, ∀ t ∈ Vsl sξ,
        (((t.1 : ℤ) - ((baseT sξ).1 : ℤ)) / ((q / q.gcd sξ.1 : ℕ) : ℤ)) ∈ I_of sξ := by
      intro sξ hsξ t ht
      have htV := (Finset.mem_filter.mp ht).1
      obtain ⟨hts, htξ⟩ := (Finset.mem_filter.mp ht).2
      have hbV := (Finset.mem_filter.mp (hbase_mem sξ hsξ)).1
      obtain ⟨hbs, hbξ⟩ := (Finset.mem_filter.mp (hbase_mem sξ hsξ)).2
      obtain ⟨cr', hcr'G, htr'⟩ := Finset.mem_image.mp htV
      obtain ⟨crb, hcrbG, htrb⟩ := Finset.mem_image.mp hbV
      obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
      obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
      have hd' := P.diff_shared_data hH hs hlr hlr' hne'
      have hgeq := hg_eq_of cr' hcr'G
      obtain ⟨hcrbm, hneb, _, heb⟩ := Finset.mem_filter.mp (hGdef ▸ hcrbG)
      obtain ⟨_, hlrb, hlrb'⟩ := P.mem_gramPairs.mp hcrbm
      have hdb := P.diff_shared_data hH hs hlrb hlrb' hneb
      have hgeqb := hg_eq_of crb hcrbG
      set κ := q.gcd sξ.1; set q₁ := q / κ; set s₁ := sξ.1 / κ
      have hκ_pos : 0 < κ := Nat.gcd_pos_of_pos_left sξ.1 hq_pos
      have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q sξ.1)) hκ_pos
      have hdvd : (q₁ : ℤ) ∣ (t.1 : ℤ) - ((baseT sξ).1 : ℤ) := by
        have hdiff : (q : ℤ) * (t.2.2 - (baseT sξ).2.2) +
            c * (sξ.1 : ℤ) * ((t.1 : ℤ) - ((baseT sξ).1 : ℤ)) = 0 := by
          dsimp only [ξ_of] at htξ hbξ; rw [hts] at htξ; rw [hbs] at hbξ
          linear_combination htξ - hbξ
        have hqZ : (q : ℤ) = (κ : ℤ) * (q₁ : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left q sξ.1)).symm
        have hsZ : (sξ.1 : ℤ) = (κ : ℤ) * (s₁ : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right q sξ.1)).symm
        have hdiff1 : (q₁ : ℤ) * (t.2.2 - (baseT sξ).2.2) +
            (c * (s₁ : ℤ)) * ((t.1 : ℤ) - ((baseT sξ).1 : ℤ)) = 0 := by
          apply mul_left_cancel₀ (by exact_mod_cast hκ_pos.ne' : (κ : ℤ) ≠ 0)
          rw [mul_zero]; rw [hqZ, hsZ] at hdiff; linear_combination hdiff
        have hcopZ : IsCoprime (q₁ : ℤ) (c * (s₁ : ℤ)) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hc := (hcop_qc.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q sξ.1))).mul_right
            (Nat.coprime_div_gcd_div_gcd hκ_pos)
          simpa [Int.gcd, Int.natAbs_mul] using hc
        exact hcopZ.dvd_of_dvd_mul_left ⟨-(t.2.2 - (baseT sξ).2.2), by linear_combination hdiff1⟩
      set m : ℤ := ((t.1 : ℤ) - ((baseT sξ).1 : ℤ)) / (q₁ : ℤ)
      have he'eq : ((baseT sξ).1 : ℤ) + (q₁ : ℤ) * m = (t.1 : ℤ) := by
        have := Int.mul_ediv_cancel' hdvd; linarith only [this]
      have he'eqR : ((baseT sξ).1 : ℝ) + (q₁ : ℝ) * (m : ℝ) = (t.1 : ℝ) := by exact_mod_cast he'eq
      have he'r : r.2 / r.2.gcd cr'.2.2 = e := he'
      have hgr : r.2.gcd cr'.2.2 = g := hgeq
      have hebr : r.2 / r.2.gcd crb.2.2 = e := heb
      have hgbr : r.2.gcd crb.2.2 = g := hgeqb
      have he'1 : e < 2 * t.1 := by
        have h1 := hd'.he_lt_2e'; have h2 : cr'.2.2 / g = t.1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr'
        rwa [he'r, hgr, h2] at h1
      have he'2 : t.1 < 2 * e := by
        have h1 := hd'.he'_lt_2e; have h2 : cr'.2.2 / g = t.1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr'
        rwa [he'r, hgr, h2] at h1
      have heb'2 : (baseT sξ).1 < 2 * e := by
        have h1 := hdb.he'_lt_2e; have h2 : crb.2.2 / g = (baseT sξ).1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htrb
        rwa [hebr, hgbr, h2] at h1
      have hm_bd : -(2 * (e : ℤ) + 1) ≤ m ∧ m ≤ 2 * (e : ℤ) + 1 := by
        have habs : |(q₁ : ℤ) * m| ≤ 2 * (e : ℤ) := by
          rw [show (q₁ : ℤ) * m = (t.1 : ℤ) - ((baseT sξ).1 : ℤ) by linarith only [he'eq], abs_le]
          constructor <;> omega
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q₁)] at habs
        have hq₁Z : (1 : ℤ) ≤ (q₁ : ℤ) := by exact_mod_cast hq₁_pos
        have hmabs : |m| ≤ 2 * (e : ℤ) := by nlinarith only [habs, hq₁Z, abs_nonneg m]
        have := abs_le.mp hmabs; constructor <;> omega
      have hvs := P.wbox_tau_mem (P.state_props cr'.1.property).2.2.1
      have htv_eq := (frame_tau_ratio hs hw_prim hws hvs (hgr ▸ hd'.hgd_wv)).1
      have htv_bd := (frame_tau_ratio hs hw_prim hws hvs (hgr ▸ hd'.hgd_wv)).2
      have hy_eq : det w cr'.1.val.1 / (g : ℤ) = (e : ℤ) * ((t.1 : ℤ) * (sξ.1 : ℤ) - (b : ℤ)) := by
        have := hd'.hy_eq
        have h1 : cr'.2.2 / g = t.1 := congrArg (fun u : ℕ × ℕ × ℤ => u.1) htr'
        have h2 : (cr'.1.val.2 / cr'.2.2) / e = sξ.1 :=
          (congrArg (fun u : ℕ × ℕ × ℤ => u.2.1) htr').trans hts
        rwa [he'r, hgr, h1, h2] at this
      have hxt : coord w cr'.1.val.1 = t.2.2 := congrArg (fun u : ℕ × ℕ × ℤ => u.2.2) htr'
      have hd_geR : (d : ℝ) = (g : ℝ) * (e : ℝ) := by exact_mod_cast hge_eq.symm
      have hqτ : (sξ.2 : ℝ) + ((q : ℝ) * α - (c : ℝ)) * ((t.1 : ℝ) * (sξ.1 : ℝ) - (b : ℝ)) =
          (q : ℝ) * (tau P.r cr'.1.val.1 / tau P.r w) := by
        have h1 : tau P.r cr'.1.val.1 / tau P.r w = (t.2.2 : ℝ) + ((t.1 : ℝ) * (sξ.1 : ℝ) - (b : ℝ)) * α := by
          rw [← htv_eq, hy_eq, hxt]; dsimp only [α]; rw [hd_geR]; push_cast; ring
        have h2 : (sξ.2 : ℝ) = (q : ℝ) * (t.2.2 : ℝ) + (c : ℝ) * ((t.1 : ℝ) * (sξ.1 : ℝ) - (b : ℝ)) := by
          rw [← htξ]; dsimp only [ξ_of]; rw [hts]; push_cast; ring
        rw [h1, h2]; ring
      dsimp only [I_of]; unfold caseB_I_of
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm_bd, ?_, ?_, ?_, ?_⟩
      · rw [he'eqR]; exact_mod_cast he'1
      · rw [he'eqR]; exact_mod_cast he'2
      · rw [he'eqR, hqτ]
        have hlo : (1 : ℝ) / 16 ≤ tau P.r cr'.1.val.1 / tau P.r w := by linarith only [htv_bd.1, htv_eq]
        nlinarith only [hlo, hq_posR]
      · rw [he'eqR, hqτ]
        have hhi : tau P.r cr'.1.val.1 / tau P.r w ≤ 16 := by linarith only [htv_bd.2, htv_eq]
        nlinarith only [hhi, hq_posR]
    have hSXi_bd : ∀ sξ ∈ SXi,
        1 ≤ sξ.1 ∧ (sξ.1 : ℝ) < 4 * (P.Y : ℝ) ^ ((1 : ℝ) / 4) ∧
        sξ.1 ≤ 4 * P.Y / e ∧ |(sξ.2 : ℝ)| ≤ 51 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
      intro sξ hsξ
      obtain ⟨t, ht, htsξ⟩ := Finset.mem_image.mp hsξ
      have htb := hV_bounds t ht
      have h1 : t.2.1 = sξ.1 := (Prod.ext_iff.mp htsξ).1
      have h2 : ξ_of t = sξ.2 := (Prod.ext_iff.mp htsξ).2
      exact ⟨h1 ▸ htb.1, h1 ▸ htb.2.1, h1 ▸ htb.2.2.1, h2 ▸ htb.2.2.2⟩
    have hbase_eq_all : ∀ sξ ∈ SXi,
        (q : ℤ) * (baseT sξ).2.2 + c * (((baseT sξ).1 : ℤ) * (sξ.1 : ℤ) - (b : ℤ)) = sξ.2 := by
      intro sξ hsξ
      have hbm := (Finset.mem_filter.mp (hbase_mem sξ hsξ)).2
      have := hbm.2; dsimp only [ξ_of] at this; rwa [hbm.1] at this
    -- (C.33): bound |I_of sξ| ≤ 23 * Y^0.51 for every sξ ∈ SXi
    have hI_card_le : ∀ sξ ∈ SXi, ((I_of sξ).card : ℝ) ≤ 23 * (P.Y : ℝ) ^ ((51 : ℝ) / 100) :=
      fun sξ hsξ => caseB_I_card_le P.Y e q b c α (baseT sξ).1 sξ hYpos hY1 he_pos hq_pos hq_lo
        (hSXi_bd sξ hsξ).1 (hSXi_bd sξ hsξ).2.2.1
    -- (C.34): ∑ sξ ∈ SXi, (I_of sξ).card ≤ 136 * Y
    have hI_sum_le : (∑ sξ ∈ SXi, ((I_of sξ).card : ℝ)) ≤ 136 * (P.Y : ℝ) :=
      caseB_I_sum_le P.Y e q b c α SXi baseT he_pos hq_pos
        (fun sξ hsξ => ⟨(hSXi_bd sξ hsξ).1, (hSXi_bd sξ hsξ).2.2.1⟩) hbase_eq_all
    -- Step 4: Split SXi into exceptional vs non-exceptional slices
    let isExc : (ℕ × ℤ) → Prop := fun sξ => (p_e : ℤ) ∣ sξ.2 + c * (b : ℤ) ∨ (p' : ℤ) ∣ sξ.2
    have hV_fib := Finset.sum_fiberwise_of_maps_to
      (g := fun t : ℕ × ℕ × ℤ => (t.2.1, ξ_of t)) (s := V) (t := SXi)
      (fun t ht => Finset.mem_image_of_mem _ ht) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hV_fib
    have hV_fib' : ∑ sξ ∈ SXi, (Vsl sξ).card = V.card := by
      rw [← hV_fib]
      refine Finset.sum_congr rfl fun sξ _ => congrArg Finset.card ?_
      ext t; simp only [Vsl, Finset.mem_filter, Prod.ext_iff]
    have hV_split : (V.card : ℝ) =
        (∑ sξ ∈ SXi.filter isExc, ((Vsl sξ).card : ℝ)) +
        (∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((Vsl sξ).card : ℝ)) := by
      rw [← hV_fib', Nat.cast_sum, Finset.sum_filter_add_sum_filter_not]
    have hcards := caseB_SXi_exc_cards P.Y b p_e p' c SXi hYpos hYbig hpe_gt hp'_gt
      (fun sξ hsξ => ⟨(hSXi_bd sξ hsξ).1, (hSXi_bd sξ hsξ).2.1, (hSXi_bd sξ hsξ).2.2.2⟩)
    have hSXi_card : (SXi.card : ℝ) ≤ 412 * (P.Y : ℝ) ^ ((76 : ℝ) / 100) := hcards.1
    -- Bound exceptional slices: ≤ 200 * Y^(76/100)
    have hExc_le : (∑ sξ ∈ SXi.filter isExc, ((Vsl sξ).card : ℝ)) ≤
        200 * (P.Y : ℝ) ^ ((76 : ℝ) / 100) := by
      have hExc_card : ((SXi.filter isExc).card : ℝ) ≤ 8 * (P.Y : ℝ) ^ ((1 : ℝ) / 4) := hcards.2
      have hVsl_le_I : ∀ sξ ∈ SXi, (Vsl sξ).card ≤ (I_of sξ).card := fun sξ hsξ =>
        caseB_Vsl_le_I q b c sξ (Vsl sξ) (baseT sξ) (I_of sξ) hq_pos hcop_qc
          (fun t ht => (Finset.mem_filter.mp ht).2)
          (Finset.mem_filter.mp (hbase_mem sξ hsξ)).2 (hI_mem sξ hsξ)
      calc ∑ sξ ∈ SXi.filter isExc, ((Vsl sξ).card : ℝ)
          ≤ ∑ _sξ ∈ SXi.filter isExc, (23 * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) :=
            Finset.sum_le_sum fun sξ hsξ =>
              (by exact_mod_cast hVsl_le_I sξ (Finset.mem_filter.mp hsξ).1 :
                ((Vsl sξ).card : ℝ) ≤ ((I_of sξ).card : ℝ)).trans (hI_card_le sξ (Finset.mem_filter.mp hsξ).1)
        _ = ((SXi.filter isExc).card : ℝ) * (23 * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (P.Y : ℝ) ^ ((1 : ℝ) / 4)) * (23 * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hExc_card (by positivity)
        _ = 184 * ((P.Y : ℝ) ^ ((1 : ℝ) / 4) * (P.Y : ℝ) ^ ((51 : ℝ) / 100)) := by ring
        _ = 184 * (P.Y : ℝ) ^ ((76 : ℝ) / 100) := by
            rw [← Real.rpow_add hYpos, show (1 : ℝ) / 4 + (51 : ℝ) / 100 = (76 : ℝ) / 100 by norm_num]
        _ ≤ 200 * (P.Y : ℝ) ^ ((76 : ℝ) / 100) := by
            have hnn : 0 ≤ (P.Y : ℝ) ^ ((76 : ℝ) / 100) := by positivity
            linarith only [hnn]
    -- Bound non-exceptional slices via gram_diff_top_slice_le
    set Q : ℕ := e * p'
    have hQ_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 2) < (Q : ℝ) := by
      have he_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (e : ℝ) :=
        hpe_gt.trans_le (by exact_mod_cast Nat.le_of_dvd he_pos hpe_dvd)
      have hmul := mul_lt_mul'' he_gt hp'_gt (by positivity) (by positivity)
      rw [← Real.rpow_add hYpos, show (3 : ℝ) / 4 + 3 / 4 = 3 / 2 by norm_num] at hmul
      simpa [Q] using hmul
    have hQ_le : (Q : ℝ) ≤ 16 * (P.Y : ℝ) ^ (2 : ℕ) := by
      have he_le4Y : e ≤ 4 * P.Y := by
        have h1 : e ∣ cr₀.1.val.2 / cr₀.2.2 := he0 ▸ hd0.he_dvd_a'
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0'.ha_mem).1).2
        have h3 : 0 < cr₀.1.val.2 / cr₀.2.2 := Nat.pos_of_ne_zero fun h => by
          have hv : cr₀.1.val.2 = (cr₀.1.val.2 / cr₀.2.2) * cr₀.2.2 := hfr0'.hv_eq
          rw [h, zero_mul] at hv; exact (P.state_props cr₀.1.property).2.1 hv
        exact (Nat.le_of_dvd h3 h1).trans h2
      have hp'_le4Y : p' ≤ 4 * P.Y := by
        have h2 : b' ≤ 4 * P.Y := hb'0 ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0'.hb_mem).1).2
        have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h => by
          have hu : cr₀.2.1.val.2 = b' * cr₀.2.2 := hb'0 ▸ hfr0'.hu_eq
          rw [h, zero_mul] at hu; exact (P.state_props cr₀.2.1.property).2.1 hu
        exact (Nat.le_of_dvd hb'_pos hp'_dvd).trans h2
      have hQeq : (Q : ℝ) = (e : ℝ) * (p' : ℝ) := by simp [Q]
      have h1 : (e : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast he_le4Y
      have h2 : (p' : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast hp'_le4Y
      nlinarith only [hQeq, h1, h2, Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) p']
    have hQ_4000 : (Q : ℝ) ^ ((1 : ℝ) / 4000) ≤ 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 2000) := by
      calc (Q : ℝ) ^ ((1 : ℝ) / 4000)
          ≤ (16 * (P.Y : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 4000) :=
            Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le (by norm_num)
        _ = (16 : ℝ) ^ ((1 : ℝ) / 4000) * ((P.Y : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 4000) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((P.Y : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 4000) :=
            mul_le_mul_of_nonneg_right (sixteen_rpow_small_le_two (by norm_num) (by norm_num)) (by positivity)
        _ = 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 2000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
              show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4000) = (1 : ℝ) / 2000 by norm_num]
    have hQ_250_lo : (P.Y : ℝ) ^ ((3 : ℝ) / 500) ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := by
      calc (P.Y : ℝ) ^ ((3 : ℝ) / 500) = ((P.Y : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 250) := by
            rw [← Real.rpow_mul hYpos.le, show ((3 : ℝ) / 2) * ((1 : ℝ) / 250) = (3 : ℝ) / 500 by norm_num]
        _ ≤ (Q : ℝ) ^ ((1 : ℝ) / 250) := Real.rpow_le_rpow (by positivity) hQ_gt.le (by norm_num)
    have hNonExc_le : (∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((Vsl sξ).card : ℝ)) ≤
        1500 * C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
      have hterm : ∀ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ),
          ((Vsl sξ).card : ℝ) ≤
            (1 + 2 * ((I_of sξ).card : ℝ) / (Q : ℝ) ^ ((1 : ℝ) / 250)) *
              (C_sr * (Q : ℝ) ^ ((1 : ℝ) / 4000)) := by
        intro sξ hsξ
        obtain ⟨hsξS, hne_exc⟩ := Finset.mem_filter.mp hsξ
        have hnot1 : ¬ ((p_e : ℤ) ∣ sξ.2 + c * (b : ℤ)) := fun h => hne_exc (Or.inl h)
        have hnot2 : ¬ ((p' : ℤ) ∣ sξ.2) := fun h => hne_exc (Or.inr h)
        have hbm := (Finset.mem_filter.mp (hbase_mem sξ hsξS)).2
        have hbase_eq : (q : ℤ) * (baseT sξ).2.2 +
            c * (((baseT sξ).1 : ℤ) * (sξ.1 : ℤ) - (b : ℤ)) = sξ.2 := by
          have := hbm.2; dsimp only [ξ_of] at this; rwa [hbm.1] at this
        exact P.gram_diff_top_slice_le n r b' e p_e p' q c sξ.1 sξ.2 hH sc Q₀ C_sr hC_sr hSR
          hYbig hQ₀Y G rfl he_pos hge_eq hg_eq_of hpe_pr hpe_dvd hpe_gt hp'_pr hp'_dvd hp'_gt
          hcop_qc hq_lo hq_hi hqa_c hpe_ndvd_c hnot1 hnot2 (Vsl sξ) Finset.Subset.rfl
          (baseT sξ).1 (baseT sξ).2.2 hbase_eq (I_of sξ) (hI_mem sξ hsξS) (hI_conv sξ)
      have hsum1 : ∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((Vsl sξ).card : ℝ) ≤
          (((SXi.filter (fun sξ => ¬ isExc sξ)).card : ℝ) +
            2 * (∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((I_of sξ).card : ℝ)) /
              (Q : ℝ) ^ ((1 : ℝ) / 250)) * (C_sr * (Q : ℝ) ^ ((1 : ℝ) / 4000)) := by
        calc ∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((Vsl sξ).card : ℝ)
            ≤ ∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ),
                (1 + 2 * ((I_of sξ).card : ℝ) / (Q : ℝ) ^ ((1 : ℝ) / 250)) *
                  (C_sr * (Q : ℝ) ^ ((1 : ℝ) / 4000)) := Finset.sum_le_sum hterm
          _ = (∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ),
                (1 + 2 * ((I_of sξ).card : ℝ) / (Q : ℝ) ^ ((1 : ℝ) / 250))) *
                  (C_sr * (Q : ℝ) ^ ((1 : ℝ) / 4000)) := (Finset.sum_mul _ _ _).symm
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                ← Finset.sum_div, ← Finset.mul_sum]
      have hcard_ne : ((SXi.filter (fun sξ => ¬ isExc sξ)).card : ℝ) ≤ 412 * (P.Y : ℝ) ^ ((76 : ℝ) / 100) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          ((SXi.filter _).card : ℝ) ≤ (SXi.card : ℝ)).trans hSXi_card
      have hIsum_ne : ∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((I_of sξ).card : ℝ) ≤ 136 * (P.Y : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)).trans hI_sum_le
      have hY_div : (P.Y : ℝ) / (P.Y : ℝ) ^ ((3 : ℝ) / 500) = (P.Y : ℝ) ^ ((497 : ℝ) / 500) := by
        symm
        rw [show (497 : ℝ) / 500 = 1 - (3 : ℝ) / 500 by norm_num, Real.rpow_sub hYpos, Real.rpow_one]
      have hterm2 : 2 * (∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((I_of sξ).card : ℝ)) /
            (Q : ℝ) ^ ((1 : ℝ) / 250) ≤ 272 * (P.Y : ℝ) ^ ((497 : ℝ) / 500) := by
        calc _ ≤ (2 * (136 * (P.Y : ℝ))) / (P.Y : ℝ) ^ ((3 : ℝ) / 500) :=
              div_le_div₀ (by positivity) (by linarith only [hIsum_ne]) (by positivity) hQ_250_lo
          _ = 272 * ((P.Y : ℝ) / (P.Y : ℝ) ^ ((3 : ℝ) / 500)) := by ring
          _ = 272 * (P.Y : ℝ) ^ ((497 : ℝ) / 500) := by rw [hY_div]
      have h76_le : (P.Y : ℝ) ^ ((76 : ℝ) / 100) ≤ (P.Y : ℝ) ^ ((497 : ℝ) / 500) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      have hprod_exp : (P.Y : ℝ) ^ ((497 : ℝ) / 500) * (P.Y : ℝ) ^ ((1 : ℝ) / 2000) ≤
          (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
        rw [← Real.rpow_add hYpos]
        exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      calc ∑ sξ ∈ SXi.filter (fun sξ => ¬ isExc sξ), ((Vsl sξ).card : ℝ)
          ≤ (684 * (P.Y : ℝ) ^ ((497 : ℝ) / 500)) * (C_sr * (2 * (P.Y : ℝ) ^ ((1 : ℝ) / 2000))) :=
            hsum1.trans (mul_le_mul (by linarith only [hcard_ne, hterm2, h76_le])
              (mul_le_mul_of_nonneg_left hQ_4000 hC_sr.le) (by positivity) (by positivity))
        _ = 1368 * C_sr * ((P.Y : ℝ) ^ ((497 : ℝ) / 500) * (P.Y : ℝ) ^ ((1 : ℝ) / 2000)) := by ring
        _ ≤ 1368 * C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
            mul_le_mul_of_nonneg_left hprod_exp (by positivity)
        _ ≤ 1500 * C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
            have hnn : 0 ≤ C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by positivity
            linarith only [hnn]
    have h76_199 : (P.Y : ℝ) ^ ((76 : ℝ) / 100) ≤ (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hG_R : (G.card : ℝ) ≤ 33 * (V.card : ℝ) := by exact_mod_cast hG_le_33V
    have hrhs : 33 * (200 + 1500 * C_sr) * (P.Y : ℝ) ^ ((199 : ℝ) / 200) =
        6600 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) + 49500 * (C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200)) := by ring
    have hne_rw : 1500 * C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200) =
        1500 * (C_sr * (P.Y : ℝ) ^ ((199 : ℝ) / 200)) := by ring
    linarith only [hG_R, hV_split, hExc_le, hNonExc_le, h76_199, hrhs, hne_rw]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.card_empty, Nat.cast_zero]; positivity

end SMP

end

end KcThm26.CM.KcShiftSharp
