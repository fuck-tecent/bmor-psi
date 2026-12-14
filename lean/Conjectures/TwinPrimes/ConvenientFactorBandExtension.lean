import Mathlib

theorem Conjectures.TwinPrimes.ConvenientFactorBandExtension : (by
  classical
  exact
    let big := fun (y : ℝ) (n : ℕ) => ∀ p ∈ n.primeFactors, y < (p : ℝ)
    ∀ (X y : ℝ) (q : ℕ), 1 < X → 1 ≤ y → q.Prime → X^(1/6:ℝ) < q → (q:ℝ) ≤ X^(3/10:ℝ) →
    let R := Real.sqrt (Real.sqrt X / q)
    let ok := fun d : ℕ => 0 < d ∧ Squarefree d ∧ big y d ∧
     ((d:ℝ) ≤ R ∨ ((d:ℝ) ≤ R * X^(19/2000:ℝ) ∧ ∃ p ∈ d.primeFactors, X^(1/25:ℝ) < p ∧ (p:ℝ) ≤ X^(9/125:ℝ)))
    (∀ d, ok d → (∀ a : ℕ, a ∣ d → ok a) ∧ ∀ p ∈ d.primeFactors, p < q) ∧
    ∀ d e, ok d → ok e → (R < (d:ℝ) ∨ R < (e:ℝ)) →
    let n := q*Nat.lcm d e
    ∃ p ∈ n.primeFactors, let v := ((n/p:ℕ):ℝ)
    (p:ℝ)*v^2 ≤ X^(499/500:ℝ) ∧ (p:ℝ)^12*v^7 ≤ X^(3993/1000:ℝ) ∧ (p:ℝ)^20*v^19 ≤ X^(9933/1000:ℝ)) := by
  classical
  intro big X y q hX _ hq hqlo _ R ok
  have hX0 : 0 < X := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hR : 0 < R := by unfold R; positivity
  have hR2 : (q : ℝ) * R^2 = X^(1/2:ℝ) := by
    unfold R
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hq0.ne', Real.sqrt_eq_rpow]
  have hrq : R < (q : ℝ) := by
    have h3 : (q : ℝ) * R^2 < (q : ℝ) * (q : ℝ)^2 := by
      rw [hR2, ← pow_succ']
      apply lt_of_eq_of_lt _ (pow_lt_pow_left₀ hqlo (by positivity) (by decide : 3 ≠ 0))
      rw [← Real.rpow_mul_natCast hX0.le]
      norm_num
    exact lt_of_not_ge fun h => h3.not_ge (by gcongr)
  have hlo : X^(19/2000:ℝ) ≤ X^(1/25:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hhi : X^(9/125:ℝ) < (q : ℝ) :=
    lt_trans (Real.rpow_lt_rpow_of_exponent_lt hX (by norm_num)) hqlo
  have bound (d : ℕ) (hd : ok d) : (d : ℝ) ≤ R * X^(19/2000:ℝ) :=
    hd.2.2.2.elim (fun h => h.trans (le_mul_of_one_le_right hR.le
      (Real.one_le_rpow hX.le (by norm_num)))) And.left
  have keep (d a : ℕ) (hd : ok d) (ha : a ∣ d) (hla : R < (a : ℝ)) :
      ∃ p ∈ a.primeFactors, X^(1/25:ℝ) < p ∧ (p:ℝ) ≤ X^(9/125:ℝ) := by
    have had : (a : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd.1 ha
    obtain ⟨p, hp, hp₁, hp₂⟩ := (hd.2.2.2.resolve_left (not_le.mpr (hla.trans_le had))).2
    obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨pp, ?_, (Nat.pos_of_dvd_of_pos ha hd.1).ne'⟩, hp₁, hp₂⟩
    obtain ⟨b, hb⟩ := ha
    rw [hb] at pd
    refine (pp.dvd_mul.mp pd).resolve_right fun hpb => ?_
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (hb ▸ dvd_mul_left b a : b ∣ d) hd.1
    have hbp : (p : ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb0 hpb
    apply (bound d hd).not_gt
    rw [hb, Nat.cast_mul]
    exact mul_lt_mul hla ((hlo.trans hp₁.le).trans hbp) (by positivity) (by positivity)
  constructor
  · intro d hd
    constructor
    · intro a ha
      have hap := Nat.pos_of_dvd_of_pos ha hd.1
      refine ⟨hap, Squarefree.squarefree_of_dvd ha hd.2.1,
        fun p h => hd.2.2.1 p (Nat.primeFactors_mono ha hd.1.ne' h), ?_⟩
      by_cases h : (a : ℝ) ≤ R
      · exact Or.inl h
      · exact Or.inr ⟨le_trans (by exact_mod_cast Nat.le_of_dvd hd.1 ha) (bound d hd),
          keep d a hd ha (lt_of_not_ge h)⟩
    · intro p hp
      obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra! hn
      have hqp : (q : ℝ) ≤ p := by exact_mod_cast hn
      obtain ⟨r, hr, _, hru⟩ := keep d p hd pd (hrq.trans_le hqp)
      obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hr
      have he := (Nat.prime_dvd_prime_iff_eq rp pp).mp rd
      subst r
      exact (hru.trans_lt hhi).not_ge hqp
  intro d e hd he hde n
  have hn : 0 < n := Nat.mul_pos hq.pos (Nat.lcm_pos hd.1 he.1)
  have hnf : ∃ p ∈ n.primeFactors, X^(1/25:ℝ) < p ∧ (p:ℝ) ≤ X^(9/125:ℝ) := by
    rcases hde with hh | hh
    · obtain ⟨p, hp, h⟩ := keep d d hd dvd_rfl hh
      exact ⟨p, Nat.primeFactors_mono ((Nat.dvd_lcm_left d e).trans (dvd_mul_left _ q)) hn.ne' hp, h⟩
    · obtain ⟨p, hp, h⟩ := keep e e he dvd_rfl hh
      exact ⟨p, Nat.primeFactors_mono ((Nat.dvd_lcm_right d e).trans (dvd_mul_left _ q)) hn.ne' hp, h⟩
  have hx : (n : ℝ) ≤ X^(519/1000:ℝ) := by
    calc
      (n : ℝ) ≤ (q : ℝ) * ((d : ℝ) * e) := by
        exact_mod_cast Nat.mul_le_mul_left q (Nat.lcm_le_mul hd.1 he.1)
      _ ≤ (q : ℝ) * ((R * X^(19/2000:ℝ)) * (R * X^(19/2000:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (bound d hd) (bound e he)
          (by positivity) (by positivity)) hq0.le
      _ = (q : ℝ) * R^2 * (X^(19/2000:ℝ))^2 := by ring
      _ = _ := by rw [hR2, ← Real.rpow_mul_natCast hX0.le, ← Real.rpow_add hX0]; norm_num
  obtain ⟨p, hp, pl, pu⟩ := hnf
  refine ⟨p, hp, ?_⟩
  intro v
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  have pv : (p : ℝ) * v = n := by
    unfold v
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ pp
    calc
      _ = ((p : ℝ) * v)^2 := by ring
      _ ≤ (X^(519/1000:ℝ))^2 := by rw [pv]; gcongr
      _ = X^(1/25:ℝ) * X^(499/500:ℝ) := by
        rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_add hX0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right pl.le (by positivity)
  · calc
      _ = (p : ℝ)^5 * ((p : ℝ) * v)^7 := by ring
      _ ≤ (X^(9/125:ℝ))^5 * (X^(519/1000:ℝ))^7 := by rw [pv]; gcongr
      _ = _ := by rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_mul_natCast hX0.le,
                        ← Real.rpow_add hX0]; norm_num
  · calc
      _ = (p : ℝ) * ((p : ℝ) * v)^19 := by ring
      _ ≤ X^(9/125:ℝ) * (X^(519/1000:ℝ))^19 := by rw [pv]; gcongr
      _ = _ := by rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_add hX0]; norm_num
