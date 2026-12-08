import Mathlib

namespace Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux

private lemma isUnit_iff_not_dvd_val {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : ZMod (p ^ k)) :
    IsUnit a ↔ ¬ (p ∣ a.val) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  nth_rw 1 [← ZMod.natCast_zmod_val a]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k),
    Nat.coprime_comm, hp.coprime_iff_not_dvd]

private lemma castHom_eq_zero_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a = 0 ↔ ¬ IsUnit a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [isUnit_iff_not_dvd_val hp hk, not_not]
  have hcast : (a.val : ZMod (p ^ k)) = a := ZMod.natCast_zmod_val a
  nth_rw 1 [← hcast]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma irreducible_p_mul_unit {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (u : ZMod (p ^ k)) (hu : IsUnit u) :
    Irreducible ((p : ZMod (p ^ k)) * u) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hk1 : 1 ≤ k := by omega
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hπp : π (p : ZMod (p ^ k)) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  refine ⟨?_, ?_⟩
  · intro hU
    have h0 : π ((p : ZMod (p ^ k)) * u) = 0 := by rw [map_mul, hπp, zero_mul]
    exact ((castHom_eq_zero_iff hp hk1 _).mp h0) hU
  · intro b c hbc
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hb, hc⟩
    have hpb : p ∣ b.val := by
      have := (isUnit_iff_not_dvd_val hp hk1 b).not.mp hb
      exact not_not.mp this
    have hpc : p ∣ c.val := by
      have := (isUnit_iff_not_dvd_val hp hk1 c).not.mp hc
      exact not_not.mp this
    have hp2_dvd_pk : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk
    let π2 : ZMod (p ^ k) →+* ZMod (p ^ 2) := ZMod.castHom hp2_dvd_pk (ZMod (p ^ 2))
    have hπ2_bc : π2 (b * c) = 0 := by
      have hb_cast : (b.val : ZMod (p ^ k)) = b := ZMod.natCast_zmod_val b
      have hc_cast : (c.val : ZMod (p ^ k)) = c := ZMod.natCast_zmod_val c
      rw [← hb_cast, ← hc_cast, map_mul, map_natCast, map_natCast, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff, sq]
      exact mul_dvd_mul hpb hpc
    have hπ2_pu : π2 ((p : ZMod (p ^ k)) * u) = 0 := by
      rw [hbc, hπ2_bc]
    rcases hu.exists_right_inv with ⟨v, huv⟩
    have hπ2_p : π2 (p : ZMod (p ^ k)) = 0 := by
      calc π2 (p : ZMod (p ^ k))
          = π2 ((p : ZMod (p ^ k)) * (u * v)) := by rw [huv, mul_one]
        _ = π2 ((p : ZMod (p ^ k)) * u) * π2 v := by rw [← mul_assoc, map_mul]
        _ = 0 := by rw [hπ2_pu, zero_mul]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hπ2_p
    have hp2 : 2 ≤ p := hp.two_le
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) hπ2_p
    nlinarith

end Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux

theorem Conjectures.Goldbach.R20ZmodAtomSumOddPrimePower : (by
    classical
    exact ∀ (p k : ℕ) [Fact p.Prime] [NeZero (p ^ k)], p ≠ 2 → 2 ≤ k →
      Finset.image₂ (· + ·)
        (Finset.univ.filter (fun a : ZMod (p ^ k) => Irreducible a))
        (Finset.univ.filter (fun a : ZMod (p ^ k) => Irreducible a)) =
      Finset.univ.filter (fun a : ZMod (p ^ k) => ¬ IsUnit a)) := by
  classical
  intro p k _ _ hp2 hk
  have hp : p.Prime := Fact.out
  have hk1 : 1 ≤ k := by omega
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have h2u : IsUnit (2 : ZMod (p ^ k)) := by
    by_contra hnu
    have h0 : π (2 : ZMod (p ^ k)) = 0 :=
      (Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.castHom_eq_zero_iff hp hk1 2).mpr hnu
    have h2p : π ((2 : ℕ) : ZMod (p ^ k)) = ((2 : ℕ) : ZMod p) := map_natCast π 2
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by
      rw [← h2p]
      simpa using h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0'
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  ext x
  simp only [Finset.mem_image₂, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hπa : π a = 0 :=
      (Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.castHom_eq_zero_iff hp hk1 a).mpr ha.not_isUnit
    have hπb : π b = 0 :=
      (Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.castHom_eq_zero_iff hp hk1 b).mpr hb.not_isUnit
    have hπab : π (a + b) = 0 := by rw [map_add, hπa, hπb, add_zero]
    exact (Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.castHom_eq_zero_iff hp hk1 (a + b)).mp hπab
  · intro hnx
    have hpx : p ∣ x.val :=
      not_not.mp ((Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.isUnit_iff_not_dvd_val hp hk1 x).not.mp hnx)
    let m : ZMod (p ^ k) := ((x.val / p : ℕ) : ZMod (p ^ k))
    have hpm : (p : ZMod (p ^ k)) * m = x := by
      dsimp only [m]
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hpx, ZMod.natCast_zmod_val]
    have hex_uv : ∃ u v : ZMod (p ^ k), IsUnit u ∧ IsUnit v ∧ u + v = m := by
      by_cases hm : IsUnit m
      · rcases h2u.exists_right_inv with ⟨inv2, hinv2⟩
        have hinv2_u : IsUnit inv2 := ⟨⟨inv2, 2, by rw [mul_comm, hinv2], hinv2⟩, rfl⟩
        refine ⟨m * inv2, m * inv2, hm.mul hinv2_u, hm.mul hinv2_u, ?_⟩
        calc m * inv2 + m * inv2 = m * (2 * inv2) := by ring
          _ = m := by rw [hinv2, mul_one]
      · refine ⟨1, m - 1, isUnit_one, ?_, by ring⟩
        by_contra hnu
        have hπm : π m = 0 :=
          (Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.castHom_eq_zero_iff hp hk1 m).mpr hm
        have hπm1 : π (m - 1) = 0 :=
          (Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.castHom_eq_zero_iff hp hk1 (m - 1)).mpr hnu
        rw [map_sub, hπm, map_one, zero_sub, neg_eq_zero] at hπm1
        have : Fact p.Prime := ⟨hp⟩
        exact one_ne_zero hπm1
    rcases hex_uv with ⟨u, v, hu, hv, huv⟩
    refine ⟨(p : ZMod (p ^ k)) * u,
      Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.irreducible_p_mul_unit hp hk u hu,
      (p : ZMod (p ^ k)) * v,
      Conjectures.Goldbach.R20ZmodAtomSumOddPrimePowerAux.irreducible_p_mul_unit hp hk v hv, ?_⟩
    rw [← mul_add, huv, hpm]
