import Mathlib

namespace Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux

private lemma isUnit_iff_castHom_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a : ZMod (p ^ k)) :
    IsUnit a ↔ ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a ≠ 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have h1 : IsUnit a ↔ ¬ (p ∣ a.val) := by
    nth_rw 1 [← ZMod.natCast_zmod_val a]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k),
      Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have h2 : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a = 0 ↔ p ∣ a.val := by
    have hcast : (a.val : ZMod (p ^ k)) = a := ZMod.natCast_zmod_val a
    nth_rw 1 [← hcast]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [h1, not_iff_not]
  exact h2.symm

private lemma p_dvd_iff_castHom_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (c : ZMod (p ^ k)) :
    (p : ZMod (p ^ k)) ∣ c ↔ ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) c = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  constructor
  · rintro ⟨d, rfl⟩
    change π ((p : ZMod (p ^ k)) * d) = 0
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h0
    have hpc : p ∣ c.val := by
      have hcast : (c.val : ZMod (p ^ k)) = c := ZMod.natCast_zmod_val c
      rw [← hcast, map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    refine ⟨((c.val / p : ℕ) : ZMod (p ^ k)), ?_⟩
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpc, ZMod.natCast_zmod_val]

private lemma fiber_card_castHom {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k) (r : ZMod p) :
    ((Finset.univ : Finset (ZMod (p ^ k))).filter
      (fun a => ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) a = r)).card =
    p ^ (k - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hlt : ∀ j : Fin (p ^ (k - 1)), r.val + p * j.val < p ^ k := by
    intro j
    have hr : r.val < p := ZMod.val_lt r
    have hj : j.val + 1 ≤ p ^ (k - 1) := j.isLt
    calc r.val + p * j.val < p + p * j.val := by omega
      _ = p * (j.val + 1) := by ring
      _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hj
      _ = p ^ k := hpk
  symm
  rw [← Fintype.card_fin (p ^ (k - 1)), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin (p ^ (k - 1))) _ => ((r.val + p * j.val : ℕ) : ZMod (p ^ k)))
    ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change π ((r.val + p * j.val : ℕ) : ZMod (p ^ k)) = r
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  · intro j₁ _ j₂ _ heq
    have hv1 : (((r.val + p * j₁.val : ℕ) : ZMod (p ^ k))).val = r.val + p * j₁.val :=
      ZMod.val_natCast_of_lt (hlt j₁)
    have hv2 : (((r.val + p * j₂.val : ℕ) : ZMod (p ^ k))).val = r.val + p * j₂.val :=
      ZMod.val_natCast_of_lt (hlt j₂)
    have hval := congr_arg ZMod.val heq
    rw [hv1, hv2] at hval
    have hppos : 0 < p := hp.pos
    have hjeq : j₁.val = j₂.val := by nlinarith
    exact Fin.ext hjeq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hmod : Nat.mod a.val p = r.val := by
      have hcast : (a.val : ZMod (p ^ k)) = a := ZMod.natCast_zmod_val a
      have ha' : (a.val : ZMod p) = r := by
        rw [← hcast, map_natCast] at ha
        exact ha
      rw [← ha', ZMod.val_natCast]
      rfl
    have hdiv_lt : a.val / p < p ^ (k - 1) := by
      have halt : a.val < p * p ^ (k - 1) := hpk.symm ▸ ZMod.val_lt a
      exact Nat.div_lt_of_lt_mul halt
    refine ⟨⟨a.val / p, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
    have hdecomp : r.val + p * (a.val / p) = a.val := by
      rw [← hmod, add_comm]
      exact Nat.div_add_mod a.val p
    dsimp only
    rw [hdecomp, ZMod.natCast_zmod_val]

end Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux

theorem Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixed : (by
    classical
    exact ∀ (p k : ℕ) [Fact p.Prime] (_ : 1 ≤ k) [NeZero (p ^ k)] (c : ZMod (p ^ k)),
      ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      p ^ (k - 1) * (if (p : ZMod (p ^ k)) ∣ c then p - 1 else p - 2)) := by
  classical
  intro p k _ hk _ c
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  let S : Finset (ZMod (p ^ k)) :=
    (Finset.univ : Finset (ZMod (p ^ k))).filter (fun a => π a ≠ 0 ∧ π a ≠ π c)
  let T : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter (fun r => r ≠ 0 ∧ r ≠ π c)
  have hpair :
      ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card = S.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
      rcases hx with ⟨h1, h2, hsum⟩
      have hπ1 : π x.1 ≠ 0 :=
        (Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.isUnit_iff_castHom_ne_zero hp hk x.1).mp h1
      have hπ2 : π x.2 ≠ 0 :=
        (Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.isUnit_iff_castHom_ne_zero hp hk x.2).mp h2
      refine ⟨hπ1, ?_⟩
      intro heq
      apply hπ2
      have hadd : π x.1 + π x.2 = π c := by rw [← map_add, hsum]
      rw [heq] at hadd
      exact add_eq_left.mp hadd
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply Prod.ext heq
      have h1 := hx₁.2.2
      have h2 := hx₂.2.2
      rw [heq] at h1
      exact add_left_cancel (h1.trans h2.symm)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ha
      refine ⟨(a, c - a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.isUnit_iff_castHom_ne_zero hp hk a).mpr ha.1,
        (Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.isUnit_iff_castHom_ne_zero hp hk (c - a)).mpr ?_,
        by ring⟩
      change π (c - a) ≠ 0
      rw [map_sub]
      exact sub_ne_zero.mpr (Ne.symm ha.2)
  rw [hpair]
  have hfib : S.card = ∑ r ∈ T, (S.filter (fun a => π a = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a ha => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S, T] at ha ⊢
      exact ha)
  rw [hfib]
  have hcongr : ∀ r ∈ T, (S.filter (fun a => π a = r)).card = p ^ (k - 1) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hr
    have hset : S.filter (fun a => π a = r) =
        (Finset.univ : Finset (ZMod (p ^ k))).filter (fun a => π a = r) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨by rw [h]; exact hr.1, by rw [h]; exact hr.2⟩, h⟩
    rw [hset]
    exact Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.fiber_card_castHom hp hk r
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  by_cases hpc : (p : ZMod (p ^ k)) ∣ c
  · have hc0 : π c = 0 :=
      (Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.p_dvd_iff_castHom_eq_zero hp hk c).mp hpc
    simp only [hpc, ↓reduceIte]
    have hT : T = (Finset.univ : Finset (ZMod p)).erase 0 := by
      ext r
      simp [T, hc0]
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  · have hc0 : π c ≠ 0 := by
      intro h0
      exact hpc ((Conjectures.Goldbach.R20ZmodUnitPairCountPrimePowerFixedAux.p_dvd_iff_castHom_eq_zero hp hk c).mpr h0)
    simp only [hpc, ↓reduceIte]
    have hT : T = ((Finset.univ : Finset (ZMod p)).erase 0).erase (π c) := by
      ext r
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      tauto
    rw [hT, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
