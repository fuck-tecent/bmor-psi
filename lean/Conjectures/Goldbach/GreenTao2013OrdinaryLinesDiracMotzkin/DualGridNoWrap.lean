import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridLattice

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

private lemma det3_opp_sign_of_sep {h u c x1 x2 : Vec3}
    (hh : h ≠ (0, 0, 0)) (hu : u ≠ (0, 0, 0))
    (hhu : dot3 h u = 0) (hhx1 : dot3 h x1 = 0) (hhx2 : dot3 h x2 = 0)
    (hcu : dot3 c u = 0) (hopp : dot3 c x1 * dot3 c x2 < 0) :
    det3 h u x1 * det3 h u x2 < 0 := by
  have hhh : 0 < dot3 h h := dot3_self_pos hh
  let w := add3 c (smul3 (-(dot3 c h / dot3 h h)) h)
  have hwh : dot3 w h = 0 := by
    have hne : dot3 h h ≠ 0 := ne_of_gt hhh
    have hexp : dot3 w h = dot3 c h - (dot3 c h / dot3 h h) * dot3 h h := by
      simp only [w, dot3, add3, smul3]; ring
    rw [hexp, div_mul_cancel₀ _ hne]; ring
  have hwu : dot3 w u = 0 := by
    have hexp : dot3 w u = dot3 c u - (dot3 c h / dot3 h h) * dot3 h u := by
      simp only [w, dot3, add3, smul3]; ring
    rw [hexp, hcu, hhu]; ring
  have hwx1 : dot3 w x1 = dot3 c x1 := by
    have hexp : dot3 w x1 = dot3 c x1 - (dot3 c h / dot3 h h) * dot3 h x1 := by
      simp only [w, dot3, add3, smul3]; ring
    rw [hexp, hhx1]; ring
  have hwx2 : dot3 w x2 = dot3 c x2 := by
    have hexp : dot3 w x2 = dot3 c x2 - (dot3 c h / dot3 h h) * dot3 h x2 := by
      simp only [w, dot3, add3, smul3]; ring
    rw [hexp, hhx2]; ring
  have hw_ne : w ≠ (0, 0, 0) := by
    intro h0; rw [h0] at hwx1
    have hcx1 : dot3 c x1 = 0 := by simpa [dot3] using hwx1.symm
    rw [hcx1, zero_mul] at hopp; exact lt_irrefl 0 hopp
  have hcross_ne : cross3 h u ≠ (0, 0, 0) := by
    intro h0
    obtain ⟨t, ht, hueq⟩ := (cross3_eq_zero_iff hh hu).mp h0
    rw [hueq, dot3_smul_right] at hhu
    exact (mul_ne_zero ht (ne_of_gt hhh)) hhu
  have hprop : cross3 (cross3 h u) w = (0, 0, 0) := by
    have hid : cross3 (cross3 h u) w =
        add3 (smul3 (dot3 h w) u) (smul3 (-dot3 u w) h) := by
      simp only [cross3, dot3, add3, smul3]; ext <;> ring
    have hhw : dot3 h w = 0 := by simp only [dot3] at hwh ⊢; linarith only [hwh]
    have huw : dot3 u w = 0 := by simp only [dot3] at hwu ⊢; linarith only [hwu]
    rw [hid, hhw, huw]; simp [smul3, add3]
  obtain ⟨t, ht, hweq⟩ := (cross3_eq_zero_iff hcross_ne hw_ne).mp hprop
  have hd1 : t * det3 h u x1 = dot3 c x1 := by
    rw [← hwx1, hweq]; unfold det3; simp only [dot3, smul3]; ring
  have hd2 : t * det3 h u x2 = dot3 c x2 := by
    rw [← hwx2, hweq]; unfold det3; simp only [dot3, smul3]; ring
  have hsq : 0 < t * t := mul_self_pos.mpr ht
  have hprod : (t * t) * (det3 h u x1 * det3 h u x2) = dot3 c x1 * dot3 c x2 := by
    rw [← hd1, ← hd2]; ring
  nlinarith only [hsq, hprod, hopp]

private lemma dot3_ne_zero_of_det3_ne_zero {h c u v : Vec3}
    (hhc : cross3 h c ≠ (0, 0, 0)) (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0))
    (hhu : dot3 h u = 0) (hcu : dot3 c u = 0) (hhv : dot3 h v = 0)
    (hdet : det3 h u v ≠ 0) : dot3 c v ≠ 0 := by
  intro hcv
  have hpu : cross3 (cross3 h c) u = (0, 0, 0) := by
    have hid : cross3 (cross3 h c) u = add3 (smul3 (dot3 h u) c) (smul3 (-dot3 c u) h) := by
      simp only [cross3, dot3, add3, smul3]; ext <;> ring
    rw [hid, hhu, hcu]; simp [smul3, add3]
  have hpv : cross3 (cross3 h c) v = (0, 0, 0) := by
    have hid : cross3 (cross3 h c) v = add3 (smul3 (dot3 h v) c) (smul3 (-dot3 c v) h) := by
      simp only [cross3, dot3, add3, smul3]; ext <;> ring
    rw [hid, hhv, hcv]; simp [smul3, add3]
  obtain ⟨t1, _, ht1⟩ := (cross3_eq_zero_iff hhc hu).mp hpu
  obtain ⟨t2, _, ht2⟩ := (cross3_eq_zero_iff hhc hv).mp hpv
  apply hdet
  rw [ht1, ht2]; unfold det3; simp only [dot3, cross3, smul3]; ring

-- Generic chain non-wrapping for stepIO along fixed wall b = T0.b.
lemma stepIO_chain_no_wrap {P : Finset RP2} (T0 : GoodTri P) (t : ℕ)
    (hcard : 2 * t + 5 ≤ P.card) (hgood : IsLGood P (2 * t + 10) T0.σ) :
    ∀ s r : Fin (t + 1), s < r →
      (stepIO^[s.1] T0).c ≠ (stepIO^[r.1] T0).c ∧
      (stepIO^[s.1 + 1] T0).a ≠ (stepIO^[r.1 + 1] T0).a := by
  let h : ↥P := T0.b
  let Ts : Fin (t + 2) → GoodTri P := fun i => stepIO^[i.1] T0
  have hTs_good : ∀ i : Fin (t + 2), IsLGood P 6 (Ts i).σ := fun i =>
    iterI_good (Int.ofNat i.1) (T := T0) (L := 6)
      (isLGood_mono (by change 6 + 2 * i.1 ≤ 2 * t + 10; omega) hgood)
  have hTs_b : ∀ i : Fin (t + 2), (Ts i).b = h := fun i => iterI_b (Int.ofNat i.1) T0
  have hTs_step : ∀ (i : ℕ) (hi : i + 1 < t + 2),
      Ts ⟨i + 1, hi⟩ = stepI (Ts ⟨i, by omega⟩) (isLGood_mono (by omega) (hTs_good ⟨i, by omega⟩)) := by
    intro i hi; change stepIO^[i + 1] T0 = _
    rw [Function.iterate_succ_apply', stepIO_eq (isLGood_mono (by omega) (hTs_good ⟨i, by omega⟩))]
  have hu_ex : ∀ i : Fin (t + 2), ∃ v : Vec3, v ≠ (0, 0, 0) ∧
      (∀ hv : v ≠ (0, 0, 0), mkRP2 v hv = join h.1 (Ts i).c.1) ∧
      dot3 (repVec h.1) v = 0 ∧ dot3 (repVec (Ts i).c.1) v = 0 ∧
      0 < signVal ((Ts i).σ (Ts i).a) * dot3 (repVec (Ts i).a.1) v ∧
      ∀ g : ↥P, 0 ≤ signVal ((Ts i).σ g) * dot3 (repVec g.1) v := by
    intro i
    obtain ⟨v, hv_ne, hv_eq, hvb, hvc, hva, hnn⟩ :=
      triangle_vertex_nonneg (isLGood_isGood (hTs_good i)).1
        (Ts i).hbc (Ts i).hca (Ts i).hab (Ts i).hb (Ts i).hc (Ts i).ha
    rw [hTs_b i] at hv_eq hvb
    exact ⟨v, hv_ne, fun _ => hv_eq, hvb, hvc, hva, hnn⟩
  let u : Fin (t + 2) → Vec3 := fun i => Classical.choose (hu_ex i)
  have hu_spec : ∀ i, u i ≠ (0, 0, 0) ∧
      (∀ hv : u i ≠ (0, 0, 0), mkRP2 (u i) hv = join h.1 (Ts i).c.1) ∧
      dot3 (repVec h.1) (u i) = 0 ∧ dot3 (repVec (Ts i).c.1) (u i) = 0 ∧
      0 < signVal ((Ts i).σ (Ts i).a) * dot3 (repVec (Ts i).a.1) (u i) ∧
      ∀ g : ↥P, 0 ≤ signVal ((Ts i).σ g) * dot3 (repVec g.1) (u i) :=
    fun i => Classical.choose_spec (hu_ex i)
  have hstep_sigma : ∀ (i : ℕ) (hi : i + 1 < t + 2),
      (Ts ⟨i + 1, hi⟩).σ = flipSign (flipSign (Ts ⟨i, by omega⟩).σ (Ts ⟨i, by omega⟩).c) (Ts ⟨i + 1, hi⟩).a := by
    intro i hi; rw [hTs_step i hi]; rfl
  have hstep_a_inc : ∀ (i : ℕ) (hi : i + 1 < t + 2),
      incident (Ts ⟨i + 1, hi⟩).a.1 (join h.1 (Ts ⟨i, by omega⟩).c.1) := by
    intro i hi; rw [hTs_step i hi]; dsimp only [stepI]
    have hsp := thirdOnTriple_spec (Ts ⟨i, by omega⟩).hbc.symm
      ((isLGood_isGood (hTs_good ⟨i, by omega⟩)).2 _ _ (Ts ⟨i, by omega⟩).hbc.symm
        (Ts ⟨i, by omega⟩).hc (Ts ⟨i, by omega⟩).hb)
    rw [join_comm, ← hTs_b ⟨i, by omega⟩]; exact hsp.2.2.1
  have hu_next_a : ∀ (i : ℕ) (hi : i + 1 < t + 2),
      dot3 (repVec (Ts ⟨i + 1, hi⟩).a.1) (u ⟨i, by omega⟩) = 0 := by
    intro i hi
    have hinc := hstep_a_inc i hi
    rw [← (hu_spec ⟨i, by omega⟩).2.1 (hu_spec ⟨i, by omega⟩).1] at hinc
    have hdot := (incident_iff_dot3_repVec _ _).mp hinc
    have hrep := mkRP2_repVec (mkRP2 (u ⟨i, by omega⟩) (hu_spec ⟨i, by omega⟩).1)
    rw [mkRP2_eq_iff (repVec_ne_zero _) (hu_spec ⟨i, by omega⟩).1] at hrep
    obtain ⟨c0, _, hceq⟩ := hrep
    rw [hceq, dot3_smul_right, hdot, mul_zero]
  have hu_prev_nonneg : ∀ (i : ℕ) (hi : i + 1 < t + 2) (g : ↥P),
      0 ≤ signVal ((Ts ⟨i + 1, hi⟩).σ g) * dot3 (repVec g.1) (u ⟨i, by omega⟩) := by
    intro i hi g
    by_cases hgc : g = (Ts ⟨i, by omega⟩).c
    · subst hgc; rw [(hu_spec ⟨i, by omega⟩).2.2.2.1, mul_zero]
    · by_cases hga : g = (Ts ⟨i + 1, hi⟩).a
      · subst hga; rw [hu_next_a i hi, mul_zero]
      · rw [hstep_sigma i hi, flipSign_apply_ne _ hga, flipSign_apply_ne _ hgc]
        exact (hu_spec ⟨i, by omega⟩).2.2.2.2.2 g
  have hdet_ne : ∀ (i : ℕ) (hi : i + 1 < t + 2),
      det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) ≠ 0 := by
    intro i hi h0
    have hprop : cross3 (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) = (0, 0, 0) := by
      by_contra hcne
      have hcross_h : cross3 (cross3 (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩)) (repVec h.1) = (0, 0, 0) := by
        have hid : cross3 (cross3 (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩)) (repVec h.1) =
            add3 (smul3 (dot3 (u ⟨i, by omega⟩) (repVec h.1)) (u ⟨i + 1, hi⟩))
                 (smul3 (-dot3 (u ⟨i + 1, hi⟩) (repVec h.1)) (u ⟨i, by omega⟩)) := by
          simp only [cross3, dot3, add3, smul3]; ext <;> ring
        have h1 : dot3 (u ⟨i, by omega⟩) (repVec h.1) = 0 := by
          have := (hu_spec ⟨i, by omega⟩).2.2.1; simp only [dot3] at this ⊢; linarith only [this]
        have h2 : dot3 (u ⟨i + 1, hi⟩) (repVec h.1) = 0 := by
          have := (hu_spec ⟨i + 1, hi⟩).2.2.1; simp only [dot3] at this ⊢; linarith only [this]
        rw [hid, h1, h2]; simp [smul3, add3]
      obtain ⟨c0, hc0, hheq⟩ := (cross3_eq_zero_iff hcne (repVec_ne_zero h.1)).mp hcross_h
      have hdet_eq : det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) =
          dot3 (cross3 (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩)) (repVec h.1) := by
        unfold det3; simp only [dot3, cross3]; ring
      rw [hdet_eq, hheq, dot3_smul_right] at h0
      exact (mul_ne_zero hc0 (ne_of_gt (dot3_self_pos hcne))) h0
    obtain ⟨c0, _, hceq⟩ := (cross3_eq_zero_iff (hu_spec ⟨i, by omega⟩).1 (hu_spec ⟨i + 1, hi⟩).1).mp hprop
    have hpos := (hu_spec ⟨i + 1, hi⟩).2.2.2.2.1
    rw [hceq, dot3_smul_right, hu_next_a i hi, mul_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdet_same_sign : ∀ (i : ℕ) (hi : i + 2 < t + 2),
      0 < det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) *
          det3 (repVec h.1) (u ⟨i + 1, by omega⟩) (u ⟨i + 2, hi⟩) := by
    intro i hi
    have hhc_ne : cross3 (repVec h.1) (repVec (Ts ⟨i + 1, by omega⟩).c.1) ≠ (0, 0, 0) :=
      cross3_ne_zero_of_ne (repVec_ne_zero h.1) (repVec_ne_zero _) (by
        rw [mkRP2_repVec, mkRP2_repVec]
        intro heq; exact (Ts ⟨i + 1, by omega⟩).hbc (by rw [hTs_b]; exact Subtype.ext heq))
    have hne_prev : dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i, by omega⟩) ≠ 0 := by
      have hdet_flip : det3 (repVec h.1) (u ⟨i + 1, by omega⟩) (u ⟨i, by omega⟩) ≠ 0 := by
        intro h0; apply hdet_ne i (by omega)
        have hanti : det3 (repVec h.1) (u ⟨i + 1, by omega⟩) (u ⟨i, by omega⟩) =
            -det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) := by
          unfold det3; simp only [dot3, cross3]; ring
        linarith only [h0, hanti]
      exact dot3_ne_zero_of_det3_ne_zero hhc_ne (hu_spec ⟨i + 1, by omega⟩).1 (hu_spec ⟨i, by omega⟩).1
        (hu_spec ⟨i + 1, by omega⟩).2.2.1 (hu_spec ⟨i + 1, by omega⟩).2.2.2.1
        (hu_spec ⟨i, by omega⟩).2.2.1 hdet_flip
    have hne_next : dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i + 2, hi⟩) ≠ 0 :=
      dot3_ne_zero_of_det3_ne_zero hhc_ne (hu_spec ⟨i + 1, by omega⟩).1 (hu_spec ⟨i + 2, hi⟩).1
        (hu_spec ⟨i + 1, by omega⟩).2.2.1 (hu_spec ⟨i + 1, by omega⟩).2.2.2.1
        (hu_spec ⟨i + 2, hi⟩).2.2.1 (hdet_ne (i + 1) hi)
    have h1 : 0 < signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
        dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i, by omega⟩) :=
      lt_of_le_of_ne (hu_prev_nonneg i (by omega) _) (Ne.symm (mul_ne_zero (signVal_ne_zero _) hne_prev))
    have h2 : signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
        dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i + 2, hi⟩) < 0 := by
      have hnn := (hu_spec ⟨i + 2, hi⟩).2.2.2.2.2 (Ts ⟨i + 1, by omega⟩).c
      have hne_ca : (Ts ⟨i + 1, by omega⟩).c ≠ (Ts ⟨i + 2, hi⟩).a := by
        have hsp := thirdOnTriple_spec (Ts ⟨i + 1, by omega⟩).hbc.symm
          ((isLGood_isGood (hTs_good ⟨i + 1, by omega⟩)).2 _ _ (Ts ⟨i + 1, by omega⟩).hbc.symm
            (Ts ⟨i + 1, by omega⟩).hc (Ts ⟨i + 1, by omega⟩).hb)
        rw [hTs_step (i + 1) hi]; exact hsp.1.symm
      rw [hstep_sigma (i + 1) hi, flipSign_apply_ne _ hne_ca, flipSign_apply_self, signVal_not] at hnn
      have hneg : -(signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
          dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i + 2, hi⟩)) > 0 :=
        lt_of_le_of_ne (by linarith only [hnn]) (Ne.symm (neg_ne_zero.mpr (mul_ne_zero (signVal_ne_zero _) hne_next)))
      linarith only [hneg]
    have hopp : dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i, by omega⟩) *
        dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i + 2, hi⟩) < 0 := by
      have hsq : signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
          signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) = 1 := by
        cases (Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c <;> simp [signVal]
      have hmul : (signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
            dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i, by omega⟩)) *
          (signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
            dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i + 2, hi⟩)) =
          (signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c) *
            signVal ((Ts ⟨i + 1, by omega⟩).σ (Ts ⟨i + 1, by omega⟩).c)) *
          (dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i, by omega⟩) *
            dot3 (repVec (Ts ⟨i + 1, by omega⟩).c.1) (u ⟨i + 2, hi⟩)) := by ring
      rw [hsq, one_mul] at hmul; nlinarith only [h1, h2, hmul]
    have hsep := det3_opp_sign_of_sep (repVec_ne_zero h.1) (hu_spec ⟨i + 1, by omega⟩).1
      (hu_spec ⟨i + 1, by omega⟩).2.2.1 (hu_spec ⟨i, by omega⟩).2.2.1 (hu_spec ⟨i + 2, hi⟩).2.2.1
      (hu_spec ⟨i + 1, by omega⟩).2.2.2.1 hopp
    have hanti : det3 (repVec h.1) (u ⟨i + 1, by omega⟩) (u ⟨i, by omega⟩) =
        -det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) := by
      unfold det3; simp only [dot3, cross3]; ring
    rw [hanti] at hsep; linarith only [hsep]
  have htriple_u : ∀ (i : Fin (t + 1)) (g : ↥P), dot3 (repVec g.1) (u ⟨i.1, by omega⟩) = 0 →
      g = h ∨ g = (Ts ⟨i.1, by omega⟩).c ∨ g = (Ts ⟨i.1 + 1, by omega⟩).a := by
    intro i g hdot0
    have hinc : incident g.1 (join h.1 (Ts ⟨i.1, by omega⟩).c.1) := by
      rw [← (hu_spec ⟨i.1, by omega⟩).2.1 (hu_spec ⟨i.1, by omega⟩).1, incident_iff_dot3_repVec]
      have hrep := mkRP2_repVec (mkRP2 (u ⟨i.1, by omega⟩) (hu_spec ⟨i.1, by omega⟩).1)
      rw [mkRP2_eq_iff (repVec_ne_zero _) (hu_spec ⟨i.1, by omega⟩).1] at hrep
      obtain ⟨c0, hc0, hceq⟩ := hrep
      have h1 := congrArg (dot3 (repVec g.1)) hceq
      rw [hdot0, dot3_smul_right] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hc0
    have hsp := thirdOnTriple_spec (Ts ⟨i.1, by omega⟩).hbc.symm
      ((isLGood_isGood (hTs_good ⟨i.1, by omega⟩)).2 _ _ (Ts ⟨i.1, by omega⟩).hbc.symm
        (Ts ⟨i.1, by omega⟩).hc (Ts ⟨i.1, by omega⟩).hb)
    have hinc' : incident g.1 (join (Ts ⟨i.1, by omega⟩).c.1 (Ts ⟨i.1, by omega⟩).b.1) := by
      rw [hTs_b, join_comm]; exact hinc
    rcases hsp.2.2.2 g hinc' with rfl | hgb | hgd
    · exact Or.inr (Or.inl rfl)
    · rw [hTs_b] at hgb; exact Or.inl hgb
    · right; right; rw [hTs_step i.1 (by omega)]; exact hgd
  have hcross_ne : ∀ s r : Fin (t + 1), s < r →
      cross3 (u ⟨s.1, by omega⟩) (u ⟨r.1, by omega⟩) ≠ (0, 0, 0) := by
    rcases lt_or_gt_of_ne (hdet_ne 0 (by omega)) with hneg0 | hpos0
    · have hall_neg : ∀ (i : ℕ) (hi : i + 1 < t + 2),
          det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) < 0 := by
        intro i hi; induction i with
        | zero => exact hneg0
        | succ m ih =>
          have hprev := ih (by omega)
          have hsame := hdet_same_sign m hi
          nlinarith only [hprev, hsame]
      have hnw := no_wrap_along_wall (P := P) (t := t) (by omega) h
        (fun i => (Ts ⟨t + 1 - i.1, by omega⟩).σ)
        (fun i => (Ts ⟨t + 1 - i.1, by omega⟩).a)
        (fun i => (Ts ⟨t + 1 - i.1, by omega⟩).c)
        (fun i => u ⟨t - i.1, by omega⟩)
        (fun i => (hu_spec ⟨t - i.1, by omega⟩).1)
        (fun i => (hu_spec ⟨t - i.1, by omega⟩).2.2.1)
        (fun i => by
          have := hu_next_a (t - i.1) (by omega)
          have hfeq : (⟨t - i.1 + 1, by omega⟩ : Fin (t + 2)) = ⟨t + 1 - i.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [← hfeq]; exact this)
        (fun i g => by
          have := hu_prev_nonneg (t - i.1) (by omega) g
          have hfeq : (⟨t - i.1 + 1, by omega⟩ : Fin (t + 2)) = ⟨t + 1 - i.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [← hfeq]; exact this)
        (fun i hi g => by
          have := (hu_spec ⟨t - i, by omega⟩).2.2.2.2.2 g
          have hfeq : (⟨t + 1 - (i + 1), by omega⟩ : Fin (t + 2)) = ⟨t - i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfeq]; exact this)
        (fun i hi g hna hnb => by
          have hfeq1 : (⟨t + 1 - (i + 1), by omega⟩ : Fin (t + 2)) = ⟨t - i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfeq2 : (⟨t - i + 1, by omega⟩ : Fin (t + 2)) = ⟨t + 1 - i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfeq1]
          have hst := hstep_sigma (t - i) (by omega)
          rw [hfeq2] at hst
          have hna' : g ≠ (Ts ⟨t + 1 - i, by omega⟩).a := hna
          have hnb' : g ≠ (Ts ⟨t - i, by omega⟩).c := by rw [← hfeq1]; exact hnb
          have := congrFun hst g
          rw [flipSign_apply_ne _ hna', flipSign_apply_ne _ hnb'] at this
          exact this.symm)
        (fun i hi g hdot0 => by
          have htr := htriple_u ⟨t - i.1, by omega⟩ g hdot0
          rcases htr with rfl | hgc | hga
          · exact Or.inl rfl
          · right; right
            have hfeq : (⟨t + 1 - (i.1 + 1), by omega⟩ : Fin (t + 2)) = ⟨t - i.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfeq]; exact hgc
          · right; left
            have hfeq : (⟨t - i.1 + 1, by omega⟩ : Fin (t + 2)) = ⟨t + 1 - i.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [← hfeq]; exact hga)
        (fun i hi => by
          have h1 := hall_neg (t - (i + 1)) (by omega)
          have hfeq : (⟨t - (i + 1) + 1, by omega⟩ : Fin (t + 2)) = ⟨t - i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfeq] at h1
          have hanti : det3 (repVec h.1) (u ⟨t - i, by omega⟩) (u ⟨t - (i + 1), by omega⟩) =
              -det3 (repVec h.1) (u ⟨t - (i + 1), by omega⟩) (u ⟨t - i, by omega⟩) := by
            unfold det3; simp only [dot3, cross3]; ring
          linarith only [h1, hanti])
      intro s r hsr hcr0
      apply hnw ⟨t - r.1, by omega⟩ ⟨t - s.1, by omega⟩ (by show t - r.1 < t - s.1; omega)
      have h1 : (⟨t - (t - r.1), by omega⟩ : Fin (t + 2)) = ⟨r.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨t - (t - s.1), by omega⟩ : Fin (t + 2)) = ⟨s.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, cross3_antisymm, hcr0]; simp [smul3]
    · have hall_pos : ∀ (i : ℕ) (hi : i + 1 < t + 2),
          0 < det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) := by
        intro i hi; induction i with
        | zero => exact hpos0
        | succ m ih =>
          have hprev := ih (by omega)
          have hsame := hdet_same_sign m hi
          nlinarith only [hprev, hsame]
      have hnw := no_wrap_along_wall (P := P) (t := t) (by omega) h
        (fun i => (Ts ⟨i.1, by omega⟩).σ)
        (fun i => (Ts ⟨i.1, by omega⟩).c)
        (fun i => (Ts ⟨i.1, by omega⟩).a)
        (fun i => u ⟨i.1, by omega⟩)
        (fun i => (hu_spec ⟨i.1, by omega⟩).1)
        (fun i => (hu_spec ⟨i.1, by omega⟩).2.2.1)
        (fun i => (hu_spec ⟨i.1, by omega⟩).2.2.2.1)
        (fun i g => (hu_spec ⟨i.1, by omega⟩).2.2.2.2.2 g)
        (fun i hi g => hu_prev_nonneg i (by omega) g)
        (fun i hi g hnc hna => by
          rw [hstep_sigma i (by omega), flipSign_apply_ne _ hna, flipSign_apply_ne _ hnc])
        (fun i hi g hdot0 => by
          rcases htriple_u i g hdot0 with rfl | hgc | hga
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hgc)
          · exact Or.inr (Or.inr hga))
        (fun i hi => hall_pos i (by omega))
      exact fun s r hsr => hnw s r hsr
  intro s r hsr
  have hcr := hcross_ne s r hsr
  have hj_ne : join h.1 (Ts ⟨s.1, by omega⟩).c.1 ≠ join h.1 (Ts ⟨r.1, by omega⟩).c.1 := by
    intro heq
    rw [← (hu_spec ⟨s.1, by omega⟩).2.1 (hu_spec ⟨s.1, by omega⟩).1, ← (hu_spec ⟨r.1, by omega⟩).2.1 (hu_spec ⟨r.1, by omega⟩).1,
        mkRP2_eq_iff (hu_spec ⟨s.1, by omega⟩).1 (hu_spec ⟨r.1, by omega⟩).1] at heq
    exact hcr ((cross3_eq_zero_iff (hu_spec ⟨s.1, by omega⟩).1 (hu_spec ⟨r.1, by omega⟩).1).mpr heq)
  refine ⟨fun hceq => hj_ne (by rw [hceq]), fun haeq => ?_⟩
  have hj_a : ∀ (i : ℕ) (hi : i + 1 < t + 2),
      join h.1 (Ts ⟨i + 1, hi⟩).a.1 = join h.1 (Ts ⟨i, by omega⟩).c.1 := by
    intro i hi
    have hinc := hstep_a_inc i hi
    have hne : h.1 ≠ (Ts ⟨i + 1, hi⟩).a.1 := by
      intro heq
      exact (Ts ⟨i + 1, hi⟩).hab (by rw [hTs_b ⟨i + 1, hi⟩]; exact Subtype.ext heq.symm)
    have hbc_ne : h.1 ≠ (Ts ⟨i, by omega⟩).c.1 := fun heq => (Ts ⟨i, by omega⟩).hbc (by rw [hTs_b]; exact Subtype.ext heq)
    exact (join_unique hne (incident_join_left hbc_ne) hinc).symm
  have hs1 := hj_a s.1 (by omega)
  have hr1 := hj_a r.1 (by omega)
  have : join h.1 (Ts ⟨s.1 + 1, by omega⟩).a.1 = join h.1 (Ts ⟨r.1 + 1, by omega⟩).a.1 := by
    change join h.1 (stepIO^[s.1 + 1] T0).a.1 = join h.1 (stepIO^[r.1 + 1] T0).a.1
    rw [haeq]
  rw [hs1, hr1] at this
  exact hj_ne this

end Conjectures.Goldbach.GreenTao2013
