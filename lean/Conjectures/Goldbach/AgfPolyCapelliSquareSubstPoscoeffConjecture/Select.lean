import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.ModFour
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Lifting

/-! We use the binary lift from AlgfPolyPoscoeffEqualDegreeConjecture.
The content argument below adapts the one in its Foundations module.
For the stronger target we also count the candidates for which X² splits. -/

namespace CapelliSplit
open Polynomial PosSplit

/-- If reduction modulo two is nonzero, a nonunit common divisor of the coefficients
forces any positive coefficient at most five to be exactly three or five and itself
to divide every coefficient. -/
private theorem small_common_divisor {g : Polynomial ℤ} {k : ℕ}
    (hp : ¬g.IsPrimitive) (hr : red g ≠ 0) (hlo : 1 ≤ g.coeff k) (hhi : g.coeff k ≤ 5) :
    (g.coeff k = 3 ∨ g.coeff k = 5) ∧ ∀ j, g.coeff k ∣ g.coeff j := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hp
  push Not at hp
  obtain ⟨d, hd, hnu⟩ := hp
  have hdvd (j : ℕ) : |d| ∣ g.coeff j :=
    (abs_dvd _ _).mpr ((C_dvd_iff_dvd_coeff _ _).mp hd j)
  have hu : |d| ≠ 1 := mt Int.isUnit_iff_abs_eq.mpr hnu
  have ho : ¬(2 : ℤ) ∣ |d| := by
    intro he
    have h2 := (C_dvd_iff_dvd_coeff 2 g).mpr (fun j => he.trans (hdvd j))
    obtain ⟨q, hq⟩ := h2
    apply hr
    rw [red, hq, Polynomial.map_mul, Polynomial.map_C]
    have hz : Int.castRingHom F 2 = 0 := by decide
    rw [hz, C_0, zero_mul]
  have hlow := abs_nonneg d
  have hup := Int.le_of_dvd (show 0 < g.coeff k by omega) (hdvd k)
  have hd' : |d| = 3 ∨ |d| = 5 := by omega
  have he : g.coeff k = |d| := by
    have h := hdvd k
    rcases hd' with h3 | h5
    · rw [h3] at h
      omega
    · rw [h5] at h
      omega
  rw [he]
  exact ⟨hd', hdvd⟩

variable {f h H : ℤ[X]} {n : ℕ} {G J : R}

def Near (n : ℕ) (h H : ℤ[X]) : Prop :=
  ∀ k ≤ n, |h.coeff k - H.coeff k| ≤ 1

theorem equalNonprimitive (a : Candidate f n h) (b : Candidate f n H)
    (hs : ∃ k ≤ n, f.coeff k ≤ 6) (hclose : Near n h H)
    (hp : ¬(f-h).IsPrimitive) (hq : ¬(f-H).IsPrimitive) : h = H := by
  obtain ⟨k, hk, hsmall⟩ := hs
  have ha := a.coeff k hk
  have hb := b.coeff k hk
  obtain ⟨hx, hxd⟩ := small_common_divisor (k := k) hp a.red_irred.ne_zero
    (by rw [coeff_sub]; omega) (by rw [coeff_sub]; omega)
  obtain ⟨hy, hyd⟩ := small_common_divisor (k := k) hq b.red_irred.ne_zero
    (by rw [coeff_sub]; omega) (by rw [coeff_sub]; omega)
  have he : (f-h).coeff k = (f-H).coeff k := by
    have hc := abs_le.mp (hclose k hk)
    rw [coeff_sub] at hx hy
    rw [coeff_sub, coeff_sub]
    omega
  rw [← he] at hyd
  ext j
  by_cases hj : j ≤ n
  · have hc := abs_le.mp (hclose j hj)
    have hd := dvd_sub (hxd j) (hyd j)
    rw [coeff_sub f h j, coeff_sub f H j] at hd
    rcases hx with h3 | h5
    · rw [h3] at hd
      omega
    · rw [h5] at hd
      omega
  · rw [coeff_eq_zero_of_natDegree_lt (a.deg.trans_lt (lt_of_not_ge hj)),
        coeff_eq_zero_of_natDegree_lt (b.deg.trans_lt (lt_of_not_ge hj))]

theorem candidateDegree (a : Candidate f n h) (hf : Good f n) :
    (f-h).natDegree = n := by
  apply le_antisymm
  · exact (natDegree_sub_le _ _).trans (max_le hf.1.le a.deg.le)
  · exact a.red_deg.symm.le.trans (natDegree_map_le (f := Int.castRingHom F))

theorem candidatePositive (a : Candidate f n h) {i : ℕ} (hi : i ≤ n) :
    0 < (f-h).coeff i := by
  rw [coeff_sub]
  exact sub_pos.mpr (a.coeff i hi).2

theorem candidateIrred (a : Candidate f n h) (hf : Good f n) (hp : (f-h).IsPrimitive) :
    Irreducible (f-h) :=
  PosSplit.irreducible_of_map (Int.castRingHom F) hp
    (a.red_deg.trans (candidateDegree a hf).symm) a.red_irred

theorem finish (a : Candidate f n h) (hf : Good f n) (sh : Strong h) (sg : Strong (f-h)) :
    Solved f n := by
  refine ⟨f-h,h,candidateDegree a hf,a.deg,?_,sg,sh,sub_add_cancel _ _⟩
  intro i hi
  exact ⟨candidatePositive a hi,(a.coeff i hi).1⟩

theorem normForced (a : Candidate f n h) (hf : Good f n) (sh : Strong h) (hs : ¬Solved f n)
    (hp : (f-h).IsPrimitive) : ∃ p : ℤ[X], expand ℤ 2 (f-h) = p * p.comp (-X) := by
  have hir := candidateIrred a hf hp
  exact badNorm hir (candidatePositive a (Nat.zero_le _))
    (fun hi => hs (finish a hf sh ⟨hir,hi⟩))

def Compatible (G J : R) : Prop :=
  ∀ u v : ℤ[X], red u = G → red v = J → ∀ i : ℕ, G.coeff i = J.coeff i →
    (u^2).coeff (2*i) ≡ (v^2).coeff (2*i) [ZMOD 4]

theorem compatible_of_failure (a : Candidate f n h) (b : Candidate f n H)
    (hf : Good f n) (sh : Strong h) (sH : Strong H) (hs : ¬Solved f n)
    (hclose : Near n h H) (hp : (f-h).IsPrimitive) (hq : (f-H).IsPrimitive) :
    Compatible (red (f-h)) (red (f-H)) := by
  obtain ⟨p,ep⟩ := normForced a hf sh hs hp
  obtain ⟨q,eq⟩ := normForced b hf sH hs hq
  intro u v hu hv i hi
  apply squareCompatible ep eq hu hv
  by_cases hin : i ≤ n
  · have hc := abs_le.mp (hclose i hin)
    have hm : ((2:ℕ):ℤ) ∣ (f-h).coeff i - (f-H).coeff i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,← coeff_red, ← coeff_red,hi,sub_self]
    simp only [coeff_sub,Nat.cast_ofNat] at hm ⊢
    omega
  · rw [coeff_eq_zero_of_natDegree_lt ((candidateDegree a hf).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((candidateDegree b hf).trans_lt (by omega))]

theorem liftNear (f : ℤ[X]) (n : ℕ) (G J : R) : Near n (liftH f n G) (liftH f n J) := by
  intro k hk
  rw [coeff_liftH _ _ _ hk,coeff_liftH _ _ _ hk,abs_le]
  unfold liftAt
  split_ifs <;> omega

theorem liftStrong (hn : 4 ≤ n) (hf : Good f n) (hG : Usable f n G) :
    Strong (liftH f n G) := by
  apply smallEdge (irreducible_liftH hn hf hG) (natDegree_liftH _ _ _)
  rw [coeff_liftH _ _ _ (Nat.zero_le n),coeff_liftH _ _ _ le_rfl]
  simp only [liftAt,ite_true,ite_eq_right (by omega : n ≠ 0)]
  unfold edge0 edgeN
  split_ifs <;> omega

theorem liftCandidate (hn : 4 ≤ n) (hf : Good f n) (hG : Usable f n G) :
    Candidate f n (liftH f n G) :=
  candidate_liftH (by omega) hf hG.1 (irreducible_liftH hn hf hG)

theorem eqBadLift (hn : 4 ≤ n) (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6)
    (hG : Usable f n G) (hJ : Usable f n J)
    (hp : ¬(f-liftH f n G).IsPrimitive) (hq : ¬(f-liftH f n J).IsPrimitive) : G = J := by
  have he := equalNonprimitive (liftCandidate hn hf hG) (liftCandidate hn hf hJ) hs
    (liftNear _ _ _ _) hp hq
  rw [← red_complement (by omega : 2 ≤ n) hf hG.1, he,
    red_complement (by omega : 2 ≤ n) hf hJ.1]

theorem liftCompat (hn : 4 ≤ n) (hf : Good f n) (hno : ¬Solved f n)
    (hG : Usable f n G) (hJ : Usable f n J)
    (hp : (f-liftH f n G).IsPrimitive) (hq : (f-liftH f n J).IsPrimitive) : Compatible G J := by
  have hout := compatible_of_failure (liftCandidate hn hf hG) (liftCandidate hn hf hJ)
    hf (liftStrong hn hf hG) (liftStrong hn hf hJ) hno (liftNear _ _ _ _) hp hq
  rwa [red_complement (by omega : 2 ≤ n) hf hG.1,
    red_complement (by omega : 2 ≤ n) hf hJ.1] at hout

end CapelliSplit
