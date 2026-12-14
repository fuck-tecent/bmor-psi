import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Density

-- The quotient is tested at every positive modulus by counting all division
-- lifts of coefficient tuples. Exact orders are recovered by inversion.
-- The mean of the sum of log(d)/d over quotient elements of order d is bounded.
-- This controls large indices even when they contain high powers of small primes.
open scoped Classical
open Filter Topology Finset FiniteLevel SieveIndex Tight

lemma Tight.hasse {W : WeierstrassCurve ℤ} {p : ℕ} [Fact p.Prime]
    (h : 16 ≤ p) (hd : (red W p).Δ ≠ 0) :
    p ≤ 2 * Nat.card (Pt W p) := by
  let E := W.map (Int.castRingHom (ZMod p))
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp e))
  have h3 : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ) : ZMod p) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp e))
  have hs := RamanujanPetersson.traceFrob_sq_le h2 h3 E
  rw [RamanujanPetersson.traceFrob,ZMod.card] at hs
  change p ≤ 2 * Nat.card E.toAffine.Point
  by_contra hn
  have t : (2:ℤ) * Nat.card E.toAffine.Point < p := by exact_mod_cast lt_of_not_ge hn
  have hp : (16:ℤ) ≤ p := by exact_mod_cast h
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by omega : (0:ℤ) ≤ p),
    mul_pos (show 0 < (p:ℤ) - 2 * Nat.card E.toAffine.Point by omega)
      (show 0 < 3 * (p:ℤ) - 2 * Nat.card E.toAffine.Point by omega)]

theorem Conjectures.Goldbach.Ogp14Tight : (by
  classical
  exact
    ∀ W : WeierstrassCurve ℤ,
    let E := W.map (Int.castRingHom ℚ)
    let good := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) (t : ℝ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        t ≤ (Set.ncard {z : R.toAffine.Point | ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z} : ℝ)
    ∀ [W₀ : E.IsElliptic],
    E.j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ) →
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), 7 ≤ r →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
    Filter.Tendsto (fun X : ℕ =>
      let S := (Finset.Icc 2 X).filter Nat.Prime
      ((S.filter (fun p => good P p ((p : ℝ)/f p))).card : ℝ)/S.card) Filter.atTop (nhds 1)) := by
  classical
  intro W E good hE _ r P hr hi f hf
  refine (Tight.density P hr hi (fun p => good P p ((p:ℝ)/f p)) ?_).congr' (Eventually.of_forall fun X => ?_)
  rotate_left
  ·
    dsimp only [ratio, primesTo]
    congr 2
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]
  intro K hk
  filter_upwards [hf.eventually (eventually_ge_atTop (2*K)),eventually_ge_atTop (16:ℕ),
    eventually_gt_atTop ((Tight.bad P).sup id)] with p hfp hp hb
  intro pp hindex
  let : Fact p.Prime := ⟨pp⟩
  have hbad : p ∉ Tight.bad P := fun h => hb.not_ge (Finset.le_sup (f := id) h)
  obtain ⟨hd,hv,_⟩ := Tight.clean P ⟨p,pp⟩ hbad
  refine ⟨pp,hd,reduced P p,fun i => (reduces_iff ..).mpr ⟨hv i,rfl⟩,?_⟩
  let H := (comb (reduced P p)).range
  have he : Tight.index P p = H.index := by
    rw [Tight.index,dite_eq_left (And.intro pp hbad),AddSubgroup.index_eq_card]
  rw [he] at hindex
  change (p:ℝ)/f p ≤ (Nat.card H:ℝ)
  have hcard : (p:ℝ) ≤ 2 * ((H.index:ℝ) * (Nat.card H:ℝ)) := by
    exact_mod_cast (Tight.hasse hp hd).trans_eq (congrArg (2 * ·) H.index_mul_card.symm)
  apply (div_le_iff₀ (by linarith : 0 < f p)).mpr
  rw [mul_comm]
  rw [← mul_assoc] at hcard
  exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
