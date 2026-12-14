import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriWeil

/- TriPComplete -/
section

/-! Combining the two phases by affine CRT. The affine variable has
components q modulo p and v - q*j modulo v*t, so the two inverse
coefficients are both obtained from the negative of its slope. -/

namespace Tri.PComplete
open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem join {p n : ℕ} [NeZero p] [NeZero n] (hc : p.Coprime n)
    (X : ZMod n) (Y : ZMod p) (z : ZMod (p*n))
    (hz : ZMod.chineseRemainder hc z = ((n : ZMod p)*Y,(p : ZMod n)*X)) :
    ZMod.stdAddChar X * ZMod.stdAddChar Y = ZMod.stdAddChar z := by
  have he : z = ((p*X.val + n*Y.val : ℕ) : ZMod (p*n)) := by
    apply (ZMod.chineseRemainder hc).injective
    rw [hz, map_natCast]
    apply Prod.ext <;> simp
  have hN : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hP : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have aux {c : ℕ} [NeZero c] (b : ℕ) :
      ZMod.stdAddChar (b : ZMod c) =
        Complex.exp (2 * Real.pi * Complex.I * b / c) := by
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := c) (b:ℤ))
  rw [he, aux, ← ZMod.natCast_zmod_val X, ← ZMod.natCast_zmod_val Y, aux, aux,
    ← Complex.exp_add]
  simp only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul]
  congr 1
  field_simp

private lemma reduce {n : ℕ} {d s w : ZMod n} (a : ZMod n)
    (hd : IsUnit d) (hs : IsUnit s) (hw : IsUnit w) :
    d * (a * (d*s*w)⁻¹) * (s*w) = a := by
  calc
    _ = a * ((d*s*w) * (d*s*w)⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ ((hd.mul hs).mul hw), mul_one]

private theorem single {p v t s j : ℕ} [NeZero p] [NeZero (v*t)]
    (hc : p.Coprime (v*t)) (hs : s.Coprime (p*(v*t))) (A : ℕ) (h : ℤ)
    (q u : ZMod (p*(v*t))) (w : (ZMod (p*(v*t)))ˣ)
    (hu : ZMod.chineseRemainder hc u = (1,-(j:ZMod (v*t))))
    (hw : ZMod.chineseRemainder hc w =
      ((q.val:ZMod p),(v:ZMod (v*t))-q.val*j)) :
    phaseP A q.val s t p v ((v:ZMod (v*t))-q.val*j).val j h =
      ZMod.stdAddChar ((-(A:ZMod (p*(v*t))) * (h:ZMod (p*(v*t))) * u * (s:ZMod (p*(v*t)))⁻¹) *
        (↑w⁻¹ : ZMod (p*(v*t)))) := by
  let E := ZMod.chineseRemainder hc
  have hsm := (ZMod.isUnit_iff_coprime s _).mpr hs
  have hwm := w.isUnit.map E
  rw [show E w = _ from hw, Prod.isUnit_iff] at hwm
  have hsp := (ZMod.isUnit_iff_coprime s p).mpr (hs.of_dvd_right (dvd_mul_right _ _))
  have hsn := (ZMod.isUnit_iff_coprime s (v*t)).mpr (hs.of_dvd_right (dvd_mul_left _ _))
  have hnp := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
  have hpn := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [phaseP_eq, ZMod.natCast_zmod_val]
  apply join hc
  apply ((hsm.mul w.isUnit).map E).mul_right_cancel
  change E _ * E _ = _ * E _
  rw [← map_mul E]
  have eq (z : ZMod (p*(v*t))) :
      z * (s : ZMod (p*(v*t)))⁻¹ * (↑w⁻¹ : ZMod (p*(v*t))) *
        ((s:ZMod (p*(v*t))) * w) = z := by
    calc
      _ = z * ((s:ZMod (p*(v*t)))⁻¹ * s) * ((↑w⁻¹:ZMod (p*(v*t))) * w) := by ring
      _ = _ := by rw [ZMod.inv_mul_of_unit _ hsm, show (↑w⁻¹:ZMod (p*(v*t))) * w = 1 from w.inv_val, mul_one, mul_one]
  rw [eq, map_mul E (s:ZMod (p*(v*t))), show E w = _ from hw, map_natCast]
  simp only [map_mul, map_neg, map_natCast, map_intCast, show E u = _ from hu]
  apply Prod.ext
  · change -(A:ZMod p) * (h:ZMod p) * 1 = ((v*t:ℕ):ZMod p) *
        (-(A:ZMod p) * (h:ZMod p) * ((q.val:ZMod p) * s * t * v)⁻¹) * ((s:ZMod p)*q.val)
    rw [mul_one, show (q.val:ZMod p) * s * t * v = ((v*t:ℕ):ZMod p) * s * q.val by
      rw [Nat.cast_mul]; ring]
    exact (reduce _ hnp hsp hwm.1).symm
  · change -(A:ZMod (v*t)) * (h:ZMod (v*t)) * -(j:ZMod (v*t)) = (p:ZMod (v*t)) *
        ((A:ZMod (v*t)) * (h:ZMod (v*t)) * j * ((p:ZMod (v*t)) * s * (v-q.val*j))⁻¹) *
          ((s:ZMod (v*t))*(v-q.val*j))
    rw [reduce _ hpn hsn hwm.2]
    ring


private theorem inv_unit {M : ℕ} {r : ZMod M} (hr : IsUnit r) : IsUnit r⁻¹ := by
  obtain ⟨e,rfl⟩ := hr
  rw [ZMod.inv_coe_unit]
  exact e⁻¹.isUnit

private theorem combine {M : ℕ} [NeZero M] {s s' : ℕ}
    (hs : s.Coprime M) (hs' : s'.Coprime M) (A : ℕ) (h h' : ℤ) (u w : ZMod M) :
    ZMod.stdAddChar ((-(A:ZMod M) * (h:ZMod M) * u * (s:ZMod M)⁻¹) * w) *
      star (ZMod.stdAddChar ((-(A:ZMod M) * (h':ZMod M) * u * (s':ZMod M)⁻¹) * w)) =
    ZMod.stdAddChar (((((A:ℤ)*(h*s' - h'*s) : ℤ) : ZMod M) *
      (-u * (s:ZMod M)⁻¹ * (s':ZMod M)⁻¹)) * w) := by
  rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  linear_combination
    (A:ZMod M) * (h:ZMod M) * u * (s:ZMod M)⁻¹ * w * ZMod.coe_mul_inv_eq_one _ hs' -
    (A:ZMod M) * (h':ZMod M) * u * (s':ZMod M)⁻¹ * w * ZMod.coe_mul_inv_eq_one _ hs

private theorem affine_sum {M : ℕ} [NeZero M] (u b a k : ZMod M)
    (hu : IsUnit u) (g : ZMod M → ℂ)
    (h₁ : ∀ q, ¬ IsUnit (u*q+b) → g q = 0)
    (h₂ : ∀ q (w : (ZMod M)ˣ), u*q+b = ↑w → g q = ZMod.stdAddChar (k * (↑w⁻¹ : ZMod M))) :
    ‖∑ q, ZMod.stdAddChar (a*q) * g q‖ = ‖kloostermanSum M (a*u⁻¹) k‖ := by
  classical
  let W := univ.filter fun q => IsUnit (u*q+b)
  let lift (w : (ZMod M)ˣ) := u⁻¹ * ((w:ZMod M) - b)
  have hl (w : (ZMod M)ˣ) : u*lift w+b = w := by
    dsimp only [lift]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_add_cancel]
  have ht : (∑ q, ZMod.stdAddChar (a*q) * g q) =
      ZMod.stdAddChar (-(a*u⁻¹*b)) * kloostermanSum M (a*u⁻¹) k := by
    calc
      _ = ∑ q ∈ W, ZMod.stdAddChar (a*q) * g q := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro q hq hq'
        rw [h₁ q (fun h => hq' (mem_filter.mpr ⟨hq,h⟩)), mul_zero]
      _ = _ := by
        rw [kloostermanSum, mul_sum]
        symm
        refine sum_bij (fun w _ => lift w) ?_ ?_ ?_ ?_
        · intro w _
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hl]
          exact w.isUnit
        · intro w _ w' _ h
          apply Units.ext
          rw [← hl w, ← hl w', h]
        · intro q hq
          obtain ⟨w,hw⟩ := (mem_filter.mp hq).2
          refine ⟨w,mem_univ _,?_⟩
          apply hu.mul_left_cancel
          exact add_right_cancel ((hl w).trans hw)
        · intro w _
          rw [h₂ _ w (hl w), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1
          dsimp only [lift]
          ring
  rw [ht, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

theorem norm_eq (A : ℕ) {s s' t p v j : ℕ} [NeZero p] [NeZero (v*t)] (h h' m : ℤ)
    (hc : p.Coprime (v*t)) (hj : j.Coprime (v*t))
    (hs : s.Coprime (p*(v*t))) (hs' : s'.Coprime (p*(v*t))) :
    ∃ x y : ZMod (p*(v*t)), IsUnit x ∧ IsUnit y ∧
      ‖completeP A s s' t p v j h h' m‖ =
      ‖kloostermanSum (p*(v*t)) ((m:ZMod (p*(v*t))) * x)
        ((((A:ℤ)*(h*s' - h'*s):ℤ):ZMod (p*(v*t))) * y)‖ := by
  let E := ZMod.chineseRemainder hc
  let u := E.symm (1,-(j:ZMod (v*t)))
  let b := E.symm (0,(v:ZMod (v*t)))
  have hu : E u = (1,-(j:ZMod (v*t))) := E.apply_symm_apply _
  have hb : E b = (0,(v:ZMod (v*t))) := E.apply_symm_apply _
  have huu : IsUnit u := by
    apply IsUnit.map E.symm
    exact Prod.isUnit_iff.mpr ⟨isUnit_one, ((ZMod.isUnit_iff_coprime _ _).mpr hj).neg⟩
  have hw (q : ZMod (p*(v*t))) :
      E (u*q+b) = ((q.val:ZMod p),(v:ZMod (v*t))-q.val*j) := by
    have hq : E q = ((q.val:ZMod p),(q.val:ZMod (v*t))) := by
      have hq := congrArg E (ZMod.natCast_zmod_val q)
      rw [map_natCast] at hq
      exact hq.symm
    rw [map_add, map_mul, hu, hb, hq]
    apply Prod.ext
    · change (1:ZMod p)*q.val + 0 = (q.val:ZMod p)
      ring
    · change -(j:ZMod (v*t))*q.val + v = (v:ZMod (v*t))-q.val*j
      ring
  refine ⟨u⁻¹, -u * (s:ZMod (p*(v*t)))⁻¹ * (s':ZMod (p*(v*t)))⁻¹,
    inv_unit huu, (huu.neg.mul (inv_unit ((ZMod.isUnit_iff_coprime _ _).mpr hs))).mul
      (inv_unit ((ZMod.isUnit_iff_coprime _ _).mpr hs')), ?_⟩
  rw [completeP_eq]
  refine affine_sum u b _ _ huu _ ?_ ?_
  · intro q hn
    have hn' : ¬ (IsUnit (q.val:ZMod p) ∧ IsUnit ((v:ZMod (v*t))-q.val*j)) := by
      intro hq
      apply hn
      rw [← E.symm_apply_apply (u*q+b), hw]
      exact IsUnit.map E.symm (Prod.isUnit_iff.mpr hq)
    exact ite_eq_right hn'
  · intro q w hq
    have hw' : E w = ((q.val:ZMod p),(v:ZMod (v*t))-q.val*j) := by rw [← hq, hw]
    have hwU := w.isUnit.map E
    rw [hw', Prod.isUnit_iff] at hwU
    dsimp only
    rw [ite_eq_left hwU, single hc hs A h q u w hu hw', single hc hs' A h' q u w hu hw']
    exact combine hs hs' A h h' u _

end
end Tri.PComplete

namespace Tri
noncomputable section

theorem completeP_weil (A : ℕ) {s s' t p v j : ℕ} (h h' m : ℤ)
    (hp : 0 < p) (hvt : 0 < v*t) (hc : p.Coprime (v*t)) (hj : j.Coprime (v*t))
    (hs : s.Coprime (p*(v*t))) (hs' : s'.Coprime (p*(v*t))) :
    ‖completeP A s s' t p v j h h' m‖ ≤ ((p*(v*t)).divisors.card : ℝ) *
      Real.sqrt (p*(v*t) : ℕ) * Real.sqrt ((p*(v*t)).gcd m.natAbs) := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero (v*t) := ⟨hvt.ne'⟩
  obtain ⟨x,y,hx,_,he⟩ := PComplete.norm_eq A h h' m hc hj hs hs'
  rw [he]
  exact weil_mul m hx _

theorem completeP_ram (A : ℕ) {s s' t p v j : ℕ} (h h' : ℤ)
    (hp : 0 < p) (hvt : 0 < v*t) (hc : p.Coprime (v*t)) (hj : j.Coprime (v*t))
    (hs : s.Coprime (p*(v*t))) (hs' : s'.Coprime (p*(v*t))) :
    ‖completeP A s s' t p v j h h' 0‖ ≤
      ((p*(v*t)).gcd ((A:ℤ)*(h*s' - h'*s)).natAbs : ℝ) := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero (v*t) := ⟨hvt.ne'⟩
  obtain ⟨x,y,_,hy,he⟩ := PComplete.norm_eq A h h' 0 hc hj hs hs'
  rw [he, Int.cast_zero, zero_mul]
  exact ram_mul _ hy

end
end Tri

end
