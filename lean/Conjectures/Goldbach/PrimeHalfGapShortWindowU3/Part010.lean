import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part009

/- PrimeAdditive.  -/
section
open Finset GoldbachDensity

namespace PrimeHalfGap

theorem finite_additive_twist {q : ℕ} [NeZero q] (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Coprime q) (w : ℕ → ℂ) (g : ZMod q → ℂ)
    (hg : ∀ u : (ZMod q)ˣ, ‖g (u : ZMod q)‖ = 1) (M : ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ p ∈ P, χ (p : ZMod q) * w p) - (if χ = 1 then M else 0)‖ ≤ B) :
    ‖(∑ p ∈ P, g (p : ZMod q) * w p) -
      charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q)) 1 * M‖ ≤
        Real.sqrt q.totient * B := by
  classical
  let c := charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q))
  have hsum : (∑ p ∈ P, g (p : ZMod q) * w p) =
      ∑ χ : DirichletCharacter ℂ q, c χ * (∑ p ∈ P, χ (p : ZMod q) * w p) := by
    calc
      _ = ∑ p ∈ P, (∑ χ : DirichletCharacter ℂ q, c χ * χ (p : ZMod q)) * w p := by
        apply Finset.sum_congr rfl
        intro p h
        have hi := charCoefficient_inversion (fun u : (ZMod q)ˣ => g (u : ZMod q))
          (ZMod.unitOfCoprime p (hp p h))
        simpa only [ZMod.coe_unitOfCoprime] using congrArg (fun z : ℂ => z * w p) hi.symm
      _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
  rw [hsum]
  exact additive_twist_error hg _ M hB hχ

theorem prime_interval_additive_twist {q L U : ℕ} [NeZero q] (hq : q ≤ L)
    (w : ℕ → ℂ) (g : ZMod q → ℂ) (hg : ∀ u : (ZMod q)ˣ, ‖g (u : ZMod q)‖ = 1)
    (M : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    let P := (Finset.Ioc L U).filter Nat.Prime
    (∀ χ : DirichletCharacter ℂ q, ‖(∑ p ∈ P, χ (p : ZMod q) * w p) -
      (if χ = 1 then M else 0)‖ ≤ B) →
    ‖(∑ p ∈ P, g (p : ZMod q) * w p) -
      charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q)) 1 * M‖ ≤
        Real.sqrt q.totient * B := by
  intro P hχ
  apply finite_additive_twist P _ w g hg M hB hχ
  intro p h
  have ⟨hmem, hprime⟩ := Finset.mem_filter.mp h
  apply hprime.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos q) (hq.trans_lt (Finset.mem_Ioc.mp hmem).1)

end PrimeHalfGap
end

/- AffineCharacter.  -/
section
open Finset GoldbachDensity
open scoped ComplexConjugate
namespace PrimeHalfGap.AffineCharacter

theorem coefficient_parseval {n : ℕ} [NeZero n] (g : (ZMod n)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, ‖charCoefficient g χ‖^2) =
    (∑ u : (ZMod n)ˣ, ‖g u‖^2) / (n.totient : ℝ) := by
  classical
  have hconj (χ : DirichletCharacter ℂ n) :
      conj (charCoefficient g χ) =
        (∑ u : (ZMod n)ˣ, conj (g u) * χ (u : ZMod n)) / (n.totient : ℂ) := by
    simp [charCoefficient]
  have he : (∑ χ : DirichletCharacter ℂ n, charCoefficient g χ * conj (charCoefficient g χ)) =
      (∑ u : (ZMod n)ˣ, (g u)*conj (g u)) / (n.totient : ℂ) := by
    simp_rw [hconj, mul_div_assoc', Finset.mul_sum, ← mul_assoc,
      mul_right_comm (charCoefficient g _) (conj _)]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, charCoefficient_inversion]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

theorem coeff_l1_of_support {n K : ℕ} [NeZero n] (g : (ZMod n)ˣ → ℂ)
    (S : Finset (ZMod n)ˣ) (hK : S.card ≤ K)
    (hg : ∀ u ∈ S, ‖g u‖ ≤ 1) (hs : ∀ u ∉ S, g u = 0) :
    ∑ χ : DirichletCharacter ℂ n, ‖charCoefficient g χ‖ ≤ Real.sqrt K := by
  classical
  have hm : (∑ u : (ZMod n)ˣ, ‖g u‖^2) ≤ (K : ℝ) := calc
    _ = ∑ u ∈ S, ‖g u‖^2 :=
      (sum_subset (subset_univ S) (fun u _ hu => by simp [hs u hu])).symm
    _ ≤ ∑ _u ∈ S, (1 : ℝ) := sum_le_sum fun u hu => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hg u hu) 2
    _ ≤ _ := by simpa using (show (S.card : ℝ) ≤ K by exact_mod_cast hK)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (ι := DirichletCharacter ℂ n)
    Finset.univ (fun _ => (1 : ℝ)) (fun χ => ‖charCoefficient g χ‖)
  have hc : Fintype.card (DirichletCharacter ℂ n) = n.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hc,
    coefficient_parseval] at hh
  have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  apply (Real.le_sqrt (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)).2
  exact hh.trans (by simpa only [div_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul] using hm)

def unitFiber (t q r : ℕ) [NeZero (t*q)] : Finset (ZMod (t*q))ˣ :=
  Finset.univ.filter fun u => (u : ZMod (t*q)).val % t = r % t

theorem unitFiber_card_le (t q r : ℕ) [NeZero t] [NeZero (t*q)] :
    (unitFiber t q r).card ≤ q := by
  let f := fun u : (ZMod (t*q))ˣ => (u : ZMod (t*q)).val / t
  suffices h : (unitFiber t q r).card ≤ (range q).card by simpa using h
  apply Finset.card_le_card_of_injOn f
  · intro u _
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul (NeZero.pos t)).mpr (by simpa [Nat.mul_comm] using (u : ZMod (t*q)).val_lt)
  · intro u hu v hv huv
    apply Units.ext
    apply ZMod.val_injective (t*q)
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    change (u : ZMod (t*q)).val / t = (v : ZMod (t*q)).val / t at huv
    calc
      _ = (u : ZMod (t*q)).val % t + t * ((u : ZMod (t*q)).val / t) := (Nat.mod_add_div _ _).symm
      _ = (v : ZMod (t*q)).val % t + t * ((v : ZMod (t*q)).val / t) := by rw [hu'.trans hv'.symm, huv]
      _ = _ := Nat.mod_add_div _ _

noncomputable def phaseOnFiber (t q r a : ℕ) [NeZero (t*q)] (u : (ZMod (t*q))ˣ) : ℂ :=
  if (u : ZMod (t*q)).val % t = r % t then rationalAdditivePhase (t*q) a u else 0

theorem coeff_l1_affine (t q r a : ℕ) [NeZero t] [NeZero (t*q)] :
    (∑ χ : DirichletCharacter ℂ (t*q), ‖charCoefficient (phaseOnFiber t q r a) χ‖) ≤ Real.sqrt q := by
  classical
  apply coeff_l1_of_support _ (unitFiber t q r) (unitFiber_card_le t q r)
  · intro u hu
    simp [phaseOnFiber, (mem_filter.mp hu).2, norm_rationalAdditivePhase]
  · intro u hu
    have hx : (u : ZMod (t*q)).val % t ≠ r % t := by simpa [unitFiber] using hu
    simp [phaseOnFiber, hx]

end PrimeHalfGap.AffineCharacter
end

/- TruePrimeAdditive.  -/
section
open Finset GoldbachDensity HalfGapWeightedMellin PrimeHalfGap.PhaseTransfer
open scoped Classical

namespace PrimeHalfGap.TruePrimeWindow

theorem true_prime_additive_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l H q : ℕ) [NeZero q] (g : ZMod q → ℂ) (A β : ℝ),
      2 ≤ X → 1 ≤ l → l+H ≤ 4*X → q ≤ X → q ≤ l →
      |β| * ((l:ℝ)+1) ≤ 8*(X:ℝ)^3 →
      (∑ χ : DirichletCharacter ℂ q, ‖charCoefficient (fun v : (ZMod q)ˣ => g v) χ‖) ≤ A →
      let c := charCoefficient (fun v : (ZMod q)ˣ => g v) 1
      ‖(∑ p ∈ (Ioc l (l+H)).filter Nat.Prime,
          g (p : ZMod q) * (Real.log p : ℂ) * cis (β*p)) -
          c*(∑ n ∈ Ioc l (l+H), cis (β*n))‖ ≤
        (A*(C*Real.sqrt X*(1+Real.log (2*(X:ℝ)))^2) +
          ‖c‖*((H:ℝ) * (|β| *((l:ℝ)+1))/l)) *
            (1+|β| *(H:ℝ)^2/((l:ℝ)+1)) := by
  obtain ⟨C,hC,h⟩ := unit_discrete_mellin_prefix
  refine ⟨C,hC,?_⟩
  intro X l H q _ g A β hX hl hu hq hql ht hA
  let c := charCoefficient (fun v : (ZMod q)ˣ => g v) 1
  let t := -β*((l:ℝ)+1)
  have habs : |t| = |β| *((l:ℝ)+1) := by
    dsimp only [t]
    rw [abs_mul, abs_neg,abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+1)]
  have hA0 : 0 ≤ A := (Finset.sum_nonneg (fun χ _ => norm_nonneg _)).trans hA
  apply additive_of_mellin_prefix l H g β _ (by positivity) c
  intro k hk
  have hpre := h X l (l+k) q g A t hX hl (by omega) (by omega) hq hql (habs.trans_le ht) hA
  refine hpre.trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  rw [habs, Nat.cast_add, add_sub_cancel_left]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)) (Nat.cast_nonneg _)

theorem true_prime_sparse_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l H q K : ℕ) [NeZero q] (g : ZMod q → ℂ)
      (S : Finset (ZMod q)ˣ) (β : ℝ),
      2 ≤ X → 1 ≤ l → l+H ≤ 4*X → q ≤ X → q ≤ l →
      |β| * ((l:ℝ)+1) ≤ 8*(X:ℝ)^3 → S.card ≤ K →
      (∀ v ∈ S, ‖g (v:ZMod q)‖ ≤ 1) → (∀ v ∉ S, g (v:ZMod q) = 0) →
      let c := charCoefficient (fun v : (ZMod q)ˣ => g v) 1
      ‖(∑ p ∈ (Ioc l (l+H)).filter Nat.Prime,
          g (p : ZMod q) * (Real.log p : ℂ) * cis (β*p)) -
          c*(∑ n ∈ Ioc l (l+H), cis (β*n))‖ ≤
        (Real.sqrt K*(C*Real.sqrt X*(1+Real.log (2*(X:ℝ)))^2) +
          ‖c‖*((H:ℝ) * (|β| *((l:ℝ)+1))/l)) *
            (1+|β| *(H:ℝ)^2/((l:ℝ)+1)) := by
  obtain ⟨C,hC,h⟩ := true_prime_additive_window
  refine ⟨C,hC,?_⟩
  intro X l H q K _ g S β hX hl hu hq hql hβ hK h₁ h₀
  apply h X l H q g (Real.sqrt K) β hX hl hu hq hql hβ
  exact PrimeHalfGap.AffineCharacter.coeff_l1_of_support _ S hK h₁ h₀

end PrimeHalfGap.TruePrimeWindow
end

/- AllRealRadians.  -/
section
namespace PrimeHalfGap.PhaseTransfer

theorem reduce_radians (β : ℝ) :
    ∃ b : ℝ, |b| ≤ Real.pi ∧ |b| ≤ |β| ∧ ∀ n : ℕ, cis (β*n) = cis (b*n) := by
  let T := 2*Real.pi
  have hT : 0 < T := by unfold T; positivity
  let a := β/T
  let k := round a
  let b := T*(a-k)
  have hscale : T*a = β := by dsimp [a]; field_simp
  have hb : |b| = T*|a-k| := by rw [show b = T*(a-k) by rfl, abs_mul, abs_of_pos hT]
  refine ⟨b,?_,?_,?_⟩
  · rw [hb]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round a) hT.le).trans_eq (by dsimp [T]; ring)
  · rw [hb, ← hscale, abs_mul, abs_of_pos hT]
    apply mul_le_mul_of_nonneg_left _ hT.le
    simpa only [Int.cast_zero,sub_zero] using round_le a 0
  · intro n
    have hβ : β*n = b*n + T*((k*(n:ℤ):ℤ):ℝ) := by
      dsimp only [b]
      rw [← hscale]
      push_cast
      ring
    rw [hβ, cis_add]
    suffices hperiod : cis (T*((k*(n:ℤ):ℤ):ℝ)) = 1 by rw [hperiod,mul_one]
    let z := k*(n:ℤ)
    change Complex.exp (Complex.I * (((T*(z:ℝ)):ℝ):ℂ)) = 1
    convert Complex.exp_int_mul_two_pi_mul_I z using 2
    unfold T
    push_cast
    ring

end PrimeHalfGap.PhaseTransfer
end

/- TruePrimeAllReal.  -/
section
open Finset GoldbachDensity HalfGapWeightedMellin PrimeHalfGap.PhaseTransfer
open scoped Classical
namespace PrimeHalfGap.TruePrimeWindow

noncomputable def errorBound (C A X l H b : ℝ) (c : ℂ) : ℝ :=
  (A*(C*Real.sqrt X*(1+Real.log (2*X))^2) + ‖c‖*(H*(|b| *(l+1))/l)) *
    (1+|b| * H^2/(l+1))

theorem true_prime_all_real :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l H q : ℕ) [NeZero q] (g : ZMod q → ℂ) (A β : ℝ),
      2 ≤ X → 1 ≤ l → l+H ≤ 4*X → q ≤ X → q ≤ l →
      (∑ χ : DirichletCharacter ℂ q, ‖charCoefficient (fun v : (ZMod q)ˣ => g v) χ‖) ≤ A →
      let c := charCoefficient (fun v : (ZMod q)ˣ => g v) 1
      ‖(∑ p ∈ (Ioc l (l+H)).filter Nat.Prime,
          g (p : ZMod q) * (Real.log p : ℂ) * cis (β*p)) -
          c*(∑ n ∈ Ioc l (l+H), cis (β*n))‖ ≤ errorBound C A X l H β c := by
  obtain ⟨C,hC,h⟩ := true_prime_additive_window
  refine ⟨C,hC,?_⟩
  intro X l H q _ g A β hX hl hu hq hql hA
  obtain ⟨b,hπ,hβ,he⟩ := reduce_radians β
  have hxp : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hlX : (l:ℝ) ≤ 4*X := by exact_mod_cast (show l ≤ 4*X by omega)
  have hcub : 4*(X:ℝ) ≤ (X:ℝ)^3 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg X : (0:ℝ)≤X)
      (mul_nonneg (sub_nonneg.mpr hxp) (by positivity : 0 ≤ (X:ℝ)+2))]
  have ht : |b| *((l:ℝ)+1) ≤ 8*(X:ℝ)^3 := calc
    _ ≤ 4*((l:ℝ)+1) := mul_le_mul_of_nonneg_right (hπ.trans Real.pi_lt_four.le) (by positivity)
    _ ≤ _ := by linarith
  have h' := h X l H q g A b hX hl hu hq hql ht hA
  have hA0 := (Finset.sum_nonneg (fun χ _ => norm_nonneg _)).trans hA
  dsimp only
  simp_rw [he]
  apply h'.trans
  unfold errorBound
  gcongr

theorem true_prime_fiber_all_real :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l H t q r : ℕ) [NeZero t] [NeZero (t*q)]
      (g : ZMod (t*q) → ℂ) (β : ℝ),
      2 ≤ X → 1 ≤ l → l+H ≤ 4*X → t*q ≤ X → t*q ≤ l →
      (∀ v : (ZMod (t*q))ˣ, ‖g (v : ZMod (t*q))‖ ≤ 1) →
      (∀ v : (ZMod (t*q))ˣ, (v:ZMod (t*q)).val % t ≠ r % t → g (v:ZMod (t*q)) = 0) →
      let c := charCoefficient (fun v : (ZMod (t*q))ˣ => g v) 1
      ‖(∑ p ∈ (Ioc l (l+H)).filter Nat.Prime,
          g (p : ZMod (t*q)) * (Real.log p : ℂ) * cis (β*p)) -
          c*(∑ n ∈ Ioc l (l+H), cis (β*n))‖ ≤ errorBound C (Real.sqrt q) X l H β c := by
  obtain ⟨C,hC,h⟩ := true_prime_all_real
  refine ⟨C,hC,?_⟩
  intro X l H t q r _ _ g β hX hl hu htq htql hg h₀
  apply h X l H (t*q) g (Real.sqrt q) β hX hl hu htq htql
  apply AffineCharacter.coeff_l1_of_support _ (AffineCharacter.unitFiber t q r)
    (AffineCharacter.unitFiber_card_le t q r)
  · exact fun v _ => hg v
  · intro v hv
    apply h₀
    simpa [AffineCharacter.unitFiber] using hv

end PrimeHalfGap.TruePrimeWindow
end

/- RoughClassIntersections.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Rough

def inIntersection (q r : ℕ) (T : Finset ℕ) (n : ℕ) : Prop :=
  n ≡ r [MOD q] ∧ ∀ p ∈ T, p ∣ n

theorem product_dvd_of_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    (∏ p ∈ T,p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  constructor
  · exact fun h p hp => (dvd_prod_of_mem (fun x : ℕ => x) hp).trans h
  · intro h
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      have hprime (j : ℕ) (hj : j ∈ T) := hT j (mem_insert_of_mem hj)
      have cp := hT p (mem_insert_self _ _)
      have hc : p.Coprime (∏ j ∈ T,j) := Nat.Coprime.prod_right fun j hj =>
        (Nat.coprime_primes cp (hprime j hj)).mpr (fun e => hp (e ▸ hj))
      rw [prod_insert hp]
      exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
        (ih hprime (fun j hj => h j (mem_insert_of_mem hj)))

theorem incompatible_empty (q r : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hr : r.Coprime q) (hbad : ∃ p ∈ T, p ∣ q) (L U : ℕ) :
    (Ioc L U).filter (inIntersection q r T) = ∅ := by
  obtain ⟨p,hp,hpq⟩ := hbad
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hnr,hpn⟩ := (mem_filter.mp hn).2
  have hpr := (hnr.dvd_iff hpq).mp (hpn p hp)
  exact (hT p hp).ne_one (Nat.eq_one_of_dvd_coprimes hr hpr hpq)

theorem unique_class (q r : ℕ) (hq : 0 < q) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hf : ∀ p ∈ T, ¬p ∣ q) :
    ∃! a : ℕ, a < q * (∏ p ∈ T,p) ∧
      ∀ n : ℕ, inIntersection q r T n ↔ n ≡ a [MOD q * (∏ p ∈ T,p)] := by
  let D := ∏ p ∈ T,p
  have hD : 0 < D := prod_pos fun p hp => (hT p hp).pos
  have cp : q.Coprime D :=
    Nat.Coprime.prod_right fun p hp => ((hT p hp).coprime_iff_not_dvd.mpr (hf p hp)).symm
  let c := Nat.chineseRemainder cp r 0
  have hc : (c : ℕ) < q * D := Nat.chineseRemainder_lt_mul cp r 0 hq.ne' hD.ne'
  have hi (n : ℕ) : inIntersection q r T n ↔ n ≡ (c : ℕ) [MOD q * D] := by
    constructor
    · intro h
      exact Nat.chineseRemainder_modEq_unique cp h.1
        (Nat.modEq_zero_iff_dvd.mpr ((product_dvd_of_primes T hT n).mpr h.2))
    · intro h
      have ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mpr h
      exact ⟨h₁.trans c.property.1,
        (product_dvd_of_primes T hT n).mp (Nat.modEq_zero_iff_dvd.mp (h₂.trans c.property.2))⟩
  refine ⟨c, ⟨hc,hi⟩, ?_⟩
  intro b hb
  have hbc : b ≡ (c : ℕ) [MOD q * D] := (hi b).mp ((hb.2 b).mpr Nat.ModEq.rfl)
  exact hbc.eq_of_lt_of_lt hb.1 hc

private theorem one_class_error (N a L U : ℕ) (hN : 0 < N) (ha : a < N) :
    |(((Ioc L U).filter (fun n => n ≡ a [MOD N])).card : ℝ) - ((U-L : ℕ) : ℝ) / N| ≤ 1 := by
  by_cases hLU : L ≤ U
  · have hper : Function.Periodic (fun n : ℕ => n ≡ a [MOD N]) N := by
      intro n
      simp [Nat.ModEq]
    have hcard : Nat.count (fun n : ℕ => n ≡ a [MOD N]) N = 1 := by
      rw [Nat.count_eq_card_filter_range]
      have he : (range N).filter (fun n => n ≡ a [MOD N]) = {a} := by
        ext n
        constructor
        · intro hn
          obtain ⟨hn,e⟩ := mem_filter.mp hn
          exact mem_singleton.mpr (e.eq_of_lt_of_lt (mem_range.mp hn) ha)
        · intro hn
          obtain rfl := mem_singleton.mp hn
          exact mem_filter.mpr ⟨mem_range.mpr ha, Nat.ModEq.rfl⟩
      rw [he, card_singleton]
    have h := periodic_window _ hN hper L (U-L)
    rw [hcard, Nat.cast_one, mul_one, show L+(U-L)=U by omega] at h
    exact h
  · have hempty : Ioc L U = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hempty, Nat.sub_eq_zero_of_le (by omega : U ≤ L)]

theorem class_intersection_error (q r : ℕ) (hq : 0 < q) (hr : r.Coprime q)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (L U : ℕ) :
    |(((Ioc L U).filter (inIntersection q r T)).card : ℝ) -
      (if ∀ p ∈ T, ¬p ∣ q then ((U-L : ℕ) : ℝ) / (q * ∏ p ∈ T,(p : ℝ)) else 0)| ≤ 1 := by
  classical
  by_cases hf : ∀ p ∈ T, ¬p ∣ q
  · rw [ite_eq_left hf]
    obtain ⟨a, ⟨ha,heq⟩, _⟩ := unique_class q r hq T hT hf
    have equal : (Ioc L U).filter (inIntersection q r T) =
        (Ioc L U).filter (fun n => n ≡ a [MOD q * ∏ p ∈ T,p]) := filter_congr (fun n _ => heq n)
    rw [equal]
    simpa only [Nat.cast_mul, Nat.cast_prod] using
      one_class_error (q * ∏ p ∈ T,p) a L U (Nat.mul_pos hq (prod_pos fun p hp => (hT p hp).pos)) ha
  · push Not at hf
    have hnone : ¬∀ p ∈ T, ¬p ∣ q := by
      obtain ⟨p,hp,hpq⟩ := hf
      exact fun h => h p hp hpq
    rw [ite_eq_right hnone, incompatible_empty q r T hT hr hf]
    norm_num

end PrimeHalfGap.Wheel.Rough
end

/- RoughProgression.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Rough

def activePrimes (z q : ℕ) : Finset ℕ := (primes z).filter (fun p => ¬p ∣ q)

noncomputable def roughClassCount (z q r L U : ℕ) : ℝ :=
  (((Ioc L U).filter fun n => n ≡ r [MOD q] ∧ ∀ p ∈ primes z, ¬p ∣ n).card : ℝ)

private theorem hit_zero (T : Finset ℕ) (n : ℕ) :
    Sieve.hit T 0 n ↔ ∀ p ∈ T, p ∣ n := by
  simp [Sieve.hit, Sieve.residues, ZMod.natCast_eq_zero_iff]

private theorem pass_zero (P : Finset ℕ) (n : ℕ) :
    wheelPass P 0 n ↔ ∀ p ∈ P, ¬p ∣ n := by
  unfold wheelPass
  refine forall₂_congr fun p _ => ?_
  simp [HalfGapEuler.admissible, ZMod.natCast_eq_zero_iff]

private theorem good_as_pass (D P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Bonferroni.goodCount D P (Sieve.badSet P 0) = ((D.filter (wheelPass P 0)).card : ℝ) := by
  unfold Bonferroni.goodCount
  congr 2
  exact Finset.filter_congr fun d _ => Sieve.unhit_iff P hp 0 d

private theorem reference_good (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Bonferroni.goodCount (range (∏ p ∈ P,p)) P (Sieve.badSet P 0) =
      (∏ p ∈ P,(p:ℝ)) * ∏ p ∈ P, (1-1/(p:ℝ)) := by
  rw [good_as_pass _ _ hp, ← Nat.count_eq_card_filter_range,
    wheelPass_count P 0 hp (fun _ _ _ => dvd_zero _)]
  simp only [dvd_zero, ite_true, Nat.cast_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p h
  have hp1 := (hp p h).one_le
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
  rw [Nat.cast_sub hp1, Nat.cast_one]
  field_simp

private theorem window_good (z q r L U : ℕ) (hr : r.Coprime q) :
    Bonferroni.goodCount ((Ioc L U).filter (fun n => n ≡ r [MOD q])) (activePrimes z q)
      (Sieve.badSet (activePrimes z q) 0) = roughClassCount z q r L U := by
  have hp : ∀ p ∈ activePrimes z q, p.Prime := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  rw [good_as_pass _ _ hp, roughClassCount]
  congr 2
  ext n
  simp only [mem_filter, pass_zero]
  constructor
  · rintro ⟨⟨hn,hnr⟩,hbad⟩
    refine ⟨hn, hnr, ?_⟩
    intro p hP hpn
    by_cases hd : p ∣ q
    · exact (mem_filter.mp hP).2.ne_one (Nat.eq_one_of_dvd_coprimes hr ((hnr.dvd_iff hd).mp hpn) hd)
    · exact hbad p (mem_filter.mpr ⟨hP, hd⟩) hpn
  · rintro ⟨hn,hnr,hbad⟩
    exact ⟨⟨hn,hnr⟩, fun p hp => hbad p (mem_filter.mp hp).1⟩

private theorem good_intersection (P T : Finset ℕ) (ht : T ⊆ P) (q r L U : ℕ) :
    Bonferroni.intersectionCount ((Ioc L U).filter (fun n => n ≡ r [MOD q])) (Sieve.badSet P 0) T =
      (((Ioc L U).filter (inIntersection q r T)).card : ℝ) := by
  rw [Sieve.intersection_eq_hit _ _ _ ht]
  congr 2
  ext n
  simp only [mem_filter, hit_zero, inIntersection, and_assoc]

private theorem short_reindex (P : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ) :
    ∑ j ∈ range (k+1), Bonferroni.layer P f j = ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k), f T := by
  unfold Bonferroni.layer
  simp only [powersetCard_eq_filter, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun T _ => by simp)

theorem rough_class_error {z q r : ℕ} (hz : 1 ≤ z) (hq : 0 < q) (hr : r.Coprime q) (L U k : ℕ) :
    |roughClassCount z q r L U -
      ((U-L : ℕ):ℝ)/q * ∏ p ∈ activePrimes z q, (1-1/(p:ℝ))| ≤
      2*(((U-L : ℕ):ℝ)/q)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3 := by
  classical
  let P := activePrimes z q
  let W := ∏ p ∈ P, p
  let D := (Ioc L U).filter (fun n => n ≡ r [MOD q])
  let A : ℝ := ((U-L : ℕ):ℝ)/q
  let θ (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1/(p:ℝ))
  let e (T : Finset ℕ) : ℝ := (3:ℝ)^T.card
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have hs : P ⊆ Icc 1 z := by
    intro p h
    have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_Icc.mpr ⟨by omega, hI.2⟩
  have hW : 0 < W := prod_pos (fun p hp => (hP p hp).pos)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hWcast : (W:ℝ) = ∏ p ∈ P,(p:ℝ) := by simp [W]
  have ref (T : Finset ℕ) (hT : T ⊆ P) (_ : T.card ≤ k) :
      Bonferroni.intersectionCount (range W) (Sieve.badSet P 0) T = (W:ℝ)*θ T := by
    rw [hWcast]
    simpa [θ, Sieve.nu, Sieve.residues, W] using Sieve.reference_intersection P T hP hT 0
  have win (T : Finset ℕ) (hT : T ⊆ P) (_ : T.card ≤ k) :
      |Bonferroni.intersectionCount D (Sieve.badSet P 0) T - A*θ T| ≤ e T := by
    rw [good_intersection P T hT]
    have hf : ∀ p ∈ T, ¬p ∣ q := fun p hp => (mem_filter.mp (hT hp)).2
    have h := class_intersection_error q r hq hr T (fun p hp => hP p (hT hp)) L U
    rw [ite_eq_left hf] at h
    have eq : A*θ T = ((U-L:ℕ):ℝ) / ((q:ℝ)*∏ p ∈ T,(p:ℝ)) := by
      unfold A θ
      rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, mul_one]
    rw [eq]
    exact h.trans (show 1 ≤ (3:ℝ)^T.card from one_le_pow₀ (by norm_num))
  have hb := Bonferroni.compare_window_period D (range W) P (Sieve.badSet P 0) (Sieve.badSet P 0)
    k θ e hA (Nat.cast_pos.mpr hW) ref win
  have refG : Bonferroni.goodCount (range W) P (Sieve.badSet P 0) =
      (W:ℝ)*∏ p ∈ P,(1-1/(p:ℝ)) := by rw [hWcast]; exact reference_good P hP
  have hk : Bonferroni.layer P θ k ≤ ((z:ℝ)+1)^6/(2:ℝ)^k := by
    refine (sum_le_sum_of_subset_of_nonneg (t := P.powerset.filter (fun T => k ≤ T.card)) ?_ ?_).trans
      (Sieve.tail_layers z k P (fun p => 1/(p:ℝ)) hs ?_)
    · intro T ht
      exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp ht).1, (mem_powersetCard.mp ht).2.ge⟩
    · intro T hT _
      exact prod_nonneg fun _ _ => by positivity
    · intro p hp
      exact ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
  have hshort := Sieve.short_layers z k hz P hs
  have hscale : A/(W:ℝ)*((W:ℝ)*∏ p ∈ P,(1-1/(p:ℝ))) = A*∏ p ∈ P,(1-1/(p:ℝ)) := by
    field_simp
  rw [window_good z q r L U hr, refG, hscale, short_reindex] at hb
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) hshort)

end PrimeHalfGap.Wheel.Rough
end

/- RoughNormalization.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Rough

private theorem totient_product (q : ℕ) :
    (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa [Rat.cast_prod, one_div] using h

private theorem split_factors (q z : ℕ) (hq : 0 < q) :
    (primes z).filter (fun p => p ∣ q) = q.primeFactors ∩ primes z := by
  ext p
  simp only [mem_filter, mem_inter]
  constructor
  · intro ⟨hp,hpq⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, hpq, hq.ne'⟩,hp⟩
  · intro ⟨hp,hpz⟩
    exact ⟨hpz,Nat.dvd_of_mem_primeFactors hp⟩

theorem active_density (z q : ℕ) (hq : 0 < q) (hbound : q.primeFactors ⊆ primes z) :
    normalizer z / (q : ℝ) * (∏ p ∈ activePrimes z q, (1 - 1 / (p : ℝ))) =
      1 / (q.totient : ℝ) := by
  classical
  let f := fun p : ℕ => (1 : ℝ) - 1/p
  have hf (p : ℕ) (hp : p ∈ primes z) : 0 < f p := by
    have hp2 : 1 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp2)
  have ha : (∏ p ∈ activePrimes z q, f p) ≠ 0 :=
    (prod_pos (fun p hp => hf p (mem_filter.mp hp).1)).ne'
  have hb : (∏ p ∈ q.primeFactors, f p) ≠ 0 :=
    (prod_pos (fun p hp => hf p (hbound hp))).ne'
  have hs := prod_filter_mul_prod_filter_not (primes z) (fun p => p ∣ q) f
  rw [split_factors q z hq, inter_eq_left.mpr hbound] at hs
  have hnorm : normalizer z = ((∏ p ∈ q.primeFactors, f p) * ∏ p ∈ activePrimes z q, f p)⁻¹ := by
    unfold normalizer
    rw [Finset.prod_inv_distrib]
    exact congrArg Inv.inv hs.symm
  rw [hnorm, totient_product]
  change _ / (q : ℝ) * (∏ p ∈ activePrimes z q, f p) = 1 / (q * ∏ p ∈ q.primeFactors,f p)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp

theorem active_density_of_le {z q : ℕ} (hq : 0 < q) (hle : q ≤ z) :
    normalizer z / (q : ℝ) * (∏ p ∈ activePrimes z q, (1 - 1 / (p : ℝ))) =
      1 / (q.totient : ℝ) := by
  apply active_density z q hq
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le, (Nat.le_of_mem_primeFactors hp).trans hle⟩,hprime⟩

end PrimeHalfGap.Wheel.Rough
end

/- RoughWeighted.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Rough

theorem normalizer_nonneg (z : ℕ) : 0 ≤ normalizer z := by
  apply Finset.prod_nonneg
  intro p hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).2 hp1.le))

theorem class_weight_eq_count (z q r L U : ℕ) :
    (∑ n ∈ (Ioc L U).filter (fun n : ℕ => n ≡ r [MOD q]), weight z n) =
      normalizer z * roughClassCount z q r L U := by
  classical
  let D := (Ioc L U).filter (fun n : ℕ => n ≡ r [MOD q])
  let good := fun n => ∀ p ∈ primes z, ¬p ∣ n
  calc
    _ = ∑ _n ∈ D.filter good, normalizer z := by
      rw [Finset.sum_filter good]
      rfl
    _ = normalizer z * roughClassCount z q r L U := by
      simp [D, good, roughClassCount, Finset.filter_filter, mul_comm]

theorem nonunit_weight_zero {z q r n : ℕ} (hq : 0 < q) (hbound : q ≤ z)
    (hr : ¬r.Coprime q) (hn : n ≡ r [MOD q]) : weight z n = 0 := by
  obtain ⟨p,hprime,hpr,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
  have hz : p ∈ primes z := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hprime.two_le, (Nat.le_of_dvd hq hpq).trans hbound⟩, hprime⟩
  have h : ¬∀ p ∈ primes z, ¬p ∣ n := fun good => good p hz ((hn.dvd_iff hpq).mpr hpr)
  simp only [weight, ite_eq_right h]

theorem nonunit_class_weight_zero {z q r : ℕ} (hq : 0 < q) (hbound : q ≤ z)
    (hr : ¬r.Coprime q) (L U : ℕ) :
    (∑ n ∈ (Ioc L U).filter (fun n : ℕ => n ≡ r [MOD q]), weight z n) = 0 :=
  Finset.sum_eq_zero (fun _ h => nonunit_weight_zero hq hbound hr (Finset.mem_filter.mp h).2)

theorem weighted_class_error {z q r : ℕ} (hq : 0 < q) (hbound : q ≤ z) (hr : r.Coprime q)
    (L U k : ℕ) :
    |(∑ n ∈ (Ioc L U).filter (fun n : ℕ => n ≡ r [MOD q]), weight z n) -
      ((U-L : ℕ):ℝ)/q.totient| ≤ normalizer z *
      (2*(((U-L : ℕ):ℝ)/q)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3) := by
  have h := rough_class_error (by omega : 1 ≤ z) hq hr L U k
  have hd := active_density_of_le hq hbound
  let N : ℝ := (U-L : ℕ)
  let V : ℝ := ∏ p ∈ activePrimes z q, (1-1/(p:ℝ))
  change normalizer z / q * V = 1 / q.totient at hd
  have eq : N/q.totient = normalizer z * (N/q*V) := by
    calc
      N/q.totient = N * (1/q.totient) := by ring
      _ = N * (normalizer z / q * V) := by rw [hd]
      _ = _ := by ring
  rw [class_weight_eq_count]
  change |normalizer z * roughClassCount z q r L U - N/q.totient| ≤ _
  rw [eq, ← mul_sub, abs_mul, abs_of_nonneg (normalizer_nonneg z)]
  exact mul_le_mul_of_nonneg_left h (normalizer_nonneg z)

theorem weighted_class_error_zmod {z q : ℕ} [NeZero q] (hbound : q ≤ z) (r : ZMod q) (L U k : ℕ) :
    |(∑ n ∈ (Ioc L U).filter (fun n : ℕ => (n : ZMod q) = r), weight z n) -
      (if IsUnit r then ((U-L : ℕ):ℝ)/q.totient else 0)| ≤ normalizer z *
      (2*(((U-L : ℕ):ℝ)/q)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3) := by
  have hi : IsUnit r ↔ r.val.Coprime q := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime r.val q
  have heq : (Ioc L U).filter (fun n : ℕ => (n : ZMod q) = r) =
      (Ioc L U).filter (fun n : ℕ => n ≡ r.val [MOD q]) := by
    apply Finset.filter_congr
    intro n _
    simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff n r.val q
  rw [heq]
  by_cases hr : IsUnit r
  · rw [ite_eq_left hr]
    exact weighted_class_error (NeZero.pos q) hbound (hi.mp hr) L U k
  · rw [ite_eq_right hr, nonunit_class_weight_zero (NeZero.pos q) hbound (mt hi.mpr hr) L U]
    simp only [sub_self, abs_zero]
    exact mul_nonneg (normalizer_nonneg z) (by positivity)

end PrimeHalfGap.Wheel.Rough
end

/- SieveL1.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough

noncomputable def primesDividing (P : Finset ℕ) (n : ℕ) : Finset ℕ := P.filter (fun p => p ∣ n)

theorem truncation_l1 {z q r : ℕ} (hz : 1 ≤ z) (hq : 0 < q) (hr : r.Coprime q)
    (l H k : ℕ) :
    let P := activePrimes z q
    let D := (Ioc l (l+H)).filter (fun n => n ≡ r [MOD q])
    (∑ n ∈ D, |(if (primesDividing P n).card = 0 then (1:ℝ) else 0) -
      Bonferroni.partialSum (primesDividing P n).card k|) ≤
        (H:ℝ)/q * (((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3 := by
  classical
  intro P D
  have hsub (n : ℕ) : P ∩ primesDividing P n = primesDividing P n :=
    inter_eq_right.mpr (filter_subset _ _)
  have hP : P ⊆ Icc 1 z := by
    intro p hp
    have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_Icc.mpr ⟨by omega,hI.2⟩
  have hi (T : Finset ℕ) (hT : T ⊆ P) :
      Bonferroni.intersectionCount D (primesDividing P) T ≤
      ((H:ℝ)/q)*(∏ p ∈ T, 1/(p:ℝ)) + 1 := by
    have he : D.filter (fun n => T ⊆ primesDividing P n) = (Ioc l (l+H)).filter (inIntersection q r T) := by
      ext n
      simp only [D, mem_filter, inIntersection]
      constructor
      · rintro ⟨⟨hn, hrn⟩, ht⟩
        exact ⟨hn,hrn,fun p hp => (mem_filter.mp (ht hp)).2⟩
      · rintro ⟨hn, hrn, ht⟩
        exact ⟨⟨hn,hrn⟩,fun p hp => mem_filter.mpr ⟨hT hp,ht p hp⟩⟩
    have hc := class_intersection_error q r hq hr T (fun p hp => (mem_filter.mp (mem_filter.mp (hT hp)).1).2) l (l+H)
    have hprime : ∀ p ∈ T, ¬p ∣ q := fun p hp => (mem_filter.mp (hT hp)).2
    simp only [ite_eq_left hprime, Nat.add_sub_cancel_left] at hc
    rw [Bonferroni.intersectionCount, he]
    have heq : ((H:ℝ)/q)*(∏ p ∈ T, 1/(p:ℝ)) = (H:ℝ)/((q:ℝ)*∏ p ∈ T,(p:ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, mul_one]
    rw [heq]
    linarith [(abs_le.mp hc).2]
  let θ (T : Finset ℕ) := ∏ p ∈ T, (1/(p:ℝ))
  have hθ : (∑ T ∈ P.powersetCard k, θ T) ≤ ((z:ℝ)+1)^6/(2:ℝ)^k := by
    refine (sum_le_sum_of_subset_of_nonneg (t := P.powerset.filter (fun T => k ≤ T.card)) ?_ ?_).trans
      (Sieve.tail_layers z k P (fun p => 1/(p:ℝ)) hP ?_)
    · intro T ht
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr hsub,hc.ge⟩
    · intro T _ _; exact prod_nonneg fun _ _ => by positivity
    · intro p _; exact ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
  have hcard : (∑ _T ∈ P.powersetCard k, (1:ℝ)) ≤ (z:ℝ)^k * Real.exp 3 := by
    refine (sum_le_sum (g := fun T => (3:ℝ)^T.card) (fun T _ => (show 1 ≤ (3:ℝ)^T.card from one_le_pow₀ (by norm_num)))).trans ?_
    have hsubsets : P.powersetCard k ⊆ P.powerset.filter (fun T => T.card ≤ k) := by
      intro T ht
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr hs,hc.le⟩
    exact (sum_le_sum_of_subset_of_nonneg hsubsets
      (fun T _ _ => pow_nonneg (by norm_num : (0:ℝ) ≤ 3) T.card)).trans (Sieve.short_layers z k hz P hP)
  calc
    _ ≤ ∑ n ∈ D, (((primesDividing P n).card.choose k : ℕ) : ℝ) := sum_le_sum fun n _ => Bonferroni.pointwise _ _
    _ = ∑ T ∈ P.powersetCard k, Bonferroni.intersectionCount D (primesDividing P) T := by
      simpa only [hsub] using Bonferroni.layer_count D P (primesDividing P) k
    _ ≤ ∑ T ∈ P.powersetCard k, (((H:ℝ)/q)*θ T+1) := sum_le_sum fun T h => hi T (mem_powersetCard.mp h).1
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; exact add_le_add (mul_le_mul_of_nonneg_left hθ (by positivity)) hcard

end PrimeHalfGap.Wheel.Rough
end

/- SieveTwistedL1.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough

theorem small_bad_class_iff {z q r n : ℕ} (hr : r.Coprime q) (hn : n ≡ r [MOD q]) :
    (primesDividing (activePrimes z q) n).card = 0 ↔ ∀ p ∈ primes z, ¬p ∣ n := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro h p hp hpn
    by_cases hd : p ∣ q
    · exact (mem_filter.mp hp).2.ne_one (Nat.eq_one_of_dvd_coprimes hr ((hn.dvd_iff hd).mp hpn) hd)
    · exact h p (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hd⟩,hpn⟩)
  · intro h p hp
    obtain ⟨hap, hpn⟩ := mem_filter.mp hp
    exact h p (mem_filter.mp hap).1 hpn

theorem twisted_sieve_truncation {z q r : ℕ} (hz : 1 ≤ z) (hq : 0 < q) (hr : r.Coprime q)
    (l H k : ℕ) (G : ℕ → ℂ) (hg : ∀ n, ‖G n‖ ≤ 1) :
    let D := (Ioc l (l+H)).filter (fun n => n ≡ r [MOD q])
    let b := fun n => (primesDividing (activePrimes z q) n).card
    ‖∑ n ∈ D, G n * (((weight z n) - normalizer z * Bonferroni.partialSum (b n) k : ℝ) : ℂ)‖ ≤
      normalizer z * ((H:ℝ)/q * (((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3) := by
  classical
  intro D b
  let W (n : ℕ) : ℝ := if b n = 0 then 1 else 0
  have he (n : ℕ) (hn : n ∈ D) : weight z n = normalizer z * W n := by
    have eq := small_bad_class_iff (z:=z) hr (mem_filter.mp hn).2
    change b n = 0 ↔ _ at eq
    by_cases hb : b n = 0
    · simp only [weight,W,ite_eq_left hb,ite_eq_left (eq.mp hb),mul_one]
    · simp only [weight,W,ite_eq_right hb,ite_eq_right (mt eq.mpr hb),mul_zero]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ D, normalizer z * |W n - Bonferroni.partialSum (b n) k| := by
      apply sum_le_sum
      intro n hn
      rw [he n hn, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (normalizer_nonneg z)]
      exact (mul_le_mul_of_nonneg_right (hg n) (mul_nonneg (normalizer_nonneg z) (abs_nonneg _))).trans (by rw [one_mul])
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (truncation_l1 hz hq hr l H k) (normalizer_nonneg z)

end PrimeHalfGap.Wheel.Rough
end

/- SieveAffineWindow.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough

theorem affine_reindex {V : Type*} [AddCommMonoid V] (r t l h : ℕ) (ht : 0 < t) (f : ℕ → V) :
    (∑ m ∈ (Ioc (r+t*l) (r+t*(l+h))).filter (fun m => m ≡ r [MOD t]), f m) =
      ∑ n ∈ Ioc l (l+h), f (r+t*n) := by
  let g := fun m => (m-r)/t
  let a := fun n => r+t*n
  have hdiv (m : ℕ) (hrm : r ≤ m) (hm : m ≡ r [MOD t]) : t ∣ m-r :=
    Nat.modEq_zero_iff_dvd.mp (by simpa using Nat.ModEq.sub_right hrm (le_refl r) hm)
  have hga (n : ℕ) : g (a n) = n := by simp [g,a,ht]
  have hag (m : ℕ) (hrm : r ≤ m) (hm : m ≡ r [MOD t]) : a (g m) = m := by
    simp only [a,g, Nat.mul_div_cancel' (hdiv m hrm hm)]; omega
  apply sum_nbij' g a
  · intro m hm
    obtain ⟨hI,hr⟩ := mem_filter.mp hm
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hI
    have e := hag m (by omega) hr
    change r+t*g m=m at e
    exact mem_Ioc.mpr ⟨Nat.lt_of_mul_lt_mul_left (by omega : t*l < t*g m),
      Nat.le_of_mul_le_mul_left (by omega : t*g m ≤ t*(l+h)) ht⟩
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have he : a n ≡ r [MOD t] := by simp [a,Nat.ModEq]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hl ht) r,
      Nat.add_le_add_left (Nat.mul_le_mul_left t hu) r⟩,he⟩
  · intro m hm; exact hag m (by have := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega) (mem_filter.mp hm).2
  · exact fun n _ => hga n
  · intro m hm; exact congrArg f (hag m (by have := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega) (mem_filter.mp hm).2).symm

theorem twisted_affine_truncation {z t r : ℕ} (hz : 1 ≤ z) (ht : 0 < t) (hr : r.Coprime t)
    (l h k : ℕ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    let b := fun n => (primesDividing (activePrimes z t) (r+t*n)).card
    ‖∑ n ∈ Ioc l (l+h), g n * ((weight z (r+t*n) - normalizer z * Bonferroni.partialSum (b n) k : ℝ) : ℂ)‖ ≤
      normalizer z * ((h:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k*Real.exp 3) := by
  intro b
  have e := twisted_sieve_truncation hz ht hr (r+t*l) (t*h) k (fun m => g ((m-r)/t)) (fun m => hg _)
  rw [show r+t*l+t*h=r+t*(l+h) by ring] at e
  dsimp only at e
  rw [affine_reindex r t l h ht] at e
  have hn (n : ℕ) : (r+t*n-r)/t = n := by simp [ht]
  simpa only [hn, Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast ht.ne' : (t:ℝ) ≠ 0)] using e

end PrimeHalfGap.Wheel.Rough
end
