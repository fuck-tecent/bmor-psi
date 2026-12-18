import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Fourier
import Conjectures.Goldbach.TgfqtLong.Frobenius
import Mathlib.Algebra.MvPolynomial.CommRing
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Models
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Wedge
import Conjectures.Goldbach.TgfqtLong.ChainMaps

namespace FullMoment
open Finset Polynomial
open scoped Classical
noncomputable section
variable {ι F K : Type} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 3) F] [Field K] [CharZero K]

omit [Field F] [DecidableEq F] [Algebra (ZMod 3) F] [CharZero K] in
lemma sum_fin_six (f : (Fin 6 → F) → K) :
    (∑ u, f u) = ∑ t, ∑ x, ∑ y, ∑ z, ∑ w, ∑ v, f ![t,x,y,z,w,v] := by
  have hs (n : ℕ) (g : (Fin (n+1) → F) → K) :
      (∑ u, g u) = ∑ a : F, ∑ b : Fin n → F, g (Fin.cons a b) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => F)), Fintype.sum_prod_type]
    rfl
  rw [hs 5]
  simp_rw [hs 4, hs 3, hs 2, hs 1, hs 0, Fintype.sum_unique]
  rfl

omit [Algebra (ZMod 3) F] [CharZero K] in
lemma phase_cut (ψ : AddChar F K) (hψ : ψ ≠ 1) (D A : F) :
    (∑ w : F, ∑ v : F, ψ (A + v * (w * D - 1))) =
      if D = 0 then 0 else (Fintype.card F : K) * ψ A := by
  simp_rw [ψ.map_add_eq_mul, ← mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
  by_cases h : D = 0
  · simp [h]
  have he (w : F) : w * D - 1 = 0 ↔ w = D⁻¹ := by
    rw [sub_eq_zero, ← one_div, eq_div_iff h]
  simp_rw [he]
  simp [h, mul_comm]

def phaseSix (b : ι → Poly) (Δ : Poly) (u : Fin 6 → F) : F :=
  u 2 * (∏ i, (u 1 + aeval (u 0) (b i))) - u 3 +
    u 5 * (u 4 * aeval (u 0) Δ - 1)

def surfaceInt (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 3) F]
    (b : ι → Poly) (Δ : Poly) : ℤ :=
  ∑ t : F with aeval t Δ ≠ 0, ∑ x : F, quadraticChar F (∏ i, (x + aeval t (b i)))

theorem phaseSix_sum (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (b : ι → Poly) (Δ : Poly) :
    (∑ u : Fin 6 → F, (quadraticChar F (u 2) : K) * (quadraticChar F (u 3) : K) *
      ψ (phaseSix b Δ u)) = (Fintype.card F : K)^2 * (surfaceInt F b Δ : K) := by
  rw [sum_fin_six, surfaceInt, Int.cast_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hD : aeval t Δ = 0
  · rw [ite_eq_right (not_not.mpr hD), mul_zero]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    change (∑ w : F, ∑ v : F, (quadraticChar F y : K) * (quadraticChar F z : K) *
      ψ (y * (∏ i, (x + aeval t (b i))) - z + v * (w * aeval t Δ - 1))) = 0
    simp_rw [← mul_sum, phase_cut ψ hψ, ite_eq_left hD, mul_zero]
  rw [ite_eq_left hD, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  let G := ∏ i, (x + aeval t (b i))
  change (∑ y, ∑ z, ∑ w : F, ∑ v : F, (quadraticChar F y : K) * (quadraticChar F z : K) *
    ψ (y * G - z + v * (w * aeval t Δ - 1))) =
      (Fintype.card F : K)^2 * (quadraticChar F G : K)
  simp_rw [← mul_sum, phase_cut ψ hψ, ite_eq_right hD]
  have hg := quadGauss_pair hc ψ hψ G 1
  rw [mul_one] at hg
  rw [sq, mul_assoc, ← hg, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [one_mul, mul_comm G y]
  ring

lemma surfaceInt_eq_surface (b : ι → Poly) (Δ : Poly) {j : ℕ} (hj : 1 ≤ j)
    (hF : Fintype.card F = 3^j) : (surfaceInt F b Δ : ℂ) = surface b Δ j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  have hcard : Fintype.card F = Fintype.card (GaloisField 3 j) := by
    rw [hF, ← Nat.card_eq_fintype_card, GaloisField.card 3 j (by omega)]
  let e := FiniteField.algEquivOfCardEq 3 hcard
  rw [surfaceInt, Int.cast_sum, surface, sum_filter, sum_filter,
    ← Equiv.sum_comp e.toEquiv]
  refine sum_congr rfl fun t _ => ?_
  change (if aeval t Δ ≠ 0 then _ else _) =
    if aeval (e t) Δ ≠ 0 then _ else _
  simp only [aeval_algHom_apply, ne_eq, map_eq_zero_iff e e.injective]
  split
  · rw [rootSum, Int.cast_sum, Complex.ofReal_sum, ← Equiv.sum_comp e.toEquiv]
    refine sum_congr rfl fun x _ => ?_
    change ((quadraticChar F (∏ i, (x + aeval t (b i)))) : ℂ) =
      (((quadraticChar (GaloisField 3 j) (∏ i, (e x + aeval (e t) (b i)))) : ℝ) : ℂ)
    rw [← char_alg_equiv e, map_prod]
    simp only [aeval_algHom_apply, map_add, Complex.ofReal_intCast]
  · rfl

open TgfqtLongProof TgfqtLongProof.EvalSum Dwork

def sixPoly (b : ι → Poly) (Δ : Poly) : MvPolynomial (Fin 6) (ZMod 3) :=
  let V := MvPolynomial.X (R := ZMod 3) (σ := Fin 6)
  V 2 * (∏ i, (V 1 + aeval (V 0) (b i))) - V 3 +
    V 5 * (V 4 * aeval (V 0) Δ - 1)

omit [Fintype F] [DecidableEq F] in
lemma sixPoly_eval (b : ι → Poly) (Δ : Poly) (u : Fin 6 → F) :
    MvPolynomial.aeval u (sixPoly b Δ) = phaseSix b Δ u := by
  simp only [sixPoly, phaseSix, map_add, map_sub, map_mul, map_prod, map_one,
    ← aeval_algHom_apply, MvPolynomial.aeval_X]

variable {d n : ℕ}

def phaseCoeffs {I : Type} (d : ℕ) (P : MvPolynomial I (ZMod 3))
    (i : ↥P.support) : FF 3 d 1 :=
  algebraMap (ZMod 3) (FF 3 d 1) (P.coeff i.val)

def phaseIndices {I : Type} (P : MvPolynomial I (ZMod 3)) (i : ↥P.support) : EvalSum.Index I :=
  i.val

lemma phasePoly_eval {I : Type} [Fintype I] (P : MvPolynomial I (ZMod 3)) (u : I → FF 3 d n) :
    EvalSum.poly (phaseCoeffs d P) (phaseIndices P) u = MvPolynomial.aeval u P := by
  have hinc (a : ZMod 3) :
      fqSubfieldIncl 3 d n (algebraMap (ZMod 3) (FF 3 d 1) a) =
      algebraMap (ZMod 3) (FF 3 d n) a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
  have hp : P = ∑ i : ↥P.support, MvPolynomial.monomial i.val (P.coeff i.val) := by
    rw [← Finset.attach_eq_univ, sum_attach (f := fun i => MvPolynomial.monomial i (P.coeff i))]
    exact P.as_sum
  conv_rhs => rw [hp, map_sum]
  unfold EvalSum.poly
  refine sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.aeval_monomial, phaseCoeffs, hinc, Finsupp.prod_fintype _ _ (by simp)]
  rfl

def sixMask : Finset (Fin 6) := {2,3}

lemma sixMask_sign (u : Fin 6 → FF 3 d n) :
    (∏ i : Fin 6, EvalSum.sign (p := 3) (i ∈ sixMask) (u i)) =
      (quadraticChar (FF 3 d n) (u 2) : ℂ_[3]) *
      (quadraticChar (FF 3 d n) (u 3) : ℂ_[3]) := by
  rw [← Finset.prod_subset (subset_univ sixMask)
    (fun i _ hi => show EvalSum.sign (p := 3) (i ∈ sixMask) (u i) = 1 by
      simp [EvalSum.sign, hi])]
  rw [sixMask, prod_insert (show (2 : Fin 6) ∉ ({3} : Finset _) by decide), prod_singleton]
  simp [EvalSum.sign]

def sixTwisted (d n : ℕ) (b : ι → Poly) (Δ : Poly) : ℂ_[3] :=
  EvalSum.twisted (phaseCoeffs d (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) sixMask n

theorem sixTwisted_eq (hd : 1 ≤ d) (hn : 1 ≤ n) (b : ι → Poly) (Δ : Poly) :
    sixTwisted d n b Δ =
    ((3 : ℂ_[3])^(d*n))^2 * (surfaceInt (FF 3 d n) b Δ : ℂ_[3]) := by
  have hψ : EvalSum.add 3 d n ≠ 1 :=
    canonicalAddChar_ne_one 3 d n dworkTheta_one_pow_p dworkTheta_one_ne_one
  have hc : ringChar (FF 3 d n) ≠ 2 := by
    rw [ringChar.eq (FF 3 d n) 3]
    decide
  have hh := phaseSix_sum hc _ hψ b Δ
  rw [show Fintype.card (FF 3 d n) = 3^(d*n) from card_fqSubfield 3 d n hd hn,
    Nat.cast_pow, Nat.cast_ofNat] at hh
  rw [← hh, sixTwisted, EvalSum.twisted]
  refine sum_congr (by ext; simp) fun u _ => ?_
  rw [phasePoly_eval, sixPoly_eval]
  apply congrArg (fun a => a * EvalSum.add 3 d n (phaseSix b Δ u))
  refine Eq.trans ?_ (sixMask_sign u)
  refine prod_congr rfl fun i _ => ?_
  unfold EvalSum.sign
  split_ifs <;> rfl

theorem sixTwisted_surface (hd : 1 ≤ d) (hn : 1 ≤ n) (b : ι → Poly) (Δ : Poly) :
    Crystalline.emb 3 (sixTwisted d n b Δ) =
      ((3 : ℂ)^(d*n))^2 * surface b Δ (d*n) := by
  rw [sixTwisted_eq hd hn, map_mul, map_pow, map_pow, map_ofNat, map_intCast]
  rw [surfaceInt_eq_surface b Δ (Nat.mul_pos hd hn) (card_fqSubfield 3 d n hd hn)]

end
end FullMoment

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

section Wedges
variable {X : Finset I → Type} [∀ t, DecidableEq (X t)] {w : ∀ t, X t → PosReal}

omit [∀ t, DecidableEq (X t)] in
theorem trace_parity (U : FredFamily w) (n : ℕ) :
    fdTrace (evenFamily U) n - fdTrace (oddFamily U) n =
      ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n) := by
  symm
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset I))
    (fun s => Even s.card), sub_eq_add_neg, fdTrace, fdTrace, ← sum_neg_distrib]
  congr 1
  · refine Eq.trans ?_ (sum_subtype (p := fun s : Finset I => Even s.card)
      (univ.filter fun s : Finset I => Even s.card) (by intro s; simp)
      (fun s => nuclearTrace ((U s)^n)))
    exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2.neg_one_pow, one_mul]
  · refine Eq.trans ?_ (sum_subtype (p := fun s : Finset I => Odd s.card)
      (univ.filter fun s : Finset I => ¬ Even s.card) (by intro s; simp [Nat.not_even_iff_odd])
      (fun s => -nuclearTrace ((U s)^n)))
    exact sum_congr rfl fun s hs => by
      rw [(Nat.not_even_iff_odd.mp (mem_filter.mp hs).2).neg_one_pow, neg_one_mul]

def wedgeModel (U : FredFamily w) (hU : ∀ t, IsNuclear (U t))
    (s : ℕ → ℤ) (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ n : ℕ, 0 < n →
      ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n) = (s n : K)) : Model s :=
  Model.fromOperators s (oddFamily U) (evenFamily U)
    (fun t => hU t.val) (fun t => hU t.val) hs hb (fun n hn => (trace_parity U n).trans (ht n hn))

def negWedgeModel (U : FredFamily w) (hU : ∀ t, IsNuclear (U t))
    (s : ℕ → ℤ) (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ n : ℕ, 0 < n →
      -(∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n)) = (s n : K)) : Model s :=
  Model.fromOperators s (evenFamily U) (oddFamily U)
    (fun t => hU t.val) (fun t => hU t.val) hs hb (fun n hn => by
      rw [← ht n hn, ← trace_parity, neg_sub])

end Wedges

open Action Filter Topology

lemma radius_good (W : J → Index I) :
    ∃ r : Radius, ∀ j, good 3 r (total (W j)) := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (3 * total (W j)) < maxDist 3 := by
    refine eventually_all.mpr fun j => ?_
    have h : Continuous fun t : ℝ => t ^ (3 * total (W j)) := by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high 3))
  obtain ⟨x,hx,hr⟩ := (hh.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin)).exists
  exact ⟨⟨x,hr⟩,hx⟩

abbrev wedgeOp (I : Type) [Fintype I] (r : Radius) :=
  FredFamily (I := fun _ : Finset I => Index I) (fun _ => rad 3 r)

structure Realization (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I) (r : Radius) where
  e : Expansion 3 I r
  goodDeg : ∀ j, good 3 r (total (W j))
  realizes : e.realizes d (fun j => lift 3 d 1 (a j)) W
  comm : ∀ (T : Finset I) (c : Finset I → I → K) (U S : Finset I),
      arrow 3 (fun j => lift 3 d 1 (a j)) W r T c U S * Reduction.L hd T e S =
        Reduction.L hd T e U * arrow 3 (fun j => lift 3 d 1 (a j)) W r T c U S

lemma realization_exists (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I) :
    ∃ r, Nonempty (Realization hd a W r) := by
  obtain ⟨r,hr⟩ := radius_good W
  obtain ⟨e,he,hc⟩ := all_comm (by decide : Odd 3) hd a hr
  exact ⟨r,⟨e,hr,he,hc⟩⟩

namespace Realization
variable {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I} {r : Radius}
    (R : Realization hd a W r) (T : Finset I)

def op : wedgeOp I r := Reduction.L hd T R.e

theorem nuclear (S : Finset I) : IsNuclear (R.op T S) :=
  (R.e.act_nuc _ _ R.realizes.1).smul _

theorem trace_eq (n : ℕ) (hn : 0 < n) :
    ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((R.op T S)^n) = twisted a W T n := by
  rw [trace_formula a W T (by decide : Odd 3) hd R.realizes hn, Reduction.frob_sum]
  rfl

end Realization
end
end FullMoment.Germ

namespace FullMoment
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section

variable {r : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly)

def sixSeq (n : ℕ) : ℤ :=
  if n = 0 then 0 else 9^n * surfaceInt (FF 3 1 n) b Δ

theorem sixSeq_zero : sixSeq b Δ 0 = 0 := ite_eq_left rfl

theorem sixSeq_padic {n : ℕ} (hn : 0 < n) : (sixSeq b Δ n : K) = sixTwisted 1 n b Δ := by
  rw [sixSeq, ite_eq_right hn.ne', Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    sixTwisted_eq le_rfl hn, one_mul, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

theorem sixSeq_complex {n : ℕ} (hn : 0 < n) :
    (sixSeq b Δ n : ℂ) = (9:ℂ)^n * surface b Δ n := by
  rw [← map_intCast (Crystalline.emb 3), sixSeq_padic b Δ hn, sixTwisted_surface le_rfl hn,
    one_mul, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

theorem sixSeq_growth : ∃ B : ℝ, 1 ≤ B ∧ ∀ n, |(sixSeq b Δ n : ℝ)| ≤ B^n := by
  refine ⟨81,by norm_num,fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h,sixSeq_zero]
  change ‖(sixSeq b Δ n : ℝ)‖ ≤ _
  rw [← Complex.norm_real, Complex.ofReal_intCast, sixSeq_complex b Δ h, norm_mul, norm_pow,
    Complex.norm_ofNat, show (81:ℝ) = 9*9 by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_left (surface_rough h b Δ) (by positivity)

abbrev SixReal (ρ : Radius) :=
  Realization (by decide : 0 < 1) (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) ρ

theorem sixReal_exists : ∃ ρ, Nonempty (SixReal b Δ ρ) :=
  realization_exists _ _ _

variable {b Δ} {ρ : Radius}

def sixModel (R : SixReal b Δ ρ) : Model (sixSeq b Δ) :=
  wedgeModel (R.op sixMask) (R.nuclear sixMask) _ (sixSeq_zero b Δ)
    (sixSeq_growth b Δ) (fun n hn => (R.trace_eq sixMask n hn).trans (sixSeq_padic b Δ hn).symm)

theorem sixModel_mult (R : SixReal b Δ ρ) :
    (sixModel R).mult = wedgeWeight (R.op sixMask) := rfl

end
end FullMoment
