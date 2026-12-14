import Mathlib
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

namespace Conjectures.Goldbach.Greaves1982WeightedSieveRoughP2GoldbachAux

open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. Pointwise Rough-P2 Switching Decomposition -/

private lemma chen_cases (m z y : ℕ) (hm : 0 < m) (hy : m < y ^ 3)
    (hrough : ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ m) (hlen : 2 < m.primeFactorsList.length) :
    (∃ a, a.Prime ∧ z ≤ a ∧ a < y ∧ a ^ 2 ∣ m) ∨
    (∃ a b, a.Prime ∧ b.Prime ∧ z ≤ a ∧ z ≤ b ∧ a < y ∧ b < y ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m) ∨
    (∃ a b c, a.Prime ∧ b.Prime ∧ c.Prime ∧ z ≤ a ∧ a < y ∧ y ≤ b ∧ b ≤ c ∧ a * b * c = m) := by
  have hp := Nat.prod_primeFactorsList hm.ne'
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  have hall : ∀ q ∈ m.primeFactorsList, q.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  obtain ⟨a, b, c, l, he⟩ : ∃ a b c l, m.primeFactorsList = a :: b :: c :: l := by
    cases h : m.primeFactorsList with
    | nil => simp [h] at hlen
    | cons a l =>
      cases l with
      | nil => simp [h] at hlen
      | cons b l =>
        cases l with
        | nil => simp [h] at hlen
        | cons c l => exact ⟨_, _, _, _, rfl⟩
  rw [he] at hp hs hall
  simp only [List.prod_cons] at hp
  have ap := hall a (by simp)
  have bp := hall b (by simp)
  have cp := hall c (by simp)
  have ab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
  have hs' := (List.pairwise_cons.mp hs).2
  have bc : b ≤ c := (List.pairwise_cons.mp hs').1 c (by simp)
  have hd (q : ℕ) (hq : q ∈ a :: b :: c :: l) : q ∣ m := by
    rw [← Nat.prod_primeFactorsList hm.ne', he]
    exact List.dvd_prod hq
  have ad := hd a (by simp)
  have bd := hd b (by simp)
  have az : z ≤ a := by by_contra! h; exact hrough a ap h ad
  have posprod (t : List ℕ) (ht : ∀ d ∈ t, d.Prime) : 1 ≤ t.prod := by
    induction t with
    | nil => simp
    | cons d t ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (ht d (by simp)).pos (ih (fun e he => ht e (by simp [he])))
  have hl := posprod l (fun e he => hall e (by simp [he]))
  have ay : a < y := by
    by_contra! hh
    have hbound : y * y * (y * 1) ≤ a * b * (c * l.prod) := by gcongr <;> omega
    nlinarith only [hbound, hp, hy]
  by_cases by' : b < y
  · by_cases eq : a = b
    · left
      refine ⟨a, ap, az, ay, c * l.prod, ?_⟩
      rw [← hp, ← eq]; ring
    · exact Or.inr (Or.inl ⟨a, b, ap, bp, az, az.trans ab, ay, by', eq, ad, bd⟩)
  · right; right
    refine ⟨a, b, c, ap, bp, cp, az, ay, by omega, bc, ?_⟩
    cases l with
    | nil => simpa [mul_assoc] using hp
    | cons d t =>
      have cd : c ≤ d := (List.pairwise_cons.mp (List.pairwise_cons.mp hs').2).1 d (by simp)
      have ht := posprod t (fun e he => hall e (by simp [he]))
      simp only [List.prod_cons] at hp
      have hbound : 1 * (y * (y * (y * 1))) ≤ a * (b * (c * (d * t.prod))) := by
        gcongr <;> first | exact ap.pos | omega
      nlinarith only [hbound, hp, hy]

private lemma chen_swap (P Q : Finset ℕ) (h : ℕ → ℕ → Prop) [DecidableRel h] :
    (∑ q ∈ Q, ((P.filter (h q)).card : ℝ)) =
    ∑ p ∈ P, ((Q.filter (fun q => h q p)).card : ℝ) := by
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm]

private lemma rough_p2_switching (M z y : ℕ) (hM : 2 ≤ M) (hMy : 2 * M ≤ y ^ 3) :
    let P := (Finset.Icc 2 (2 * M - 1)).filter Nat.Prime
    let rough := fun p : ℕ => ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (2 * M - p)
    let S_good := ((P.filter (fun p : ℕ => (2 * M - p).primeFactorsList.length ≤ 2 ∧ rough p)).card : ℝ)
    let S₁ := ((P.filter rough).card : ℝ)
    let S₂ := ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((P.filter (fun p : ℕ => q ∣ (2 * M - p) ∧ rough p)).card : ℝ)
    let S₃ := ((((Finset.Ico z y).filter Nat.Prime) ×ˢ
      (((Finset.Icc y (2 * M)).filter Nat.Prime) ×ˢ
       ((Finset.Icc y (2 * M)).filter Nat.Prime))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        let q₁ := t.1; let q₂ := t.2.1; let q₃ := t.2.2
        q₂ ≤ q₃ ∧ q₁ * q₂ * q₃ + 2 ≤ 2 * M ∧
        Nat.Prime (2 * M - q₁ * q₂ * q₃))).card
    let S_sq := ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((P.filter (fun p : ℕ => q ^ 2 ∣ (2 * M - p))).card : ℝ)
    S₁ - (1 / 2 : ℝ) * S₂ - (1 / 2 : ℝ) * (S₃ : ℝ) - S_sq ≤ S_good := by
  intro P rough S_good S₁ S₂ S₃ S_sq
  let Q := (Finset.Ico z y).filter Nat.Prime
  let R := (Finset.Icc y (2 * M)).filter Nat.Prime
  let good := fun p : ℕ => (2 * M - p).primeFactorsList.length ≤ 2 ∧ rough p
  let small := fun q p : ℕ => q ∣ (2 * M - p) ∧ rough p
  let square := fun q p : ℕ => q ^ 2 ∣ (2 * M - p)
  let val := fun t : ℕ × (ℕ × ℕ) => t.1 * t.2.1 * t.2.2
  let T := (Q ×ˢ (R ×ˢ R)).filter (fun t => t.2.1 ≤ t.2.2 ∧ val t + 2 ≤ 2 * M ∧ (2 * M - val t).Prime)
  let fiber := fun p => T.filter (fun t => 2 * M - val t = p)
  change ((P.filter rough).card : ℝ) - (1 / 2 : ℝ) * (∑ q ∈ Q, ((P.filter (small q)).card : ℝ)) -
    (1 / 2 : ℝ) * (T.card : ℝ) - (∑ q ∈ Q, ((P.filter (square q)).card : ℝ)) ≤ (P.filter good).card
  have hT : (T.card : ℝ) = ∑ p ∈ P, ((fiber p).card : ℝ) := by
    norm_cast
    apply Finset.card_eq_sum_card_fiberwise (f := fun t => 2 * M - val t)
    intro t ht
    obtain ⟨ht0, _, hp, hpr⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha, hbc⟩ := Finset.mem_product.mp ht0
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    have hv : 0 < val t :=
      Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp ha).2.pos (Finset.mem_filter.mp hb).2.pos)
        (Finset.mem_filter.mp hc).2.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [val] at hv hp ⊢; omega,
      by dsimp only [val] at hv hp ⊢; omega⟩, hpr⟩
  rw [hT, chen_swap P Q small, chen_swap P Q square, Finset.natCast_card_filter,
    Finset.natCast_card_filter]
  have hpt (p : ℕ) (hp : p ∈ P) :
      (if rough p then (1 : ℝ) else 0) - (1 / 2 : ℝ) * (Q.filter (fun q => small q p)).card -
      (1 / 2 : ℝ) * (fiber p).card - (Q.filter (fun q => square q p)).card ≤
      (if good p then (1 : ℝ) else 0) := by
    obtain ⟨hp', pp⟩ := Finset.mem_filter.mp hp
    have hpm := Finset.mem_Icc.mp hp'
    have mpos : 0 < 2 * M - p := by omega
    have mlt : 2 * M - p < y ^ 3 := by omega
    have mbound : (2 * M - p) + 2 ≤ 2 * M := by omega
    have msub : 2 * M - (2 * M - p) = p := by omega
    by_cases hg : good p
    · simp only [hg, ↓reduceIte]
      split_ifs <;> linarith [
        Nat.cast_nonneg ((Q.filter (fun q => small q p)).card : ℕ) (α := ℝ),
        Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ),
        Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
    simp only [hg, ↓reduceIte]
    by_cases hr : rough p
    · simp only [hr, ↓reduceIte]
      have hnotlen : ¬ ((2 * M - p).primeFactorsList.length ≤ 2) := fun h => hg ⟨h, hr⟩
      have len : 2 < (2 * M - p).primeFactorsList.length := Nat.lt_of_not_ge hnotlen
      have cases' := chen_cases (2 * M - p) z y mpos mlt hr len
      have memQ (a : ℕ) (pa : a.Prime) (za : z ≤ a) (ay : a < y) : a ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨za, ay⟩, pa⟩
      rcases cases' with ⟨a, pa, za, ay, had⟩ |
          ⟨a, b, pa, pb, za, zb, ay, by', hab, ad, bd⟩ |
          ⟨a, b, c, pa, pb, pc, za, ay, yb, bc, he⟩
      · have hcard : 1 ≤ (Q.filter (fun q => square q p)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨memQ a pa za ay, had⟩⟩
        have hreal : (1 : ℝ) ≤ (Q.filter (fun q => square q p)).card := by exact_mod_cast hcard
        linarith [
          Nat.cast_nonneg ((Q.filter (fun q => small q p)).card : ℕ) (α := ℝ),
          Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ)]
      · have hcard : 2 ≤ (Q.filter (fun q => small q p)).card :=
          Finset.one_lt_card.mpr
            ⟨a, Finset.mem_filter.mpr ⟨memQ a pa za ay, ad, hr⟩,
             b, Finset.mem_filter.mpr ⟨memQ b pb zb by', bd, hr⟩, hab⟩
        have hreal : (2 : ℝ) ≤ (Q.filter (fun q => small q p)).card := by exact_mod_cast hcard
        linarith [
          Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ),
          Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
      · have ad : a ∣ 2 * M - p := ⟨b * c, by rw [← he, Nat.mul_assoc]⟩
        have hc : c ≤ 2 * M := by
          have hh := Nat.le_of_dvd mpos (show c ∣ 2 * M - p from ⟨a * b, by rw [← he, Nat.mul_comm c]⟩)
          exact hh.trans (Nat.sub_le _ _)
        have habc : (a, b, c) ∈ fiber p := by
          have ht : val (a, b, c) = 2 * M - p := he
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨memQ a pa za ay,
            Finset.mem_product.mpr ⟨?_, ?_⟩⟩, bc, ?_, ?_⟩, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨yb, bc.trans hc⟩, pb⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨yb.trans bc, hc⟩, pc⟩
          · simpa only [ht] using mbound
          · simpa only [ht, msub] using pp
          · simpa only [ht] using msub
        have ha : 0 < (Q.filter (fun q => small q p)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨memQ a pa za ay, ad, hr⟩⟩
        have ht : 0 < (fiber p).card := Finset.card_pos.mpr ⟨_, habc⟩
        have ha' : (1 : ℝ) ≤ (Q.filter (fun q => small q p)).card := by exact_mod_cast ha
        have ht' : (1 : ℝ) ≤ (fiber p).card := by exact_mod_cast ht
        linarith [Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
    · simp only [hr, ↓reduceIte]
      linarith [
        Nat.cast_nonneg ((Q.filter (fun q => small q p)).card : ℕ) (α := ℝ),
        Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ),
        Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum hpt

/-! ### 2. Analytic Bounds on `u_f`, `u_F`, and the `I₃` Integral -/

private def θg : ℝ := 495 / 1000
private def αg : ℝ := 1 / 10

private def gKernel (isLower : Bool) (r : ℝ) : ℝ :=
  4 * (if isLower then u_f (r / αg) else u_F (r / αg)) / r

private lemma log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 := by
  let f : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  have hf_cont : ContinuousOn f (Set.Ici 1) := by
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici 1) :=
      continuousOn_inv₀.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht))
    have hlog : ContinuousOn Real.log (Set.Ici 1) :=
      Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht))
    exact ((continuousOn_id.sub hinv).div_const 2).sub hlog
  have hderiv : ∀ t ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt f ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have h1 : HasDerivAt (fun s : ℝ => s - s⁻¹) (1 - -(t ^ 2)⁻¹) t :=
      (hasDerivAt_id t).sub (hasDerivAt_inv ht0.ne')
    have h2 : HasDerivAt f ((1 - -(t ^ 2)⁻¹) / 2 - t⁻¹) t :=
      (h1.div_const 2).sub (Real.hasDerivAt_log ht0.ne')
    convert h2 using 1
    field_simp [ht0.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hf_cont
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t ht).deriv]; positivity)
  have h0 : f 1 ≤ f x := hmono Set.self_mem_Ici hx hx
  dsimp [f] at h0
  simp only [inv_one, sub_self, zero_div, Real.log_one] at h0
  linarith

private def i3BoundNat : List ℕ :=
  [481, 437, 399, 366, 336, 310, 286, 264, 244, 226,
   209, 194, 179, 165, 152, 140, 128, 117, 107, 97,
   87, 77, 68, 59, 50, 42, 33, 25, 17, 9]

private lemma i3BoundNat_check :
    ∀ j ∈ Finset.range 30,
      210000 * ((510 - 7 * j) ^ 2 - 90000) ≤
        (i3BoundNat.getD j 0) * (2 * (510 - 7 * j) * (90 + 7 * j) * (810 - 7 * j)) := by
  decide

private lemma i3BoundNat_sum_le :
    (∑ j ∈ Finset.range 30, i3BoundNat.getD j 0) ≤ 5310 := by
  decide

private lemma i3_upper_from_riemann {I₃ : ℝ}
    (hriem : let h : ℝ := ((1 : ℝ) / 3 - (1 : ℝ) / 10) / ((30 : ℕ) : ℝ)
      let g : ℝ → ℝ := fun u => Real.log (2 - 3 * u) / (u * (1 - u))
      I₃ ≤ h * ∑ j ∈ Finset.range 30, g ((1 : ℝ) / 10 + (j : ℝ) * h)) :
    4 * I₃ ≤ 2124 / 1000 := by
  dsimp only at hriem
  set h : ℝ := ((1 : ℝ) / 3 - (1 : ℝ) / 10) / ((30 : ℕ) : ℝ)
  have hh_eq : h = 7 / 900 := by dsimp [h]; norm_num
  have hterm : ∀ j ∈ Finset.range 30,
      h * (Real.log (2 - 3 * ((1 : ℝ) / 10 + (j : ℝ) * h)) /
        (((1 : ℝ) / 10 + (j : ℝ) * h) * (1 - ((1 : ℝ) / 10 + (j : ℝ) * h)))) ≤
      ((i3BoundNat.getD j 0 : ℕ) : ℝ) / 10000 := by
    intro j hj
    have hj30 : j < 30 := Finset.mem_range.mp hj
    have hjR : (j : ℝ) ≤ 29 := by exact_mod_cast (show j ≤ 29 by omega)
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    set u : ℝ := (1 : ℝ) / 10 + (j : ℝ) * h
    have hu_eq : u = (90 + 7 * (j : ℝ)) / 900 := by dsimp [u]; rw [hh_eq]; ring
    have h1u_eq : 1 - u = (810 - 7 * (j : ℝ)) / 900 := by rw [hu_eq]; ring
    have hx_eq : 2 - 3 * u = (510 - 7 * (j : ℝ)) / 300 := by rw [hu_eq]; ring
    have hx_ge1 : 1 ≤ 2 - 3 * u := by rw [hx_eq]; linarith
    have hu_pos : 0 < u := by rw [hu_eq]; linarith
    have h1u_pos : 0 < 1 - u := by rw [h1u_eq]; linarith
    have hlog := log_le_half_sub_inv hx_ge1
    have hstep1 : h * (Real.log (2 - 3 * u) / (u * (1 - u))) ≤
        h * (((2 - 3 * u) - (2 - 3 * u)⁻¹) / 2 / (u * (1 - u))) := by
      have hh0 : 0 ≤ h := by rw [hh_eq]; norm_num
      have hden0 : 0 ≤ u * (1 - u) := mul_nonneg hu_pos.le h1u_pos.le
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hden0) hh0
    have hnum_pos : (0 : ℝ) < 510 - 7 * (j : ℝ) := by linarith
    have hdenA_pos : (0 : ℝ) < 90 + 7 * (j : ℝ) := by linarith
    have hdenB_pos : (0 : ℝ) < 810 - 7 * (j : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < 2 * (510 - 7 * (j : ℝ)) * (90 + 7 * (j : ℝ)) * (810 - 7 * (j : ℝ)) := by
      positivity
    have halg : h * (((2 - 3 * u) - (2 - 3 * u)⁻¹) / 2 / (u * (1 - u))) =
        21 * ((510 - 7 * (j : ℝ)) ^ 2 - 90000) /
          (2 * (510 - 7 * (j : ℝ)) * (90 + 7 * (j : ℝ)) * (810 - 7 * (j : ℝ))) := by
      rw [h1u_eq, hx_eq, hu_eq, hh_eq]
      field_simp [hnum_pos.ne', hdenA_pos.ne', hdenB_pos.ne']
      ring
    have hnat := i3BoundNat_check j hj
    have hsub1 : 7 * j ≤ 510 := by omega
    have hsub2 : 7 * j ≤ 810 := by omega
    have hsub3 : 90000 ≤ (510 - 7 * j) ^ 2 := by
      calc 90000 = 300 ^ 2 := by norm_num
        _ ≤ (510 - 7 * j) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hcast : (210000 : ℝ) * ((510 - 7 * (j : ℝ)) ^ 2 - 90000) ≤
        ((i3BoundNat.getD j 0 : ℕ) : ℝ) *
          (2 * (510 - 7 * (j : ℝ)) * (90 + 7 * (j : ℝ)) * (810 - 7 * (j : ℝ))) := by
      have hR : ((210000 * ((510 - 7 * j) ^ 2 - 90000) : ℕ) : ℝ) ≤
          (((i3BoundNat.getD j 0) * (2 * (510 - 7 * j) * (90 + 7 * j) * (810 - 7 * j)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_sub hsub1, Nat.cast_sub hsub2, Nat.cast_sub hsub3, Nat.cast_ofNat] at hR
      linarith
    have hstep2 : 21 * ((510 - 7 * (j : ℝ)) ^ 2 - 90000) /
          (2 * (510 - 7 * (j : ℝ)) * (90 + 7 * (j : ℝ)) * (810 - 7 * (j : ℝ))) ≤
        ((i3BoundNat.getD j 0 : ℕ) : ℝ) / 10000 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    exact hstep1.trans (by rw [halg]; exact hstep2)
  have hsum : I₃ ≤ (5310 : ℝ) / 10000 := by
    calc I₃ ≤ ∑ j ∈ Finset.range 30,
            h * (Real.log (2 - 3 * ((1 : ℝ) / 10 + (j : ℝ) * h)) /
              (((1 : ℝ) / 10 + (j : ℝ) * h) * (1 - ((1 : ℝ) / 10 + (j : ℝ) * h)))) := by
            rw [← Finset.mul_sum]; exact hriem
      _ ≤ ∑ j ∈ Finset.range 30, ((i3BoundNat.getD j 0 : ℕ) : ℝ) / 10000 :=
            Finset.sum_le_sum hterm
      _ = ((∑ j ∈ Finset.range 30, i3BoundNat.getD j 0 : ℕ) : ℝ) / 10000 := by
            rw [← Finset.sum_div, Nat.cast_sum]
      _ ≤ (5310 : ℝ) / 10000 := by
            gcongr
            exact_mod_cast i3BoundNat_sum_le
  linarith

private lemma integral_inv_sub_one {s : ℝ} (hs : 2 ≤ s) :
    ∫ t in (2 : ℝ)..s, 1 / (t - 1) = Real.log (s - 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) s,
      HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (t - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hne : t - 1 ≠ 0 := by linarith [ht.1]
    have h1 := ((hasDerivAt_id t).sub_const 1).log hne
    simpa [one_div] using h1
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    have hsub : ContinuousOn (fun t : ℝ => t - 1) (Set.Icc 2 s) := continuousOn_id.sub continuousOn_const
    refine continuousOn_const.div hsub ?_
    intro t ht
    have hpos : (0 : ℝ) < t - 1 := by linarith [ht.1]
    exact hpos.ne'
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlog1 : Real.log ((2 : ℝ) - 1) = 0 := by norm_num
  rw [hval, hlog1, sub_zero]

private lemma u_f_ge_log_sub_one {s : ℝ} (hs : 2 ≤ s) :
    Real.log (s - 1) ≤ u_f s := by
  have hI := u_f_integral_eq (a := 2) le_rfl hs
  have hf2 : u_f 2 = 0 := u_f_le_two le_rfl
  have hsub : ContinuousOn (fun t : ℝ => t - 1) (Set.Icc 2 s) := continuousOn_id.sub continuousOn_const
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    refine continuousOn_const.div hsub ?_
    intro t ht
    have hpos : (0 : ℝ) < t - 1 := by linarith [ht.1]
    exact hpos.ne'
  have hint2 : IntervalIntegrable (fun t : ℝ => u_F (t - 1) / (t - 1)) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    refine (u_F_continuousOn.comp hsub fun t ht => by simp; linarith [ht.1]).div hsub ?_
    intro t ht
    have hpos : (0 : ℝ) < t - 1 := by linarith [ht.1]
    exact hpos.ne'
  have hle : ∫ t in (2 : ℝ)..s, 1 / (t - 1) ≤ ∫ t in (2 : ℝ)..s, u_F (t - 1) / (t - 1) := by
    refine intervalIntegral.integral_mono_on hs hint1 hint2 fun t ht => ?_
    exact div_le_div_of_nonneg_right (u_F_ge_one (by linarith [ht.1])) (by linarith [ht.1])
  rw [integral_inv_sub_one hs] at hle
  linarith

private lemma u_f_eq_log_on_two_four {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    u_f s = Real.log (s - 1) := by
  have hI := u_f_integral_eq (a := 2) le_rfl hs2
  have hf2 : u_f 2 = 0 := u_f_le_two le_rfl
  have hcongr : ∫ t in (2 : ℝ)..s, u_F (t - 1) / (t - 1) = ∫ t in (2 : ℝ)..s, 1 / (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hs2] at ht
    rw [u_F_on_zero_three (by linarith [ht.1]) (by linarith [ht.2])]
  rw [hcongr, integral_inv_sub_one hs2] at hI
  linarith

private lemma u_F_le_quad {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    u_F s ≤ 1 + (s - 3) ^ 2 / 4 := by
  have hI := u_F_integral_eq (a := 3) (by norm_num) hs3
  have hF3 : u_F 3 = 1 := u_F_on_zero_three (by norm_num) le_rfl
  have hint1 : IntervalIntegrable (fun t : ℝ => u_f (t - 1) / (t - 1)) volume 3 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs3]
    have hsub : ContinuousOn (fun t : ℝ => t - 1) (Set.Icc 3 s) := continuousOn_id.sub continuousOn_const
    refine (u_f_continuousOn.comp hsub fun t ht => by simp; linarith [ht.1]).div hsub
      fun t ht => ne_of_gt (by linarith [ht.1])
  have hint2 : IntervalIntegrable (fun t : ℝ => (t - 3) / 2) volume 3 s :=
    ((continuousOn_id.sub continuousOn_const).div_const 2).intervalIntegrable
  have hle : ∫ t in (3 : ℝ)..s, u_f (t - 1) / (t - 1) ≤ ∫ t in (3 : ℝ)..s, (t - 3) / 2 := by
    refine intervalIntegral.integral_mono_on hs3 hint1 hint2 fun t ht => ?_
    have ht1_2 : 2 ≤ t - 1 := by linarith [ht.1]
    have ht1_4 : t - 1 ≤ 4 := by linarith [ht.2]
    rw [u_f_eq_log_on_two_four ht1_2 ht1_4]
    have hlog : Real.log (t - 1 - 1) ≤ (t - 1 - 1) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [ht.1])
    have hlog_nn : 0 ≤ Real.log (t - 1 - 1) := Real.log_nonneg (by linarith [ht.1])
    have ht1_pos : (0 : ℝ) < t - 1 := by linarith [ht.1]
    calc Real.log (t - 1 - 1) / (t - 1)
        ≤ (t - 3) / (t - 1) := div_le_div_of_nonneg_right (by linarith) ht1_pos.le
      _ ≤ (t - 3) / 2 := div_le_div_of_nonneg_left (by linarith [ht.1]) (by norm_num) ht1_2
  have heval : ∫ t in (3 : ℝ)..s, (t - 3) / 2 = (s - 3) ^ 2 / 4 := by
    have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) s,
        HasDerivAt (fun x : ℝ => (x - 3) ^ 2 / 4) ((t - 3) / 2) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x - 3) ^ 2 / 4)
          ((((2 : ℕ) : ℝ) * (t - 3) ^ (2 - 1) * 1) / 4) t :=
        (((hasDerivAt_id t).sub_const 3).pow 2).div_const 4
      have heq : (((2 : ℕ) : ℝ) * (t - 3) ^ (2 - 1) * 1) / 4 = (t - 3) / 2 := by
        norm_num
        ring
      rwa [heq] at h1
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2
    have h0 : ((3 : ℝ) - 3) ^ 2 / 4 = 0 := by norm_num
    linarith
  linarith

private lemma gKernel_true_ge : (1110 / 100 : ℝ) ≤ gKernel true θg := by
  unfold gKernel θg αg
  simp only [↓reduceIte]
  have huf : Real.log (79 / 20 : ℝ) ≤ u_f ((495 / 1000 : ℝ) / (1 / 10)) := by
    have h := u_f_ge_log_sub_one (s := (495 / 1000 : ℝ) / (1 / 10)) (by norm_num)
    convert h using 2
    norm_num
  have hlog : (137363 / 100000 : ℝ) ≤ Real.log (79 / 20 : ℝ) := by
    have h1 : (79 / 20 : ℝ) = (2 : ℝ) * 2 * ((80 / 79 : ℝ)⁻¹) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_inv]
    have h2 : Real.log (80 / 79 : ℝ) ≤ 80 / 79 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith [Real.log_two_gt_d9]
  linarith

private lemma gKernel_continuousOn_Ioi (isLower : Bool) :
    ContinuousOn (gKernel isLower) (Set.Ioi 0) := by
  unfold gKernel
  have hdiv : ContinuousOn (fun r : ℝ => r / αg) (Set.Ioi 0) := continuousOn_id.div_const αg
  have hmaps : Set.MapsTo (fun r : ℝ => r / αg) (Set.Ioi 0) (Set.Ioi 0) :=
    fun r hr => div_pos hr (show 0 < αg by unfold αg; norm_num)
  have hnum : ContinuousOn (fun r : ℝ => 4 * (if isLower then u_f (r / αg) else u_F (r / αg)))
      (Set.Ioi 0) := by
    cases isLower
    · exact continuousOn_const.mul (u_F_continuousOn.comp hdiv hmaps)
    · exact continuousOn_const.mul (u_f_continuousOn.comp hdiv hmaps)
  exact hnum.div continuousOn_id fun r hr => ne_of_gt hr

private lemma gKernel_false_integral_le :
    ∫ u in (1 / 10 : ℝ)..(1 / 3 : ℝ), (1 / u) * (gKernel false (θg - u) / 2) ≤ 883 / 100 := by
  set c : ℝ := 39 / 200
  have hint_full : IntervalIntegrable
      (fun u : ℝ => (1 / u) * (gKernel false (θg - u) / 2)) volume (1 / 10) (1 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    have h1 : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc (1 / 10) (1 / 3)) :=
      continuousOn_const.div continuousOn_id fun u hu => ne_of_gt (by linarith [hu.1])
    have h2 : ContinuousOn (fun u : ℝ => gKernel false (θg - u) / 2) (Set.Icc (1 / 10) (1 / 3)) :=
      ((gKernel_continuousOn_Ioi false).comp (continuousOn_const.sub continuousOn_id)
        fun u hu => by unfold θg; simp; linarith [hu.2]).div_const 2
    exact h1.mul h2
  have hint_left : IntervalIntegrable
      (fun u : ℝ => (1 / u) * (gKernel false (θg - u) / 2)) volume (1 / 10) c :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)
      (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num [c]))
  have hint_right : IntervalIntegrable
      (fun u : ℝ => (1 / u) * (gKernel false (θg - u) / 2)) volume c (1 / 3) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num [c])
      (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num))
  have hmain_int : IntervalIntegrable (fun u : ℝ => 2 / (u * (θg - u))) volume (1 / 10) (1 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    have hden : ContinuousOn (fun u : ℝ => u * (θg - u)) (Set.Icc (1 / 10) (1 / 3)) :=
      continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    refine continuousOn_const.div hden ?_
    intro u hu
    have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
    have hθu_pos : (0 : ℝ) < θg - u := by unfold θg; linarith [hu.2]
    exact mul_ne_zero hu_pos.ne' hθu_pos.ne'
  have hmain_left : IntervalIntegrable (fun u : ℝ => 2 / (u * (θg - u))) volume (1 / 10) c :=
    hmain_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)
      (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num [c]))
  have hmain_right : IntervalIntegrable (fun u : ℝ => 2 / (u * (θg - u))) volume c (1 / 3) :=
    hmain_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num [c])
      (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num))
  have hcorr_int : IntervalIntegrable
      (fun u : ℝ => 50 * ((c - u) ^ 2 / (u * (θg - u)))) volume (1 / 10) c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num [c])]
    have hnum : ContinuousOn (fun u : ℝ => (c - u) ^ 2) (Set.Icc (1 / 10) c) :=
      (continuousOn_const.sub continuousOn_id).pow 2
    have hden : ContinuousOn (fun u : ℝ => u * (θg - u)) (Set.Icc (1 / 10) c) :=
      continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    refine continuousOn_const.mul (hnum.div hden ?_)
    intro u hu
    have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
    have hθu_pos : (0 : ℝ) < θg - u := by unfold θg; dsimp only [c] at hu; linarith [hu.2]
    exact mul_ne_zero hu_pos.ne' hθu_pos.ne'
  have hright_eq : ∫ u in c..(1 / 3 : ℝ), (1 / u) * (gKernel false (θg - u) / 2) =
      ∫ u in c..(1 / 3 : ℝ), 2 / (u * (θg - u)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num [c])] at hu
    unfold gKernel
    simp only [Bool.false_eq_true, ↓reduceIte]
    have huF : u_F ((θg - u) / αg) = 1 :=
      u_F_on_zero_three (by unfold θg αg; linarith [hu.2]) (by unfold θg αg; dsimp [c] at hu; linarith [hu.1])
    have hu0 : u ≠ 0 := ne_of_gt (by dsimp [c] at hu; linarith [hu.1])
    have hθu : θg - u ≠ 0 := ne_of_gt (by unfold θg; linarith [hu.2])
    rw [huF]
    field_simp [hu0, hθu]
    ring
  have hleft_le : ∫ u in (1 / 10 : ℝ)..c, (1 / u) * (gKernel false (θg - u) / 2) ≤
      (∫ u in (1 / 10 : ℝ)..c, 2 / (u * (θg - u))) +
      (∫ u in (1 / 10 : ℝ)..c, 50 * ((c - u) ^ 2 / (u * (θg - u)))) := by
    rw [← intervalIntegral.integral_add hmain_left hcorr_int]
    refine intervalIntegral.integral_mono_on (by norm_num [c]) hint_left (hmain_left.add hcorr_int) fun u hu => ?_
    unfold gKernel
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs3 : 3 ≤ (θg - u) / αg := by unfold θg αg; dsimp [c] at hu; linarith [hu.2]
    have hs4 : (θg - u) / αg ≤ 4 := by unfold θg αg; linarith [hu.1]
    have huF := u_F_le_quad hs3 hs4
    have hu0 : u ≠ 0 := ne_of_gt (by linarith [hu.1])
    have hθu : θg - u ≠ 0 := ne_of_gt (by unfold θg; dsimp [c] at hu; linarith [hu.2])
    have hden_pos : 0 < u * (θg - u) := mul_pos (by linarith [hu.1]) (by unfold θg; dsimp [c] at hu; linarith [hu.2])
    have heq1 : (1 / u) * (4 * u_F ((θg - u) / αg) / (θg - u) / 2) =
        2 * u_F ((θg - u) / αg) / (u * (θg - u)) := by field_simp [hu0, hθu]; ring
    have heq2 : 2 * (1 + ((θg - u) / αg - 3) ^ 2 / 4) / (u * (θg - u)) =
        2 / (u * (θg - u)) + 50 * ((c - u) ^ 2 / (u * (θg - u))) := by
      unfold θg αg; dsimp [c]; field_simp [hu0, hθu]; ring
    rw [heq1, ← heq2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huF (by norm_num)) hden_pos.le
  have hmain_eval : ∫ u in (1 / 10 : ℝ)..(1 / 3 : ℝ), 2 / (u * (θg - u)) =
      (2 / θg) * (Real.log ((1 / 3 : ℝ) / (θg - 1 / 3)) - Real.log ((1 / 10 : ℝ) / (θg - 1 / 10))) := by
    have hderiv : ∀ u ∈ Set.uIcc (1 / 10 : ℝ) (1 / 3),
        HasDerivAt (fun x : ℝ => (2 / θg) * (Real.log x - Real.log (θg - x))) (2 / (u * (θg - u))) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hθu : θg - u ≠ 0 := by unfold θg; linarith [hu.2]
      have hθ0 : θg ≠ 0 := by unfold θg; norm_num
      have hd1 : HasDerivAt (fun x : ℝ => Real.log x) u⁻¹ u := Real.hasDerivAt_log hu0
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (θg - x)) ((-1) / (θg - u)) u := by
        simpa using ((hasDerivAt_const u θg).sub (hasDerivAt_id u)).log hθu
      have hd := (hd1.sub hd2).const_mul (2 / θg)
      convert hd using 1
      field_simp [hu0, hθu, hθ0]
      ring
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmain_int
    rw [hval, ← mul_sub,
      ← Real.log_div (by norm_num) (by unfold θg; norm_num),
      ← Real.log_div (by norm_num) (by unfold θg; norm_num)]
  have hcorr_eval : ∫ u in (1 / 10 : ℝ)..c, 50 * ((c - u) ^ 2 / (u * (θg - u))) =
      50 * (-(c - 1 / 10) + (c ^ 2 / θg) * Real.log (c / (1 / 10)) +
        ((θg - c) ^ 2 / θg) * Real.log ((θg - 1 / 10) / (θg - c))) := by
    have hderiv : ∀ u ∈ Set.uIcc (1 / 10 : ℝ) c,
        HasDerivAt
          (fun x : ℝ => 50 * (-x + (c ^ 2 / θg) * Real.log x - ((θg - c) ^ 2 / θg) * Real.log (θg - x)))
          (50 * ((c - u) ^ 2 / (u * (θg - u)))) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num [c])] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hθu : θg - u ≠ 0 := by unfold θg; dsimp [c] at hu; linarith [hu.2]
      have hθ0 : θg ≠ 0 := by unfold θg; norm_num
      have hd1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
      have hd2 : HasDerivAt (fun x : ℝ => (c ^ 2 / θg) * Real.log x) ((c ^ 2 / θg) * u⁻¹) u :=
        (Real.hasDerivAt_log hu0).const_mul _
      have hd3 : HasDerivAt (fun x : ℝ => ((θg - c) ^ 2 / θg) * Real.log (θg - x))
          (((θg - c) ^ 2 / θg) * ((-1) / (θg - u))) u := by
        simpa using (((hasDerivAt_const u θg).sub (hasDerivAt_id u)).log hθu).const_mul _
      have hd := ((hd1.add hd2).sub hd3).const_mul 50
      convert hd using 1
      field_simp [hu0, hθu, hθ0]
      ring
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcorr_int
    rw [hval]
    have hl1 : Real.log c - Real.log (1 / 10 : ℝ) = Real.log (c / (1 / 10)) :=
      (Real.log_div (by norm_num [c]) (by norm_num)).symm
    have hl2 : Real.log (θg - 1 / 10) - Real.log (θg - c) = Real.log ((θg - 1 / 10) / (θg - c)) :=
      (Real.log_div (by unfold θg; norm_num) (by unfold θg; norm_num [c])).symm
    rw [← hl1, ← hl2]
    ring
  have hsplit : ∫ u in (1 / 10 : ℝ)..(1 / 3 : ℝ), (1 / u) * (gKernel false (θg - u) / 2) =
      (∫ u in (1 / 10 : ℝ)..c, (1 / u) * (gKernel false (θg - u) / 2)) +
      (∫ u in c..(1 / 3 : ℝ), (1 / u) * (gKernel false (θg - u) / 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  have hmain_split : ∫ u in (1 / 10 : ℝ)..(1 / 3 : ℝ), 2 / (u * (θg - u)) =
      (∫ u in (1 / 10 : ℝ)..c, 2 / (u * (θg - u))) +
      (∫ u in c..(1 / 3 : ℝ), 2 / (u * (θg - u))) :=
    (intervalIntegral.integral_add_adjacent_intervals hmain_left hmain_right).symm
  have hnum : (2 / θg) * (Real.log ((1 / 3 : ℝ) / (θg - 1 / 3)) - Real.log ((1 / 10 : ℝ) / (θg - 1 / 10))) +
      50 * (-(c - 1 / 10) + (c ^ 2 / θg) * Real.log (c / (1 / 10)) +
        ((θg - c) ^ 2 / θg) * Real.log ((θg - 1 / 10) / (θg - c))) ≤ 883 / 100 := by
    unfold θg; dsimp only [c]
    have hr1 : Real.log ((1 / 3 : ℝ) / (495 / 1000 - 1 / 3)) -
        Real.log ((1 / 10 : ℝ) / (495 / 1000 - 1 / 10)) =
        3 * Real.log 2 + Real.log (395 / 388 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have heq : ((1 / 3 : ℝ) / (495 / 1000 - 1 / 3)) / ((1 / 10 : ℝ) / (495 / 1000 - 1 / 10)) =
          (2 : ℝ) ^ (3 : ℕ) * (395 / 388 : ℝ) := by norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have hlog1 : Real.log (395 / 388 : ℝ) ≤ 395 / 388 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hr2 : Real.log ((39 / 200 : ℝ) / (1 / 10)) = Real.log 2 + Real.log (39 / 40 : ℝ) := by
      have heq : (39 / 200 : ℝ) / (1 / 10) = 2 * (39 / 40 : ℝ) := by norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num)]
    have hlog2 : Real.log (39 / 40 : ℝ) ≤ 39 / 40 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hr3 : (495 / 1000 - 1 / 10 : ℝ) / (495 / 1000 - 39 / 200) = 79 / 60 := by norm_num
    have hlog3 : Real.log (79 / 60 : ℝ) ≤ ((79 / 60 : ℝ) - (79 / 60 : ℝ)⁻¹) / 2 :=
      log_le_half_sub_inv (by norm_num)
    rw [hr1, hr2, hr3]
    linarith [Real.log_two_lt_d9]
  linarith

/-! ### 3. Linear Sieve Evaluation at `z = N^(1/10)` and `D = N^(495/1000)` -/

private def gRemSum (N e : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (⌊(N : ℝ) ^ θg⌋₊ / e),
    (maxPrimeAPError (N : ℝ) (e * k) + (2 + (Nat.log 2 N : ℝ)))

private lemma prod_totient_of_prime_finset {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset (fun p hp => (hR p hp).1), Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => by
    have hp2 := (hR p hp).2
    simp only [chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma sieveDivMass_sub_li2_le {N e : ℕ} {R : Finset ℕ}
    (hN : 4 ≤ N) (he1 : 1 ≤ e) (hNe : Nat.Coprime N e)
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N * 1 ∧ ¬ p ∣ e) :
    let m := ∏ p ∈ R, p
    |sieveDivMass ((shiftedCand N 1 0).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) m -
      gProd chenG m * (li2 (N : ℝ) / (e.totient : ℝ))| ≤
      maxPrimeAPError (N : ℝ) (e * m) + (2 + (Nat.log 2 N : ℝ)) := by
  intro m
  have hm_pos : 0 < m := prod_pos fun p hp => (hR p hp).1.pos
  have hcop_em : Nat.Coprime e m :=
    Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.2).symm
  have hcop_Nm : Nat.Coprime N m := Nat.Coprime.prod_right fun p hp =>
    ((hR p hp).1.coprime_iff_not_dvd.mpr fun h => (hR p hp).2.2.1 (by simpa using h)).symm
  have hmain_eq : gProd chenG m * (li2 (N : ℝ) / (e.totient : ℝ)) =
      li2 (N : ℝ) / ((e * m).totient : ℝ) := by
    rw [gProd_chenG_eq_inv_totient (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩),
      Nat.totient_mul hcop_em, Nat.cast_mul]
    ring
  rw [hmain_eq, sieveDivMass_const_one]
  set k := e * m
  have hfilt_em : ((shiftedCand N 1 0).filter (fun n => e ∣ n)).filter (fun n => m ∣ n) =
      (shiftedCand N 1 0).filter (fun n => k ∣ n) := by
    ext n; simp only [k, mem_filter]
    exact ⟨fun ⟨⟨hn, hen⟩, hmn⟩ => ⟨hn, hcop_em.mul_dvd_of_dvd_of_dvd hen hmn⟩,
      fun ⟨hn, h⟩ => ⟨⟨hn, dvd_trans (dvd_mul_right e m) h⟩, dvd_trans (dvd_mul_left m e) h⟩⟩
  have hcard_cand : ((shiftedCand N 1 0).filter (fun n => k ∣ n)).card =
      ((candPrimes N 1 0).filter (fun p => k ∣ N - p)).card := by
    have himg : (shiftedCand N 1 0).filter (fun n => k ∣ n) =
        ((candPrimes N 1 0).filter (fun p => k ∣ N - p)).image (fun p => N - p) := by
      ext n; simp only [shiftedCand, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, ⟨hp, h⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h⟩
    rw [himg]
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 : p₁ ≤ N := by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp₁).1).1).2; omega
      have h2 : p₂ ≤ N := by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).2; omega
      omega
  rw [hfilt_em, hcard_cand]
  obtain ⟨c, hclt, hccop, hcrt⟩ :=
    ExceptionalModuli.reduced_crt (d := 1) (k := k) (a := 0) (b := N)
      Nat.one_pos (Nat.mul_pos (by omega) hm_pos) (Nat.coprime_one_left k)
      (Nat.coprime_one_right 0) (hNe.mul_right hcop_Nm)
  rw [one_mul] at hclt hccop hcrt
  have hmod_iff : ∀ p : ℕ, p ≤ N → (k ∣ N - p ↔ Nat.mod p k = c) := fun p hpN => by
    have h2 : k ∣ N - p ↔ (p ≡ N [MOD k]) :=
      ⟨fun hd => by
        have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_right p
        rw [Nat.sub_add_cancel hpN, zero_add] at h; exact h.symm,
      fun hm => Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' p
        (by rw [Nat.sub_add_cancel hpN, zero_add]; exact hm.symm))⟩
    have h3 : Nat.mod p k = c ↔ (p ≡ c [MOD k]) := by
      change p % k = c ↔ p % k = c % k; rw [Nat.mod_eq_of_lt hclt]
    have h1 : p ≡ 0 [MOD 1] := Nat.modEq_one
    rw [h2, h3]
    exact ⟨fun hm => (hcrt p).mp ⟨h1, hm⟩, fun hc => ((hcrt p).mpr hc).2⟩
  set A := (candPrimes N 1 0).filter (fun p => k ∣ N - p)
  set B := (Icc 1 (Nat.floor (N : ℝ))).filter (fun p => p.Prime ∧ Nat.mod p k = c)
  have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hAB : A ⊆ B := fun p hp => by
    rcases mem_filter.mp hp with ⟨hpC, hkp⟩
    rcases mem_filter.mp hpC with ⟨hIcc, hpP, _, _⟩
    have hI := mem_Icc.mp hIcc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by rw [hflN]; omega⟩, hpP, (hmod_iff p (by omega)).mp hkp⟩
  have hsdiff : B \ A ⊆ ({N - 1, N} : Finset ℕ) ∪ N.primeFactors := fun p hp => by
    rcases mem_sdiff.mp hp with ⟨hpB, hnpA⟩
    rcases mem_filter.mp hpB with ⟨hIcc, hpP, hpc⟩
    rw [hflN] at hIcc; have hI := mem_Icc.mp hIcc
    by_cases hbig : p = N - 1 ∨ p = N
    · exact mem_union_left _ (by rcases hbig with rfl | rfl <;> simp)
    · refine mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
      by_contra hpndvd
      have hkdiv := (hmod_iff p hI.2).mpr hpc
      exact hnpA (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, Nat.mod_one p, hpndvd⟩, hkdiv⟩)
  have hcard_diff : B.card - A.card ≤ 2 + Nat.log 2 N := by
    have hsd : (B \ A).card = B.card - A.card := by rw [card_sdiff, inter_eq_left.mpr hAB]
    rw [← hsd]
    exact (card_le_card hsdiff).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_insert_le _ _).trans (by simp)) (primeFactors_card_le_log2 (by omega))))
  have hAB_card := card_le_card hAB
  have hdiff_R : |(A.card : ℝ) - (primeAPCount (N : ℝ) k c : ℝ)| ≤ 2 + (Nat.log 2 N : ℝ) := by
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ 2 + (Nat.log 2 N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)), ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff
  have herr_B := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N : ℝ)) (x := (N : ℝ))
    (Nat.cast_nonneg N) le_rfl hclt hccop
  have htri : |(A.card : ℝ) - li2 (N : ℝ) / (k.totient : ℝ)| ≤
      |(A.card : ℝ) - (primeAPCount (N : ℝ) k c : ℝ)| +
      |(primeAPCount (N : ℝ) k c : ℝ) - li2 (N : ℝ) / (k.totient : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((A.card : ℝ) - (primeAPCount (N : ℝ) k c : ℝ))
      ((primeAPCount (N : ℝ) k c : ℝ) - li2 (N : ℝ) / (k.totient : ℝ))
  linarith

private lemma prod_union_injOn {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases mem_product.mp h₁ with ⟨hS₁, hT₁⟩; rcases mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := mem_powerset.mp hS₁; have hS₂Q := mem_powerset.mp hS₂
  have hT₁P := mem_powerset.mp (mem_filter.mp hT₁).1; have hT₂P := mem_powerset.mp (mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₁Q hT₁P hp)),
      ← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (disjoint_left.mp hdisj (hS₁Q hp))
    · rcases mem_union.mp (hun.symm ▸ mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases mem_union.mp (hun.symm ▸ mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

private lemma riRem_le_gRemSum {N e : ℕ} {u₀ z D_sieve : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = siftPrimes N 1 z)
    (hQ_sub : Q ⊆ smallPrimeSet u₀) (hN : 4 ≤ N) (he1 : 1 ≤ e) (hNe : Nat.Coprime N e)
    (he_sift : ∀ p ∈ siftPrimes N 1 z, ¬ p ∣ e)
    (hD_eq : D_sieve = (N : ℝ) ^ θg / ((e : ℝ) * prodSmallPrimes u₀))
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter W,
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    riRemX ((shiftedCand N 1 0).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) (gProd chenG)
      (li2 (N : ℝ) / (e.totient : ℝ)) Q P' W ≤ gRemSum N e := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ prodSmallPrimes u₀ :=
    prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (mem_filter.mp hq).2.1.one_le)
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  set F : ℕ → ℝ := fun m => maxPrimeAPError (N : ℝ) (e * m) + (2 + (Nat.log 2 N : ℝ))
  rw [riRemX, ← sum_product', gRemSum]
  have hle_F : ∑ ST ∈ dom, |sieveDivMass ((shiftedCand N 1 0).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
        (∏ p ∈ ST.1 ∪ ST.2, p) - gProd chenG (∏ p ∈ ST.1 ∪ ST.2, p) * (li2 (N : ℝ) / (e.totient : ℝ))| ≤
      ∑ ST ∈ dom, F (∏ p ∈ ST.1 ∪ ST.2, p) := sum_le_sum fun ST hST => by
    rcases mem_product.mp hST with ⟨hS, hT⟩
    exact sieveDivMass_sub_li2_le hN he1 hNe fun p hp => by
      have hpS : p ∈ siftPrimes N 1 z :=
        hQP ▸ union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp
      rcases mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, hpnd, he_sift p hpS⟩
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Icc 1 (⌊(N : ℝ) ^ θg⌋₊ / e) := fun ST hST => by
    rcases mem_product.mp hST with ⟨hS, hT⟩
    have hm_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := prod_pos fun p hp =>
      (hprime p (union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp)).pos
    have hm_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θg / (e : ℝ) :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ θg / (e : ℝ) := by rw [hD_eq]; field_simp [(prodSmallPrimes_pos u₀).ne', hepos.ne']
    have hem_lt : ((e * ∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θg := by
      rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hepos).mp hm_lt
    exact mem_Icc.mpr ⟨hm_pos, (Nat.le_div_iff_mul_le (by omega)).mpr
      (by simpa [mul_comm] using Nat.le_floor hem_lt.le)⟩
  refine hle_F.trans ?_
  rw [← sum_image (prod_union_injOn hdisj hprime W)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ =>
    (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))

private lemma gKernel_le_64 (isLower : Bool) {r : ℝ} (hr : αg ≤ r) :
    0 ≤ gKernel isLower r ∧ gKernel isLower r ≤ 64 := by
  have hα : 0 < αg := by unfold αg; norm_num
  have hr_pos : 0 < r := lt_of_lt_of_le hα hr
  have hs1 : 1 ≤ r / αg := (one_le_div hα).mpr hr
  have hu : 0 ≤ (if isLower then u_f (r / αg) else u_F (r / αg)) ∧
      (if isLower then u_f (r / αg) else u_F (r / αg)) ≤ r / αg := by
    cases isLower
    · exact ⟨u_F_nonneg (by linarith), u_F_le_self hs1⟩
    · exact ⟨u_f_nonneg _, u_f_le_self hs1⟩
  unfold gKernel
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hu.1) hr_pos.le, ?_⟩
  calc 4 * (if isLower then u_f (r / αg) else u_F (r / αg)) / r
      ≤ 4 * (r / αg) / r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by norm_num)) hr_pos.le
    _ = 4 / αg := by field_simp [hr_pos.ne', hα.ne']
    _ ≤ 64 := by unfold αg; norm_num

private lemma gKernel_eq_buchstab_scale (isLower : Bool) {r : ℝ} (hr : 0 < r) :
    gKernel isLower r =
      (if isLower then buchstabf cBuchstab (r / αg) else buchstabF cBuchstab (r / αg)) *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / αg) := by
  have hα : 0 < αg := by unfold αg; norm_num
  unfold gKernel
  cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h := buchstabF_cBuchstab_mul_exp_neg_gamma (s := r / αg) (div_pos hr hα).ne'
    rw [show buchstabF cBuchstab (r / αg) * (2 * Real.exp (-Real.eulerMascheroniConstant) / αg) =
      (buchstabF cBuchstab (r / αg) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / αg) by ring, h]
    field_simp [hα.ne', hr.ne']; ring
  · have h := buchstabf_cBuchstab_mul_exp_neg_gamma (s := r / αg) (div_pos hr hα).ne'
    rw [show buchstabf cBuchstab (r / αg) * (2 * Real.exp (-Real.eulerMascheroniConstant) / αg) =
      (buchstabf cBuchstab (r / αg) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / αg) by ring, h]
    field_simp [hα.ne', hr.ne']; ring

private lemma bjs_coeff_err_bounds {K Ks LV sc err δ_LV δ_k : ℝ}
    (hKs_nn : 0 ≤ Ks) (hKs_64 : Ks ≤ 64) (hLV_nn : 0 ≤ LV) (hLV_2 : LV ≤ 2)
    (hLV_err : |LV - 1| ≤ 3 * δ_LV) (h64 : 64 * (3 * δ_LV) ≤ δ_k / 4)
    (hkdiff : |Ks - K| ≤ δ_k / 4) (_hsc_nn : 0 ≤ sc) (hsc_64 : sc ≤ 64)
    (herr_nn : 0 ≤ err) (herr_bd : 130 * err ≤ δ_k / 4) :
    |LV * Ks - K| ≤ δ_k / 2 ∧ err * (LV * sc) ≤ δ_k / 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : |LV * Ks - Ks| ≤ 64 * (3 * δ_LV) := by
      rw [show LV * Ks - Ks = (LV - 1) * Ks by ring, abs_mul, abs_of_nonneg hKs_nn]
      have := abs_nonneg (LV - 1)
      nlinarith
    have htri := abs_add_le (LV * Ks - Ks) (Ks - K)
    rw [sub_add_sub_cancel] at htri
    linarith
  · have hprod : LV * sc ≤ 128 := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod herr_nn
    linarith

set_option maxHeartbeats 2000000 in
private lemma greaves_sieve_eval (isLower : Bool) {δ_k : ℝ} (hδk : 0 < δ_k) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N e : ℕ,
      N₀ ≤ N → Even N → 1 ≤ e → Nat.Coprime N e →
      (∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ p ∣ e) →
      (if isLower then 2 * αg + 1 / 100 else αg + 1 / 100) ≤
        θg - Real.log (e : ℝ) / Real.log (N : ℝ) →
      θg - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θg →
      let rem := θg - Real.log (e : ℝ) / Real.log (N : ℝ)
      if isLower then
        (gKernel true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) - gRemSum N e ≤
          sieveCount ((shiftedCand N 1 0).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
            (siftPrimes N 1 ((N : ℝ) ^ αg))
      else
        sieveCount ((shiftedCand N 1 0).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (siftPrimes N 1 ((N : ℝ) ^ αg)) ≤
          (gKernel false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) + gRemSum N e := by
  set ε : ℝ := min (1 / 74) (δ_k / (520 * (bjsLyapBound + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : 130 * (ε * bjsLyapBound) ≤ δ_k / 4 := by
    have hb := bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : ε ≤ δ_k / (520 * (bjsLyapBound + 1)))
      (by positivity : 0 ≤ 130 * bjsLyapBound)
    have hle : 130 * bjsLyapBound * (δ_k / (520 * (bjsLyapBound + 1))) ≤ δ_k / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  have hα_pos : 0 < αg := by unfold αg; norm_num
  have huc : UniformContinuousOn (gKernel isLower) (Set.Icc αg θg) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((gKernel_continuousOn_Ioi isLower).mono fun x hx => lt_of_lt_of_le hα_pos hx.1)
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_k / 4) (by positivity)
  set δ_LV : ℝ := min (1 / 4) (δ_k / 1024)
  have hδLV : 0 < δ_LV := lt_min (by norm_num) (by positivity)
  obtain ⟨N_li, hNli4, hNli⟩ := li2_ratio_asymp hδLV
  obtain ⟨N_V, hNV⟩ := chen_eulerProd_asymp δ_LV hδLV
  set Δ_lim : ℝ := min (1 / 200) (δ_uc / 2)
  have hΔlim : 0 < Δ_lim := lt_min (by norm_num) (by positivity)
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (prodSmallPrimes u₀) + 1) / Δ_lim)))
  refine ⟨max N_li (max N_V N_Q), le_trans hNli4 (le_max_left _ _),
    fun N e hN hEven he1 hNe he_sift hrem_lo hrem_hi => ?_⟩
  dsimp only
  set rem := θg - Real.log (e : ℝ) / Real.log (N : ℝ)
  have hN_li : N_li ≤ N := (le_max_left _ _).trans hN
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNli4.trans hN_li
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hCQ_pos := prodSmallPrimes_pos u₀
  set Δ_Q : ℝ := Real.log (prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogN]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim.le
    rw [mul_div_cancel₀ _ hΔlim.ne'] at h
    linarith
  have hΔQ_200 : Δ_Q < 1 / 200 := lt_of_lt_of_le hΔQ_lt (min_le_left _ _)
  have hΔQ_uc : Δ_Q < δ_uc := lt_of_lt_of_le hΔQ_lt ((min_le_right _ _).trans (by linarith))
  set z : ℝ := (N : ℝ) ^ αg
  have hz1 : 1 < z := Real.one_lt_rpow hN1 hα_pos
  have hz_lo : (N : ℝ) ^ (t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold t0 αg; norm_num)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold αg; norm_num : αg ≤ 1)
  set D_sieve : ℝ := (N : ℝ) ^ θg / ((e : ℝ) * prodSmallPrimes u₀)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; positivity
  set rem_s : ℝ := rem - Δ_Q
  have hlogD : Real.log D_sieve = rem_s * Real.log (N : ℝ) := by
    dsimp [D_sieve, rem_s, rem, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos θg).ne' (mul_pos he_pos hCQ_pos).ne',
      Real.log_rpow hNpos θg, Real.log_mul he_pos.ne' hCQ_pos.ne']
    field_simp [hlogN.ne']; ring
  have hlogz : Real.log z = αg * Real.log (N : ℝ) := Real.log_rpow hNpos αg
  have hs_eq : Real.log D_sieve / Real.log z = rem_s / αg := by
    rw [hlogD, hlogz]; field_simp [hlogN.ne', hα_pos.ne']
  have hrem_ge_base : αg + 1 / 100 ≤ rem := by
    cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrem_lo
    · exact hrem_lo
    · unfold αg at *; linarith
  have hrems_ge : αg ≤ rem_s := by dsimp [rem_s]; linarith
  have hrems_le : rem_s ≤ θg := by dsimp [rem_s]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right hrems_ge hlogN.le
  set Q : Finset ℕ := (siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := disjoint_left.mpr fun p h1 h2 => by
    linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
  have hQP : Q ∪ P' = siftPrimes N 1 z := by
    ext p; simp only [Q, P', mem_union, mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ smallPrimeSet u₀ := fun p hp => by
    rcases mem_filter.mp hp with ⟨hs, hpu⟩; rcases mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd chenG Q := prod_nonneg fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set I_e : Finset ℕ := (shiftedCand N 1 0).filter (fun n => e ∣ n)
  set X_e : ℝ := li2 (N : ℝ) / (e.totient : ℝ)
  have hX_nn : 0 ≤ X_e := div_nonneg (PrimeBV.li2_nonneg _) (by positivity)
  set L_rat : ℝ := li2 (N : ℝ) / ((N : ℝ) / Real.log (N : ℝ))
  set V_base : ℝ := 2 * singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  set V_rat : ℝ := eulerProd chenG (siftPrimes N 1 z) / V_base
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (singularFactor_pos N 1)) (Real.exp_pos _)) (Real.log_pos hz1)
  have hL_err : |L_rat - 1| ≤ δ_LV := hNli N hN_li
  have hV_err : |V_rat - 1| ≤ δ_LV := hNV N 1 z hN_V hEven le_rfl (by omega) hz_lo hz_hi
  have hLV_err : |L_rat * V_rat - 1| ≤ 3 * δ_LV := by
    have hLb := abs_le.mp hL_err
    have hVb := abs_le.mp hV_err
    have h14 : δ_LV ≤ 1 / 4 := min_le_left _ _
    have hVabs : |V_rat| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |(L_rat - 1) * V_rat| ≤ (5 / 4) * δ_LV := by
      rw [abs_mul]
      calc |L_rat - 1| * |V_rat| ≤ δ_LV * (5 / 4) := by gcongr
        _ = (5 / 4) * δ_LV := by ring
    rw [show L_rat * V_rat - 1 = (L_rat - 1) * V_rat + (V_rat - 1) by ring]
    linarith [abs_add_le ((L_rat - 1) * V_rat) (V_rat - 1)]
  have hLV_nn : 0 ≤ L_rat * V_rat := by
    have := (abs_le.mp hLV_err).1; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  have hLV_2 : L_rat * V_rat ≤ 2 := by
    have := (abs_le.mp hLV_err).2; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  set sc2 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / αg
  have hsc2_64 : sc2 ≤ 64 := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    dsimp [sc2]; unfold αg; linarith
  have hXeV : X_e * eulerProd chenG (Q ∪ P') = (L_rat * V_rat) * sc2 * (mainScale N 1 / (e.totient : ℝ)) := by
    rw [hQP]
    have hL : li2 (N : ℝ) = L_rat * ((N : ℝ) / Real.log (N : ℝ)) := by
      dsimp [L_rat]; field_simp [hNpos.ne', hlogN.ne']
    have hV : eulerProd chenG (siftPrimes N 1 z) = V_rat * V_base := by
      dsimp [V_rat]; field_simp [hVbase_pos.ne']
    have hetot : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    dsimp [X_e, sc2]; rw [hL, hV]; dsimp [V_base]; rw [hlogz]
    unfold mainScale; simp only [Nat.totient_one, Nat.cast_one, one_mul]
    field_simp [hetot, hlogN.ne', hα_pos.ne']
  have hscale_nn : 0 ≤ mainScale N 1 / (e.totient : ℝ) :=
    div_nonneg (mainScale_pos (by omega) le_rfl).le (by positivity)
  have hkern_diff : |gKernel isLower rem_s - gKernel isLower rem| ≤ δ_k / 4 := by
    have hdist : dist rem_s rem < δ_uc := by
      rw [Real.dist_eq, show rem_s - rem = -Δ_Q by dsimp [rem_s]; ring, abs_neg, abs_of_nonneg hΔQ_nn]
      exact hΔQ_uc
    exact (Real.dist_eq _ _ ▸ hδuc rem_s ⟨hrems_ge, hrems_le⟩ rem ⟨by linarith, hrem_hi⟩ hdist).le
  have h64LV : 64 * (3 * δ_LV) ≤ δ_k / 4 := by have : δ_LV ≤ δ_k / 1024 := min_le_right _ _; linarith
  have hh_le := exp_two_mul_h_bjs_le_one (div_nonneg (lt_of_lt_of_le hα_pos hrems_ge).le hα_pos.le)
  cases isLower
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z) ≤
      (gKernel false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) + gRemSum N e
    have hub := upper_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
      hz1 hDz hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
    dsimp only at hub; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hub
    have hrem_bd : riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DPlus D_sieve) ≤ gRemSum N e :=
      riRem_le_gRemSum hdisj hQP hQ_sub hN4 he1 hNe he_sift rfl (DPlus D_sieve)
        fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
    have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    set err1 : ℝ := ε * C1_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / αg))
    have herr_nn : 0 ≤ err1 := by dsimp [err1]; have := h_bjs_nonneg (rem_s / αg); positivity
    have herr_le : err1 ≤ ε * bjsLyapBound :=
      (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (C1_bjs_le_lyapBound hε0 hε74) hε0.le)
    have hce := bjs_coeff_err_bounds (err := err1)
      (gKernel_le_64 false hrems_ge).1 (gKernel_le_64 false hrems_ge).2
      hLV_nn hLV_2 hLV_err h64LV hkern_diff (by dsimp [sc2]; positivity) hsc2_64
      herr_nn (by linarith)
    have h1 : buchstabF cBuchstab (rem_s / αg) * (L_rat * V_rat * sc2) =
        L_rat * V_rat * gKernel false rem_s := by
      rw [gKernel_eq_buchstab_scale false (lt_of_lt_of_le hα_pos hrems_ge)]
      simp only [Bool.false_eq_true, ↓reduceIte]; dsimp [sc2]; ring
    have hcoeff : (buchstabF cBuchstab (rem_s / αg) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
        (L_rat * V_rat * sc2) ≤ gKernel false rem + δ_k := by
      rw [add_mul, h1, show ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg) = err1 by
        dsimp [err1]; ring]
      linarith [(abs_le.mp hce.1).2, hce.2]
    have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
    have hassoc1 : (buchstabF cBuchstab (rem_s / αg) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
        (L_rat * V_rat * sc2 * (mainScale N 1 / (e.totient : ℝ))) =
        ((buchstabF cBuchstab (rem_s / αg) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
          (L_rat * V_rat * sc2)) * (mainScale N 1 / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
    have hassoc2 : (gKernel false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) =
        (gKernel false rem + δ_k) * (mainScale N 1 / (e.totient : ℝ)) := mul_div_assoc _ _ _
    rw [hassoc1] at hub; rw [hassoc2]; linarith
  · simp only [↓reduceIte] at hrem_lo ⊢
    change (gKernel true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) - gRemSum N e ≤
      sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z)
    have hDz2 : z ^ 2 ≤ D_sieve := by
      rw [← Real.log_le_log_iff (by positivity) hD_pos, Real.log_pow, hlogz, hlogD]
      have : 2 * αg ≤ rem_s := by dsimp [rem_s]; linarith
      push_cast
      nlinarith
    have hlb := lower_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
      hz1 hDz2 hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
    dsimp only at hlb; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hlb
    have hrem_bd : riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DMinus D_sieve) ≤ gRemSum N e :=
      riRem_le_gRemSum hdisj hQP hQ_sub hN4 he1 hNe he_sift rfl (DMinus D_sieve)
        fun S hS T hT => (riRemMinus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz)
          (fun p hp => lt_of_lt_of_le (hP'_lt p hp) hDz) hS hT).2.2
    have hC2_nn : 0 ≤ C2_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    set err2 : ℝ := ε * C2_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / αg))
    have herr_nn : 0 ≤ err2 := by dsimp [err2]; have := h_bjs_nonneg (rem_s / αg); positivity
    have herr_le : err2 ≤ ε * bjsLyapBound :=
      (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (C2_bjs_le_lyapBound hε0 hε74) hε0.le)
    have hce := bjs_coeff_err_bounds (err := err2)
      (gKernel_le_64 true hrems_ge).1 (gKernel_le_64 true hrems_ge).2
      hLV_nn hLV_2 hLV_err h64LV hkern_diff (by dsimp [sc2]; positivity) hsc2_64
      herr_nn (by linarith)
    have h1 : buchstabf cBuchstab (rem_s / αg) * (L_rat * V_rat * sc2) =
        L_rat * V_rat * gKernel true rem_s := by
      rw [gKernel_eq_buchstab_scale true (lt_of_lt_of_le hα_pos hrems_ge)]
      simp only [↓reduceIte]; dsimp [sc2]; ring
    have hcoeff : gKernel true rem - δ_k ≤
        (buchstabf cBuchstab (rem_s / αg) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
          (L_rat * V_rat * sc2) := by
      rw [sub_mul, h1, show ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg) = err2 by
        dsimp [err2]; ring]
      linarith [(abs_le.mp hce.1).1, hce.2]
    have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
    have hassoc1 : (buchstabf cBuchstab (rem_s / αg) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
        (L_rat * V_rat * sc2 * (mainScale N 1 / (e.totient : ℝ))) =
        ((buchstabf cBuchstab (rem_s / αg) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / αg)) *
          (L_rat * V_rat * sc2)) * (mainScale N 1 / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
    have hassoc2 : (gKernel true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) =
        (gKernel true rem - δ_k) * (mainScale N 1 / (e.totient : ℝ)) := mul_div_assoc _ _ _
    rw [hassoc1] at hlb; rw [hassoc2]; linarith

/-! ### 4. Remainder, Square-Divisor, Boundary, and `S₃` Bounds -/

private lemma divisor_regroup_step (M : ℕ) (A : Finset ℕ) (H : ℕ → ℝ)
    (hA : ∀ p ∈ A, 1 ≤ p) (hH : ∀ n, 0 ≤ H n) :
    ∑ p ∈ A, ∑ k ∈ Icc 1 (M / p), H (p * k) ≤
      ∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) * H n := by
  set S := A.sigma (fun p => Icc 1 (M / p))
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Icc 1 M := fun x hx => by
    rcases mem_sigma.mp hx with ⟨hp, hk⟩; rcases mem_Icc.mp hk with ⟨hk1, hkM⟩
    have hp1 := hA x.1 hp
    exact mem_Icc.mpr ⟨Nat.mul_pos hp1 hk1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp1).mp hkM⟩
  rw [sum_sigma', ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hfib : (S.filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card :=
    card_le_card_of_injOn (fun x => x.1)
      (fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2, (mem_filter.mp hx).2.symm⟩, by omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        dsimp only at heq
        have hp1 : 0 < x₁.1 := hA x₁.1 (mem_sigma.mp (mem_filter.mp hx₁).1).1
        have hk : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left hp1 (by rw [(mem_filter.mp hx₁).2, ← (mem_filter.mp hx₂).2, heq])
        cases x₁; cases x₂; dsimp at heq hk; subst heq; subst hk; rfl)
  calc ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), H (x.1 * x.2)
      = ∑ _x ∈ S.filter (fun x => x.1 * x.2 = n), H n :=
        sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = ((S.filter (fun x => x.1 * x.2 = n)).card : ℝ) * H n := by simp [nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * H n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib) (hH n)

private lemma harmonic_sum_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := hk
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        rw [Real.log_div hkpos.ne' hk1pos.ne'] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk1pos.ne']; ring
        linarith
      linarith [ih hk1]

private lemma card_Icc_dvd_le (M d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤ M / d := by
  have h1 : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (M / d)).card :=
    Finset.card_le_card_of_injOn (fun n => n / d)
      (fun n hn => by
        simp only [Finset.mem_coe, mem_filter, mem_Icc] at hn ⊢
        obtain ⟨⟨hn1, hnM⟩, hdn⟩ := hn
        refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega), Nat.div_le_div_right hnM⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        dsimp only at heq
        have hd1 := (mem_filter.mp hn₁).2
        have hd2 := (mem_filter.mp hn₂).2
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])
  simpa [Nat.card_Icc] using h1

private lemma sum_divisors_card_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hswap : ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, if d ∣ n then (1 : ℝ) else 0 := fun n hn => by
      have hn1 := (mem_Icc.mp hn).1
      have hnM := (mem_Icc.mp hn).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hdn, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), (Nat.le_of_dvd (by omega) hdn).trans hnM⟩, hdn⟩
      · rintro ⟨_, hdn⟩
        exact ⟨hdn, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  calc ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact_mod_cast card_Icc_dvd_le M d (mem_Icc.mp hd).1
    _ ≤ ∑ d ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le
    _ = (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one M hM) (Nat.cast_nonneg M)

set_option maxHeartbeats 2000000 in
private lemma bv_remainders_small :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      gRemSum N 1 ≤ (1 / 100 : ℝ) * mainScale N 1 ∧
      ∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3), gRemSum N q ≤ (1 / 100 : ℝ) * mainScale N 1 := by
  have hθ : θg < 1 / 2 := by unfold θg; norm_num
  obtain ⟨C0, hC0, hBV0⟩ := PrimeBV.max_prime_bv_weighted θg hθ 0 4 (by norm_num)
  obtain ⟨C1, hC1, hBV1⟩ := PrimeBV.max_prime_bv_weighted θg hθ 1 4 (by norm_num)
  obtain ⟨N_log, hNlog4, hNlog⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / (8000 * (max C0 C1 + 10))) (α := 1 / 4) (by positivity) (by norm_num) 4
  rw [Filter.eventually_atTop] at hBV0 hBV1
  obtain ⟨X0, hX0⟩ := hBV0
  obtain ⟨X1, hX1⟩ := hBV1
  set N_big : ℕ := max 16 (max N_log (max (Nat.ceil (max X0 X1))
    (Nat.ceil (Real.exp (max (400 * (C0 + C1 + 1)) 20)))))
  refine ⟨N_big, by omega, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNlog_le : N_log ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNX0 : X0 ≤ (N : ℝ) := (le_max_left X0 X1).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN))
  have hNX1 : X1 ≤ (N : ℝ) := (le_max_right X0 X1).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN))
  have hlog_ge : max (400 * (C0 + C1 + 1)) 20 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (max (400 * (C0 + C1 + 1)) 20)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
  have hlog20 : (20 : ℝ) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlog_ge
  have hlogC : 400 * (C0 + C1 + 1) ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_ge
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hms : (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ mainScale N 1 := by
    simpa [mul_div_assoc] using SieveDirect.mainScale_ge_div (by omega : 2 ≤ N) le_rfl
  set M : ℕ := ⌊(N : ℝ) ^ θg⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by unfold θg; norm_num))
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ θg := Nat.floor_le (by positivity)
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := hM_le.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ N)) (by unfold θg; norm_num))
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hM1) hM_le_N
  have hlog2N : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 := nat_log2_le_real_log_div (by omega : 2 ≤ N)
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hBV0_N := hX0 (N : ℝ) hNX0
  have hBV1_N := hX1 (N : ℝ) hNX1
  have hrpow4 : (Real.log (N : ℝ)) ^ (-(4 : ℝ)) = 1 / (Real.log (N : ℝ)) ^ (4 : ℕ) := by
    rw [Real.rpow_neg hlog_pos.le, one_div, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow4] at hBV0_N hBV1_N
  have hlog4_rpow := hNlog N hNlog_le
  have hN_split : (N : ℝ) ^ θg * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
      (by unfold θg; norm_num : θg + 1 / 4 ≤ 1)
  have htail_bd : (M : ℝ) * (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ)) ≤
      (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have hlog2N_nn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    have hfac1 : (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ)) ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
      nlinarith
    have hmul1 : (M : ℝ) * (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ)) ≤
        4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 2 := by
      calc (M : ℝ) * (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ))
          = (M : ℝ) * ((Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ))) := by ring
        _ ≤ (N : ℝ) ^ θg * (4 * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul hM_le hfac1 (by positivity) (by positivity)
        _ = 4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 2 := by ring
    have hmul2 : 4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 4 ≤ (1 / 400 : ℝ) * (N : ℝ) := by
      have h1 : (Real.log (N : ℝ)) ^ 4 ≤ (1 / 1600 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hcc : 1 / (8000 * (max C0 C1 + 10)) ≤ (1 / 1600 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 0 ≤ max C0 C1 := le_trans hC0.le (le_max_left _ _)
          linarith
        exact hlog4_rpow.trans (mul_le_mul_of_nonneg_right hcc (by positivity))
      calc 4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 4
          ≤ 4 * (N : ℝ) ^ θg * ((1 / 1600 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 400 : ℝ) * ((N : ℝ) ^ θg * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (1 / 400 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN_split (by norm_num)
    have hdiv : 4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2
          = 4 * (N : ℝ) ^ θg * (Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (1 / 400 : ℝ) * (N : ℝ) := hmul2
    linarith
  have hC0_bd : C0 * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 4) ≤
      (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have h1 : C0 ≤ (1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h2 : C0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤
        ((1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hNpos.le) (by positivity)
    have h3 : ((1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 =
        (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      field_simp [hlog_pos.ne']
    linarith [show C0 * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 4) = C0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 by ring]
  have hC1_bd : C1 * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 4) ≤
      (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have h1 : C1 ≤ (1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h2 : C1 * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤
        ((1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hNpos.le) (by positivity)
    have h3 : ((1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 =
        (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      field_simp [hlog_pos.ne']
    linarith [show C1 * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ 4) = C1 * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 by ring]
  constructor
  · unfold gRemSum
    simp only [Nat.div_one, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    simp only [pow_zero, one_mul] at hBV0_N
    change ∑ q ∈ Finset.Icc 1 M, maxPrimeAPError (N : ℝ) q ≤ _ at hBV0_N
    have hMlog_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1)]
    have htail1 : (M : ℝ) * (2 + (Nat.log 2 N : ℝ)) ≤
        (M : ℝ) * (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ)) := by
      have : (M : ℝ) * 1 ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hMlog_ge1 (Nat.cast_nonneg M)
      nlinarith [show (0 : ℝ) ≤ 2 + (Nat.log 2 N : ℝ) by positivity]
    change (∑ k ∈ Finset.Icc 1 M, maxPrimeAPError (N : ℝ) k) + (M : ℝ) * (2 + (Nat.log 2 N : ℝ)) ≤ _
    linarith only [hBV0_N, hC0_bd, htail1, htail_bd, hms]
  · have hreg := divisor_regroup_step M (primeBinCoprime N 1 (1 / 10) (1 / 3))
      (fun n => maxPrimeAPError (N : ℝ) n + (2 + (Nat.log 2 N : ℝ)))
      (fun p hp => (mem_primeBin_iff.mp (mem_filter.mp hp).1).1.one_le)
      (fun n => add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
    have hsplit : ∑ n ∈ Finset.Icc 1 M,
        (n.divisors.card : ℝ) * (maxPrimeAPError (N : ℝ) n + (2 + (Nat.log 2 N : ℝ))) =
        (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * maxPrimeAPError (N : ℝ) n) +
        (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ)) * (2 + (Nat.log 2 N : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    simp only [pow_one] at hBV1_N
    change ∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) * maxPrimeAPError (N : ℝ) q ≤ _ at hBV1_N
    have htau := sum_divisors_card_le M hM1
    have htau_mul : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ)) * (2 + (Nat.log 2 N : ℝ)) ≤
        (M : ℝ) * (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ)) :=
      mul_le_mul_of_nonneg_right htau (by positivity)
    have hsum_le : ∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3), gRemSum N q ≤
        (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * maxPrimeAPError (N : ℝ) n) +
        (M : ℝ) * (Real.log (M : ℝ) + 1) * (2 + (Nat.log 2 N : ℝ)) := by
      unfold gRemSum
      refine hreg.trans ?_
      rw [hsplit]
      exact add_le_add le_rfl htau_mul
    linarith only [hsum_le, hBV1_N, hC1_bd, htail_bd, hms]

private lemma sum_inv_sq_Ico_le (z y : ℕ) (hz : 2 ≤ z) :
    ∑ q ∈ Finset.Ico z y, (1 / ((q : ℝ) ^ 2)) ≤ 1 / ((z : ℝ) - 1) := by
  by_cases hzy : z ≤ y
  · have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k,
        (1 / (((z + j : ℕ) : ℝ) - 1) - 1 / ((z + j : ℕ) : ℝ)) =
        1 / ((z : ℝ) - 1) - 1 / (((z + k : ℕ) : ℝ) - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : (((z + m : ℕ) : ℝ)) = (((z + (m + 1) : ℕ) : ℝ) - 1) := by push_cast; ring
        rw [← heq]
        ring
    have hbij : ∑ q ∈ Finset.Ico z y, (1 / ((q : ℝ) ^ 2)) =
        ∑ j ∈ Finset.range (y - z), (1 / (((z + j : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_bij (fun q _ => q - z)
        (fun q hq => by simp only [mem_Ico, mem_range] at hq ⊢; omega)
        (fun q₁ hq₁ q₂ hq₂ heq => by simp only [mem_Ico] at hq₁ hq₂; omega)
        (fun j hj => ⟨z + j, by simp only [mem_Ico, mem_range] at hj ⊢; omega, by omega⟩)
        (fun q hq => by simp only [mem_Ico] at hq; rw [show z + (q - z) = q by omega])
    rw [hbij]
    have hpt : ∑ j ∈ Finset.range (y - z), (1 / (((z + j : ℕ) : ℝ) ^ 2)) ≤
        ∑ j ∈ Finset.range (y - z), (1 / (((z + j : ℕ) : ℝ) - 1) - 1 / ((z + j : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hq2 : (2 : ℝ) ≤ ((z + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z + j)
      have hqpos : (0 : ℝ) < ((z + j : ℕ) : ℝ) := by linarith
      have hqm1 : (0 : ℝ) < ((z + j : ℕ) : ℝ) - 1 := by linarith
      have hdiff : 1 / (((z + j : ℕ) : ℝ) - 1) - 1 / ((z + j : ℕ) : ℝ) =
          1 / (((z + j : ℕ) : ℝ) * (((z + j : ℕ) : ℝ) - 1)) := by
        field_simp [hqpos.ne', hqm1.ne']; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hqpos hqm1) (by nlinarith)
    have hend_nn : 0 ≤ 1 / (((z + (y - z) : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((z + (y - z) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z + (y - z))
      exact div_nonneg zero_le_one (by linarith)
    linarith [htel (y - z)]
  · have hemp : Finset.Ico z y = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact div_nonneg zero_le_one (by linarith)

private lemma s_sq_small :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let z := ⌈(N : ℝ) ^ ((1 : ℝ) / 10)⌉₊
      let y := ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊
      let P := (Finset.Icc 2 (N - 1)).filter Nat.Prime
      (∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
        ((P.filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ)) ≤ (1 / 100 : ℝ) * mainScale N 1 := by
  obtain ⟨N_log, hNlog4, hNlog⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / 400) (α := 1 / 10) (by norm_num) (by norm_num) 2
  refine ⟨max N_log 1024, le_trans hNlog4 (le_max_left _ _), fun N hN => ?_⟩
  dsimp only
  have hN1024 : 1024 ≤ N := (le_max_right _ _).trans hN
  have hNlog_le : N_log ≤ N := (le_max_left _ _).trans hN
  set z := ⌈(N : ℝ) ^ ((1 : ℝ) / 10)⌉₊
  set y := ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊
  set P := (Finset.Icc 2 (N - 1)).filter Nat.Prime
  have hN10 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
    have h2 : ((2 : ℝ) ^ (10 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast (show 2 ^ 10 ≤ N by omega)
    calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hz2 : 2 ≤ z := by exact_mod_cast (hN10.trans (Nat.le_ceil _))
  have hz_m1 : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (z : ℝ) - 1 := by
    have hzR : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (z : ℝ) := Nat.le_ceil _
    linarith
  have hcard : ∀ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((P.filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ) ≤ (N : ℝ) * (1 / ((q : ℝ) ^ 2)) := by
    intro q hq
    have hqp : q.Prime := (mem_filter.mp hq).2
    have hq2_pos : 1 ≤ q ^ 2 := by have := hqp.two_le; nlinarith
    have hinj : (P.filter (fun p => q ^ 2 ∣ (N - p))).card ≤
        ((Finset.Icc 1 N).filter (fun m => q ^ 2 ∣ m)).card := by
      refine Finset.card_le_card_of_injOn (fun p => N - p)
        (fun p hp => by
          simp only [P, Finset.mem_coe, mem_filter, mem_Icc] at hp ⊢
          exact ⟨⟨by omega, by omega⟩, hp.2⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          dsimp only at heq
          have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp₁).1).1).2
          have h2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).2
          omega)
    have hle := hinj.trans (card_Icc_dvd_le N (q ^ 2) hq2_pos)
    calc ((P.filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ)
        ≤ ((N / q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ (N : ℝ) / ((q ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ) * (1 / ((q : ℝ) ^ 2)) := by push_cast; ring
  have hsum_le : ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((P.filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ) ≤ (N : ℝ) * (1 / ((z : ℝ) - 1)) := by
    calc ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, ((P.filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ)
        ≤ ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (N : ℝ) * (1 / ((q : ℝ) ^ 2)) :=
          Finset.sum_le_sum hcard
      _ ≤ ∑ q ∈ Finset.Ico z y, (N : ℝ) * (1 / ((q : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (N : ℝ) * ∑ q ∈ Finset.Ico z y, (1 / ((q : ℝ) ^ 2)) := (Finset.mul_sum ..).symm
      _ ≤ (N : ℝ) * (1 / ((z : ℝ) - 1)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le z y hz2) (Nat.cast_nonneg N)
  have hNlog_bd := hNlog N hNlog_le
  have hms : (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ mainScale N 1 := by
    simpa [mul_div_assoc] using SieveDirect.mainScale_ge_div (by omega : 2 ≤ N) le_rfl
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hz_pos : 0 < (z : ℝ) - 1 := by linarith
  have hinv : 1 / ((z : ℝ) - 1) ≤ (1 / 200 : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ hz_pos (by positivity)]
    linarith
  have hfinal : (N : ℝ) * (1 / ((z : ℝ) - 1)) ≤ (1 / 200 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    calc (N : ℝ) * (1 / ((z : ℝ) - 1))
        ≤ (N : ℝ) * ((1 / 200 : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg N)
      _ = (1 / 200 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
  linarith

private lemma tendsto_twinConst_Icc :
    Tendsto
      (fun n : ℕ => ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 ChenCore.twinConst) := by
  let g : ℕ → ℝ := fun p => if 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hhp_p : HasProd (fun p : Nat.Primes => g (p : ℕ)) ChenCore.twinConst :=
    ChenCore.multipliable_twinConst.hasProd
  have hhp_n : HasProd (fun n : ℕ => if n.Prime then g n else 1) ChenCore.twinConst :=
    (Nat.Primes.hasProd_iff_hasProd_ite g).mp hhp_p
  have hnat : Tendsto (fun n : ℕ => ∏ p ∈ Finset.range (n + 1), if p.Prime then g p else 1)
      atTop (𝓝 ChenCore.twinConst) :=
    hhp_n.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  refine hnat.congr fun n => ?_
  have hsub : (Finset.Icc 3 n).filter Nat.Prime ⊆ Finset.range (n + 1) := fun p hp =>
    mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)
  calc (∏ p ∈ Finset.range (n + 1), if p.Prime then g p else 1)
      = ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime, if p.Prime then g p else 1 := by
        symm
        refine Finset.prod_subset hsub fun p hp hnot => ?_
        have hpn : p ≤ n := by have := mem_range.mp hp; omega
        by_cases hpP : p.Prime
        · have hp2 : ¬ (2 < p) := fun h2 => hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpn⟩, hpP⟩)
          simp [g, hpP, hp2]
        · simp [hpP]
    _ = ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpP : p.Prime := (mem_filter.mp hp).2
        have hp3 : 2 < p := by have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega
        simp [g, hpP, hp3]

set_option maxHeartbeats 2000000 in
private lemma s3_upper_bound :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      let X : ℝ := 2 * (M : ℝ)
      let z : ℕ := ⌈X ^ ((1 : ℝ) / 10)⌉₊
      let y : ℕ := ⌈X ^ ((1 : ℝ) / 3)⌉₊
      let S₃ := ((((Finset.Ico z y).filter Nat.Prime) ×ˢ
        (((Finset.Icc y (2 * M)).filter Nat.Prime) ×ˢ
         ((Finset.Icc y (2 * M)).filter Nat.Prime))).filter
        (fun t : ℕ × (ℕ × ℕ) =>
          let q₁ := t.1; let q₂ := t.2.1; let q₃ := t.2.2
          q₂ ≤ q₃ ∧ q₁ * q₂ * q₃ + 2 ≤ 2 * M ∧
          Nat.Prime (2 * M - q₁ * q₂ * q₃))).card
      (1 / 2 : ℝ) * (S₃ : ℝ) ≤ (214 / 100 : ℝ) * mainScale (2 * M) 1 := by
  obtain ⟨I₃, _, hriem, hbd⟩ := Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound
  have h4I3 : 4 * I₃ ≤ 2124 / 1000 := i3_upper_from_riemann (hriem 30 (by norm_num)).2
  obtain ⟨M₁, hM₁16, hS₃⟩ := hbd (1 / 200) (by norm_num)
  have hlim := Metric.tendsto_atTop.mp tendsto_twinConst_Icc (ChenCore.twinConst / 1000)
    (div_pos ChenCore.twinConst_pos (by norm_num))
  obtain ⟨N_tw, hNtw⟩ := hlim
  refine ⟨max M₁ N_tw, le_trans hM₁16 (le_max_left _ _), fun M hM => ?_⟩
  dsimp only
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans hM
  have hMNtw : N_tw ≤ 2 * M := ((le_max_right _ _).trans hM).trans (by omega)
  have hraw := hS₃ M hMM₁
  dsimp only at hraw
  have hraw' :
      (((((Finset.Ico ⌈(2 * (M : ℝ)) ^ ((1 : ℝ) / 10)⌉₊ ⌈(2 * (M : ℝ)) ^ ((1 : ℝ) / 3)⌉₊).filter Nat.Prime) ×ˢ
        (((Finset.Icc ⌈(2 * (M : ℝ)) ^ ((1 : ℝ) / 3)⌉₊ (2 * M)).filter Nat.Prime) ×ˢ
         ((Finset.Icc ⌈(2 * (M : ℝ)) ^ ((1 : ℝ) / 3)⌉₊ (2 * M)).filter Nat.Prime))).filter
        (fun t : ℕ × (ℕ × ℕ) =>
          t.2.1 ≤ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + 2 ≤ 2 * M ∧
          Nat.Prime (2 * M - t.1 * t.2.1 * t.2.2))).card : ℝ) ≤
      (4 * I₃ + 1 / 200) *
        (2 * (∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ (Finset.Icc 3 (2 * M)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ M),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)))) *
        (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2 := by
    convert hraw using 1 <;> congr! 25
  have htw_dist := hNtw (2 * M) hMNtw
  rw [Real.dist_eq] at htw_dist
  have htw_le : (∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      (1001 / 1000 : ℝ) * ChenCore.twinConst := by
    have := (abs_lt.mp htw_dist).2
    linarith
  have hcorr_eq :
      ((Finset.Icc 3 (2 * M)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ M)) =
      ((2 * M * 1).primeFactors.filter (2 < ·)) := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h3, _⟩, hp, hd⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) 1, by omega⟩, by omega⟩
    · rintro ⟨⟨hp, hd, _⟩, h2⟩
      have hd2M : p ∣ 2 * M := by simpa using hd
      have hcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      have hdM : p ∣ M := hcop.dvd_of_dvd_mul_left hd2M
      exact ⟨⟨by omega, Nat.le_of_dvd (by omega) hd2M⟩, hp, hdM⟩
  have hcorr_nn : 0 ≤ ∏ p ∈ ((2 * M * 1).primeFactors.filter (2 < ·)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hShl_le :
      2 * (∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        (∏ p ∈ (Finset.Icc 3 (2 * M)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ M),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      (1001 / 500 : ℝ) * singularFactor (2 * M) 1 := by
    rw [hcorr_eq]
    unfold singularFactor
    have h1 := mul_le_mul_of_nonneg_left htw_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right h1 hcorr_nn
    linarith [show 2 * ((1001 / 1000 : ℝ) * twinConst) *
        (∏ p ∈ (2 * M * 1).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
      (1001 / 500 : ℝ) * (twinConst *
        ∏ p ∈ (2 * M * 1).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) by ring]
  have hcoeff : 4 * I₃ + 1 / 200 ≤ 2129 / 1000 := by linarith
  have hX_eq : (2 * (M : ℝ)) = ((2 * M : ℕ) : ℝ) := by push_cast; ring
  have hX_nn : 0 ≤ (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2 := by positivity
  have hShl_nn : 0 ≤ 2 * (∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ (Finset.Icc 3 (2 * M)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ M),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    rw [hcorr_eq]
    have htw_nn : 0 ≤ ∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) htw_nn) hcorr_nn
  have hmain_eq : singularFactor (2 * M) 1 * (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2 =
      mainScale (2 * M) 1 := by
    unfold mainScale
    rw [hX_eq]
    simp only [Nat.totient_one, Nat.cast_one, one_mul]
  have hstep1 :
      (4 * I₃ + 1 / 200) *
        (2 * (∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ (Finset.Icc 3 (2 * M)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ M),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)))) *
        (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2 ≤
      (2129 / 1000 : ℝ) * ((1001 / 500 : ℝ) * singularFactor (2 * M) 1) *
        (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2 := by
    have ha : (4 * I₃ + 1 / 200) *
        (2 * (∏ p ∈ (Finset.Icc 3 (2 * M)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ (Finset.Icc 3 (2 * M)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ M),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)))) ≤
        (2129 / 1000 : ℝ) * ((1001 / 500 : ℝ) * singularFactor (2 * M) 1) :=
      mul_le_mul hcoeff hShl_le hShl_nn (by norm_num)
    have hb := mul_le_mul_of_nonneg_right ha hX_nn
    simpa [mul_div_assoc] using hb
  have hfinal := hraw'.trans hstep1
  rw [show (2129 / 1000 : ℝ) * ((1001 / 500 : ℝ) * singularFactor (2 * M) 1) *
      (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2 =
    (2129 / 1000 : ℝ) * (1001 / 500 : ℝ) *
      (singularFactor (2 * M) 1 * (2 * (M : ℝ)) / (Real.log (2 * (M : ℝ))) ^ 2) by ring,
    hmain_eq] at hfinal
  have hms_nn : 0 ≤ mainScale (2 * M) 1 := (mainScale_pos (by omega) le_rfl).le
  nlinarith

private lemma s1_ge_sieveCount {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) :
    let z := ⌈(N : ℝ) ^ αg⌉₊
    let P := (Finset.Icc 2 (N - 1)).filter Nat.Prime
    let rough := fun p : ℕ => ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (N - p)
    sieveCount (shiftedCand N 1 0) (fun _ => (1 : ℝ)) (siftPrimes N 1 ((N : ℝ) ^ αg)) ≤
      ((P.filter rough).card : ℝ) := by
  intro z P rough
  rw [sieveCount_const_one]
  suffices hcard : ((shiftedCand N 1 0).filter (fun m => ∀ q ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ q ∣ m)).card ≤
      (P.filter rough).card by exact_mod_cast hcard
  have h1 : ((shiftedCand N 1 0).filter (fun m => ∀ q ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ q ∣ m)).card ≤
      ((candPrimes N 1 0).filter (fun p => ∀ q ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ q ∣ (N - p))).card := by
    refine Finset.card_le_card_of_injOn (fun m => N - m)
      (fun m hm => by
        simp only [Finset.mem_coe, mem_filter] at hm ⊢
        rcases mem_image.mp hm.1 with ⟨p, hp, rfl⟩
        have hpN : p ≤ N := by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega
        rw [Nat.sub_sub_self hpN]
        exact ⟨hp, hm.2⟩)
      (fun m₁ hm₁ m₂ hm₂ heq => by
        dsimp only at heq
        rcases mem_image.mp (mem_filter.mp hm₁).1 with ⟨p₁, hp₁, rfl⟩
        rcases mem_image.mp (mem_filter.mp hm₂).1 with ⟨p₂, hp₂, rfl⟩
        have h1 := (mem_Icc.mp (mem_filter.mp hp₁).1).2
        have h2 := (mem_Icc.mp (mem_filter.mp hp₂).1).2
        omega)
  refine h1.trans (Finset.card_le_card fun p hp => ?_)
  rcases mem_filter.mp hp with ⟨hpC, hsift⟩
  rcases mem_filter.mp hpC with ⟨hIcc, hpP, _, hpndvd⟩
  have hI := mem_Icc.mp hIcc
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hI.1, by omega⟩, hpP⟩, ?_⟩
  intro q hq hqz hqdvd
  rcases eq_or_lt_of_le hq.two_le with rfl | hq2
  · have hpne2 : p ≠ 2 := by
      rintro rfl
      exact hpndvd (even_iff_two_dvd.mp hEven)
    have hpodd : Odd p := hpP.odd_of_ne_two hpne2
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hpodd
    obtain ⟨k, hk⟩ := hqdvd
    omega
  · by_cases hqN : q ∣ N
    · have hqp : q ∣ p := by
        rcases hqN with ⟨a, ha⟩
        rcases hqdvd with ⟨b, hb⟩
        exact ⟨a - b, by rw [Nat.mul_sub_left_distrib, ← ha, ← hb, Nat.sub_sub_self (by omega)]⟩
      rcases (Nat.dvd_prime hpP).mp hqp with hq1 | rfl
      · omega
      · exact hpndvd hqN
    · exact hsift q (mem_filter.mpr ⟨mem_range.mpr hqz, hq, hq2, by simpa using hqN⟩) hqdvd

private lemma s2_le_coprime_sieveCount {N : ℕ} (hN : 4 ≤ N) :
    let z := ⌈(N : ℝ) ^ αg⌉₊
    let y := ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊
    let P := (Finset.Icc 2 (N - 1)).filter Nat.Prime
    let rough := fun p : ℕ => ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (N - p)
    (∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ)) ≤
    (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
      sieveCount ((shiftedCand N 1 0).filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
        (siftPrimes N 1 ((N : ℝ) ^ αg))) +
      ((Nat.log 2 N : ℝ) + 2) ^ 2 := by
  intro z y P rough
  have hPB : (Finset.Ico z y).filter Nat.Prime = primeBin N (1 / 10) (1 / 3) := rfl
  rw [hPB]
  set A := primeBinCoprime N 1 (1 / 10) (1 / 3)
  set B := (primeBin N (1 / 10) (1 / 3)).filter (fun q => q ∣ N)
  have hsplit_q : ∑ q ∈ primeBin N (1 / 10) (1 / 3),
      ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ) =
      (∑ q ∈ A, ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ)) +
      (∑ q ∈ B, ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ)) := by
    have hdisj : Disjoint A B := disjoint_left.mpr fun q h1 h2 => by
      have hn : ¬ q ∣ N * 1 := (mem_filter.mp h1).2
      have hd : q ∣ N := (mem_filter.mp h2).2
      exact hn (by simpa using hd)
    have hun : A ∪ B = primeBin N (1 / 10) (1 / 3) := by
      ext q; simp only [A, B, primeBinCoprime, mem_union, mem_filter, mul_one]
      tauto
    rw [← hun, Finset.sum_union hdisj]
  rw [hsplit_q]
  have hB_le : ∑ q ∈ B, ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    have hpt : ∀ q ∈ B, ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ) ≤ 1 := by
      intro q hq
      have hqP : q.Prime := (mem_primeBin_iff.mp (mem_filter.mp hq).1).1
      have hqN : q ∣ N := (mem_filter.mp hq).2
      have hsub : P.filter (fun p => q ∣ (N - p) ∧ rough p) ⊆ {q} := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpP, hqdvd, _⟩
        have hpI := mem_Icc.mp (mem_filter.mp hpP).1
        have hpPr := (mem_filter.mp hpP).2
        have hqp : q ∣ p := by
          rcases hqN with ⟨a, ha⟩
          rcases hqdvd with ⟨b, hb⟩
          exact ⟨a - b, by rw [Nat.mul_sub_left_distrib, ← ha, ← hb, Nat.sub_sub_self (by omega)]⟩
        rcases (Nat.dvd_prime hpPr).mp hqp with hq1 | rfl
        · have := hqP.two_le; omega
        · exact mem_singleton_self q
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hBsub : B ⊆ N.primeFactors := fun q hq =>
      Nat.mem_primeFactors.mpr ⟨(mem_primeBin_iff.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2, by omega⟩
    calc ∑ q ∈ B, ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ)
        ≤ ∑ _q ∈ B, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = (B.card : ℝ) := by simp
      _ ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hBsub
      _ ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast primeFactors_card_le_log2 (by omega)
  have hA_split : ∑ q ∈ A, ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ) ≤
      (∑ q ∈ A, (((candPrimes N 1 0).filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ)) +
      (∑ q ∈ A, (((P \ candPrimes N 1 0).filter (fun p => q ∣ (N - p))).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hsub : P.filter (fun p => q ∣ (N - p) ∧ rough p) ⊆
        ((candPrimes N 1 0).filter (fun p => q ∣ (N - p) ∧ rough p)) ∪
        ((P \ candPrimes N 1 0).filter (fun p => q ∣ (N - p))) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, hqd, hhr⟩
      by_cases hC : p ∈ candPrimes N 1 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hC, hqd, hhr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpP, hC⟩, hqd⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hC_le : ∀ q ∈ A,
      (((candPrimes N 1 0).filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ) ≤
      sieveCount ((shiftedCand N 1 0).filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
        (siftPrimes N 1 ((N : ℝ) ^ αg)) := by
    intro q _
    rw [sieveCount_const_one]
    suffices hcard : ((candPrimes N 1 0).filter (fun p => q ∣ (N - p) ∧ rough p)).card ≤
        (((shiftedCand N 1 0).filter (fun m => q ∣ m)).filter
          (fun m => ∀ r ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ r ∣ m)).card by exact_mod_cast hcard
    refine Finset.card_le_card_of_injOn (fun p => N - p)
      (fun p hp => by
        simp only [Finset.mem_coe, mem_filter] at hp ⊢
        refine ⟨⟨mem_image.mpr ⟨p, hp.1, rfl⟩, hp.2.1⟩, fun r hr => ?_⟩
        rcases mem_filter.mp hr with ⟨hrz, hrP, _, _⟩
        exact hp.2.2 r hrP (mem_range.mp hrz))
      (fun p₁ hp₁ p₂ hp₂ heq => by
        dsimp only at heq
        have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp₁).1).1).2
        have h2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).2
        omega)
  have hdiff_le : ∑ q ∈ A, (((P \ candPrimes N 1 0).filter (fun p => q ∣ (N - p))).card : ℝ) ≤
      ((Nat.log 2 N : ℝ) + 1) * (Nat.log 2 N : ℝ) := by
    rw [chen_swap (P \ candPrimes N 1 0) A (fun q p => q ∣ (N - p))]
    have hinner : ∀ p ∈ P \ candPrimes N 1 0,
        ((A.filter (fun q => q ∣ (N - p))).card : ℝ) ≤ (Nat.log 2 N : ℝ) := by
      intro p hp
      have hpP := (mem_sdiff.mp hp).1
      have hpI := mem_Icc.mp (mem_filter.mp hpP).1
      have hsub : A.filter (fun q => q ∣ (N - p)) ⊆ (N - p).primeFactors := fun q hq =>
        Nat.mem_primeFactors.mpr ⟨(mem_primeBin_iff.mp (mem_filter.mp (mem_filter.mp hq).1).1).1,
          (mem_filter.mp hq).2, by omega⟩
      have hcard : (A.filter (fun q => q ∣ (N - p))).card ≤ Nat.log 2 N := by
        refine (Finset.card_le_card hsub).trans ?_
        by_cases h1 : N - p = 1
        · rw [h1]; simp
        · exact (primeFactors_card_le_log2 (by omega)).trans (Nat.log_mono_right (by omega))
      exact_mod_cast hcard
    have hPdiff : (P \ candPrimes N 1 0).card ≤ 1 + Nat.log 2 N := by
      have hsub : P \ candPrimes N 1 0 ⊆ {N - 1} ∪ N.primeFactors := by
        intro p hp
        rcases mem_sdiff.mp hp with ⟨hpP, hnotC⟩
        rcases mem_filter.mp hpP with ⟨hIcc, hpPr⟩
        have hI := mem_Icc.mp hIcc
        by_cases hlast : p = N - 1
        · exact mem_union_left _ (mem_singleton.mpr hlast)
        · refine mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpPr, ?_, by omega⟩)
          by_contra hndvd
          exact hnotC (mem_filter.mpr ⟨mem_Icc.mpr ⟨hI.1, by omega⟩, hpPr, Nat.mod_one p, hndvd⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (by simpa using Nat.add_le_add_left (primeFactors_card_le_log2 (by omega)) 1))
    calc ∑ p ∈ P \ candPrimes N 1 0, ((A.filter (fun q => q ∣ (N - p))).card : ℝ)
        ≤ ∑ _p ∈ P \ candPrimes N 1 0, (Nat.log 2 N : ℝ) := Finset.sum_le_sum hinner
      _ = ((P \ candPrimes N 1 0).card : ℝ) * (Nat.log 2 N : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ((1 + Nat.log 2 N : ℕ) : ℝ) * (Nat.log 2 N : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hPdiff) (Nat.cast_nonneg _)
      _ = ((Nat.log 2 N : ℝ) + 1) * (Nat.log 2 N : ℝ) := by push_cast; ring
  have hsumC : ∑ q ∈ A, (((candPrimes N 1 0).filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ) ≤
      ∑ q ∈ A, sieveCount ((shiftedCand N 1 0).filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
        (siftPrimes N 1 ((N : ℝ) ^ αg)) := Finset.sum_le_sum hC_le
  have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  nlinarith

set_option maxHeartbeats 2000000 in
private lemma s2_upper_bound :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let z := ⌈(N : ℝ) ^ ((1 : ℝ) / 10)⌉₊
      let y := ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊
      let P := (Finset.Icc 2 (N - 1)).filter Nat.Prime
      let rough := fun p : ℕ => ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (N - p)
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
        ((P.filter (fun p => q ∣ (N - p) ∧ rough p)).card : ℝ)) ≤
        (887 / 100 : ℝ) * mainScale N 1 := by
  obtain ⟨N_s, hNs4, hSieve⟩ := greaves_sieve_eval false (δ_k := 1 / 200) (by norm_num)
  obtain ⟨N_bv, hNbv4, hBV⟩ := bv_remainders_small
  let G : ℝ → ℝ → ℝ := fun _ u => (gKernel false (θg - u) + 1 / 200) / 2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      ({(0 : ℝ)} ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ)) := by
    have h1 : ContinuousOn (fun u : ℝ => gKernel false (θg - u)) (Set.Icc (1 / 10) (1 / 3)) :=
      (gKernel_continuousOn_Ioi false).comp (continuousOn_const.sub continuousOn_id)
        fun u hu => by unfold θg; simp; linarith [hu.2]
    exact (((h1.add continuousOn_const).div_const 2).comp continuousOn_snd fun p hp => hp.2)
  obtain ⟨N_m, hMert⟩ := primeBin_weighted_sum_uniform (a := 1 / 10) (b := 1 / 3)
    (by norm_num) (by norm_num) isCompact_singleton hG_cont 0 (1 / 200) (by norm_num)
  obtain ⟨N_log, hNlog4, hNlog⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / 4000) (α := 1 / 2) (by norm_num) (by norm_num) 4
  refine ⟨max 1024 (max N_s (max N_bv (max N_m N_log))), by omega, fun N hN hEven => ?_⟩
  dsimp only
  have hN1024 : 1024 ≤ N := (le_max_left _ _).trans hN
  have hNs : N_s ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNbv : N_bv ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNm : N_m ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hNlog_le : N_log ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hms_pos : 0 < mainScale N 1 := mainScale_pos (by omega) le_rfl
  have hstep_b := s2_le_coprime_sieveCount (by omega : 4 ≤ N)
  dsimp only [αg] at hstep_b
  have hq_bound : ∀ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
      sieveCount ((shiftedCand N 1 0).filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
        (siftPrimes N 1 ((N : ℝ) ^ αg)) ≤
      (gKernel false (θg - Real.log (q : ℝ) / Real.log (N : ℝ)) + 1 / 200) *
        mainScale N 1 / ((q : ℝ) - 1) + gRemSum N q := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqBin, hqndvd⟩
    have hqndvdN : ¬ q ∣ N := by simpa using hqndvd
    obtain ⟨hqP, hq_lo, hq_hi⟩ := mem_primeBin_iff.mp hqBin
    have hcopNq : Nat.Coprime N q := (hqP.coprime_iff_not_dvd.mpr hqndvdN).symm
    have hq_sift : ∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ p ∣ q := fun p hp hdiv => by
      have hpP : p.Prime := (mem_filter.mp hp).2.1
      have hplt : (p : ℝ) < (N : ℝ) ^ αg := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
      rcases (Nat.dvd_prime hqP).mp hdiv with hp1 | rfl
      · have := hpP.two_le; omega
      · unfold αg at hplt; linarith
    have hlog_mem := log_div_log_mem_Ico_of_mem_primeBin (by omega : 2 ≤ N) hqBin
    have hrem_lo : αg + 1 / 100 ≤ θg - Real.log (q : ℝ) / Real.log (N : ℝ) := by
      unfold αg θg; linarith [hlog_mem.2]
    have hrem_hi : θg - Real.log (q : ℝ) / Real.log (N : ℝ) ≤ θg := by
      linarith [hlog_mem.1]
    have hS := hSieve N q hNs hEven hqP.one_le hcopNq hq_sift hrem_lo hrem_hi
    simp only [Bool.false_eq_true, ↓reduceIte] at hS
    have htot : (q.totient : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rwa [htot] at hS
  have hsum_q :
      (1 / 2 : ℝ) * (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
        sieveCount ((shiftedCand N 1 0).filter (fun m => q ∣ m)) (fun _ => (1 : ℝ))
          (siftPrimes N 1 ((N : ℝ) ^ αg))) ≤
      (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
        (1 / ((q : ℝ) - 1)) * G 0 (Real.log (q : ℝ) / Real.log (N : ℝ))) * mainScale N 1 +
      (1 / 2 : ℝ) * (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3), gRemSum N q) := by
    have h1 := Finset.sum_le_sum hq_bound
    rw [Finset.sum_add_distrib] at h1
    have hrew : (1 / 2 : ℝ) * (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
        (gKernel false (θg - Real.log (q : ℝ) / Real.log (N : ℝ)) + 1 / 200) *
          mainScale N 1 / ((q : ℝ) - 1)) =
        (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
          (1 / ((q : ℝ) - 1)) * G 0 (Real.log (q : ℝ) / Real.log (N : ℝ))) * mainScale N 1 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [G]; ring
    linarith
  have hMert_N := (hMert N 1 ∅ 0 (Set.mem_singleton 0) hNm le_rfl (by omega) (by simp)).2
  simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] at hMert_N
  have hG_int_le : (∫ u in (1 / 10 : ℝ)..(1 / 3 : ℝ), (1 / u) * G 0 u) ≤ 885 / 100 := by
    have hG_eq : ∀ u : ℝ, (1 / u) * G 0 u =
        (1 / u) * (gKernel false (θg - u) / 2) + (1 / 400) * (1 / u) := fun u => by
      dsimp [G]; ring
    simp_rw [hG_eq]
    have hinv_cont : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc (1 / 10) (1 / 3)) := by
      refine continuousOn_const.div continuousOn_id ?_
      intro u hu
      have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
      exact hu_pos.ne'
    have hi1 : IntervalIntegrable (fun u : ℝ => (1 / u) * (gKernel false (θg - u) / 2))
        volume (1 / 10) (1 / 3) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      exact hinv_cont.mul
        (((gKernel_continuousOn_Ioi false).comp (continuousOn_const.sub continuousOn_id)
          fun u hu => by unfold θg; simp; linarith [hu.2]).div_const 2)
    have hi2 : IntervalIntegrable (fun u : ℝ => (1 / 400 : ℝ) * (1 / u)) volume (1 / 10) (1 / 3) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul hinv_cont
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hinv_int : ∫ u in (1 / 10 : ℝ)..(1 / 3 : ℝ), 1 / u = Real.log (10 / 3 : ℝ) := by
      have hderiv : ∀ u ∈ Set.uIcc (1 / 10 : ℝ) (1 / 3),
          HasDerivAt Real.log (1 / u) u := fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
        simpa [one_div] using Real.hasDerivAt_log hu_pos.ne'
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by norm_num)]
          exact hinv_cont)
      rw [hval, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlog103 : Real.log (10 / 3 : ℝ) ≤ 10 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith [gKernel_false_integral_le]
  have hsum_coeff : (∑ q ∈ primeBinCoprime N 1 (1 / 10) (1 / 3),
      (1 / ((q : ℝ) - 1)) * G 0 (Real.log (q : ℝ) / Real.log (N : ℝ))) ≤ 8855 / 1000 := by
    have := (abs_le.mp hMert_N).2
    linarith
  have hBV_q := (hBV N hNbv).2
  have hbound_sq : (1 / 2 : ℝ) * (((Nat.log 2 N : ℝ) + 2) ^ 2) ≤ (1 / 1000 : ℝ) * mainScale N 1 := by
    have hms : (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ mainScale N 1 := by
      simpa [mul_div_assoc] using SieveDirect.mainScale_ge_div (by omega : 2 ≤ N) le_rfl
    have hlog_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
      have h2 : (Real.exp 2) ≤ (N : ℝ) := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hsq : Real.exp 2 < 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        have hN9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 9 ≤ N)
        linarith
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 2) h2
    have hlog2N : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 := nat_log2_le_real_log_div (by omega : 2 ≤ N)
      have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hlog2N_nn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hsq1 : ((Nat.log 2 N : ℝ) + 2) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hlog4 := hNlog N hNlog_le
    have hdiv2 : (1 / 2 : ℝ) * (((Nat.log 2 N : ℝ) + 2) ^ 2) ≤
        (1 / 2000 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hN1024R : (32 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : ((32 : ℝ) ^ (2 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast (show 32 ^ 2 ≤ N by omega)
        calc (32 : ℝ) = ((32 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hNhalf2 : 32 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        have hsqN : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N))]; norm_num
        nlinarith
      calc (1 / 2 : ℝ) * (((Nat.log 2 N : ℝ) + 2) ^ 2) * (Real.log (N : ℝ)) ^ 2
          ≤ (1 / 2 : ℝ) * (9 * (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
        _ = (9 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (9 / 2 : ℝ) * ((1 / 4000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ ≤ (1 / 2000 : ℝ) * (N : ℝ) := by nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum_coeff hms_pos.le
  dsimp only [αg] at hsum_q
  linarith

set_option maxHeartbeats 2000000 in
theorem greaves_main_aux :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
        c * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
          (((Finset.Ico 2 N).filter (fun p : ℕ =>
              Nat.Prime p ∧
              (N - p).primeFactorsList.length ≤ 2 ∧
              (∀ q : ℕ, Nat.Prime q → q ∣ (N - p) → ((N : ℝ) ^ ((1 : ℝ) / 10)) ≤ (q : ℝ)))).card : ℝ) := by
  obtain ⟨N_s1, _, hS1⟩ := greaves_sieve_eval true (δ_k := 1 / 100) (by norm_num)
  obtain ⟨N_bv, _, hBV⟩ := bv_remainders_small
  obtain ⟨N_sq, _, hSq⟩ := s_sq_small
  obtain ⟨M_3, _, hS3⟩ := s3_upper_bound
  obtain ⟨N_s2, _, hS2⟩ := s2_upper_bound
  set N₀ : ℕ := max 16 (max N_s1 (max N_bv (max N_sq (max (2 * M_3) N_s2))))
  refine ⟨1 / 40, N₀, by norm_num, le_max_left _ _, fun N hN h2N => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNs1 : N_s1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNbv : N_bv ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNsq : N_sq ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN2M3 : 2 * M_3 ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hNs2 : N_s2 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  obtain ⟨M, rfl⟩ := h2N
  have hM3 : M_3 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hEven : Even (2 * M) := ⟨M, by ring⟩
  set z : ℕ := ⌈((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 10)⌉₊
  set y : ℕ := ⌈((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌉₊
  have hMy : 2 * M ≤ y ^ 3 := by
    have h1 : (((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ≤ (y : ℝ) := Nat.le_ceil _
    have h2 : (((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (y : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact_mod_cast h2
  have hsw := rough_p2_switching M z y hM2 hMy
  dsimp only [z, y] at hsw
  have h1_sieve := hS1 (2 * M) 1 hNs1 hEven le_rfl (Nat.coprime_one_right _)
    (fun p hp hdiv => by
      have hp2 := (Finset.mem_filter.mp hp).2.2.1
      have := Nat.le_of_dvd Nat.one_pos hdiv; omega)
    (by
      simp only [Nat.cast_one, Real.log_one, zero_div, sub_zero]
      unfold αg θg
      norm_num)
    (by simp only [Nat.cast_one, Real.log_one, zero_div, sub_zero, le_rfl])
  simp only [Nat.totient_one, Nat.cast_one, Real.log_one, zero_div, sub_zero, div_one,
    ↓reduceIte] at h1_sieve
  rw [show (shiftedCand (2 * M) 1 0).filter (fun m => 1 ∣ m) = shiftedCand (2 * M) 1 0 by
    ext m; simp] at h1_sieve
  have h1_count := s1_ge_sieveCount (by omega : 4 ≤ 2 * M) hEven
  dsimp only [αg] at h1_sieve h1_count
  have h1_kern := gKernel_true_ge
  have h1_rem := (hBV (2 * M) hNbv).1
  have h2_ub := hS2 (2 * M) hNs2 hEven
  dsimp only at h2_ub
  have h3_ub := hS3 M hM3
  dsimp only at h3_ub
  have hXeq : (2 * (M : ℝ)) = ((2 * M : ℕ) : ℝ) := by push_cast; ring
  simp only [hXeq] at h3_ub
  have hsq_ub := hSq (2 * M) hNsq
  dsimp only at hsq_ub
  have hms_pos : 0 < ChenCore.mainScale (2 * M) 1 :=
    SieveDirect.mainScale_pos (by omega) le_rfl
  have hms_ge : (1 / 2 : ℝ) * (((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2) ≤
      ChenCore.mainScale (2 * M) 1 := by
    simpa [mul_div_assoc] using SieveDirect.mainScale_ge_div (by omega : 2 ≤ 2 * M) le_rfl
  have hS1_lb : (1108 / 100 : ℝ) * ChenCore.mainScale (2 * M) 1 ≤
      ((((Finset.Icc 2 (2 * M - 1)).filter Nat.Prime).filter
        (fun p : ℕ => ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (2 * M - p))).card : ℝ) := by
    have hmul : (1109 / 100 : ℝ) * ChenCore.mainScale (2 * M) 1 ≤
        (gKernel true θg - 1 / 100) * ChenCore.mainScale (2 * M) 1 :=
      mul_le_mul_of_nonneg_right (by linarith) hms_pos.le
    dsimp only [z]
    linarith
  have hcomb : (6 / 100 : ℝ) * ChenCore.mainScale (2 * M) 1 ≤
      ((((Finset.Icc 2 (2 * M - 1)).filter Nat.Prime).filter
        (fun p : ℕ => (2 * M - p).primeFactorsList.length ≤ 2 ∧
          ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (2 * M - p))).card : ℝ) := by
    dsimp only [z] at hS1_lb ⊢
    linarith
  have hfinal_lb : (1 / 40 : ℝ) * ((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 ≤
      ((((Finset.Icc 2 (2 * M - 1)).filter Nat.Prime).filter
        (fun p : ℕ => (2 * M - p).primeFactorsList.length ≤ 2 ∧
          ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ (2 * M - p))).card : ℝ) := by
    have hnn : 0 ≤ ((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 := by positivity
    have h1 : (1 / 40 : ℝ) * ((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 ≤
        (6 / 100 : ℝ) * ((1 / 2 : ℝ) * (((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2)) := by
      have : (1 / 40 : ℝ) * ((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 =
          (1 / 40 : ℝ) * (((2 * M : ℕ) : ℝ) / (Real.log ((2 * M : ℕ) : ℝ)) ^ 2) := by ring
      rw [this]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hms_ge (by norm_num : (0 : ℝ) ≤ 6 / 100)]
  refine hfinal_lb.trans ?_
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
  rcases Finset.mem_filter.mp hp with ⟨hpP, hlen, hrough⟩
  rcases Finset.mem_filter.mp hpP with ⟨hIcc, hpPr⟩
  have hI := Finset.mem_Icc.mp hIcc
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hI.1, by omega⟩, hpPr, hlen, ?_⟩
  intro q hq hqdvd
  have hqz : z ≤ q := by
    by_contra hlt
    exact hrough q hq (Nat.lt_of_not_ge hlt) hqdvd
  exact (Nat.le_ceil _).trans (by exact_mod_cast hqz)

end

end Conjectures.Goldbach.Greaves1982WeightedSieveRoughP2GoldbachAux

theorem Conjectures.Goldbach.Greaves1982WeightedSieveRoughP2Goldbach : (letI := Classical.propDecidable;
∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 16 ≤ N₀ ∧
  ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
    c * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
      (((Finset.Ico 2 N).filter (fun p : ℕ =>
          Nat.Prime p ∧
          (N - p).primeFactorsList.length ≤ 2 ∧
          (∀ q : ℕ, Nat.Prime q → q ∣ (N - p) → ((N : ℝ) ^ ((1 : ℝ) / 10)) ≤ (q : ℝ)))).card : ℝ)) := by
  classical
  obtain ⟨c, N₀, hc, hN₀, hbd⟩ :=
    Conjectures.Goldbach.Greaves1982WeightedSieveRoughP2GoldbachAux.greaves_main_aux
  refine ⟨c, N₀, hc, hN₀, fun N hN h2N => ?_⟩
  convert hbd N hN h2N using 2
  congr 1
  exact Finset.filter_congr_decidable _ _ _
