import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.Moment

/-!
Fourth moment of a sum over squares, with a logarithmic loss only
(adapted from the verified module `KcDeviationPrescribedWindowPrimeSize.Basics`).
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

namespace FM

/-- Additive character `e(t) = exp(2 π i t)`. -/
def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma integral_e_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, e ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  have h := KcNPS.coef_int k
  unfold e
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase at h
  exact h

lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x :=
  intervalIntegral.integral_finsetSum h

lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
      have hsub : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [hcast]; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
      have hle : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by linarith
      have hlog := Real.log_le_log (div_pos hmpos hm1pos) hle
      rw [Real.log_exp, Real.log_div hmpos.ne' hm1pos.ne'] at hlog
      linarith
    linarith


set_option maxHeartbeats 600000 in
lemma fourth_moment_squares (B : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hB : B ⊆ Finset.Icc 1 N) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∫ α in (0 : ℝ)..1,
      ‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 ≤
      9 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) := by
  classical
  -- Step 1: Orthogonality identifies the 4th moment with the number of quadruples a^2 + b^2 = c^2 + d^2 in B^4
  let Qset : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2
  have hmom_eq :
      ∫ α in (0 : ℝ)..1, ‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 =
      (Qset.card : ℝ) := by
    have hceq :
        (((∫ α in (0 : ℝ)..1, ‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 : ℝ) : ℂ)) =
        (Qset.card : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      have hpt : ∀ α : ℝ,
          ((‖∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ ^ 4 : ℝ) : ℂ) =
          ∑ q ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
            e (((sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * α) := by
        intro α
        let S : ℂ := ∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)
        have h4 : ((‖S‖ ^ 4 : ℝ) : ℂ) = (S * S) * starRingEnd ℂ (S * S) := by
          rw [show (‖S‖ ^ 4 : ℝ) = ‖S * S‖ ^ 2 by rw [norm_mul]; ring,
            Complex.ofReal_pow, ← Complex.mul_conj']
        rw [h4]
        have hSS : S * S = ∑ p ∈ B ×ˢ B, e (((sgn * ((2 * (p.1 ^ 2 + p.2 ^ 2) : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
          dsimp only [S]
          rw [Finset.sum_mul, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← e_add]; congr 1; push_cast; ring
        rw [hSS, map_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [← e_neg, ← e_add]; congr 1; push_cast; ring
      simp_rw [hpt]
      have hint : ∀ q ∈ (B ×ˢ B) ×ˢ (B ×ˢ B), IntervalIntegrable
          (fun α : ℝ => e (((sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * α))
          volume 0 1 := fun _ _ =>
        (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral_sum_finset _ _ 0 1 hint]
      simp_rw [integral_e_int]
      have hiff : ∀ q : (ℕ × ℕ) × (ℕ × ℕ),
          (sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) = 0) ↔
          q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 := by
        intro q
        rcases hsgn with rfl | rfl <;> omega
      have hsum_flt : ∑ q ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
          (if sgn * (2 * ((q.1.1 ^ 2 + q.1.2 ^ 2 : ℕ) : ℤ) - 2 * ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℤ)) = 0
            then (1 : ℂ) else 0) = (Qset.card : ℂ) := by
        rw [Finset.sum_congr rfl fun q _ => by rw [if_congr (hiff q) rfl rfl]]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hsum_flt
    have hre := congrArg Complex.re hceq
    simpa using hre
  rw [hmom_eq]
  -- Step 2: Partition Qset into diagonal (a = c) and off-diagonal (a > c or a < c)
  let Qdiag := Qset.filter fun q => q.1.1 = q.2.1
  let Qgt := Qset.filter fun q => q.2.1 < q.1.1
  let Qlt := Qset.filter fun q => q.1.1 < q.2.1
  have hcard_split : Qset.card ≤ Qdiag.card + Qgt.card + Qlt.card := by
    have hsub : Qset ⊆ (Qdiag ∪ Qgt) ∪ Qlt := by
      intro q hq
      simp only [Qdiag, Qgt, Qlt, Finset.mem_union, Finset.mem_filter]
      rcases lt_trichotomy q.1.1 q.2.1 with h | h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdiag_le : Qdiag.card ≤ N ^ 2 := by
    have hinj : Qdiag.card = (Qdiag.image fun q => (q.1.1, q.1.2)).card := by
      symm; refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have he1 := (Finset.mem_filter.mp h1.1).2
      have he2 := (Finset.mem_filter.mp h2.1).2
      have hp := Prod.mk.inj heq
      have hbd1 : q₁.1.2 = q₁.2.2 := by
        have : q₁.1.2 ^ 2 = q₁.2.2 ^ 2 := by rw [h1.2] at he1; omega
        nlinarith
      have hbd2 : q₂.1.2 = q₂.2.2 := by
        have : q₂.1.2 ^ 2 = q₂.2.2 ^ 2 := by rw [h2.2] at he2; omega
        nlinarith
      exact Prod.ext (Prod.ext hp.1 hp.2) (Prod.ext (by omega) (by omega))
    rw [hinj]
    have hsub : Qdiag.image (fun q => (q.1.1, q.1.2)) ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqB := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      exact Finset.mem_product.mpr ⟨hB hqB.1, hB hqB.2⟩
    calc (Qdiag.image fun q => (q.1.1, q.1.2)).card
        ≤ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N ^ 2 := by simp [sq]
  have hlt_eq_gt : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) (fun q hq => ?_)
      (fun a _ b _ h => by cases a; cases b; simp at h; simp [h])
      (fun q hq => ⟨(q.2, q.1), ?_, rfl⟩)
    · have hqf := Finset.mem_filter.mp hq
      have hqQ := Finset.mem_filter.mp hqf.1
      have hqp := Finset.mem_product.mp hqQ.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqp.2, hqp.1⟩, hqQ.2.symm⟩, hqf.2⟩
    · have hqf := Finset.mem_filter.mp hq
      have hqQ := Finset.mem_filter.mp hqf.1
      have hqp := Finset.mem_product.mp hqQ.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqp.2, hqp.1⟩, hqQ.2.symm⟩, hqf.2⟩
  -- Step 3: Inject Qgt into (x, y, g, k) with 1 ≤ x, y ≤ N, 1 ≤ g ≤ N/max(x,y), 1 ≤ k ≤ 2N/max(x,y)
  let fiber (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
    Finset.Icc 1 (N / max p.1 p.2) ×ˢ Finset.Icc 1 (2 * N / max p.1 p.2)
  let T : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).sigma fiber
  let φ : ((ℕ × ℕ) × (ℕ × ℕ)) → (Σ _ : ℕ × ℕ, ℕ × ℕ) := fun q =>
    let u := q.1.1 - q.2.1
    let w := q.2.2 - q.1.2
    let g := Nat.gcd u w
    let x := u / g
    let y := w / g
    ⟨(x, y), (g, (q.1.1 + q.2.1) / y)⟩
  have hgt_le_T : Qgt.card ≤ T.card := by
    have hinj : Set.InjOn φ (Qgt : Set _) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have he1 := (Finset.mem_filter.mp h1.1).2
      have he2 := (Finset.mem_filter.mp h2.1).2
      have hd1 : q₁.1.2 < q₁.2.2 := by nlinarith [h1.2]
      have hd2 : q₂.1.2 < q₂.2.2 := by nlinarith [h2.2]
      have hrec : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q.2.1 < q.1.1 → q.1.2 < q.2.2 →
          q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 →
          let u := q.1.1 - q.2.1
          let w := q.2.2 - q.1.2
          let g := Nat.gcd u w
          let x := u / g
          let y := w / g
          let k := (q.1.1 + q.2.1) / y
          q.1.1 - q.2.1 = g * x ∧ q.2.2 - q.1.2 = g * y ∧
          q.1.1 + q.2.1 = k * y ∧ q.2.2 + q.1.2 = k * x := by
        intro q ha hb heq'
        dsimp only
        set u := q.1.1 - q.2.1
        set w := q.2.2 - q.1.2
        set g := Nat.gcd u w
        set x := u / g
        set y := w / g
        have hu1 : 1 ≤ u := by omega
        have hw1 : 1 ≤ w := by omega
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left w hu1
        have hgu : g ∣ u := Nat.gcd_dvd_left u w
        have hgw : g ∣ w := Nat.gcd_dvd_right u w
        have hgx : g * x = u := Nat.mul_div_cancel' hgu
        have hgy : g * y = w := Nat.mul_div_cancel' hgw
        have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg1
        have hdiff_eq : u * (q.1.1 + q.2.1) = w * (q.2.2 + q.1.2) := by
          have h1' : u * (q.1.1 + q.2.1) + q.2.1 ^ 2 = q.1.1 ^ 2 := by
            dsimp only [u]; zify [ha.le]; ring
          have h2' : w * (q.2.2 + q.1.2) + q.1.2 ^ 2 = q.2.2 ^ 2 := by
            dsimp only [w]; zify [hb.le]; ring
          omega
        have hxy_eq : x * (q.1.1 + q.2.1) = y * (q.2.2 + q.1.2) := by
          have : g * (x * (q.1.1 + q.2.1)) = g * (y * (q.2.2 + q.1.2)) := by
            calc g * (x * (q.1.1 + q.2.1)) = (g * x) * (q.1.1 + q.2.1) := by ring
              _ = u * (q.1.1 + q.2.1) := by rw [hgx]
              _ = w * (q.2.2 + q.1.2) := hdiff_eq
              _ = (g * y) * (q.2.2 + q.1.2) := by rw [hgy]
              _ = g * (y * (q.2.2 + q.1.2)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hg1 this
        have hydvd : y ∣ q.1.1 + q.2.1 := hcop.symm.dvd_of_dvd_mul_left ⟨q.2.2 + q.1.2, hxy_eq⟩
        have hy1 : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd hw1 hgw) hg1
        have hky : (q.1.1 + q.2.1) / y * y = q.1.1 + q.2.1 := Nat.div_mul_cancel hydvd
        have hkx : (q.1.1 + q.2.1) / y * x = q.2.2 + q.1.2 := by
          have : y * ((q.1.1 + q.2.1) / y * x) = y * (q.2.2 + q.1.2) := by
            calc y * ((q.1.1 + q.2.1) / y * x) = x * ((q.1.1 + q.2.1) / y * y) := by ring
              _ = x * (q.1.1 + q.2.1) := by rw [hky]
              _ = y * (q.2.2 + q.1.2) := hxy_eq
          exact Nat.eq_of_mul_eq_mul_left hy1 this
        exact ⟨hgx.symm, hgy.symm, hky.symm, hkx.symm⟩
      have hr1 := hrec q₁ h1.2 hd1 he1
      have hr2 := hrec q₂ h2.2 hd2 he2
      have hfst := congrArg Sigma.fst heq
      have hsnd := eq_of_heq (Sigma.mk.inj heq).2
      dsimp only [φ] at hfst hsnd
      have hxy := Prod.mk.inj hfst
      have hgk := Prod.mk.inj hsnd
      have ha_sub : q₁.1.1 - q₁.2.1 = q₂.1.1 - q₂.2.1 := by rw [hr1.1, hr2.1, hxy.1, hgk.1]
      have ha_add : q₁.1.1 + q₁.2.1 = q₂.1.1 + q₂.2.1 := by rw [hr1.2.2.1, hr2.2.2.1, hgk.2, hxy.2]
      have hb_sub : q₁.2.2 - q₁.1.2 = q₂.2.2 - q₂.1.2 := by rw [hr1.2.1, hr2.2.1, hxy.2, hgk.1]
      have hb_add : q₁.2.2 + q₁.1.2 = q₂.2.2 + q₂.1.2 := by rw [hr1.2.2.2, hr2.2.2.2, hgk.2, hxy.1]
      exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))
    have hmaps : Qgt.image φ ⊆ T := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hqf := Finset.mem_filter.mp hq
      have hqQ := Finset.mem_filter.mp hqf.1
      have hqp := Finset.mem_product.mp hqQ.1
      have ha1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.1).1)
      have hb1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.1).2)
      have hc1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.2).1)
      have hd1 := Finset.mem_Icc.mp (hB (Finset.mem_product.mp hqp.2).2)
      have hdb : q.1.2 < q.2.2 := by nlinarith [hqf.2, hqQ.2]
      dsimp only [φ, T, fiber]
      set u := q.1.1 - q.2.1
      set w := q.2.2 - q.1.2
      set g := Nat.gcd u w
      set x := u / g
      set y := w / g
      have hu1 : 1 ≤ u := by omega
      have hw1 : 1 ≤ w := by omega
      have huN : u ≤ N := by omega
      have hwN : w ≤ N := by omega
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left w hu1
      have hgu : g ∣ u := Nat.gcd_dvd_left u w
      have hgw : g ∣ w := Nat.gcd_dvd_right u w
      have hgx : g * x = u := Nat.mul_div_cancel' hgu
      have hgy : g * y = w := Nat.mul_div_cancel' hgw
      have hx1 : 1 ≤ x := Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg1
      have hy1 : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd hw1 hgw) hg1
      have hxN : x ≤ N := (Nat.div_le_self u g).trans huN
      have hyN : y ≤ N := (Nat.div_le_self w g).trans hwN
      have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg1
      have hdiff_eq : u * (q.1.1 + q.2.1) = w * (q.2.2 + q.1.2) := by
        have h1' : u * (q.1.1 + q.2.1) + q.2.1 ^ 2 = q.1.1 ^ 2 := by dsimp only [u]; zify [hqf.2.le]; ring
        have h2' : w * (q.2.2 + q.1.2) + q.1.2 ^ 2 = q.2.2 ^ 2 := by dsimp only [w]; zify [hdb.le]; ring
        omega
      have hxy_eq : x * (q.1.1 + q.2.1) = y * (q.2.2 + q.1.2) := by
        have : g * (x * (q.1.1 + q.2.1)) = g * (y * (q.2.2 + q.1.2)) := by
          calc g * (x * (q.1.1 + q.2.1)) = (g * x) * (q.1.1 + q.2.1) := by ring
            _ = u * (q.1.1 + q.2.1) := by rw [hgx]
            _ = w * (q.2.2 + q.1.2) := hdiff_eq
            _ = (g * y) * (q.2.2 + q.1.2) := by rw [hgy]
            _ = g * (y * (q.2.2 + q.1.2)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg1 this
      have hydvd : y ∣ q.1.1 + q.2.1 := hcop.symm.dvd_of_dvd_mul_left ⟨q.2.2 + q.1.2, hxy_eq⟩
      have hky : (q.1.1 + q.2.1) / y * y = q.1.1 + q.2.1 := Nat.div_mul_cancel hydvd
      have hkx : (q.1.1 + q.2.1) / y * x = q.2.2 + q.1.2 := by
        have : y * ((q.1.1 + q.2.1) / y * x) = y * (q.2.2 + q.1.2) := by
          calc y * ((q.1.1 + q.2.1) / y * x) = x * ((q.1.1 + q.2.1) / y * y) := by ring
            _ = x * (q.1.1 + q.2.1) := by rw [hky]
            _ = y * (q.2.2 + q.1.2) := hxy_eq
        exact Nat.eq_of_mul_eq_mul_left hy1 this
      have hk1 : 1 ≤ (q.1.1 + q.2.1) / y := Nat.div_pos (Nat.le_of_dvd (by omega) hydvd) hy1
      have hg_max : g ≤ N / max x y := by
        refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
        rcases le_total x y with hle | hle
        · rw [max_eq_right hle, hgy]; exact hwN
        · rw [max_eq_left hle, hgx]; exact huN
      have hk_max : (q.1.1 + q.2.1) / y ≤ 2 * N / max x y := by
        refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
        rcases le_total x y with hle | hle
        · rw [max_eq_right hle, hky]; omega
        · rw [max_eq_left hle, hkx]; omega
      exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, Finset.mem_Icc.mpr ⟨hy1, hyN⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hg_max⟩, Finset.mem_Icc.mpr ⟨hk1, hk_max⟩⟩⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hmaps
  -- Step 4: Bound T.card ≤ 4 * N^2 * (1 + log N) by grouping (x, y) by m = max(x, y)
  have hT_le : (T.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) := by
    have hT_eq : (T.card : ℝ) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (((N / max p.1 p.2) : ℕ) : ℝ) * (((2 * N / max p.1 p.2) : ℕ) : ℝ) := by
      dsimp only [T, fiber]
      rw [Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [hT_eq]
    have hpt : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        (((N / max p.1 p.2) : ℕ) : ℝ) * (((2 * N / max p.1 p.2) : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ 2 / ((max p.1 p.2 : ℕ) : ℝ) ^ 2 := by
      intro p hp
      have hm1 : 1 ≤ max p.1 p.2 := le_trans (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1 (le_max_left _ _)
      have hmpos : (0 : ℝ) < ((max p.1 p.2 : ℕ) : ℝ) := by exact_mod_cast hm1
      have h1 : (((N / max p.1 p.2) : ℕ) : ℝ) ≤ (N : ℝ) / ((max p.1 p.2 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hmpos]; exact_mod_cast Nat.div_mul_le_self N (max p.1 p.2)
      have h2 : (((2 * N / max p.1 p.2) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / ((max p.1 p.2 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hmpos]
        have hmul := Nat.div_mul_le_self (2 * N) (max p.1 p.2)
        have hR : ((2 * N / max p.1 p.2 * max p.1 p.2 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hmul
        simpa [Nat.cast_mul] using hR
      calc _ ≤ ((N : ℝ) / ((max p.1 p.2 : ℕ) : ℝ)) * ((2 * (N : ℝ)) / ((max p.1 p.2 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 / ((max p.1 p.2 : ℕ) : ℝ) ^ 2 := by ring
    have hsum1 := Finset.sum_le_sum hpt
    have hfib :
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (2 * (N : ℝ) ^ 2 / ((max p.1 p.2 : ℕ) : ℝ) ^ 2) =
        ∑ m ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m)).card : ℝ) *
            (2 * (N : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => max p.1 p.2) (t := Finset.Icc 1 N)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
          Finset.sum_const, nsmul_eq_mul]
      · intro p hp
        have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_Icc.mpr ⟨le_trans h1.1 (le_max_left _ _), max_le h1.2 h2.2⟩
    have hcard_m : ∀ m ∈ Finset.Icc 1 N,
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m)).card : ℝ) ≤ 2 * (m : ℝ) := by
      intro m _
      have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m) ⊆
          ({m} ×ˢ Finset.Icc 1 m) ∪ (Finset.Icc 1 m ×ˢ {m}) := by
        intro p hp
        have hmax := (Finset.mem_filter.mp hp).2
        have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
        have hp2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_Icc]
        rcases le_total p.1 p.2 with hle | hle
        · rw [max_eq_right hle] at hmax; exact Or.inr ⟨⟨hp1, by omega⟩, hmax⟩
        · rw [max_eq_left hle] at hmax; exact Or.inl ⟨hmax, ⟨hp2, by omega⟩⟩
      have hle : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => max p.1 p.2 = m)).card ≤ 2 * m := by
        calc _ ≤ (({m} ×ˢ Finset.Icc 1 m) ∪ (Finset.Icc 1 m ×ˢ {m})).card := Finset.card_le_card hsub
          _ ≤ ({m} ×ˢ Finset.Icc 1 m).card + (Finset.Icc 1 m ×ˢ {m}).card := Finset.card_union_le _ _
          _ = 2 * m := by simp; omega
      exact_mod_cast hle
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N, (2 * (m : ℝ)) * (2 * (N : ℝ) ^ 2 / (m : ℝ) ^ 2) :=
            (hsum1.trans_eq hfib).trans (Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_right (hcard_m m hm) (by positivity))
      _ = 4 * (N : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega)
            field_simp [hmpos]; ring
      _ ≤ 4 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hN) (by positivity)
  have hcast : (Qset.card : ℝ) ≤ (Qdiag.card : ℝ) + (Qgt.card : ℝ) + (Qlt.card : ℝ) := by exact_mod_cast hcard_split
  have hdiagR : (Qdiag.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hdiag_le
  have hgtR : (Qgt.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hgt_le_T
  have hltR : (Qlt.card : ℝ) = (Qgt.card : ℝ) := by exact_mod_cast hlt_eq_gt
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  nlinarith only [hcast, hdiagR, hgtR, hltR, hT_le, hlog_nn, sq_nonneg (N : ℝ)]


end FM

end KcSqrtPair
