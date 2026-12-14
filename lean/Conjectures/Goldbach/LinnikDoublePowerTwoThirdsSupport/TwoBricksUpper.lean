import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoBricks
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRosserWeight
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost

/- TwoRosserBox -/
section

/-! Applying the upper Rosser sieve to a signed shift of a prime box.
The wheel class and the divisibility test can be joined into a single
reduced class. All relevant moduli have prime factors below the box. -/

open Finset Dyadic2k.RI Lin2.Bricks
namespace Lin2.Rosser

private theorem neg_unit {d : ℕ} {Δ : ℤ} (hd : d.Coprime Δ.natAbs) :
    IsUnit (-(Δ : ZMod d)) := by
  have h := (ZMod.isUnit_iff_coprime _ _).mpr hd.symm
  apply IsUnit.neg
  rcases Int.natAbs_eq Δ with ht | ht
  · rw [ht, Int.cast_natCast]
    exact h
  · rw [ht, Int.cast_neg, Int.cast_natCast]
    exact h.neg

private theorem joint_class {H d : ℕ} {a : ZMod H} {Δ : ℤ} (ha : IsUnit a)
    (hd : d.Coprime (H * Δ.natAbs)) :
    ∃ c : ZMod (H * d), IsUnit c ∧ ∀ n : ℕ,
      ((n : ZMod H) = a ∧ (d : ℤ) ∣ (n : ℤ) + Δ) ↔ (n : ZMod (H * d)) = c := by
  obtain ⟨hh, hΔ⟩ := Nat.coprime_mul_iff_right.mp hd
  let e := ZMod.chineseRemainder hh.symm
  have hu : IsUnit (a, -(Δ : ZMod d)) := Prod.isUnit_iff.mpr ⟨ha, neg_unit hΔ⟩
  refine ⟨e.symm (a, -(Δ : ZMod d)), hu.map e.symm, fun n => ?_⟩
  rw [e.eq_symm_apply, map_natCast, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast, eq_neg_iff_add_eq_zero]

private theorem box_coprime {H z d r : ℕ} [NeZero H] {lo hi p : Fin r → ℕ}
    (hlo : ∀ i, H < lo i) (hz : ∀ i, z < lo i) (hp : p ∈ box lo hi)
    (hd : 0 < d) (hpf : ∀ q ∈ d.primeFactors, q ≤ z) :
    (∏ i, p i).Coprime (H * d) := by
  refine Nat.coprime_prod_left_iff.mpr ?_
  intro i _
  obtain ⟨hlt, _, hpr⟩ := mem_box.mp hp i
  refine Nat.coprime_mul_iff_right.mpr ⟨hpr.coprime_iff_not_dvd.mpr ?_,
    hpr.coprime_iff_not_dvd.mpr ?_⟩
  · intro hv
    exact (not_le.mpr ((hlo i).trans_le hlt)) (Nat.le_of_dvd (NeZero.pos H) hv)
  · intro hv
    exact (not_le.mpr ((hz i).trans_le hlt))
      (hpf _ (Nat.mem_primeFactors.mpr ⟨hpr, hv, hd.ne'⟩))

private theorem add_error {w S T E : ℝ} (hw : |w| ≤ 1) (h : |S - T| ≤ E) :
    w * S ≤ w * T + E := by
  rw [← sub_le_iff_le_add', ← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans h)

/-- Taking a gcd with the factorial preserves every divisibility test up to
the sieve level and gives a positive argument even at the zero shift value. -/
private theorem signed_pointwise {B z D : ℕ} (he : 2 ∣ B) (hz : z < D) (hD : 1 < D)
    (x : ℤ) :
    (if ∀ p ∈ allowed B z, ¬ (p : ℤ) ∣ x then (1 : ℝ) else 0) ≤
      ∑ d ∈ oddModuli D, if (d : ℤ) ∣ x then weight B z D d else 0 := by
  let m := x.natAbs.gcd D.factorial
  have hm : 0 < m := Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos D)
  have heq {d : ℕ} (hd : 0 < d) (hle : d ≤ D) : d ∣ m ↔ (d : ℤ) ∣ x := by
    unfold m
    rw [Int.natCast_dvd, Nat.dvd_gcd_iff, and_iff_left (Nat.dvd_factorial hd hle)]
  have hp : (∀ p ∈ allowed B z, ¬ p ∣ m) ↔ (∀ p ∈ allowed B z, ¬ (p : ℤ) ∣ x) := by
    refine forall_congr' fun p => forall_congr' fun hp => not_congr ?_
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact heq h₁ (h₂.trans hz.le)
  simp only [← hp]
  refine (pointwise he hz hD hm).trans_eq (sum_congr rfl ?_)
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hd).1
  simp only [heq h₁ h₂]

private theorem expand {B z D H r : ℕ} (he : 2 ∣ B) (hz : z < D) (hD : 1 < D)
    {lo hi : Fin r → ℕ} (hl : ∀ i, 2 ≤ lo i) (a : ZMod H) (Δ : ℤ) :
    (∑ p ∈ (box lo hi).filter (fun p =>
      ((∏ i, p i : ℕ) : ZMod H) = a ∧
      ∀ q ∈ allowed B z, ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ), wt lo p) ≤
    ∑ d ∈ oddModuli D, weight B z D d *
      ∑ p ∈ (box lo hi).filter (fun p =>
        ((∏ i, p i : ℕ) : ZMod H) = a ∧ (d : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ), wt lo p := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm (s := oddModuli D)]
  refine sum_le_sum fun p hp => ?_
  by_cases h : ((∏ i, p i : ℕ) : ZMod H) = a
  · simp only [h, true_and]
    have hw := zero_le_one.trans (one_le_wt hl hp)
    simpa only [sum_mul, ite_mul, mul_ite, zero_mul, one_mul, mul_zero] using
      mul_le_mul_of_nonneg_right (signed_pointwise he hz hD (((∏ i, p i : ℕ) : ℤ) + Δ)) hw
  · simp only [h, false_and, ite_false, mul_zero, sum_const_zero, le_refl]

theorem box_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N H D z r : ℕ} [NeZero H],
      2 ≤ N → 2 ∣ H → 1 < D → z < D → H * D ≤ N →
      ∀ (lo hi : Fin r → ℕ), (∀ i, H < lo i) → (∀ i, z < lo i) →
      (∏ i, hi i) ≤ N →
      ∀ (a : ZMod H), IsUnit a → ∀ Δ : ℤ,
      let P := allowed (H * Δ.natAbs) z
      (∑ p ∈ (box lo hi).filter (fun p =>
        ((∏ i, p i : ℕ) : ZMod H) = a ∧
        ∀ q ∈ P, ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ), wt lo p) ≤
        (oddTotientMass D (rosserArithmeticWeight P D true) / (H.totient : ℝ)) *
          (∑ p ∈ box lo hi, wt lo p) +
        (D : ℝ) * (Real.sqrt N * (C * Real.log (2 * (N:ℝ)^2)^2)^r) := by
  obtain ⟨C, hC, hprog⟩ := progression
  refine ⟨C,hC,?_⟩
  intro N H D z r _ hN hH hD hz hHD lo hi hlo hzl hhi a ha Δ
  let B := H * Δ.natAbs
  let E := Real.sqrt N * (C * Real.log (2 * (N : ℝ)^2)^2)^r
  let W := ∑ p ∈ box lo hi, wt lo p
  have he : 2 ∣ B := dvd_mul_of_dvd_left hH _
  have hH₂ := Nat.le_of_dvd (NeZero.pos H) hH
  have h₃ : ∀ i, 3 ≤ lo i := fun i => Nat.lt_of_le_of_lt hH₂ (hlo i)
  have hE : 0 ≤ E := by
    have hc := zero_lt_one.trans_le hC
    unfold E
    positivity
  refine (expand he hz hD (fun i => hH₂.trans (hlo i).le) a Δ).trans ?_
  calc
    _ ≤ ∑ d ∈ oddModuli D, ((weight B z D d / d.totient) / H.totient * W + E) := by
      refine sum_le_sum fun d _ => ?_
      by_cases hw : weight B z D d = 0
      · simpa only [hw, zero_mul, zero_div, zero_add] using hE
      obtain ⟨hd, _, hlt, _, hcop, hpf⟩ := support he hw
      have hq : H * d ≤ N := (Nat.mul_le_mul_left H hlt.le).trans hHD
      let : NeZero d := ⟨hd.ne'⟩
      obtain ⟨c, hc, hcrt⟩ := joint_class (Δ := Δ) ha hcop
      have h := hprog hN hq lo hi h₃ hhi
        (fun _ hp => box_coprime hlo hzl hp hd hpf) c hc
      have hφ : (H * d).totient = H.totient * d.totient :=
        Nat.totient_mul (Nat.coprime_mul_iff_right.mp hcop).1.symm
      rw [hφ, Nat.cast_mul] at h
      simp only [hcrt]
      refine (add_error (abs_weight B z D d) h).trans_eq ?_
      unfold W E
      ring
    _ ≤ _ := by
      have hc : (oddModuli D).card ≤ D := by
        unfold oddModuli
        exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hE)

end Lin2.Rosser

end

/- TwoBricksUpper -/
section

/-! Counting sifted tuples with a sharp product bound. -/

open Finset Dyadic2k.RI Lin2.Rosser

namespace Lin2.Bricks

private theorem error_le {N : ℕ} (hN : 2 ≤ N) {c C : ℝ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    (r D : ℕ) :
    (c * Real.log N)^r * ((D : ℝ) *
      (Real.sqrt ((2*N:ℕ):ℝ) * (C * Real.log (2 * ((2*N:ℕ):ℝ)^2)^2)^r)) ≤
      max 1 (Real.sqrt 2 * (25*c*C)^r) * D * Real.sqrt N * Real.log N ^ (3*r) := by
  have hc₀ := zero_lt_one.trans_le hc
  have hC₀ := zero_lt_one.trans_le hC
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hn
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hx : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog' : Real.log (2 * (2 * (N:ℝ))^2) ≤ 5 * Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hn₀.ne']
    push_cast
    linarith
  have hz : 0 ≤ Real.log (2 * (2 * (N:ℝ))^2) :=
    Real.log_nonneg (by nlinarith)
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (c * Real.log N)^r * ((D : ℝ) *
        (Real.sqrt 2 * Real.sqrt N * (C * (5 * Real.log N)^2)^r)) := by gcongr
    _ = (Real.sqrt 2 * (25*c*C)^r) * D * Real.sqrt N * Real.log N ^ (3*r) := by
      rw [pow_mul]
      simp only [mul_pow]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

theorem upper {r : ℕ} {u : ℝ} (hu : 1 < u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N H D z : ℕ} [NeZero H],
      2 ≤ N → 2 ∣ H → 1 < D → z < D → H * D ≤ 2*N →
      ∀ (a : ZMod H), IsUnit a → ∀ Δ : ℤ,
      ∀ (S U : Finset (Fin r → ℕ)),
      (∀ p ∈ S, (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ H < p i ∧ z < p i) →
      (∀ p : Fin r → ℕ, (∏ i, (p i : ℝ)) ≤ u*N →
        (∀ i, (p i).Prime ∧ ∃ x ∈ S, ∃ y ∈ S, x i ≤ p i ∧ p i ≤ y i) → p ∈ U) →
      let P := allowed (H * Δ.natAbs) z
      ∀ A : ℝ, 0 ≤ A →
        oddTotientMass D (rosserArithmeticWeight P D true) / (H.totient : ℝ) ≤ A →
      ((S.filter (fun p => ((∏ i, p i : ℕ) : ZMod H) = a ∧
        ∀ q ∈ P, ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ)).card : ℝ) ≤
        A * u * U.card + C * D * Real.sqrt N * Real.log N ^ (3*r) := by
  obtain ⟨c,hc,grid⟩ := grid_upper (r := r) hu
  obtain ⟨C,hC,rect⟩ := box_upper
  refine ⟨max 1 (Real.sqrt 2 * (25*c*C)^r), le_max_left _ _, ?_⟩
  intro N H D z _ hN hH hD hz hHD a ha Δ S U hs hU P A hA hmass
  have hH₂ := Nat.le_of_dvd (NeZero.pos H) hH
  let E := (D : ℝ) * (Real.sqrt ((2*N:ℕ):ℝ) *
    (C * Real.log (2 * ((2*N:ℕ):ℝ)^2)^2)^r)
  have hE : 0 ≤ E := by
    have hC₀ := zero_lt_one.trans_le hC
    unfold E
    positivity
  have hs' (p) (hp : p ∈ S) : (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ 3 ≤ p i := by
    exact ⟨(hs p hp).1, fun i => ⟨((hs p hp).2 i).1,
      Nat.lt_of_le_of_lt hH₂ ((hs p hp).2 i).2.1⟩⟩
  refine (grid hN S U hs' hU (fun p => ((∏ i, p i : ℕ) : ZMod H) = a ∧
    ∀ q ∈ P, ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ) A E hA hE ?_).trans
    (add_le_add le_rfl (error_le hN hc hC r D))
  intro lo hi hlo hhi
  have hl (i) : H < lo i ∧ z < lo i := by
    obtain ⟨p,hp,he⟩ := hlo i
    rw [he]
    exact ((hs p hp).2 i).2
  refine (rect (by omega) hH hD hz hHD lo hi (fun i => (hl i).1)
    (fun i => (hl i).2) hhi a ha Δ).trans ?_
  apply add_le_add _ le_rfl
  refine mul_le_mul_of_nonneg_right hmass (sum_nonneg fun p hp => ?_)
  exact zero_le_one.trans (one_le_wt (fun i => hH₂.trans (hl i).1.le) hp)

theorem cell_upper {r : ℕ} {u : ℝ} (hu : 1 < u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N H D z : ℕ} [NeZero H],
      2 ≤ N → 2 ∣ H → 1 < D → z < D → H * D ≤ 2*N →
      ∀ (a : ZMod H), IsUnit a → ∀ Δ : ℤ,
      ∀ (R : Tag.Row) (x : Fin r → ℕ),
      (∀ p ∈ R.cell N x 1, ∀ i, H < p i ∧ z < p i) →
      let P := allowed (H * Δ.natAbs) z
      ∀ A : ℝ, 0 ≤ A →
        oddTotientMass D (rosserArithmeticWeight P D true) / (H.totient : ℝ) ≤ A →
      (((R.cell N x 1).filter (fun p => ((∏ i, p i : ℕ) : ZMod H) = a ∧
        ∀ q ∈ P, ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ)).card : ℝ) ≤
        A * u * (R.cell N x u).card + C * D * Real.sqrt N * Real.log N ^ (3*r) := by
  obtain ⟨C,hC,h⟩ := upper (r := r) hu
  refine ⟨C,hC,?_⟩
  intro N H D z _ hN hH hD hz hHD a ha Δ R x hl
  refine h hN hH hD hz hHD a ha Δ (R.cell N x 1) (R.cell N x u) ?_ cell_closed
  intro p hp
  obtain ⟨h₁,h₂⟩ := Tag.Row.mem_cell.mp hp
  rw [one_mul] at h₂
  exact ⟨by exact_mod_cast h₂, fun i => ⟨(h₁ i).1,hl p hp i⟩⟩

end Lin2.Bricks

end
