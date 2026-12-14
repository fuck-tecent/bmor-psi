import Mathlib
import Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound

noncomputable section

namespace EuclideanNineRowsProof

open Finset Matrix UnitBound
open scoped Classical Matrix

private theorem red_sq (v : Vec) : sqLen v = ∑ i, v i ^ 2 := by
  simp only [sqLen, dotProduct, sq]

private theorem red_nonneg (v : Vec) : 0 ≤ sqLen v := by
  rw [red_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem red_swap (v w : Vec) : area w v = area v w := by
  unfold area
  rw [dotProduct_comm w v, mul_comm (sqLen w)]

private theorem red_plus (v w : Vec) :
    area v (w + v) = area v w ∧ sqLen (w + v) = sqLen w + sqLen v + 2 * (v ⬝ᵥ w) := by
  unfold area sqLen
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm w v]
  constructor <;> ring

private theorem red_minus (v w : Vec) :
    area v (w - v) = area v w ∧ sqLen (w - v) = sqLen w + sqLen v - 2 * (v ⬝ᵥ w) := by
  unfold area sqLen
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w v]
  constructor <;> ring

private theorem red_onLine {p : ℕ} {u : J → ZMod p} {v w : Vec}
    (hv : onLine u v) (hw : onLine u w) : onLine u (w + v) ∧ onLine u (w - v) := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨d, hd⟩ := hw
  constructor
  · refine ⟨d + c, fun i => ?_⟩
    rw [Pi.add_apply, Int.cast_add, hd, hc, add_mul]
  · refine ⟨d - c, fun i => ?_⟩
    rw [Pi.sub_apply, Int.cast_sub, hd, hc, sub_mul]

private theorem red_min {p : ℕ} {u : J → ZMod p} {x y : Vec}
    (hx : onLine u x) (hy : onLine u y) :
    ∃ v w : Vec, onLine u v ∧ onLine u w ∧ area v w = area x y ∧ sqLen v ≤ sqLen w ∧
      ∀ z : Vec, onLine u z → area v z = area v w → sqLen w ≤ sqLen z := by
  let P (n : ℕ) := ∃ v w : Vec, onLine u v ∧ onLine u w ∧ area v w = area x y ∧
    sqLen v ≤ sqLen w ∧ (sqLen v + sqLen w).toNat = n
  have hpair (v w : Vec) (hv : onLine u v) (hw : onLine u w)
      (he : area v w = area x y) : P (sqLen v + sqLen w).toNat := by
    rcases le_total (sqLen v) (sqLen w) with h | h
    · exact ⟨v, w, hv, hw, he, h, rfl⟩
    · exact ⟨w, v, hw, hv, (red_swap v w).trans he, h, by rw [add_comm]⟩
  have hex : ∃ n, P n := ⟨_, hpair x y hx hy rfl⟩
  obtain ⟨v, w, hv, hw, he, hle, hmin⟩ := Nat.find_spec hex
  refine ⟨v, w, hv, hw, he, hle, ?_⟩
  intro z hz hez
  have h := Nat.find_min' hex (hpair v z hv hz (hez.trans he))
  rw [← hmin] at h
  have hv0 := red_nonneg v
  have hz0 := red_nonneg z
  omega

private theorem red_vector {p : ℕ} {u : J → ZMod p} {x y : Vec}
    (hx : onLine u x) (hy : onLine u y) (hpos : 0 < area x y) :
    ∃ v : Vec, onLine u v ∧ 0 < sqLen v ∧ 3 * (sqLen v) ^ 2 ≤ 4 * area x y := by
  obtain ⟨v, w, hv, hw, he, hle, hmin⟩ := red_min hx hy
  have hv0 := red_nonneg v
  have hvp : 0 < sqLen v := by
    by_contra! h
    have hz : sqLen v = 0 := le_antisymm h hv0
    rw [← he, area, hz, zero_mul] at hpos
    linarith only [hpos, sq_nonneg (v ⬝ᵥ w)]
  refine ⟨v, hv, hvp, ?_⟩
  obtain ⟨hp, hm⟩ := red_onLine hv hw
  have hp' := hmin (w + v) hp (red_plus v w).1
  have hm' := hmin (w - v) hm (red_minus v w).1
  rw [(red_plus v w).2] at hp'
  rw [(red_minus v w).2] at hm'
  have hpair := mul_nonneg (by linarith only [hp'] : 0 ≤ sqLen v + 2 * (v ⬝ᵥ w))
    (by linarith only [hm'] : 0 ≤ sqLen v - 2 * (v ⬝ᵥ w))
  rw [← he, area]
  linarith only [hpair, mul_le_mul_of_nonneg_left hle hv0]

private theorem red_cauchy (v : Vec) :
    ((∑ i, (v i).natAbs : ℕ) : ℤ) ^ 2 ≤ 11 * sqLen v := by
  have hc : ((univ : Finset UnitBound.J).card : ℤ) = 11 := by
    norm_num only [UnitBound.J, card_univ, Fintype.card_sum, Fintype.card_fin]
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |v i|)
  simpa only [Nat.cast_sum, Int.natCast_natAbs, sq_abs, red_sq, hc] using h

private theorem red_numeric_362 {p : ℕ} {L : ℤ} (hL : 0 < L)
    (hb : 3 * L ^ 2 ≤ 4 * ((p : ℤ) ^ 2 * 362 ^ 9)) :
    11 * L ≤ 4150024120157 * (p : ℤ) := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ 11 * L)
    (by positivity : 0 ≤ 4150024120157 * (p : ℤ))).mp
  have hnum : (4 : ℤ) * 11 ^ 2 * 362 ^ 9 ≤ 3 * 4150024120157 ^ 2 := by norm_num
  have h1 : 3 * (11 * L) ^ 2 ≤ 4 * 11 ^ 2 * 362 ^ 9 * (p : ℤ) ^ 2 := by
    linarith only [hb]
  have h2 : 4 * 11 ^ 2 * 362 ^ 9 * (p : ℤ) ^ 2 ≤ 3 * 4150024120157 ^ 2 * (p : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right hnum (sq_nonneg (p : ℤ))
  linarith only [h1, h2]

private theorem gram_real_362 (A : Matrix (Fin 9) (Fin 9) ℝ) (ha : A.PosSemidef)
    (ht : A.trace ≤ 9 * 362) : A.det ≤ (362 : ℝ) ^ 9 := by
  let a := ha.isHermitian.eigenvalues
  have ht' : (∑ i, a i) ≤ 9 * 362 := by
    rw [ha.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa [a] using ht
  have he : (∑ i, (a i / 362 - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith only [ht']
  calc
    A.det = ∏ i, a i := by simpa [a] using ha.isHermitian.det_eq_prod_eigenvalues
    _ ≤ ∏ i, (362 * Real.exp (a i / 362 - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => ha.eigenvalues_nonneg i) ?_
      intro i _
      linarith only [Real.add_one_le_exp (a i / 362 - 1)]
    _ ≤ (362 : ℝ) ^ 9 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr he)

private theorem gram_bound_362 (H : Rows) (hs : ∀ i, ∑ j, H i j ^ 2 ≤ (362 : ℤ)) :
    (H * Hᵀ).det ≤ (362 : ℤ) ^ 9 := by
  let B : Matrix (Fin 9) J ℝ := H.map fun z => (z : ℝ)
  have ha : (B * Bᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial B]
    exact Matrix.posSemidef_self_mul_conjTranspose B
  have ht : (B * Bᵀ).trace ≤ 9 * 362 := by
    change (∑ i, (B * Bᵀ) i i) ≤ _
    calc
      _ ≤ ∑ _i : Fin 9, (362 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : (∑ j, (H i j : ℝ) ^ 2) ≤ 362 := by exact_mod_cast hs i
        simpa only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          pow_two] using hi
      _ = _ := by simp
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_det, Matrix.map_mul_intCast, Int.cast_pow, Int.cast_ofNat]
  exact gram_real_362 _ ha ht

private theorem reduce_small_362 {p : ℕ} [Fact p.Prime] {u : J → ZMod p}
    (hu : ∀ i, u i ≠ 0) (hp : 2390413893210433 ≤ p)
    {x y : Vec} (hx : onLine u x) (hy : onLine u y)
    (hpos : 0 < area x y) (hb : area x y ≤ (p : ℤ) ^ 2 * 362 ^ 9) :
    ∃ (U : ZMod p) (a : Vec), U ≠ 0 ∧
      (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
      (∑ i, (a i).natAbs) ^ 2 ≤ 4150024120157 * p ∧
      24 * (∑ i, (a i).natAbs) < p := by
  obtain ⟨v, hv, hposv, hred⟩ := red_vector hx hy hpos
  have hlen := red_numeric_362 (p := p) hposv
    (hred.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  have hpZ : (2390413893210433 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpi : (4150024120157 : ℤ) < 11 * (p : ℤ) := by linarith only [hpZ]
  have hp0 : (0 : ℤ) < p := by linarith only [hpZ]
  have hlt : sqLen v < (p : ℤ) ^ 2 := by
    linarith only [hlen, mul_lt_mul_of_pos_right hpi hp0]
  obtain ⟨c, hc⟩ := hv
  have hc0 : c ≠ 0 := by
    intro hz
    have hd : (p : ℤ) ^ 2 ∣ sqLen v := by
      rw [red_sq]
      refine Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd ?_ 2
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) p).mp
      rw [hc, hz, zero_mul]
    exact (not_le.mpr hlt) (Int.le_of_dvd hposv hd)
  have hsum_sq : (∑ i, (v i).natAbs) ^ 2 ≤ 4150024120157 * p := by
    exact_mod_cast (red_cauchy v).trans hlen
  have h24 : 24 * (∑ i, (v i).natAbs) < p := by
    by_contra! hge
    have hsq1 : p * p ≤ (24 * ∑ i, (v i).natAbs) ^ 2 := by
      have : p ^ 2 ≤ (24 * ∑ i, (v i).natAbs) ^ 2 := Nat.pow_le_pow_left hge 2
      simpa [sq] using this
    have hsq2 : (24 * ∑ i, (v i).natAbs) ^ 2 = 576 * (∑ i, (v i).natAbs) ^ 2 := by ring
    have hsq3 : 576 * (∑ i, (v i).natAbs) ^ 2 ≤ 2390413893210432 * p := by
      have hmul := Nat.mul_le_mul_left 576 hsum_sq
      have h576 : 576 * (4150024120157 * p) = 2390413893210432 * p := by ring
      omega
    have hsq4 : 2390413893210432 * p < p * p :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega : 0 < p)
    omega
  refine ⟨c⁻¹, v, inv_ne_zero hc0, ?_, hsum_sq, h24⟩
  intro i
  constructor
  · intro hi
    have hn := mul_ne_zero hc0 (hu i)
    apply hn
    rw [← hc i, hi, Int.cast_zero]
  · rw [hc i, mul_comm c, mul_assoc, mul_inv_cancel₀ hc0, mul_one]

theorem conclusion_362 :
    ∀ (p : ℕ) (hp : p.Prime), 2390413893210433 ≤ p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
        (∃ h : Fin 9 → Fin 11 → ℤ,
          LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
          ∀ i, (∑ j, h i j ^ 2) ≤ (362 : ℤ) ∧
            (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
            (∑ j, (h i j : ZMod p) * u j) = 0) →
          ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
            (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
            (∑ i, (a i).natAbs) ^ 2 ≤ 4150024120157 * p ∧
            24 * (∑ i, (a i).natAbs) < p := by
  rintro p hp hpn u hu ⟨h, hi, hrow⟩
  let : Fact p.Prime := ⟨hp⟩
  let H : Rows := Matrix.of fun i j => h i (re j)
  have hI : LinearIndependent (ZMod p) (fun i j => (H i j : ZMod p)) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro c hc
    apply hi c
    funext k
    obtain ⟨j, rfl⟩ := re.surjective k
    have he := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at he ⊢
    exact he
  have hs (i) : (∑ j, H i j ^ 2) ≤ 362 := by
    exact (Equiv.sum_comp re (fun j => h i j ^ 2)).le.trans (hrow i).1
  have he (i) : (∑ j, (H i j : ZMod p) * u (re j)) = 0 :=
    (Equiv.sum_comp re (fun j => (h i j : ZMod p) * u j)).trans (hrow i).2.2
  obtain ⟨r, s, hb⟩ := completion hI
  obtain ⟨R, x, y, hB, hx, hy⟩ := basis_pair hb
  have hd : (block H R s).det ≠ 0 := fun e => hB (by rw [e, Int.cast_zero])
  obtain ⟨v, w, hv, hw, ha⟩ := restrict_line (u := u ∘ re) (fun j => hu _) (lift_mod hB hx hy he)
  rw [area_eq hd hx hy] at ha
  have hpos : 0 < area v w := by
    rw [ha]
    have pp : 0 < p := by omega
    exact mul_pos (by positivity) (gram_pos hd)
  have hbound : area v w ≤ (p : ℤ) ^ 2 * 362 ^ 9 := by
    rw [ha]
    exact mul_le_mul_of_nonneg_left (gram_bound_362 H hs) (sq_nonneg _)
  obtain ⟨U, a, hU, ha1, ha2, ha3⟩ := reduce_small_362 (fun j => hu _) hpn hv hw hpos hbound
  refine ⟨U, a ∘ re.symm, hU, ?_, ?_, ?_⟩
  · intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha1 (re.symm i)
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp re.symm (fun i => (a i).natAbs)]
    exact ha2
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp re.symm (fun i => (a i).natAbs)]
    exact ha3

end EuclideanNineRowsProof

end

theorem Conjectures.LonelyRunner.EuclideanNineRowsCommonUnit : (by
  classical
  exact
    ∀ (p : ℕ) (hp : p.Prime), 2390413893210433 ≤ p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
        let shortRows : Prop := ∃ h : Fin 9 → Fin 11 → ℤ,
          LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
          ∀ i, (∑ j, h i j ^ 2) ≤ (362 : ℤ) ∧
            (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
            (∑ j, (h i j : ZMod p) * u j) = 0
        shortRows →
          ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
            (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
            (∑ i, (a i).natAbs) ^ 2 ≤ 4150024120157 * p ∧
            24 * (∑ i, (a i).natAbs) < p) := by
  exact EuclideanNineRowsProof.conclusion_362
