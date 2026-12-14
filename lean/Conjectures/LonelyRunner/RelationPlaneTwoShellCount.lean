import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace RelationPlaneTwoShellCountProof

private lemma card_even_of_fpf_invol {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_inv : ∀ x ∈ S, f (f x) = x)
    (hf_ne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S = ∅
    · subst hS; rw [← hn]; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hfx : f x ∈ S := hf_mem x hx
      have hne : f x ≠ x := hf_ne x hx
      let S' := (S.erase x).erase (f x)
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx'
        omega
      have hS'_mem : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hf_mem y hy.2.2⟩
        · intro heq
          apply hy.2.1
          have := congrArg f heq
          rw [hf_inv y hy.2.2, hf_inv x hx] at this
          exact this
        · intro heq
          apply hy.1
          have := congrArg f heq
          rw [hf_inv y hy.2.2] at this
          exact this
      have hS'_inv : ∀ y ∈ S', f (f y) = y := fun y hy =>
        hf_inv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hS'_ne : ∀ y ∈ S', f y ≠ y := fun y hy =>
        hf_ne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hev := ih S'.card (by omega) S' hS'_mem hS'_inv hS'_ne rfl
      rw [← hn, hcard]
      exact hev.add ⟨1, rfl⟩

private lemma card_hyperplane_zmod {m : ℕ} [NeZero m] (n : Fin 3 → ZMod m)
    (i0 : Fin 3) (hu : IsUnit (n i0)) :
    (Finset.univ.filter (fun x : Fin 3 → ZMod m =>
      x ≠ 0 ∧ ∑ i : Fin 3, n i * x i = 0)).card = m * m - 1 := by
  classical
  let H : Finset (Fin 3 → ZMod m) := Finset.univ.filter (fun x => ∑ i : Fin 3, n i * x i = 0)
  have h0mem : (0 : Fin 3 → ZMod m) ∈ H := by simp [H]
  have hfilter : Finset.univ.filter (fun x : Fin 3 → ZMod m =>
      x ≠ 0 ∧ ∑ i : Fin 3, n i * x i = 0) = H.erase 0 := by
    ext x
    simp [H, Finset.mem_erase, and_comm]
  rw [hfilter, Finset.card_erase_of_mem h0mem]
  obtain ⟨u, hu_eq⟩ := hu
  let c : ZMod m := (u⁻¹ : (ZMod m)ˣ)
  have hc : c * n i0 = 1 := by
    rw [← hu_eq]; exact Units.inv_mul u
  have hcardH : H.card = m * m := by
    let others : Fin 2 → Fin 3 :=
      match i0 with
      | ⟨0, _⟩ => ![1, 2]
      | ⟨1, _⟩ => ![0, 2]
      | ⟨2, _⟩ => ![0, 1]
    have hcard_eq : H.card = (Finset.univ : Finset (ZMod m × ZMod m)).card := by
      refine Finset.card_bij (fun x _ => (x (others 0), x (others 1))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy hxy
        simp only [Prod.mk.injEq] at hxy
        have hxs : ∑ i : Fin 3, n i * x i = 0 := (Finset.mem_filter.mp hx).2
        have hys : ∑ i : Fin 3, n i * y i = 0 := (Finset.mem_filter.mp hy).2
        have hsum_eq : n i0 * x i0 = n i0 * y i0 := by
          fin_cases i0
          · change n 0 * x 0 = n 0 * y 0
            simp only [Fin.sum_univ_three] at hxs hys
            simp only [others, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
            rw [hxy.1, hxy.2] at hxs
            linear_combination hxs - hys
          · change n 1 * x 1 = n 1 * y 1
            simp only [Fin.sum_univ_three] at hxs hys
            simp only [others, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
            rw [hxy.1, hxy.2] at hxs
            linear_combination hxs - hys
          · change n 2 * x 2 = n 2 * y 2
            simp only [Fin.sum_univ_three] at hxs hys
            simp only [others, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
            rw [hxy.1, hxy.2] at hxs
            linear_combination hxs - hys
        have hi0 : x i0 = y i0 := by
          have := congrArg (c * ·) hsum_eq
          simpa only [← mul_assoc, hc, one_mul] using this
        funext j
        fin_cases i0 <;> fin_cases j <;> simp_all [others]
      · intro ⟨a, b⟩ _
        fin_cases i0
        · refine ⟨![-(c * (n 1 * a + n 2 * b)), a, b], ?_, rfl⟩
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hc' : n 0 * c = 1 := by rw [mul_comm]; exact hc
          calc
            n 0 * -(c * (n 1 * a + n 2 * b)) + n 1 * a + n 2 * b
                = -((n 0 * c) * (n 1 * a + n 2 * b)) + (n 1 * a + n 2 * b) := by ring
            _ = -(1 * (n 1 * a + n 2 * b)) + (n 1 * a + n 2 * b) := by rw [hc']
            _ = 0 := by ring
        · refine ⟨![a, -(c * (n 0 * a + n 2 * b)), b], ?_, rfl⟩
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hc' : n 1 * c = 1 := by rw [mul_comm]; exact hc
          calc
            n 0 * a + n 1 * -(c * (n 0 * a + n 2 * b)) + n 2 * b
                = -((n 1 * c) * (n 0 * a + n 2 * b)) + (n 0 * a + n 2 * b) := by ring
            _ = -(1 * (n 0 * a + n 2 * b)) + (n 0 * a + n 2 * b) := by rw [hc']
            _ = 0 := by ring
        · refine ⟨![a, b, -(c * (n 0 * a + n 1 * b))], ?_, rfl⟩
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hc' : n 2 * c = 1 := by rw [mul_comm]; exact hc
          calc
            n 0 * a + n 1 * b + n 2 * -(c * (n 0 * a + n 1 * b))
                = -((n 2 * c) * (n 0 * a + n 1 * b)) + (n 0 * a + n 1 * b) := by ring
            _ = -(1 * (n 0 * a + n 1 * b)) + (n 0 * a + n 1 * b) := by rw [hc']
            _ = 0 := by ring
    rw [hcard_eq, Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [hcardH]

end RelationPlaneTwoShellCountProof

theorem Conjectures.LonelyRunner.RelationPlaneTwoShellCount : (by
  classical
  exact
    ∀ (p : ℕ) (hp : p.Prime), 2390413893210433 ≤ p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (u : Fin 3 → ZMod p), (∀ i, u i ≠ 0) →
        (∀ h : Fin 3 → ℤ, (∑ i, h i ^ 2) ≤ (362 : ℤ) →
          (∑ i, (h i : ZMod p) * u i) = 0 → ∀ i, h i = 0) →
        let a : (Fin 3 → Fin 39) → Fin 3 → ℤ := fun h i => ((h i).val : ℤ) - 19
        let w := fun h => ∑ i, a h i ^ 2
        let R := Finset.univ.filter (fun h : Fin 3 → Fin 39 =>
          0 < w h ∧ (∑ i, (a h i : ZMod p) * u i) = 0)
        R.card ≤ 14 ∧ (R.filter (fun h => w h ≤ 724)).card ≤ 6) := by
  classical
  intro p hp hp_ge
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro u hu hshort a w R
  have ha_inj : Function.Injective a := by
    intro h1 h2 heq
    funext i
    have hi := congrFun heq i
    dsimp only [a] at hi
    ext
    omega
  have ha_abs : ∀ h i, |a h i| ≤ 19 := by
    intro h i
    have hv := (h i).isLt
    dsimp only [a]
    rw [abs_le]
    omega
  have hw_le : ∀ h, w h ≤ 1083 := by
    intro h
    dsimp only [w]
    rw [Fin.sum_univ_three]
    have h0 : a h 0 ^ 2 ≤ 361 := by nlinarith [abs_le.mp (ha_abs h 0)]
    have h1 : a h 1 ^ 2 ≤ 361 := by nlinarith [abs_le.mp (ha_abs h 1)]
    have h2 : a h 2 ^ 2 ≤ 361 := by nlinarith [abs_le.mp (ha_abs h 2)]
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hdet_zero : ∀ h1 ∈ R, ∀ h2 ∈ R, ∀ h3 ∈ R,
      (Matrix.of ![a h1, a h2, a h3]).det = 0 := by
    intro h1 hh1 h2 hh2 h3 hh3
    let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![a h1, a h2, a h3]
    have hM_u : (M.map (Int.cast (R := ZMod p))).mulVec u = 0 := by
      funext i
      fin_cases i
      · simpa [M, Matrix.mulVec, dotProduct] using (Finset.mem_filter.mp hh1).2.2
      · simpa [M, Matrix.mulVec, dotProduct] using (Finset.mem_filter.mp hh2).2.2
      · simpa [M, Matrix.mulVec, dotProduct] using (Finset.mem_filter.mp hh3).2.2
    have hdet_mod : (M.det : ZMod p) = 0 := by
      by_contra hne
      have hdet_map : (M.map (Int.cast (R := ZMod p))).det ≠ 0 := by
        have hrm : M.map (Int.cast (R := ZMod p)) = (Int.castRingHom (ZMod p)).mapMatrix M := rfl
        rw [hrm, ← RingHom.map_det]
        simpa using hne
      have hinv := Matrix.nonsing_inv_mul (M.map (Int.cast (R := ZMod p))) (isUnit_iff_ne_zero.mpr hdet_map)
      have hu0 : u = 0 := by
        calc
          u = (1 : Matrix (Fin 3) (Fin 3) (ZMod p)).mulVec u := (Matrix.one_mulVec u).symm
          _ = ((M.map (Int.cast (R := ZMod p)))⁻¹ * M.map (Int.cast (R := ZMod p))).mulVec u := by rw [hinv]
          _ = (M.map (Int.cast (R := ZMod p)))⁻¹.mulVec ((M.map (Int.cast (R := ZMod p))).mulVec u) := by
            rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hM_u, Matrix.mulVec_zero]
      exact hu 0 (congrFun hu0 0)
    have hdvd : (p : ℤ) ∣ M.det := (ZMod.intCast_zmod_eq_zero_iff_dvd M.det p).mp hdet_mod
    have hdet_abs : |M.det| ≤ 41154 := by
      have hbound : ∀ x y z : ℤ, |x| ≤ 19 → |y| ≤ 19 → |z| ≤ 19 → |x * y * z| ≤ 6859 := by
        intro x y z hx hy hz
        rw [abs_mul, abs_mul]
        have hxy : |x| * |y| ≤ 361 := by nlinarith [abs_nonneg x, abs_nonneg y]
        nlinarith [abs_nonneg x, abs_nonneg y, abs_nonneg z]
      have hdet_exp : M.det =
          a h1 0 * a h2 1 * a h3 2 - a h1 0 * a h2 2 * a h3 1 -
          a h1 1 * a h2 0 * a h3 2 + a h1 1 * a h2 2 * a h3 0 +
          a h1 2 * a h2 0 * a h3 1 - a h1 2 * a h2 1 * a h3 0 := by
        simp only [M, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
      rw [hdet_exp]
      have b1 := hbound _ _ _ (ha_abs h1 0) (ha_abs h2 1) (ha_abs h3 2)
      have b2 := hbound _ _ _ (ha_abs h1 0) (ha_abs h2 2) (ha_abs h3 1)
      have b3 := hbound _ _ _ (ha_abs h1 1) (ha_abs h2 0) (ha_abs h3 2)
      have b4 := hbound _ _ _ (ha_abs h1 1) (ha_abs h2 2) (ha_abs h3 0)
      have b5 := hbound _ _ _ (ha_abs h1 2) (ha_abs h2 0) (ha_abs h3 1)
      have b6 := hbound _ _ _ (ha_abs h1 2) (ha_abs h2 1) (ha_abs h3 0)
      linarith [abs_sub (a h1 0 * a h2 1 * a h3 2 - a h1 0 * a h2 2 * a h3 1 -
          a h1 1 * a h2 0 * a h3 2 + a h1 1 * a h2 2 * a h3 0 +
          a h1 2 * a h2 0 * a h3 1) (a h1 2 * a h2 1 * a h3 0),
        abs_add_le (a h1 0 * a h2 1 * a h3 2 - a h1 0 * a h2 2 * a h3 1 -
          a h1 1 * a h2 0 * a h3 2 + a h1 1 * a h2 2 * a h3 0) (a h1 2 * a h2 0 * a h3 1),
        abs_add_le (a h1 0 * a h2 1 * a h3 2 - a h1 0 * a h2 2 * a h3 1 -
          a h1 1 * a h2 0 * a h3 2) (a h1 1 * a h2 2 * a h3 0),
        abs_sub (a h1 0 * a h2 1 * a h3 2 - a h1 0 * a h2 2 * a h3 1) (a h1 1 * a h2 0 * a h3 2),
        abs_sub (a h1 0 * a h2 1 * a h3 2) (a h1 0 * a h2 2 * a h3 1)]
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      have hp_int : (41155 : ℤ) ≤ (p : ℤ) := by omega
      have hmul : (p : ℤ) * |k| ≤ 41154 := by
        rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at hdet_abs
        exact hdet_abs
      have habs : |k| = 0 := by nlinarith [abs_nonneg k]
      exact abs_eq_zero.mp habs
    rw [hk, hk0, mul_zero]
  -- Existence of primitive normal n : Fin 3 → ℤ with an odd coordinate
  by_cases hRempty : R = ∅
  · rw [hRempty]; simp
  obtain ⟨n, i0, hn_odd, hn_orth⟩ :
      ∃ (n : Fin 3 → ℤ) (i0 : Fin 3), ¬ (2 ∣ n i0) ∧ ∀ h ∈ R, ∑ i : Fin 3, n i * a h i = 0 := by
    let cross : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun v1 v2 =>
      ![v1 1 * v2 2 - v1 2 * v2 1, v1 2 * v2 0 - v1 0 * v2 2, v1 0 * v2 1 - v1 1 * v2 0]
    have hraw : ∃ n0 : Fin 3 → ℤ, n0 ≠ 0 ∧ ∀ h ∈ R, ∑ i : Fin 3, n0 i * a h i = 0 := by
      by_cases hpair : ∃ h1 ∈ R, ∃ h2 ∈ R, cross (a h1) (a h2) ≠ 0
      · obtain ⟨h1, hh1, h2, hh2, hcr⟩ := hpair
        refine ⟨cross (a h1) (a h2), hcr, fun h hh => ?_⟩
        have hdet := hdet_zero h1 hh1 h2 hh2 h hh
        rw [Matrix.det_fin_three] at hdet
        simp only [Fin.sum_univ_three, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hdet
        linear_combination hdet
      · push Not at hpair
        obtain ⟨h0, hh0⟩ := Finset.nonempty_iff_ne_empty.mpr hRempty
        have hw0 : 0 < w h0 := (Finset.mem_filter.mp hh0).2.1
        have hcol : ∀ h ∈ R,
            a h0 1 * a h 2 = a h0 2 * a h 1 ∧
            a h0 2 * a h 0 = a h0 0 * a h 2 ∧
            a h0 0 * a h 1 = a h0 1 * a h 0 := by
          intro h hh
          have hcr := hpair h0 hh0 h hh
          have c0 := congrFun hcr 0
          have c1 := congrFun hcr 1
          have c2 := congrFun hcr 2
          simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Pi.zero_apply] at c0 c1 c2
          exact ⟨sub_eq_zero.mp c0, sub_eq_zero.mp c1, sub_eq_zero.mp c2⟩
        by_cases h00 : a h0 0 ≠ 0
        · refine ⟨![-a h0 1, a h0 0, 0], fun hzero => h00 (by simpa using congrFun hzero 1), fun h hh => ?_⟩
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, zero_mul, add_zero]
          have := (hcol h hh).2.2
          linarith
        · push Not at h00
          refine ⟨![1, 0, 0], fun hzero => by simpa using congrFun hzero 0, fun h hh => ?_⟩
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, one_mul, zero_mul, add_zero]
          have hc := hcol h hh
          have hnz : a h0 1 ≠ 0 ∨ a h0 2 ≠ 0 := by
            by_contra hboth
            push Not at hboth
            simp only [w, Fin.sum_univ_three, h00, hboth.1, hboth.2] at hw0
            omega
          rcases hnz with h1 | h2
          · have : a h0 1 * a h 0 = 0 := by rw [← hc.2.2, h00, zero_mul]
            exact (mul_eq_zero.mp this).resolve_left h1
          · have : a h0 2 * a h 0 = 0 := by rw [hc.2.1, h00, zero_mul]
            exact (mul_eq_zero.mp this).resolve_left h2
    obtain ⟨n0, hn0_ne, hn0_orth⟩ := hraw
    let g : ℕ := Nat.gcd (n0 0).natAbs (Nat.gcd (n0 1).natAbs (n0 2).natAbs)
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have h0' : (n0 0).natAbs = 0 ∧ Nat.gcd (n0 1).natAbs (n0 2).natAbs = 0 :=
        Nat.gcd_eq_zero_iff.mp hg0
      have h12 : (n0 1).natAbs = 0 ∧ (n0 2).natAbs = 0 := Nat.gcd_eq_zero_iff.mp h0'.2
      apply hn0_ne
      funext i
      fin_cases i
      · exact Int.natAbs_eq_zero.mp h0'.1
      · exact Int.natAbs_eq_zero.mp h12.1
      · exact Int.natAbs_eq_zero.mp h12.2
    have hg_dvd : ∀ i : Fin 3, (g : ℤ) ∣ n0 i := by
      intro i
      have hnat : g ∣ (n0 i).natAbs := by
        fin_cases i
        · exact Nat.gcd_dvd_left _ _
        · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
        · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
      exact Int.natCast_dvd.mpr hnat
    let n : Fin 3 → ℤ := fun i => n0 i / (g : ℤ)
    have hn_mul : ∀ i, (g : ℤ) * n i = n0 i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
    have hn_odd_ex : ∃ i0 : Fin 3, ¬ (2 ∣ n i0) := by
      by_contra hall
      push Not at hall
      have h2g_dvd : ∀ i : Fin 3, 2 * g ∣ (n0 i).natAbs := by
        intro i
        obtain ⟨k, hk⟩ := hall i
        have h1 : n0 i = ((2 * g : ℕ) : ℤ) * k := by
          rw [← hn_mul i, hk]; push_cast; ring
        have h2 : ((2 * g : ℕ) : ℤ) ∣ n0 i := ⟨k, h1⟩
        exact Int.natCast_dvd.mp h2
      have h2g_le : 2 * g ∣ g := Nat.dvd_gcd (h2g_dvd 0) (Nat.dvd_gcd (h2g_dvd 1) (h2g_dvd 2))
      have hle := Nat.le_of_dvd hg_pos h2g_le
      omega
    obtain ⟨i0, hi0⟩ := hn_odd_ex
    refine ⟨n, i0, hi0, fun h hh => ?_⟩
    have hmul : (g : ℤ) * ∑ i : Fin 3, n i * a h i = 0 := by
      rw [Finset.mul_sum]
      have heq : ∀ i : Fin 3, (g : ℤ) * (n i * a h i) = n0 i * a h i := fun i => by
        rw [← mul_assoc, hn_mul i]
      simp_rw [heq]
      exact hn0_orth h hh
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hg_pos.ne')
  -- Negation involution on R
  let negH : (Fin 3 → Fin 39) → (Fin 3 → Fin 39) := fun h i => ⟨38 - (h i).val, by omega⟩
  have ha_neg : ∀ h i, a (negH h) i = - a h i := by
    intro h i
    have hv := (h i).isLt
    dsimp only [a, negH]
    omega
  have hw_neg : ∀ h, w (negH h) = w h := by
    intro h
    simp only [w, ha_neg, neg_sq]
  have hneg_mem : ∀ h ∈ R, negH h ∈ R := by
    intro h hh
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    refine ⟨by rw [hw_neg]; exact hh.1, ?_⟩
    have hsum : ∑ i : Fin 3, (a (negH h) i : ZMod p) * u i = - ∑ i : Fin 3, (a h i : ZMod p) * u i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha_neg, Int.cast_neg, neg_mul]
    rw [hsum, hh.2, neg_zero]
  have hneg_inv : ∀ h ∈ R, negH (negH h) = h := by
    intro h _
    funext i
    have hv := (h i).isLt
    ext
    dsimp only [negH]
    omega
  have hneg_ne : ∀ h ∈ R, negH h ≠ h := by
    intro h hh heq
    have h0 : ∀ i, a h i = 0 := by
      intro i
      have hi := congrFun (congrArg a heq) i
      rw [ha_neg] at hi
      omega
    have hw0 : w h = 0 := by simp [w, h0]
    have hpos := (Finset.mem_filter.mp hh).2.1
    omega
  -- Part 1: R.card ≤ 14 via mod 4
  have hR_le14 : R.card ≤ 14 := by
    let φ4 : (Fin 3 → Fin 39) → (Fin 3 → ZMod 4) := fun h i => (a h i : ZMod 4)
    let H4 : Finset (Fin 3 → ZMod 4) := Finset.univ.filter (fun x =>
      x ≠ 0 ∧ ∑ i : Fin 3, (n i : ZMod 4) * x i = 0)
    have hunit4 : IsUnit ((n i0 : ZMod 4)) := by
      have hodd : n i0 % 2 = 1 := by omega
      have hmod4 : n i0 % 4 = 1 ∨ n i0 % 4 = 3 := by omega
      have hcast : (n i0 : ZMod 4) = ((n i0 % 4 : ℤ) : ZMod 4) := by
        have h1 : n i0 = 4 * (n i0 / 4) + n i0 % 4 := by omega
        have h4z : (4 : ZMod 4) = 0 := by decide
        conv_lhs => rw [h1]
        push_cast
        rw [h4z, zero_mul, zero_add]
      rw [hcast]
      rcases hmod4 with h1 | h3
      · rw [h1]; exact isUnit_one
      · rw [h3]
        refine isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
    have hH4_card : H4.card = 15 := by
      have := RelationPlaneTwoShellCountProof.card_hyperplane_zmod (m := 4) (fun i => (n i : ZMod 4)) i0 hunit4
      simpa [H4] using this
    have hφ4_mem : ∀ h ∈ R, φ4 h ∈ H4 := by
      intro h hh
      simp only [H4, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro h0
        have hdvd4 : ∀ i, (4 : ℤ) ∣ a h i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a h i) 4).mp (congrFun h0 i)
        let v : Fin 3 → ℤ := fun i => a h i / 4
        have hv_mul : ∀ i, 4 * v i = a h i := fun i => Int.mul_ediv_cancel' (hdvd4 i)
        have hv_sq : ∑ i : Fin 3, v i ^ 2 ≤ 362 := by
          have h16 : 16 * ∑ i : Fin 3, v i ^ 2 = w h := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hv_mul i]; ring
          linarith [hw_le h]
        have hv_rel : ∑ i : Fin 3, (v i : ZMod p) * u i = 0 := by
          apply mul_left_cancel₀ h4ne
          rw [mul_zero, Finset.mul_sum]
          have hsum_eq : ∑ i : Fin 3, (4 : ZMod p) * ((v i : ZMod p) * u i) =
              ∑ i : Fin 3, (a h i : ZMod p) * u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hv_mul i]; push_cast; ring
          rw [hsum_eq]
          exact (Finset.mem_filter.mp hh).2.2
        have hv0 := hshort v hv_sq hv_rel
        have hw0 : w h = 0 := by
          simp only [w]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← hv_mul i, hv0 i]; ring
        linarith [(Finset.mem_filter.mp hh).2.1]
      · have h0 := hn_orth h hh
        have hcast : ((∑ i : Fin 3, n i * a h i : ℤ) : ZMod 4) = 0 := by rw [h0]; simp
        simpa [φ4, Int.cast_sum, Int.cast_mul] using hcast
    have hφ4_inj : Set.InjOn φ4 (R : Set (Fin 3 → Fin 39)) := by
      intro h1 hh1 h2 hh2 heq
      have hdvd4 : ∀ i, (4 : ℤ) ∣ a h1 i - a h2 i := by
        intro i
        have hi : (a h1 i : ZMod 4) = (a h2 i : ZMod 4) := congrFun heq i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by rw [Int.cast_sub, sub_eq_zero]; exact hi)
      let v : Fin 3 → ℤ := fun i => (a h1 i - a h2 i) / 4
      have hv_mul : ∀ i, 4 * v i = a h1 i - a h2 i := fun i => Int.mul_ediv_cancel' (hdvd4 i)
      have hv_sq : ∑ i : Fin 3, v i ^ 2 ≤ 362 := by
        have h16 : 16 * ∑ i : Fin 3, v i ^ 2 = ∑ i : Fin 3, (a h1 i - a h2 i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hv_mul i]; ring
        have hdiff_le : ∀ i, (a h1 i - a h2 i) ^ 2 ≤ 1444 := fun i => by
          have b1 := abs_le.mp (ha_abs h1 i)
          have b2 := abs_le.mp (ha_abs h2 i)
          nlinarith
        have hsum_le : ∑ i : Fin 3, (a h1 i - a h2 i) ^ 2 ≤ 4332 := by
          rw [Fin.sum_univ_three]
          linarith [hdiff_le 0, hdiff_le 1, hdiff_le 2]
        omega
      have hv_rel : ∑ i : Fin 3, (v i : ZMod p) * u i = 0 := by
        apply mul_left_cancel₀ h4ne
        rw [mul_zero, Finset.mul_sum]
        have hsum_eq : ∑ i : Fin 3, (4 : ZMod p) * ((v i : ZMod p) * u i) =
            (∑ i : Fin 3, (a h1 i : ZMod p) * u i) - ∑ i : Fin 3, (a h2 i : ZMod p) * u i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_mul, ← Int.cast_sub, ← hv_mul i]; push_cast; ring
        rw [hsum_eq, (Finset.mem_filter.mp hh1).2.2, (Finset.mem_filter.mp hh2).2.2, sub_self]
      have hv0 := hshort v hv_sq hv_rel
      apply ha_inj
      funext i
      have := hv_mul i
      rw [hv0 i, mul_zero] at this
      omega
    have hcard_le15 : R.card ≤ 15 := by
      calc
        R.card = (R.image φ4).card := (Finset.card_image_of_injOn hφ4_inj).symm
        _ ≤ H4.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ4_mem)
        _ = 15 := hH4_card
    have hev : Even R.card :=
      RelationPlaneTwoShellCountProof.card_even_of_fpf_invol R negH hneg_mem hneg_inv hneg_ne
    obtain ⟨m, hm⟩ := hev
    omega
  -- Part 2: (R.filter (fun h => w h ≤ 724)).card ≤ 6 via mod 2
  have hR724_le6 : (R.filter (fun h => w h ≤ 724)).card ≤ 6 := by
    let R7 := R.filter (fun h => w h ≤ 724)
    let φ2 : (Fin 3 → Fin 39) → (Fin 3 → ZMod 2) := fun h i => (a h i : ZMod 2)
    let H2 : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun x =>
      x ≠ 0 ∧ ∑ i : Fin 3, (n i : ZMod 2) * x i = 0)
    have hunit2 : IsUnit ((n i0 : ZMod 2)) := by
      have hodd : n i0 % 2 = 1 := by omega
      have hcast : (n i0 : ZMod 2) = ((n i0 % 2 : ℤ) : ZMod 2) := by
        have h1 : n i0 = 2 * (n i0 / 2) + n i0 % 2 := by omega
        have h2z : (2 : ZMod 2) = 0 := by decide
        conv_lhs => rw [h1]
        push_cast
        rw [h2z, zero_mul, zero_add]
      rw [hcast, hodd]
      exact isUnit_one
    have hH2_card : H2.card = 3 := by
      have := RelationPlaneTwoShellCountProof.card_hyperplane_zmod (m := 2) (fun i => (n i : ZMod 2)) i0 hunit2
      simpa [H2] using this
    have hφ2_mem : ∀ h ∈ R7, φ2 h ∈ H2 := by
      intro h hh
      have hhR : h ∈ R := (Finset.mem_filter.mp hh).1
      have hw7 : w h ≤ 724 := (Finset.mem_filter.mp hh).2
      simp only [H2, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro h0
        have hdvd2 : ∀ i, (2 : ℤ) ∣ a h i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a h i) 2).mp (congrFun h0 i)
        let v : Fin 3 → ℤ := fun i => a h i / 2
        have hv_mul : ∀ i, 2 * v i = a h i := fun i => Int.mul_ediv_cancel' (hdvd2 i)
        have hv_sq : ∑ i : Fin 3, v i ^ 2 ≤ 362 := by
          have h4 : 4 * ∑ i : Fin 3, v i ^ 2 = w h := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hv_mul i]; ring
          omega
        have hv_rel : ∑ i : Fin 3, (v i : ZMod p) * u i = 0 := by
          apply mul_left_cancel₀ h2ne
          rw [mul_zero, Finset.mul_sum]
          have hsum_eq : ∑ i : Fin 3, (2 : ZMod p) * ((v i : ZMod p) * u i) =
              ∑ i : Fin 3, (a h i : ZMod p) * u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hv_mul i]; push_cast; ring
          rw [hsum_eq]
          exact (Finset.mem_filter.mp hhR).2.2
        have hv0 := hshort v hv_sq hv_rel
        have hw0 : w h = 0 := by
          simp only [w]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← hv_mul i, hv0 i]; ring
        linarith [(Finset.mem_filter.mp hhR).2.1]
      · have h0 := hn_orth h hhR
        have hcast : ((∑ i : Fin 3, n i * a h i : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
        simpa [φ2, Int.cast_sum, Int.cast_mul] using hcast
    have hfiber_le2 : ∀ c ∈ H2, (R7.filter (fun h => φ2 h = c)).card ≤ 2 := by
      intro c _
      by_cases hf : (R7.filter (fun h => φ2 h = c)) = ∅
      · rw [hf]; simp
      obtain ⟨h1, hh1⟩ := Finset.nonempty_iff_ne_empty.mpr hf
      have hsub : R7.filter (fun h => φ2 h = c) ⊆ {h1, negH h1} := by
        intro h2 hh2
        have hh1R7 := (Finset.mem_filter.mp hh1).1
        have hh2R7 := (Finset.mem_filter.mp hh2).1
        have hc12 : φ2 h1 = φ2 h2 := (Finset.mem_filter.mp hh1).2.trans (Finset.mem_filter.mp hh2).2.symm
        have hh1R := (Finset.mem_filter.mp hh1R7).1
        have hh2R := (Finset.mem_filter.mp hh2R7).1
        have hw1 := (Finset.mem_filter.mp hh1R7).2
        have hw2 := (Finset.mem_filter.mp hh2R7).2
        have hdvd_p : ∀ i, (2 : ℤ) ∣ a h1 i + a h2 i := by
          intro i
          have hi : (a h1 i : ZMod 2) = (a h2 i : ZMod 2) := congrFun hc12 i
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
          rw [Int.cast_add, hi]
          have h2z : (2 : ZMod 2) = 0 := by decide
          have : (a h2 i : ZMod 2) + (a h2 i : ZMod 2) = 2 * (a h2 i : ZMod 2) := by ring
          rw [this, h2z, zero_mul]
        have hdvd_m : ∀ i, (2 : ℤ) ∣ a h1 i - a h2 i := by
          intro i
          have hi : (a h1 i : ZMod 2) = (a h2 i : ZMod 2) := congrFun hc12 i
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub, sub_eq_zero]; exact hi)
        let vp : Fin 3 → ℤ := fun i => (a h1 i + a h2 i) / 2
        let vm : Fin 3 → ℤ := fun i => (a h1 i - a h2 i) / 2
        have hvp_mul : ∀ i, 2 * vp i = a h1 i + a h2 i := fun i => Int.mul_ediv_cancel' (hdvd_p i)
        have hvm_mul : ∀ i, 2 * vm i = a h1 i - a h2 i := fun i => Int.mul_ediv_cancel' (hdvd_m i)
        have hpara : 2 * ((∑ i : Fin 3, vp i ^ 2) + ∑ i : Fin 3, vm i ^ 2) = w h1 + w h2 := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          dsimp only [w]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp' := hvp_mul i
          have hm' := hvm_mul i
          have h4 : 4 * vp i ^ 2 + 4 * vm i ^ 2 = 2 * (a h1 i ^ 2 + a h2 i ^ 2) := by
            rw [show 4 * vp i ^ 2 + 4 * vm i ^ 2 = (2 * vp i) ^ 2 + (2 * vm i) ^ 2 by ring, hp', hm']
            ring
          omega
        have hvp_rel : ∑ i : Fin 3, (vp i : ZMod p) * u i = 0 := by
          apply mul_left_cancel₀ h2ne
          rw [mul_zero, Finset.mul_sum]
          have hsum_eq : ∑ i : Fin 3, (2 : ZMod p) * ((vp i : ZMod p) * u i) =
              (∑ i : Fin 3, (a h1 i : ZMod p) * u i) + ∑ i : Fin 3, (a h2 i : ZMod p) * u i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← add_mul, ← Int.cast_add, ← hvp_mul i]; push_cast; ring
          rw [hsum_eq, (Finset.mem_filter.mp hh1R).2.2, (Finset.mem_filter.mp hh2R).2.2, add_zero]
        have hvm_rel : ∑ i : Fin 3, (vm i : ZMod p) * u i = 0 := by
          apply mul_left_cancel₀ h2ne
          rw [mul_zero, Finset.mul_sum]
          have hsum_eq : ∑ i : Fin 3, (2 : ZMod p) * ((vm i : ZMod p) * u i) =
              (∑ i : Fin 3, (a h1 i : ZMod p) * u i) - ∑ i : Fin 3, (a h2 i : ZMod p) * u i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sub_mul, ← Int.cast_sub, ← hvm_mul i]; push_cast; ring
          rw [hsum_eq, (Finset.mem_filter.mp hh1R).2.2, (Finset.mem_filter.mp hh2R).2.2, sub_self]
        have hcases : (∑ i : Fin 3, vp i ^ 2) ≤ 362 ∨ (∑ i : Fin 3, vm i ^ 2) ≤ 362 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with hp_le | hm_le
        · right
          have hvp0 := hshort vp hp_le hvp_rel
          apply ha_inj
          funext i
          rw [ha_neg]
          have := hvp_mul i
          rw [hvp0 i, mul_zero] at this
          omega
        · left
          have hvm0 := hshort vm hm_le hvm_rel
          apply ha_inj
          funext i
          have := hvm_mul i
          rw [hvm0 i, mul_zero] at this
          omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hpart : R7.card = ∑ c ∈ H2, (R7.filter (fun h => φ2 h = c)).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := φ2) (s := R7) (t := H2)
        (fun h hh => hφ2_mem h hh)
      exact this
    calc
      R7.card = ∑ c ∈ H2, (R7.filter (fun h => φ2 h = c)).card := hpart
      _ ≤ ∑ _c ∈ H2, 2 := Finset.sum_le_sum hfiber_le2
      _ = H2.card * 2 := by simp
      _ = 6 := by rw [hH2_card]
  exact ⟨hR_le14, hR724_le6⟩
