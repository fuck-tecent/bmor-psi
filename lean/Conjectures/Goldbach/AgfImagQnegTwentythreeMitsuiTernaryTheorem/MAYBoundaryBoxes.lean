import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardRealPlace

open Set Filter MeasureTheory
open scoped Topology ENNReal

def coeff {R : Type*} [Zero R] {m : ℕ} (x : Fin m → R) (j : ℕ) : R :=
  if h : j < m then x ⟨j, h⟩ else 0

def coordinateMatrix {R : Type*} [Semiring R] (n k θ : ℕ) (x : Fin (n-k) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun r s => if s.val ≤ r.val then coeff x (r.val - s.val)
    else (θ : R) * coeff x (n + r.val - s.val))

noncomputable def realForm (n k θ : ℕ) (x : Fin (n-k) → ℝ) : ℝ :=
  (coordinateMatrix n k θ x).det

theorem realForm_intCast (n k θ : ℕ) (z : Fin (n-k) → ℤ) :
    realForm n k θ (fun i => (z i : ℝ)) = ((coordinateMatrix n k θ z).det : ℝ) := by
  have hc (j : ℕ) : coeff (fun i => (z i : ℝ)) j = ((coeff z j : ℤ) : ℝ) := by
    by_cases h : j < n-k <;> simp [coeff, h]
  unfold realForm
  rw [Int.cast_det]
  congr 1
  ext r s
  simp [coordinateMatrix, hc]

theorem realForm_frozen_grid (n k θ N : ℕ) (a : Fin (n-k) → Fin N) :
    realForm n k θ (fun i => (((a i).val + 1 : ℕ) : ℝ)) =
      ((let c : ℕ → ℤ := fun j => if h : j < n-k then (((a ⟨j, h⟩).val + 1 : ℕ) : ℤ) else 0
        (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then c (r.val - s.val)
          else (θ : ℤ) * c (n + r.val - s.val))).det : ℤ) : ℝ) := by
  simpa only [Int.cast_natCast, coordinateMatrix, coeff] using
    realForm_intCast n k θ (fun i => (((a i).val + 1 : ℕ) : ℤ))

theorem realForm_continuous (n k θ : ℕ) : Continuous (realForm n k θ) := by
  have hc (j : ℕ) : Continuous (fun x : Fin (n-k) → ℝ => coeff x j) := by
    by_cases h : j < n-k
    · simpa only [coeff, dite_eq_left h] using (continuous_apply (⟨j, h⟩ : Fin (n-k)))
    · simp only [coeff, dite_eq_right h]; exact continuous_const
  apply Continuous.matrix_det
  apply continuous_matrix
  intro r s
  by_cases h : s.val ≤ r.val
  · simpa only [coordinateMatrix, Matrix.of_apply, ite_eq_left h] using hc (r.val - s.val)
  · simp only [coordinateMatrix, Matrix.of_apply, ite_eq_right h]
    exact continuous_const.mul (hc _)

theorem realForm_homogeneous (n k θ : ℕ) (t : ℝ) (x : Fin (n-k) → ℝ) :
    realForm n k θ (t • x) = t ^ n * realForm n k θ x := by
  have hc (j : ℕ) : coeff (t • x) j = t * coeff x j := by
    by_cases h : j < n-k <;> simp [coeff, h, Pi.smul_apply, smul_eq_mul]
  have hm : coordinateMatrix n k θ (t • x) = t • coordinateMatrix n k θ x := by
    ext r s
    simp [coordinateMatrix, Matrix.smul_apply, smul_eq_mul, hc, mul_left_comm, mul_ite]
  simp only [realForm, hm, Matrix.det_smul, Fintype.card_fin]

def axisLine (m : ℕ) (u t : ℝ) (i : Fin m) : ℝ := if i.val = 0 then u else t

theorem realForm_on_axis (n k θ : ℕ) (hm : 0 < n-k) (u : ℝ) :
    realForm n k θ (axisLine (n-k) u 0) = u ^ n := by
  have hc (j : ℕ) : coeff (axisLine (n-k) u 0) j = if j = 0 then u else 0 := by
    by_cases hj : j = 0
    · subst j; simp [coeff, axisLine, hm]
    · by_cases hj' : j < n-k <;> simp [coeff, axisLine, hj, hj']
  have hmat : coordinateMatrix n k θ (axisLine (n-k) u 0) = Matrix.diagonal (fun _ => u) := by
    ext r s
    by_cases h : r = s
    · subst s; simp [coordinateMatrix, hc]
    · have hne : r.val ≠ s.val := fun heq => h (Fin.ext heq)
      by_cases hs : s.val ≤ r.val
      · have hdiff : r.val - s.val ≠ 0 := by omega
        simp only [coordinateMatrix, Matrix.of_apply, ite_eq_left hs, hc, ite_eq_right hdiff,
          Matrix.diagonal_apply, ite_eq_right h]
      · have hslt := s.isLt
        have hdiff : n + r.val - s.val ≠ 0 := by omega
        simp only [coordinateMatrix, Matrix.of_apply, ite_eq_right hs, hc, ite_eq_right hdiff,
          mul_zero, Matrix.diagonal_apply, ite_eq_right h]
  simp only [realForm, hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

def unitCube (m : ℕ) : Set (Fin m → ℝ) := univ.pi (fun _ => Ioo 0 1)

def positiveRegion (n k θ : ℕ) : Set (Fin (n-k) → ℝ) :=
  unitCube (n-k) ∩ {x | 0 < realForm n k θ x}

theorem positiveRegion_open (n k θ : ℕ) : IsOpen (positiveRegion n k θ) :=
  (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).inter
    (isOpen_lt continuous_const (realForm_continuous n k θ))

theorem positiveRegion_nonempty (n k θ : ℕ) (hm : 0 < n-k) :
    (positiveRegion n k θ).Nonempty := by
  let f := axisLine (n-k) (1/2)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i.val = 0
    · simp only [f, axisLine, ite_eq_left hi]; exact continuous_const
    · simp only [f, axisLine, ite_eq_right hi]; exact continuous_id
  have hpos : 0 < realForm n k θ (f 0) := by
    rw [show f 0 = axisLine (n-k) (1/2) 0 from rfl, realForm_on_axis n k θ hm]
    positivity
  have hp : {t | 0 < realForm n k θ (f t)} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const ((realForm_continuous n k θ).comp hf)).mem_nhds hpos
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 < t ∧ t < 1) ∧ 0 < realForm n k θ (f t) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), nhdsWithin_le_nhds hp]
      with t ht₀ ht₁ htpos
    exact ⟨⟨ht₀, ht₁⟩, htpos⟩
  obtain ⟨t, ht, hft⟩ := he.exists
  refine ⟨f t, Set.mem_univ_pi.mpr ?_, hft⟩
  intro i
  by_cases h : i.val = 0
  · simp only [f, axisLine, ite_eq_left h, Set.mem_Ioo]; norm_num
  · simpa only [f, axisLine, ite_eq_right h, Set.mem_Ioo] using ht

theorem positiveRegion_volume (n k θ : ℕ) (hm : 0 < n-k) :
    0 < volume (positiveRegion n k θ) ∧ volume (positiveRegion n k θ) ≤ 1 := by
  refine ⟨(positiveRegion_open n k θ).measure_pos volume (positiveRegion_nonempty n k θ hm), ?_⟩
  calc
    volume (positiveRegion n k θ) ≤ volume (unitCube (n-k)) := measure_mono Set.inter_subset_left
    _ = 1 := by simp [unitCube, volume_pi_pi, Real.volume_Ioo]

theorem positiveRegion_real_volume (n k θ : ℕ) (hm : 0 < n-k) :
    0 < (volume (positiveRegion n k θ)).toReal ∧
      (volume (positiveRegion n k θ)).toReal ≤ 1 := by
  obtain ⟨hpos, hle⟩ := positiveRegion_volume n k θ hm
  have hfinite := hle.trans_lt (by simp : (1 : ℝ≥0∞) < ⊤)
  exact ⟨ENNReal.toReal_pos hpos.ne' hfinite.ne, by simpa using ENNReal.toReal_mono (by simp) hle⟩

end MaynardRealPlace

namespace MaynardSmallNorm

open Finset Polynomial

private lemma pow_lt_root_prod (s : Multiset ℂ) (x : ℂ) (h : ℝ) (hh : 0 ≤ h)
    (hs : s ≠ 0) (hf : ∀ z ∈ s, h < ‖x-z‖) :
    h ^ s.card < ‖(s.map (x - ·)).prod‖ := by
  induction s using Multiset.induction with
  | empty => contradiction
  | cons a s ih =>
    have ha := hf a (Multiset.mem_cons_self ..)
    by_cases he : s = 0
    · subst s; simpa using ha
    · have ht := ih he (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul]
      calc
        _ ≤ ‖(s.map (x - ·)).prod‖ * h := mul_le_mul_of_nonneg_right ht.le hh
        _ < ‖x-a‖ * ‖(s.map (x - ·)).prod‖ := by
          rw [mul_comm ‖(s.map (x - ·)).prod‖ h]
          exact mul_lt_mul_of_pos_right ha ((pow_nonneg hh _).trans_lt ht)

theorem exists_near_root (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (x : ℂ) (h : ℝ) (hh : 0 ≤ h) (hv : ‖p.eval x‖ ≤ h ^ p.natDegree) :
    ∃ z ∈ p.roots, ‖x-z‖ ≤ h := by
  have hs := IsAlgClosed.splits p
  have hdeg := hs.natDegree_eq_card_roots
  have hnon : p.roots ≠ 0 := by
    intro he; rw [hdeg, he] at hn; simp at hn
  by_contra! hfar
  rw [hs.eval_eq_prod_roots_of_monic hp, hdeg] at hv
  exact (not_lt_of_ge hv) (pow_lt_root_prod _ _ _ hh hnon hfar)

private noncomputable def diskPoints (N h : ℕ) (z : ℂ) : Finset (Fin N) := by
  classical
  exact univ.filter (fun i => ‖(((i.val + 1 : ℕ) : ℂ) - z)‖ ≤ h)

private theorem diskPoints_card (N h : ℕ) (z : ℂ) : (diskPoints N h z).card ≤ 2*h+1 := by
  classical
  let L := ⌊z.re⌋
  calc
    _ ≤ (Icc (L - (h : ℤ)) (L + (h : ℤ))).card := by
      apply card_le_card_of_injOn (fun i : Fin N => (i.val : ℤ) + 1)
      · intro i hi
        have hnorm := (Finset.mem_filter.mp hi).2
        have habs := (Complex.abs_re_le_norm ((((i.val + 1 : ℕ) : ℂ) - z))).trans hnorm
        simp only [Complex.sub_re, Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re] at habs
        have hlo : (L : ℝ) - (h : ℝ) ≤ (i.val : ℝ) + 1 := by
          linarith [(abs_le.mp habs).1, Int.floor_le z.re]
        have hhi : (i.val : ℝ) + 1 < (L : ℝ) + (h : ℝ) + 1 := by
          linarith [(abs_le.mp habs).2, Int.lt_floor_add_one z.re]
        have hlo' : L - (h : ℤ) ≤ (i.val : ℤ) + 1 := by exact_mod_cast hlo
        have hhi' : (i.val : ℤ) + 1 < L + (h : ℤ) + 1 := by exact_mod_cast hhi
        apply mem_Icc.mpr
        change L - (h : ℤ) ≤ (i.val : ℤ) + 1 ∧ (i.val : ℤ) + 1 ≤ L + h
        omega
      · intro i _ j _ hij
        change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at hij
        apply Fin.ext
        exact_mod_cast (add_right_cancel hij : (i.val : ℤ) = j.val)
    _ = _ := by rw [Int.card_Icc]; omega

theorem monic_small_grid (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (N h : ℕ) :
    (univ.filter (fun i : Fin N => ‖p.eval ((i.val + 1 : ℕ) : ℂ)‖ ≤ (h : ℝ) ^ p.natDegree)).card ≤
      p.natDegree * (2*h+1) := by
  classical
  have hsub : (univ.filter (fun i : Fin N => ‖p.eval ((i.val + 1 : ℕ) : ℂ)‖ ≤ (h : ℝ) ^ p.natDegree))
      ⊆ p.roots.toFinset.biUnion (diskPoints N h) := by
    intro i hi
    obtain ⟨z, hz, hd⟩ := exists_near_root p hp hn _ _ (Nat.cast_nonneg _) (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr hz, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ z ∈ p.roots.toFinset, (diskPoints N h z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ p.roots.toFinset, (2*h+1) := sum_le_sum (fun z _ => diskPoints_card N h z)
    _ = p.roots.toFinset.card * (2*h+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))

def coefficient {R : Type*} [Zero R] {m : ℕ} (a : Fin m → R) (j : ℕ) : R :=
  if hj : j < m then a ⟨j, hj⟩ else 0

def cyclicMatrix {R : Type*} [Semiring R] (n θ : ℕ) {m : ℕ} (a : Fin m → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of (fun r s =>
      if s.val ≤ r.val then coefficient a (r.val - s.val)
      else (θ : R) * coefficient a (n + r.val - s.val))

private theorem coeff_cons_succ {m : ℕ} (tail : Fin m → ℂ) (t : ℂ) (j : ℕ) (hj : j ≠ 0) :
    coefficient (Fin.cons t tail) j = coefficient (Fin.cons 0 tail) j := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  by_cases hb : b+1 < m+1
  · have hidx : (⟨b+1, hb⟩ : Fin (m+1)) = (⟨b, by omega⟩ : Fin m).succ := rfl
    simp only [coefficient, dite_eq_left hb, hidx, Fin.cons_succ]
  · simp only [coefficient, dite_eq_right hb]

noncomputable def slicePolynomial (n θ : ℕ) {m : ℕ} (tail : Fin m → ℂ) : ℂ[X] :=
  (-(cyclicMatrix n θ (Fin.cons 0 tail))).charpoly

theorem slicePolynomial_monic (n θ : ℕ) {m : ℕ} (tail : Fin m → ℂ) :
    (slicePolynomial n θ tail).Monic := Matrix.charpoly_monic _

theorem slicePolynomial_degree (n θ : ℕ) {m : ℕ} (tail : Fin m → ℂ) :
    (slicePolynomial n θ tail).natDegree = n := by simp [slicePolynomial]

theorem slicePolynomial_eval (n θ : ℕ) {m : ℕ} (tail : Fin m → ℂ) (t : ℂ) :
    (slicePolynomial n θ tail).eval t = (cyclicMatrix n θ (Fin.cons t tail)).det := by
  rw [slicePolynomial, Matrix.eval_charpoly, sub_neg_eq_add]
  congr 1
  ext r s
  rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst s; simp [cyclicMatrix, coefficient]
  · have hv : r.val ≠ s.val := fun h => hrs (Fin.ext h)
    rw [ite_eq_right hrs, zero_add]
    simp only [cyclicMatrix, Matrix.of_apply]
    by_cases h : s.val ≤ r.val
    · simp only [ite_eq_left h]
      exact (coeff_cons_succ tail t _ (by omega)).symm
    · simp only [ite_eq_right h]
      have hs := s.isLt
      rw [coeff_cons_succ tail t _ (by omega)]

def gridPoint {R : Type*} [NatCast R] {m N : ℕ} (a : Fin m → Fin N) (i : Fin m) : R :=
  ((a i).val + 1 : ℕ)

noncomputable def smallPoints (n θ m N h : ℕ) : Finset (Fin m → Fin N) := by
  classical
  exact univ.filter (fun a : Fin m → Fin N =>
    ‖(cyclicMatrix n θ (gridPoint (R := ℂ) a)).det‖ ≤ (h : ℝ)^n)

theorem smallPoints_succ_card (n θ m N h : ℕ) (hn : 0 < n) :
    (smallPoints n θ (m+1) N h).card ≤ N ^ m * n * (2*h+1) := by
  classical
  let S := smallPoints n θ (m+1) N h
  have hmaps : Set.MapsTo (fun (a : Fin (m+1) → Fin N) (j : Fin m) => a j.succ)
      (S : Set _) (↑(univ : Finset (Fin m → Fin N)) : Set (Fin m → Fin N)) := by
    intro a _
    exact mem_univ (fun j : Fin m => a j.succ)
  change S.card ≤ _
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _y : Fin m → Fin N, n * (2*h+1) := by
      apply sum_le_sum
      intro y _
      let p := slicePolynomial n θ (gridPoint (R := ℂ) y)
      calc
        _ ≤ (univ.filter (fun i : Fin N => ‖p.eval ((i.val + 1 : ℕ) : ℂ)‖ ≤
            (h : ℝ) ^ p.natDegree)).card := by
          apply card_le_card_of_injOn (fun a => a 0)
          · intro a ha
            obtain ⟨hS, hy⟩ := mem_filter.mp ha
            have hv := (mem_filter.mp hS).2
            have hc : gridPoint (R := ℂ) a =
                Fin.cons (((a 0).val + 1 : ℕ) : ℂ) (gridPoint (R := ℂ) y) := by
              funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp only [gridPoint, Fin.cons_zero]
              · have h : a j.succ = y j := congrFun hy j
                simp only [gridPoint, Fin.cons_succ, h]
            apply mem_filter.mpr
            refine ⟨mem_univ _, ?_⟩
            simpa only [p, slicePolynomial_eval, slicePolynomial_degree, ← hc] using hv
          · intro a ha b hb hab
            have ht : Fin.tail a = Fin.tail b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
            funext i
            exact Fin.cases hab (fun j => congrFun ht j) i
        _ ≤ p.natDegree * (2*h+1) := monic_small_grid p (slicePolynomial_monic ..)
          (by simpa only [p, slicePolynomial_degree] using hn) N h
        _ = _ := by simp only [p, slicePolynomial_degree]
    _ = _ := by simp [mul_assoc]

theorem smallPoints_card (n θ m N h : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (smallPoints n θ m N h).card ≤ N ^ (m-1) * n * (2*h+1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa only [Nat.add_one_sub_one] using smallPoints_succ_card n θ l N h hn

private theorem gridInt_norm (n θ m N : ℕ) (a : Fin m → Fin N) :
    ‖(cyclicMatrix n θ (gridPoint (R := ℂ) a)).det‖ =
      (((cyclicMatrix n θ (gridPoint (R := ℤ) a)).det.natAbs : ℕ) : ℝ) := by
  have hc (j : ℕ) : coefficient (gridPoint (R := ℂ) a) j =
      ((coefficient (gridPoint (R := ℤ) a) j : ℤ) : ℂ) := by
    by_cases hj : j < m <;> simp [coefficient, gridPoint, hj]
  have hm : cyclicMatrix n θ (gridPoint (R := ℂ) a) =
      (cyclicMatrix n θ (gridPoint (R := ℤ) a)).map (fun x => (x : ℂ)) := by
    ext r s
    simp [cyclicMatrix, hc]
  rw [hm, ← Int.cast_det, Complex.norm_intCast]
  simp

theorem frozen_small_norm_card (n k θ N h : ℕ) (hm : 0 < n-k) :
    ((univ : Finset (Fin (n-k) → Fin N)).filter (fun a =>
       (let c : ℕ → ℤ := fun j => if hj : j < n-k then (((a ⟨j, hj⟩).val+1 : ℕ) : ℤ) else 0
        (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then c (r.val-s.val)
          else (θ : ℤ) * c (n+r.val-s.val))).det).natAbs ≤ h^n)).card ≤
        N ^ ((n-k)-1) * n * (2*h+1) := by
  classical
  apply (Finset.card_le_card ?_).trans (smallPoints_card n θ (n-k) N h (by omega) hm)
  intro a ha
  obtain ⟨_, hv⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [gridInt_norm]
  exact_mod_cast hv

theorem frozen_small_norm_of_le (n k θ N H h : ℕ) (hm : 0 < n-k) (hH : H ≤ h^n) :
    ((univ : Finset (Fin (n-k) → Fin N)).filter (fun a =>
      (cyclicMatrix n θ (gridPoint (R := ℤ) a)).det.natAbs ≤ H)).card ≤
        N ^ ((n-k)-1) * n * (2*h+1) := by
  classical
  apply (card_le_card ?_).trans (frozen_small_norm_card n k θ N h hm)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans hH⟩

end MaynardSmallNorm

namespace MaynardBoundary

open Finset MaynardSmallNorm
open Filter
open scoped Topology

private theorem product_difference {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B) (hfg : ∀ i ∈ s, |f i-g i| ≤ D) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * D * B^(s.card-1) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf' := fun i (hi : i ∈ s) => hf i (mem_insert_of_mem hi)
    have hg' := fun i (hi : i ∈ s) => hg i (mem_insert_of_mem hi)
    have hfg' := fun i (hi : i ∈ s) => hfg i (mem_insert_of_mem hi)
    have hpf : |∏ i ∈ s, f i| ≤ B^s.card := by
      rw [abs_prod]
      simpa only [prod_const] using prod_le_prod₀ (fun i _ => abs_nonneg (f i)) hf'
    have hpg := ih hf' hg' hfg'
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.add_sub_cancel]
    have rid : f a*(∏ i ∈ s, f i)-g a*(∏ i ∈ s, g i) =
        (f a-g a)*(∏ i ∈ s, f i)+g a*((∏ i ∈ s,f i)-∏ i ∈ s,g i) := by ring
    rw [rid]
    calc
      _ ≤ |(f a-g a)*(∏ i ∈ s, f i)| + |g a*((∏ i ∈ s,f i)-∏ i ∈ s,g i)| := abs_add_le ..
      _ ≤ D*B^s.card + B*((s.card:ℝ)*D*B^(s.card-1)) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hfg a (mem_insert_self ..)) hpf (abs_nonneg _) hD)
          (mul_le_mul (hg a (mem_insert_self ..)) hpg (abs_nonneg _) hB)
      _ = _ := by
        cases e : s.card with
        | zero => simp
        | succ l => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

theorem det_difference (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (T D : ℝ)
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hA : ∀ i j, |A i j| ≤ T) (hB : ∀ i j, |B i j| ≤ T)
    (hd : ∀ i j, |A i j - B i j| ≤ D) :
    |A.det - B.det| ≤ (n.factorial : ℝ) * n * D * T^(n-1) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← sum_sub_distrib]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |σ.sign • (∏ i, A (σ i) i) - σ.sign • (∏ i, B (σ i) i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((n:ℝ)*D*T^(n-1)) := by
      apply sum_le_sum
      intro σ _
      rw [← smul_sub]
      have hu (z : ℝ) : |σ.sign • z| = |z| := AbsoluteValue.abs.map_units_int_smul σ.sign z
      rw [hu]
      simpa only [card_univ, Fintype.card_fin] using product_difference univ
        (fun i => A (σ i) i) (fun i => B (σ i) i) T D hT hD
        (fun i _ => hA ..) (fun i _ => hB ..) (fun i _ => hd ..)
    _ = _ := by simp [Fintype.card_perm]; ring

def constant (n θ : ℕ) := n.factorial * n * (1 + θ)^n

noncomputable def form (n θ : ℕ) {m : ℕ} (x : Fin m → ℝ) : ℝ := (cyclicMatrix n θ x).det

theorem form_difference {n m θ : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    (x y : Fin m → ℝ) (hx : ∀ i, |x i| ≤ M) (hy : ∀ i, |y i| ≤ M)
    (hxy : ∀ i, |x i - y i| ≤ 1) :
    |form n θ x - form n θ y| ≤ (constant n θ : ℝ) * M^(n-1) := by
  let L : ℝ := 1+θ
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α:=ℝ) θ]
  have hc (v : Fin m → ℝ) (hv : ∀ i, |v i| ≤ M) (j : ℕ) : |coefficient v j| ≤ M := by
    unfold coefficient
    split_ifs <;> simp_all
  have hdc (j : ℕ) : |coefficient x j - coefficient y j| ≤ 1 := by
    unfold coefficient
    split_ifs <;> simp_all
  have hmat (v : Fin m → ℝ) (hv : ∀ i, |v i| ≤ M) (a b : Fin n) :
      |cyclicMatrix n θ v a b| ≤ L*M := by
    simp only [cyclicMatrix, Matrix.of_apply]
    split_ifs
    · exact (hc v hv _).trans (le_mul_of_one_le_left hM hL)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg θ)]
      exact mul_le_mul (by dsimp [L]; linarith) (hc v hv _) (abs_nonneg _) (zero_le_one.trans hL)
  have hdelta (a b : Fin n) : |cyclicMatrix n θ x a b - cyclicMatrix n θ y a b| ≤ L := by
    simp only [cyclicMatrix, Matrix.of_apply]
    split_ifs
    · exact (hdc _).trans hL
    · rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg θ)]
      exact (mul_le_mul_of_nonneg_left (hdc _) (Nat.cast_nonneg θ)).trans
        (by dsimp [L]; linarith)
  have H := det_difference n _ _ (L*M) L (mul_nonneg (by linarith) hM)
    (by linarith) (hmat x hx) (hmat y hy) hdelta
  change |(cyclicMatrix n θ x).det - (cyclicMatrix n θ y).det| ≤ _
  apply H.trans_eq
  rw [mul_pow]
  have hLn : L * L^(n-1) = L^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  calc
    _ = (n.factorial:ℝ)*n*(L*L^(n-1))*M^(n-1) := by ring
    _ = _ := by rw [hLn]; simp [constant,L]

noncomputable def crossingBoxes (n θ m M : ℕ) : Finset (Fin m → Fin M) := by
  classical
  exact univ.filter (fun a : Fin m → Fin M => ∃ x y : Fin m → ℝ,
    (∀ i, x i ∈ Set.Icc ((a i).val : ℝ) ((a i).val+1 : ℝ)) ∧
    (∀ i, y i ∈ Set.Icc ((a i).val : ℝ) ((a i).val+1 : ℝ)) ∧
    form n θ x ≤ 0 ∧ 0 ≤ form n θ y)

theorem crossing_vertex_bound {n θ m M : ℕ} (hn : 0 < n) {a : Fin m → Fin M}
    (ha : a ∈ crossingBoxes n θ m M) :
    |form n θ (gridPoint (R:=ℝ) a)| ≤ (constant n θ : ℝ)*(M : ℝ)^(n-1) := by
  classical
  obtain ⟨_,x,y,hx,hy,hxP,hyP⟩ := (@Finset.mem_filter _ _ _ _ _).mp ha
  let v := gridPoint (R:=ℝ) a
  have hv (i : Fin m) : |v i| ≤ (M : ℝ) := by
    change |(((a i).val+1 : ℕ) : ℝ)| ≤ _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (a i).isLt
  have hdist (u : Fin m → ℝ) (hu : ∀ i, u i ∈ Set.Icc ((a i).val : ℝ) ((a i).val+1 : ℝ)) :
      |form n θ v - form n θ u| ≤ (constant n θ : ℝ)*(M : ℝ)^(n-1) := by
    apply form_difference hn (Nat.cast_nonneg M) v u hv
    · intro i
      have hlo := (hu i).1
      have hhi := (hu i).2
      have hi : ((a i).val : ℝ)+1 ≤ M := by exact_mod_cast (a i).isLt
      rw [abs_of_nonneg ((Nat.cast_nonneg _).trans hlo)]
      exact hhi.trans hi
    · intro i
      have hlo := (hu i).1
      have hhi := (hu i).2
      change |(((a i).val+1 : ℕ) : ℝ) - u i| ≤ _
      rw [Nat.cast_add, Nat.cast_one, abs_le]; constructor <;> linarith
  by_cases hz : 0 ≤ form n θ v
  · rw [show gridPoint (R:=ℝ) a = v from rfl, abs_of_nonneg hz]
    calc
      _ ≤ form n θ v - form n θ x := by linarith
      _ ≤ _ := (le_abs_self _).trans (hdist x hx)
  · rw [show gridPoint (R:=ℝ) a = v from rfl, abs_of_nonpos (le_of_not_ge hz)]
    calc
      _ ≤ -(form n θ v - form n θ y) := by linarith
      _ ≤ _ := (neg_le_abs _).trans (hdist y hy)

private theorem norm_grid_eq {n θ m M : ℕ} (a : Fin m → Fin M) :
    ‖(cyclicMatrix n θ (gridPoint (R:=ℂ) a)).det‖ =
      |form n θ (gridPoint (R:=ℝ) a)| := by
  let A := cyclicMatrix n θ (gridPoint (R:=ℝ) a)
  have hc (j : ℕ) : coefficient (gridPoint (R:=ℂ) a) j =
      Complex.ofRealHom (coefficient (gridPoint (R:=ℝ) a) j) := by
    by_cases hj : j < m <;> simp [coefficient,hj,gridPoint]
  have hmat : cyclicMatrix n θ (gridPoint (R:=ℂ) a) = Complex.ofRealHom.mapMatrix A := by
    ext i j
    simp only [A, cyclicMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    by_cases hij : j.val ≤ i.val
    · simp only [hij, ↓reduceIte, hc]
    · simp only [hij, ↓reduceIte, hc, map_mul, map_natCast]
  rw [hmat, ← RingHom.map_det]
  change ‖(A.det : ℂ)‖ = |A.det|
  rw [Complex.norm_real, Real.norm_eq_abs]

noncomputable def radius (n θ M : ℕ) : ℕ :=
  constant n θ * ⌈(M : ℝ)^(1-1/(n:ℝ))⌉₊

private theorem radius_power (n θ M : ℕ) (hn : 0 < n) :
    (constant n θ : ℝ)*(M : ℝ)^(n-1) ≤ ((radius n θ M : ℕ) : ℝ)^n := by
  let e := 1-(1 : ℝ)/(n:ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hex : e*(n : ℝ) = ((n-1 : ℕ):ℝ) := by
    dsimp [e]
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
  have hp : (M : ℝ) ^ (n-1) ≤ ((⌈(M : ℝ)^e⌉₊:ℕ):ℝ)^n := by
    calc
      _ = ((M : ℝ)^e)^n := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), hex, Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.le_ceil _) n
  have hc : (constant n θ : ℝ) ≤ (constant n θ : ℝ)^n := by
    exact_mod_cast Nat.le_self_pow hn.ne' (constant n θ)
  change _ ≤ ((constant n θ * ⌈(M:ℝ)^e⌉₊ : ℕ):ℝ)^n
  rw [Nat.cast_mul,mul_pow]
  exact mul_le_mul hc hp (by positivity) (by positivity)

theorem crossingBoxes_card (n θ m M : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (crossingBoxes n θ m M).card ≤ M^(m-1)*n*(2*radius n θ M+1) := by
  have hsub : crossingBoxes n θ m M ⊆ smallPoints n θ m M (radius n θ M) := by
    intro a ha
    classical
    apply (@Finset.mem_filter _ _ _ _ _).mpr
    refine ⟨mem_univ _, ?_⟩
    rw [norm_grid_eq]
    exact (crossing_vertex_bound hn ha).trans (radius_power n θ M hn)
  exact (Finset.card_le_card hsub).trans (smallPoints_card n θ m M (radius n θ M) hn hm)

theorem crossingBoxes_ratio (n θ m M : ℕ) (hn : 0 < n) (hm : 0 < m) (hM : 1 ≤ M) :
    ((crossingBoxes n θ m M).card : ℝ)/(M : ℝ)^m ≤
      ((n:ℝ)*(4*(constant n θ : ℝ)+1))*(M:ℝ)^(-(1/(n:ℝ))) := by
  let e := 1-1/(n:ℝ)
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : 0 < (M : ℝ) := zero_lt_one.trans_le hMR
  have he : 0 ≤ e := by dsimp [e]; apply sub_nonneg.mpr; exact one_div_le_one_div_of_le zero_lt_one hnR |>.trans_eq (by norm_num)
  have hu : 1 ≤ (M : ℝ)^e := Real.one_le_rpow hMR he
  have hceil : ((⌈(M:ℝ)^e⌉₊:ℕ):ℝ) ≤ 2*(M:ℝ)^e :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hMpos.le _)).le.trans (by linarith)
  have hrad : ((2*radius n θ M+1:ℕ):ℝ) ≤ (4*(constant n θ : ℝ)+1)*(M:ℝ)^e := by
    change ((2*(constant n θ * ⌈(M:ℝ)^e⌉₊)+1 : ℕ):ℝ) ≤ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α:=ℝ) (constant n θ))]
  have hcard : ((crossingBoxes n θ m M).card:ℝ) ≤ (M:ℝ)^(m-1)*(n:ℝ)*((2*radius n θ M+1:ℕ):ℝ) := by
    exact_mod_cast crossingBoxes_card n θ m M hn hm
  have hpow : (M:ℝ)^m = (M:ℝ)^(m-1)*(M:ℝ) := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hsplit : (M:ℝ)^e = (M:ℝ) * (M:ℝ)^(-(1/(n:ℝ))) := by
    dsimp [e]
    rw [sub_eq_add_neg, Real.rpow_add hMpos, Real.rpow_one]
  apply (div_le_iff₀ (pow_pos hMpos m)).mpr
  calc
    _ ≤ _ := hcard.trans (mul_le_mul_of_nonneg_left hrad (by positivity))
    _ = _ := by rw [hpow,hsplit]; ring

theorem crossingBoxes_density_zero (n θ m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Tendsto (fun M : ℕ => ((crossingBoxes n θ m M).card:ℝ)/(M:ℝ)^m) atTop (𝓝 0) := by
  let C := (n:ℝ)*(4*(constant n θ : ℝ)+1)
  apply squeeze_zero' (g := fun M : ℕ => C*(M:ℝ)^(-(1/(n:ℝ))))
    (Eventually.of_forall fun M => by positivity)
    ((eventually_ge_atTop (1:ℕ)).mono (fun M hM => crossingBoxes_ratio n θ m M hn hm hM))
  have h := (tendsto_rpow_neg_atTop (show 0 < 1/(n:ℝ) by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa using (tendsto_const_nhds (x:=C)).mul h

noncomputable def unitCrossingBoxes (n k θ M : ℕ) : Finset (Fin (n-k) → Fin M) := by
  classical
  exact univ.filter (fun a : Fin (n-k) → Fin M => ∃ x y : Fin (n-k) → ℝ,
    (∀ i, x i ∈ Set.Icc (((a i).val : ℝ)/M) ((((a i).val:ℝ)+1)/M)) ∧
    (∀ i, y i ∈ Set.Icc (((a i).val : ℝ)/M) ((((a i).val:ℝ)+1)/M)) ∧
    MaynardRealPlace.realForm n k θ x ≤ 0 ∧ 0 ≤ MaynardRealPlace.realForm n k θ y)

theorem unitCrossingBoxes_eq (n k θ M : ℕ) (hM : 0 < M) :
    unitCrossingBoxes n k θ M = crossingBoxes n θ (n-k) M := by
  classical
  ext a
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hhom (t : ℝ) (x : Fin (n-k) → ℝ) :
      form n θ (t • x) = t^n * MaynardRealPlace.realForm n k θ x :=
    MaynardRealPlace.realForm_homogeneous n k θ t x
  constructor
  · intro ha
    obtain ⟨_,x,y,hx,hy,hxP,hyP⟩ := (@Finset.mem_filter _ _ _ _ _).mp ha
    have hmap (u : Fin (n-k) → ℝ)
        (hu : ∀ i, u i ∈ Set.Icc (((a i).val:ℝ)/M) ((((a i).val:ℝ)+1)/M)) :
        ∀ i, ((M:ℝ) • u) i ∈ Set.Icc ((a i).val:ℝ) (((a i).val:ℝ)+1) := by
      intro i
      change _ ≤ (M:ℝ) * u i ∧ (M:ℝ) * u i ≤ _
      rw [mul_comm (M:ℝ) (u i)]
      exact ⟨(div_le_iff₀ hp).mp (hu i).1,(le_div_iff₀ hp).mp (hu i).2⟩
    apply (@Finset.mem_filter _ _ _ _ _).mpr
    refine ⟨mem_univ _, (M:ℝ) • x, (M:ℝ) • y, hmap x hx, hmap y hy, ?_, ?_⟩
    · rw [hhom]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp.le n) hxP
    · rw [hhom]
      exact mul_nonneg (pow_nonneg hp.le n) hyP
  · intro ha
    obtain ⟨_,x,y,hx,hy,hxP,hyP⟩ := (@Finset.mem_filter _ _ _ _ _).mp ha
    have hmap (u : Fin (n-k) → ℝ)
        (hu : ∀ i, u i ∈ Set.Icc ((a i).val:ℝ) (((a i).val:ℝ)+1)) :
        ∀ i, (((M:ℝ)⁻¹) • u) i ∈ Set.Icc (((a i).val:ℝ)/M) ((((a i).val:ℝ)+1)/M) := by
      intro i
      change _ ≤ (M:ℝ)⁻¹ * u i ∧ (M:ℝ)⁻¹ * u i ≤ _
      rw [mul_comm (M:ℝ)⁻¹ (u i), div_eq_mul_inv, div_eq_mul_inv]
      exact ⟨mul_le_mul_of_nonneg_right (hu i).1 (inv_nonneg.mpr hp.le),
        mul_le_mul_of_nonneg_right (hu i).2 (inv_nonneg.mpr hp.le)⟩
    apply (@Finset.mem_filter _ _ _ _ _).mpr
    refine ⟨mem_univ _, (M:ℝ)⁻¹ • x, (M:ℝ)⁻¹ • y, hmap x hx, hmap y hy, ?_, ?_⟩
    · rw [MaynardRealPlace.realForm_homogeneous]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hxP
    · rw [MaynardRealPlace.realForm_homogeneous]
      exact mul_nonneg (by positivity) hyP

theorem unit_crossing_density_zero (n k θ : ℕ) (hm : 0 < n-k) :
    Tendsto (fun M : ℕ => ((unitCrossingBoxes n k θ M).card:ℝ)/(M:ℝ)^(n-k)) atTop (𝓝 0) := by
  apply (crossingBoxes_density_zero n θ (n-k) (by omega) hm).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  rw [unitCrossingBoxes_eq n k θ M hM]

end MaynardBoundary
