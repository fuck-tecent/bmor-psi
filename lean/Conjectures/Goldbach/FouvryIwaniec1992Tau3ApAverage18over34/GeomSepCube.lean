import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSepCost

/-!
For a three-term dot product, decompose the region of positivity into dyadic
cubes on its first side. Each cube tests entry into this region using only
the second side. At entry the dot product has size comparable to at most
the side length, hence its fourth power has summable separated mass.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Dwork.Tau.Mean.Geom.Separation

structure Dot (M : ℝ) where
  x : Plane → ℝ
  y : Plane → ℝ
  z : ℝ → ℝ
  p : Plane → ℝ
  q : Plane → ℝ
  r : Plane → ℝ
  mx : Measurable x
  my : Measurable y
  mp : Measurable p
  mq : Measurable q
  mr : Measurable r
  bx : ∀ t, 0 ≤ x t ∧ x t < 1
  by' : ∀ t, 0 ≤ y t ∧ y t < 1
  bz : ∀ t, 0 ≤ z t ∧ z t < 1
  bp : ∀ u, |p u| ≤ M
  bq : ∀ u, |q u| ≤ M
  br : ∀ u, |r u| ≤ M

namespace Dot
variable {M : ℝ} (D : Dot M)

def eval : Kernel := fun t u z => D.x t * D.p u + D.y t * D.q u + D.z z * D.r u

lemma eval_cost (hm : 0 < M) : Cost (M+M+M) D.eval := by
  have ax := Cost.atom (w := fun _ => 1) hm D.mx D.mp
    (fun t => by rw [abs_of_nonneg (D.bx t).1]; exact (D.bx t).2.le) D.bp (by simp)
  have ay := Cost.atom (w := fun _ => 1) hm D.my D.mq
    (fun t => by rw [abs_of_nonneg (D.by' t).1]; exact (D.by' t).2.le) D.bq (by simp)
  have az := Cost.atom (p := fun _ => 1) (w := D.z) hm measurable_const D.mr (by simp)
    D.br (fun t => by rw [abs_of_nonneg (D.bz t).1]; exact (D.bz t).2.le)
  exact ((ax.add ay).add az).congr fun _ _ _ => by unfold eval; ring

abbrev Cube (n : ℕ) := Fin (2^n) × Fin (2^n) × Fin (2^n)

def ctr (i j k : ℕ) (u : Plane) : ℝ := i * D.p u + j * D.q u + k * D.r u

private lemma half_bound (i : ℕ) {b : ℝ} (hb : |b| ≤ M) :
    |(i:ℝ)*b - 2 * ((i / 2 : ℕ):ℝ)*b| ≤ M := by
  have hl : 0 ≤ (i:ℝ) - 2*((i / 2 : ℕ):ℝ) := by
    rw [sub_nonneg]
    exact_mod_cast (show 2 * (i / 2) ≤ i by omega)
  have hu : (i:ℝ) - 2*((i / 2 : ℕ):ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show i ≤ 1 + 2 * (i / 2) by omega)
  rw [← sub_mul, abs_mul, abs_of_nonneg hl]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hb

private lemma ctr_half (i j k : ℕ) (u : Plane) :
    |D.ctr i j k u - 2 * D.ctr (i/2) (j/2) (k/2) u| ≤ 3*M := by
  let A := (i:ℝ)*D.p u - 2*((i/2 : ℕ):ℝ)*D.p u
  let B := (j:ℝ)*D.q u - 2*((j/2 : ℕ):ℝ)*D.q u
  let C := (k:ℝ)*D.r u - 2*((k/2 : ℕ):ℝ)*D.r u
  rw [show D.ctr i j k u - 2 * D.ctr (i/2) (j/2) (k/2) u = A+B+C by
    unfold A B C ctr; ring]
  let hA : |A| ≤ M := half_bound _ (D.bp u)
  let hB : |B| ≤ M := half_bound _ (D.bq u)
  let hC : |C| ≤ M := half_bound _ (D.br u)
  linarith [abs_add_le A B, abs_add_le (A+B) C]

def enter (i j k : ℕ) (u : Plane) : Prop :=
  3*M < D.ctr i j k u ∧ D.ctr (i/2) (j/2) (k/2) u ≤ 3*M

private lemma ctr_meas (i j k : ℕ) : Measurable (D.ctr i j k) :=
  ((D.mp.const_mul _).add (D.mq.const_mul _)).add (D.mr.const_mul _)

private lemma enter_meas (i j k : ℕ) : MeasurableSet {u | D.enter i j k u} :=
  (measurableSet_lt measurable_const (D.ctr_meas i j k)).inter
    (measurableSet_le (D.ctr_meas (i/2) (j/2) (k/2)) measurable_const)

private lemma ctr_bound (i j k : ℕ) (u : Plane) (h : D.enter i j k u) :
    |D.ctr i j k u| ≤ 9*M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (D.bp u)
  rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ D.ctr i j k u)]
  linarith [h.2, (abs_le.mp (D.ctr_half i j k u)).2]

open scoped Classical in
def piece (n i j k : ℕ) : Kernel := fun t u z =>
  if ⌊(2:ℝ)^n * D.x t⌋₊ = i ∧ ⌊(2:ℝ)^n * D.y t⌋₊ = j ∧
      ⌊(2:ℝ)^n * D.z z⌋₊ = k ∧ D.enter i j k u then (2:ℝ)^n * D.eval t u z else 0

private lemma frac_bound {a : ℝ} (ha : 0 ≤ a) (i : ℕ) (hi : ⌊a⌋₊ = i) :
    |a - i| ≤ 1 := by
  subst i
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ha))]
  linarith [Nat.lt_floor_add_one a]

lemma piece_cost (hm : 0 < M) (n i j k : ℕ) : Cost (9*M+M+M+M) (D.piece n i j k) := by
  classical
  let A t := ⌊(2:ℝ)^n * D.x t⌋₊ = i ∧ ⌊(2:ℝ)^n * D.y t⌋₊ = j
  let B z := ⌊(2:ℝ)^n * D.z z⌋₊ = k
  let E := D.enter i j k
  have ma : MeasurableSet {t | A t} :=
    (measurableSet_eq_fun (D.mx.const_mul ((2:ℝ)^n)).nat_floor
      (measurable_const (a := i))).inter
      (measurableSet_eq_fun (D.my.const_mul ((2:ℝ)^n)).nat_floor
        (measurable_const (a := j)))
  have me : MeasurableSet {u | E u} := D.enter_meas _ _ _
  let a0 t : ℝ := if A t then 1 else 0
  let ax t : ℝ := if A t then (2:ℝ)^n * D.x t - i else 0
  let ay t : ℝ := if A t then (2:ℝ)^n * D.y t - j else 0
  let b0 z : ℝ := if B z then 1 else 0
  let bz z : ℝ := if B z then (2:ℝ)^n * D.z z - k else 0
  let e0 u := if E u then D.ctr i j k u else 0
  let ex u := if E u then D.p u else 0
  let ey u := if E u then D.q u else 0
  let ez u := if E u then D.r u else 0
  have ma0 : Measurable a0 := Measurable.ite ma measurable_const measurable_const
  have ba0 : ∀ t, |a0 t| ≤ 1 := fun t => by unfold a0; split <;> simp
  have bb0 : ∀ z, |b0 z| ≤ 1 := fun z => by unfold b0; split <;> simp
  have h0 : Cost (9*M) (fun t u z => a0 t * e0 u * b0 z) := by
    refine Cost.atom (by positivity) ma0 (Measurable.ite me (D.ctr_meas _ _ _)
      measurable_const) ba0 ?_ bb0
    intro u
    unfold e0
    split
    · apply D.ctr_bound
      assumption
    · rw [abs_zero]; positivity
  have hx : Cost M (fun t u z => ax t * ex u * b0 z) := by
    refine Cost.atom hm (Measurable.ite ma ((D.mx.const_mul _).sub_const _) measurable_const)
      (Measurable.ite me D.mp measurable_const) ?_ ?_ bb0
    · intro t
      unfold ax
      split
      next h => exact frac_bound (mul_nonneg (by positivity) (D.bx t).1) _ h.1
      · simp
    · intro u
      unfold ex
      split
      · exact D.bp _
      · simpa using hm.le
  have hy : Cost M (fun t u z => ay t * ey u * b0 z) := by
    refine Cost.atom hm (Measurable.ite ma ((D.my.const_mul _).sub_const _) measurable_const)
      (Measurable.ite me D.mq measurable_const) ?_ ?_ bb0
    · intro t
      unfold ay
      split
      next h => exact frac_bound (mul_nonneg (by positivity) (D.by' t).1) _ h.2
      · simp
    · intro u
      unfold ey
      split
      · exact D.bq _
      · simpa using hm.le
  have hz : Cost M (fun t u z => a0 t * ez u * bz z) := by
    refine Cost.atom hm ma0 (Measurable.ite me D.mr measurable_const) ba0 ?_ ?_
    · intro u
      unfold ez
      split
      · exact D.br _
      · simpa using hm.le
    · intro z
      unfold bz
      split
      next h => exact frac_bound (mul_nonneg (by positivity) (D.bz z).1) _ h
      · simp
  refine (((h0.add hx).add hy).add hz).congr ?_
  intro t u z
  rw [show D.piece n i j k t u z =
    (if A t ∧ B z ∧ E u then (2:ℝ)^n * D.eval t u z else 0) by
    simp only [piece, A, B, E, and_assoc]]
  by_cases ha : A t
  · by_cases hb : B z
    · by_cases he : E u
      · simp only [a0, ax, ay, b0, bz, e0, ex, ey, ez, ha, hb, he, and_self, ite_true,
          ctr, eval]
        ring
      · simp [e0, ex, ey, ez, he]
    · simp [b0, bz, hb]
  · simp [a0, ax, ay, ha]

def centre (t u : Plane) (z : ℝ) (n : ℕ) :=
  D.ctr ⌊(2:ℝ)^n * D.x t⌋₊ ⌊(2:ℝ)^n * D.y t⌋₊ ⌊(2:ℝ)^n * D.z z⌋₊ u

private lemma half_floor (n : ℕ) (x : ℝ) :
    ⌊(2:ℝ)^(n+1) * x⌋₊ / 2 = ⌊(2:ℝ)^n * x⌋₊ := by
  rw [← Nat.floor_div_ofNat]
  congr 1
  ring

private lemma centre_mono (t u : Plane) (z : ℝ) (n : ℕ)
    (h : 3*M < D.centre t u z n) : 3*M < D.centre t u z (n+1) := by
  have he := D.ctr_half ⌊(2:ℝ)^(n+1)*D.x t⌋₊ ⌊(2:ℝ)^(n+1)*D.y t⌋₊
    ⌊(2:ℝ)^(n+1)*D.z z⌋₊ u
  simp only [half_floor] at he
  unfold centre at *
  linarith [(abs_le.mp he).1]

private lemma centre_error (t u : Plane) (z : ℝ) (n : ℕ) :
    |(2:ℝ)^n*D.eval t u z - D.centre t u z n| ≤ 3*M := by
  let e (x b : ℝ) := ((2:ℝ)^n*x - ⌊(2:ℝ)^n*x⌋₊) * b
  have he (x b : ℝ) (hx : 0 ≤ x) (hb : |b| ≤ M) : |e x b| ≤ M := by
    unfold e
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (frac_bound (by positivity) _ rfl)).trans hb
  let a := e (D.x t) (D.p u)
  let b := e (D.y t) (D.q u)
  let c := e (D.z z) (D.r u)
  rw [show (2:ℝ)^n*D.eval t u z - D.centre t u z n = a+b+c by
    unfold eval centre ctr a b c e
    ring]
  have ha : |a| ≤ M := he _ _ (D.bx t).1 (D.bp u)
  have hb : |b| ≤ M := he _ _ (D.by' t).1 (D.bq u)
  have hc : |c| ≤ M := he _ _ (D.bz z).1 (D.br u)
  linarith [abs_add_le a b, abs_add_le (a+b) c]

def gain (t u : Plane) (z : ℝ) (n : ℕ) : ℝ :=
  if 3*M < D.centre t u z n then (D.eval t u z)^4 else 0

private lemma gain_zero (t u : Plane) (z : ℝ) : D.gain t u z 0 = 0 := by
  have h0 (x : ℝ) (hx : 0 ≤ x ∧ x < 1) : ⌊x⌋₊ = 0 := by
    rw [← Nat.lt_one_iff, Nat.floor_lt hx.1]
    simpa using hx.2
  have hm : 0 ≤ M := (abs_nonneg _).trans (D.bp u)
  simp [gain, centre, ctr, h0 _ (D.bx t), h0 _ (D.by' t), h0 _ (D.bz z),
    not_lt.mpr (show 0 ≤ 3*M by positivity)]

private lemma gain_eventually (t u : Plane) (z : ℝ) :
    ∀ᶠ n in atTop, D.gain t u z n = (max (D.eval t u z) 0)^4 := by
  by_cases h : 0 < D.eval t u z
  · have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const h
    filter_upwards [ht.eventually (eventually_gt_atTop (6*M))] with n hn
    have hp : 3*M < D.centre t u z n := by
      linarith [(abs_le.mp (D.centre_error t u z n)).2]
    rw [gain, ite_eq_left hp, max_eq_left h.le]
  · refine Eventually.of_forall fun n => ?_
    have hn : ¬ 3*M < D.centre t u z n := by
      have he := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2:ℝ)^n) (le_of_not_gt h)
      linarith [(abs_le.mp (D.centre_error t u z n)).1]
    rw [gain, ite_eq_right hn, max_eq_right (le_of_not_gt h)]
    norm_num

def layer (n : ℕ) : Kernel := fun t u z =>
  ∑ i : Cube (n+1),
    ((2:ℝ)^(n+1))⁻¹ ^ 4 * (D.piece (n+1) i.1 i.2.1 i.2.2 t u z)^4

private lemma floor_fin {x : ℝ} (hx : 0 ≤ x ∧ x < 1) (n : ℕ) : ⌊(2:ℝ)^n * x⌋₊ < 2^n := by
  rw [Nat.floor_lt (mul_nonneg (by positivity) hx.1)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) hx.2

lemma layer_eq (n : ℕ) (t u : Plane) (z : ℝ) :
    D.layer n t u z = D.gain t u z (n+1) - D.gain t u z n := by
  classical
  let a : Cube (n+1) := (⟨_, floor_fin (D.bx t) _⟩, ⟨_, floor_fin (D.by' t) _⟩,
    ⟨_, floor_fin (D.bz z) _⟩)
  unfold layer
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · have he : D.enter a.1 a.2.1 a.2.2 u ↔
        3*M < D.centre t u z (n+1) ∧ D.centre t u z n ≤ 3*M := by
      simp only [enter, a, centre, half_floor]
    have hp : D.piece (n+1) a.1 a.2.1 a.2.2 t u z =
        if 3*M < D.centre t u z (n+1) ∧ D.centre t u z n ≤ 3*M then
          (2:ℝ)^(n+1)*D.eval t u z else 0 := by
      simp only [piece, he, show ⌊(2:ℝ)^(n+1)*D.x t⌋₊ = a.1.val from rfl,
        show ⌊(2:ℝ)^(n+1)*D.y t⌋₊ = a.2.1.val from rfl,
        show ⌊(2:ℝ)^(n+1)*D.z z⌋₊ = a.2.2.val from rfl, true_and]
    rw [hp]
    by_cases hn : 3*M < D.centre t u z n
    · simp [gain, hn, D.centre_mono _ _ _ _ hn, not_le.mpr hn]
    · by_cases hs : 3*M < D.centre t u z (n+1)
      · simp only [hs, le_of_not_gt hn, and_self, ite_true, gain, ite_eq_right hn, sub_zero]
        rw [← mul_pow, inv_mul_cancel_left₀ (by positivity)]
      · simp [gain, hn, hs]
  · intro b _ hne
    have hb : D.piece (n+1) b.1 b.2.1 b.2.2 t u z = 0 := by
      unfold piece
      apply ite_eq_right
      rintro ⟨hi,hj,hk,_⟩
      exact hne (Prod.ext (Fin.ext hi.symm) (Prod.ext (Fin.ext hj.symm) (Fin.ext hk.symm)))
    simp [hb]

lemma layer_sum (t u : Plane) (z : ℝ) :
    HasSum (fun n => D.layer n t u z) ((max (D.eval t u z) 0)^4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [D.layer_eq]
    simp only [sum_range_sub, D.gain_zero, sub_zero]
    exact tendsto_const_nhds.congr' ((D.gain_eventually t u z).mono fun _ h => h.symm)
  · intro n
    unfold layer
    exact sum_nonneg fun _ _ => by positivity

def total (M : ℝ) := (9*M+M+M+M)^4

lemma layer_cost (hm : 0 < M) (n : ℕ) :
    Cost ((1/2:ℝ)^(n+1) * total M) (D.layer n) := by
  have hK : 0 < ((2:ℝ)^(n+1))⁻¹ ^ 4 := by positivity
  have h0 : Cost (((2:ℝ)^(n+1))⁻¹ ^ 4) (fun _ _ _ => ((2:ℝ)^(n+1))⁻¹ ^ 4) := by
    refine (Cost.atom (p := fun _ => 1) (q := fun _ => ((2:ℝ)^(n+1))⁻¹ ^ 4)
      (w := fun _ => 1) hK measurable_const measurable_const (by simp)
      (fun _ => (abs_of_pos hK).le) (by simp)).congr ?_
    intros
    ring
  have h := Cost.fin fun i : Cube (n+1) =>
    h0.mul ((D.piece_cost hm (n+1) i.1 i.2.1 i.2.2).pow 4)
  have hc : (Fintype.card (Cube (n+1)):ℝ) *
        (((2:ℝ)^(n+1))⁻¹ ^ 4 * (9*M+M+M+M)^4) = (1/2:ℝ)^(n+1) * total M := by
    simp only [Cube, Fintype.card_prod, Fintype.card_fin, total, one_div, inv_pow]
    push_cast
    field_simp
  rw [← hc]
  exact h

theorem positive_cost (hm : 0 < M) :
    Cost (total M) (fun t u z => (max (D.eval t u z) 0)^4) := by
  refine Cost.series (F := D.layer) (D.layer_cost hm) ?_ D.layer_sum
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_right ((1/2:ℝ) * total M)
  rw [show (1-(1/2:ℝ))⁻¹ * ((1/2:ℝ)*total M) = total M by ring] at h
  exact h.congr_fun fun _ => by ring

end Dot
end Dwork.Tau.Mean.Geom.Separation
