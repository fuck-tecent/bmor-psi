import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior042
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior043
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior047

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Schanuel.Cube.Displacement
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

structure Frame (v : ι → Vec) (r b : Batch) (t : ℝ) (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)

include D in
lemma tol_pos : 0 < t := r.hpos.trans_le D.tol

lemma m_pos : 0 < D.m := by
  have := D.twice
  have := N_pos r b
  omega

def reach (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  ‖v i‖ + t * extent v + t*t

def err (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  t * (reach v i t + reach v i t) + t * (extent v)^2

def pot (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.F i) ^ 2

def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x, v i⟫

lemma reach_and_pot (hx : x ∈ box ι D.m) :
    r.h * dist (D.g x) (D.F i) ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  let u := pos v (N r b) x
  let a := dist u ((r.n:ℝ) • v i)
  let d := dist (D.g x) (D.F i)
  have ha : 0 ≤ a := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  have ht := D.tol_pos
  have hr := r.hpos
  have diff : |d - a| ≤ t := D.geo _ hx i
  have hu : ‖u‖ ≤ extent v :=
    norm_pos_self v (N_pos ..) (mem_box.mpr fun k => (mem_box.mp hx k).trans D.m_le)
  have ha' : r.h*a ≤ ‖v i‖ + t * extent v := by
    have h : a ≤ ‖u‖ + r.n * ‖v i‖ := by
      rw [← Real.norm_of_nonneg (show 0 ≤ (r.n:ℝ) from r.pos_real.le), ← norm_smul]
      exact dist_le_norm_add_norm ..
    have e : r.h * ‖u‖ ≤ t * extent v :=
      mul_le_mul D.tol hu (norm_nonneg _) ht.le
    linear_combination e + r.h*h + ‖v i‖ * r.n_mul_h
  have ha'' : r.h*a ≤ reach v i t :=
    ha'.trans (le_add_of_nonneg_right (by positivity))
  have hd' : r.h * d ≤ reach v i t := by
    have e : r.h*(d-a) ≤ t*t :=
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) diff) hr.le).trans
        (mul_le_mul_of_nonneg_right D.tol ht.le)
    unfold reach
    linear_combination e + ha'
  refine ⟨hd', ?_⟩
  refine (abs_sub_le _ (r.h * a^2) _).trans (add_le_add ?_ ?_)
  · change |r.h * d^2 - _| ≤ _
    rw [show r.h * d^2 - r.h * a^2 = (d-a)*(r.h*d+r.h*a) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r.h*d+r.h*a by positivity)]
    exact mul_le_mul diff (add_le_add hd' ha'') (by positivity) ht.le
  · have e : r.h * a^2 - trend v r b i x = r.h * ‖u‖^2 := by
      unfold a trend
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      linear_combination -2 * ⟪u, v i⟫ * r.n_mul_h
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) ht.le

def progress (i j : ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot j x - D.pot j (x + step i 1))

lemma mean_progress :
    |(𝔼 x ∈ grid ι D.m, D.progress i j x) - 2*⟪v i, v j⟫| ≤ 4*err v j t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) (2*_), ← expect_sub_distrib]
  refine Eq.trans_le ?_ (expect_derivative_bound D.m_pos D.twice i
    (f := fun x => D.pot j x - trend v r b j x)
    (fun _ hx => (D.reach_and_pot _ hx).2))
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left, Nat.cast_one]
  have hN : (N r b : ℝ) ≠ 0 := by exact_mod_cast (N_pos ..).ne'
  linear_combination 2 * ⟪v i, v j⟫ * (mul_inv_cancel₀ hN)

def time (r b : Batch) : I :=
  ⟨r.h / N r b, by
    have hp : (1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩

lemma n_mul_time (r b : Batch) : N r b * ((time r b):ℝ) = r.h :=
  mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')

variable [Space X]

def y (x : ι → ℕ) (i : ι) : X := chord (D.g x) (D.F i) (time r b)

def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

lemma loss_nonneg (x : ι → ℕ) (i : ι) : 0 ≤ D.loss x i := by unfold loss; positivity

def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

lemma pair_nonneg (x : ι → ℕ) (i j : ι) : 0 ≤ D.pair x i j := by unfold pair; positivity

lemma pair_le (x : ι → ℕ) (i j : ι) :
    D.pair x i j ≤ dist (v i) (v j) + t := by
  apply le_trans _ (D.span ..)
  rw [← n_mul_time r b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dist_chord_tip ..) (by positivity)

lemma loss_step (hx : x ∈ grid ι D.m) :
    D.loss x i ^ 2 + D.progress i i x ≤ (‖v i‖ + t)^2 + (reach v i t)^2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i (grid_box hx)).1
  rw [← n_mul_time r b] at hr
  have ht := (time r b).property.1
  have hb := pow_le_pow_left₀ (by positivity) hr 2
  have hc : 0 ≤ ((time r b):ℝ) *
      (N r b * dist (D.g (x+step i 1)) (D.g x)) ^ 2 := by positivity
  unfold loss y progress pot
  rw [← n_mul_time r b]
  linear_combination (N r b : ℝ)^2 *
    cn (D.g x) (D.F i) (time r b) (D.g (x+step i 1)) + ha + hb + hc

def lossBound (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t)^2 + (reach v i t)^2 - 2*‖v i‖^2 + 4*err v i t)

lemma loss_avg : (𝔼 x ∈ grid ι D.m, D.loss x i) ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m)
    (fun x => D.loss x i) (fun _ => 1)
  simp only [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  have hl := expect_le ne (fun x hx => D.loss_step i hx)
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp (D.mean_progress i i)).1
  rw [real_inner_self_eq_norm_sq] at hp
  linear_combination hl + hp

def skew (i j : ι) (x : ι → ℕ) : ℝ :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

omit [Space X] in
lemma skew_avg :
    2*dist (v i) (v j)^2 - 8*(err v i t + err v j t) ≤ 𝔼 x ∈ grid ι D.m, D.skew i j x := by
  simp only [skew, expect_sub_distrib, expect_add_distrib]
  rw [dist_eq_norm, norm_sub_sq_real]
  have ii := (abs_le.mp (D.mean_progress i i)).1
  have jj := (abs_le.mp (D.mean_progress j j)).1
  have ij := (abs_le.mp (D.mean_progress i j)).2
  have ji := (abs_le.mp (D.mean_progress j i)).2
  rw [real_inner_self_eq_norm_sq] at ii jj
  rw [real_inner_comm] at ji
  linear_combination ii + jj + ij + ji

lemma skew_le (x : ι → ℕ) :
    D.skew i j x / 2 ≤ (D.loss x i + D.pair x i j + D.loss x j) * (dist (v i) (v j) + t) := by
  let a := D.g (x + step i 1)
  let c := D.g (x + step j 1)
  have he : D.skew i j x / 2 =
      N r b * r.h * cross a c (D.F i) (D.F j) := by
    unfold skew progress pot cross a c
    ring
  have ht := D.tol_pos
  have hr := r.hpos
  calc
    _ ≤ N r b * r.h * (dist a c * dist (D.F i) (D.F j)) :=
      he.trans_le (mul_le_mul_of_nonneg_left (cross_le ..) (by positivity))
    _ = (N r b * dist a c) * (r.h * dist (D.F i) (D.F j)) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (D.span ..) (by positivity) ?_
      · unfold loss pair
        simp only [← mul_add]
        exact mul_le_mul_of_nonneg_left
          ((dist_triangle_right a c (D.y x j)).trans
            (add_le_add_left (dist_triangle a (D.y x i) (D.y x j)) _)) (by positivity)
      · unfold loss pair; positivity

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d+t)^2 - d^2 + 2*t*(d+t) + 2*(d+t)*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

lemma pair_avg :
    (𝔼 x ∈ grid ι D.m, (D.pair x i j - dist (v i) (v j))^2) ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let d := dist (v i) (v j)
  have pt (x : ι → ℕ) (_ : x ∈ grid ι D.m) :
      (D.pair x i j - d)^2 + D.skew i j x ≤
      ((d+t)^2 + d^2 + 2*t*(d+t)) + 2*(d+t) * (D.loss x i + D.loss x j) := by
    dsimp [d]
    have h := D.pair_le x i j
    linear_combination 2 * D.skew_le i j x +
      pow_le_pow_left₀ (D.pair_nonneg ..) h 2 + 2*t*h
  have h := expect_le_expect pt
  rw [expect_add_distrib, expect_add_distrib, expect_const (grid_nonempty D.m_pos),
    ← mul_expect, expect_add_distrib] at h
  dsimp only [d] at h
  dsimp only [pairBound]
  linear_combination h + D.skew_avg i j +
    2*(dist (v i) (v j) + t) * D.loss_avg i + 2*(dist (v i) (v j) + t) * D.loss_avg j

def bill (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j))^2

lemma loss_le_bill (x : ι → ℕ) : (∑ i, D.loss x i) ≤ D.bill x := by
  unfold bill
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma bill_nonneg (x : ι → ℕ) : 0 ≤ D.bill x :=
  (sum_nonneg fun _ _ => D.loss_nonneg ..).trans (D.loss_le_bill x)

lemma pair_le_bill (x : ι → ℕ) (i j : ι) :
    (D.pair x i j - dist (v i) (v j))^2 ≤ D.bill x := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => D.loss_nonneg ..) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun k => (D.pair x i k - dist (v i) (v k))^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

def billBound (v : ι → Vec) (t : ℝ) : ℝ :=
  (∑ i, lossBound v i t) + ∑ i, ∑ j, pairBound v i j t

lemma bill_avg : (𝔼 x ∈ grid ι D.m, D.bill x) ≤ billBound v t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..)

lemma continuous_billBound (v : ι → Vec) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop

lemma billBound_zero (v : ι → Vec) : billBound v 0 = 0 := by
  have herr (i : ι) : err v i 0 = 0 := by simp [err]
  have hl (i : ι) : lossBound v i 0 = 0 := by
    unfold lossBound
    rw [herr]
    unfold reach
    convert Real.sqrt_zero using 1
    congr 1; ring
  simp [billBound, pairBound, herr, hl]

end Frame

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def mid (f g : Mesh ι X) : Mesh ι X :=
  fun x => chord (f x) (g x) halfTime

def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X) : Prop :=
  ∀ (i : ι) (x : ι → ℕ), (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g (x + step i (h i))) ≤ h i * p i

def Smooth (l : ℕ) (f g : Mesh ι X) : Prop :=
  ∀ P : Mesh ι X → Prop, (∀ y ∈ box ι l, P (fun x => f (x + y))) →
    (∀ u v, P u → P v → P (mid u v)) →
    P g

omit [Fintype ι] in
private lemma halve {m n : ℕ} {p : ι → ℝ} {h : ι → ℕ} (k : ι) {g : Mesh ι X}
    (hg : Axis m n p (h + step k (h k)) g) :
    Axis m n p h (mid g (fun x => g (x + step k (h k)))) := by
  intro i x hx
  let s := step k (h k)
  have bound (j) : (x + step i (h i) + s) j ≤ m + (h + s) j := by
    rw [Pi.add_apply, Pi.add_apply h, ← add_assoc]
    gcongr; exact hx j
  have hn : (0:ℝ) ≤ n := by positivity
  unfold mid
  by_cases hik : i = k
  · subst i
    rw [chord_halfTime_symm]
    refine (mul_le_mul_of_nonneg_left (dist_chord_tip ..) hn).trans ?_
    specialize hg k x
    rw [Pi.add_apply h _ k, step_self, step_add, ← add_assoc] at hg
    rw [coe_halfTime]
    specialize hg bound
    push_cast at hg
    linear_combination hg / 2

  · specialize hg i
    simp only [Pi.add_apply h _ i, step_of_ne hik, add_zero] at hg
    refine (mul_le_mul_of_nonneg_left (dist_chord_le ..) hn).trans ?_
    have h0 := hg x (fun j => (Nat.le_add_right ..).trans (bound j))
    have h1 := hg (x+s)
    rw [add_right_comm] at h1
    rw [coe_halfTime]
    linear_combination h0/2 + h1 bound /2

private lemma descent {l : ℕ} (hl : ∃ k : ℕ, l = 2^k) (P : (ι → ℕ) → Prop)
    (base : P (fun _ => l))
    (move : ∀ h i, P (h + step i (h i)) → P h) :
    P (fun _ => 1) := by
  obtain ⟨a,ha⟩ := hl
  have lp : 0 < l := by rw [ha]; positivity
  by_contra bad
  let ok (h : ι → ℕ) := ∀ i, ∃ k : ℕ, h i * 2^k = l
  let s := (box ι l).filter fun h => ok h ∧ ¬ P h
  have mem (h) : h ∈ s ↔ ok h ∧ ¬ P h := by
    rw [mem_filter, and_iff_right_iff_imp]
    intro hh
    refine mem_box.mpr fun i => ?_
    obtain ⟨k,e⟩ := hh.1 i
    exact e ▸ Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨h, hh, hmax⟩ := exists_maximal (s := s)
    ⟨fun _ => 1, (mem _).mpr ⟨fun i => ⟨a, by rw [one_mul, ha]⟩, bad⟩⟩
  obtain ⟨okh, nh⟩ := (mem _).mp hh
  obtain ⟨i, ne⟩ : ∃ i, h i ≠ l := by
    by_contra! e
    exact nh (funext e ▸ base)
  obtain ⟨_ | k,e⟩ := okh i
  · simp at e; contradiction
  let h' := h + step i (h i)
  have ok' : ok h' := by
    intro j
    by_cases he : j = i
    · subst j
      refine ⟨k, (?_ : _ = _).trans e⟩
      rw [show h' i = h i + h i by simp [h'], pow_succ]
      ring
    · simpa [h', step_of_ne he] using okh j
  have hle : h ≤ h' := fun _ => Nat.le_add_right ..
  have hh' : h' ∈ s := (mem _).mpr ⟨ok', mt (move h i) nh⟩
  have hle' := hmax hh' hle i
  simp [h'] at hle'
  rw [hle', zero_mul] at e
  omega

lemma smooth {m n l : ℕ} {p : ι → ℝ} {f : Mesh ι X}
    (hl : ∃ k : ℕ, l = 2^k) (hf : Axis m n p (fun _ => l) f) :
    ∃ g, Axis m n p (fun _ => 1) g ∧ Smooth l f g := by
  let P (h : ι → ℕ) := ∃ g, Axis m n p h g ∧ ∀ y ≤ h, Smooth l f (fun x => g (x+y))
  suffices hp : P (fun _ => 1) by
    obtain ⟨g,hg,H⟩ := hp
    exact ⟨g,hg,by simpa using H 0 (fun _ => Nat.zero_le _)⟩
  apply descent hl P
  · exact ⟨f,hf, fun y hy _ root _ => root y (mem_box.mpr hy)⟩
  · rintro h i ⟨g,hg,H⟩
    refine ⟨_, halve i hg, ?_⟩
    intro y hy Q base move
    let s := step i (h i)
    have h1 := H y (hy.trans fun _ => Nat.le_add_right ..) Q base move
    have h2 := H (y + s) (add_le_add hy le_rfl) Q base move
    simp only [← add_assoc] at h2
    exact move _ _ h1 h2

omit [Space X] in
lemma Axis.fine {m n : ℕ} {p : ι → ℝ} {g : Mesh ι X}
    (hg : Axis m n p (fun _ => 1) g)
    (x) (hx : x ∈ grid ι m) (i : ι) :
    n * dist (g x) (g (x + step i 1)) ≤ p i := by
  simpa using hg i x (fun j => Nat.le_succ_of_le (mem_box.mp (grid_unit_step hx i) j))

end Regularize

section Setup

variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → Vec}

def tol (v : ι → Vec) (C h : ℝ) : ℝ :=
  h * (2*C + 2 + 4*extent v)

def Net (v : ι → Vec) (A : Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)

lemma Batch.sq_le (r : Batch) : r.h^2 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

lemma Batch.cube_le (r : Batch) : r.h^3 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

variable {A : Boundary ι r → X}

lemma Net.bound (h : Net v A) (a b) :
    dist (A a) (A b) ≤ dist (refPos r v a) (refPos r v b) + r.h^3 :=
  sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2

lemma le_tol {C : ℝ} (hc : 0 ≤ C) (v : ι → Vec) (r : Batch) :
    r.h ≤ tol v C r.h := by
  have hw := extent_nonneg v
  exact le_mul_of_one_le_right r.hpos.le (by linarith)

private lemma Net.frame_aux [Space X] (h : Net v A) {m l : ℕ}
    (hm : m ≤ N r b) (hm2 : N r b ≤ 2*m)
    (hl : ∃ k : ℕ, l = 2^k)
    (hd : ∃ d, l = d*b.n)
    (pad : m+l ≤ N r b + b.n)
    (vlo : r.h^2 ≤ (l:ℝ)/(N r b))
    (vhi : (l:ℝ)/(N r b) ≤ r.h)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (m+l),
      dist (f x) (A (mark r b x)) ≤ (l/(N r b):ℝ) * (C*r.h)) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have hn : (0:ℝ) < N r b := by exact_mod_cast N_pos ..
  let q := (l:ℝ) / N r b
  have hq : 0 ≤ q := (sq_nonneg _).trans vlo
  have hr := r.hpos
  have hw := extent_nonneg v
  have er (x) (hx : x ∈ box ι (m+l)) :
      refPos r v (mark r b x) = pos v r.side (cell b.n x) := by
    apply ref_anchor
    apply cell_box b.pos
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  have hax : Axis m (N r b) (fun i => ‖v i‖ + tol v C r.h) (fun _ => l) f := by
    obtain ⟨d,he⟩ := hd
    have hqd : q = (d:ℝ)/r.side := by
      rw [show q = (l:ℝ) / N r b from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne']
    intro i x hx
    let y := x + step i l
    have hy : y ∈ box ι (m+l) := mem_box.mpr hx
    have hx0 : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (hx j)
    suffices hxy : dist (f x) (f y) ≤ q * (‖v i‖ + tol v C r.h) by
      calc
        _ ≤ (N r b : ℝ) * (q * (‖v i‖ + tol v C r.h)) :=
          mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, show q = (l:ℝ) / N r b from rfl, mul_div_cancel₀ _ hn.ne']
    have hh := h.bound (mark r b x) (mark r b y)
    have ey : cell b.n y = cell b.n x + step i d := by
      unfold y
      rw [he, cell_step b.pos]
    rw [er _ hx0, er _ hy, ey, dist_pos_step, ← hqd] at hh

    refine (dist_triangle4 _ (A (mark r b x)) (A (mark r b y)) _).trans ?_
    rw [dist_comm _ (f y)]
    unfold tol
    have slack : 0 ≤ q*r.h*(1+4*extent v) := by positivity
    change ∀ x ∈ _, _ ≤ q * _ at hf
    change _ ≤ q at vlo
    linear_combination hf x hx0 + hh + hf y hy + r.h*vlo + slack
  obtain ⟨g,hg,hs⟩ := smooth hl hax
  refine ⟨⟨m,hm,hm2,g, A ∘ far r, le_tol hc .., hg.fine, ?_, ?_⟩,rfl,rfl,hs⟩
  · intro x hx i
    have hx' : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (mem_box.mp hx j).trans (Nat.le_add_right ..)
    have ha z (hz : z ∈ box ι (m+l)) :
        dist (refPos r v (mark r b z)) (pos v (N r b) z) ≤ r.h * extent v := by
      rw [er z hz]
      refine (cell_dist b.pos v r.side z).trans ?_
      rw [r.inv_side]
      exact mul_le_mul_of_nonneg_right r.sq_le hw
    have hg0 : dist (g x) (A (mark r b x)) ≤ r.h * (C+1+3*extent v) := by
      refine hs (fun g => dist (g x) (A (mark r b x)) ≤ _) (fun y hy => ?_)
        (fun u v hu hv => Geoconvex.closedBall _ _ hu hv halfTime)
      have hz := box_add hx hy
      apply (dist_triangle _ (A (mark r b (x+y))) _).trans
      rw [dist_comm _ (A (mark r b x))]
      have dz := ha _ hz
      rw [dist_comm] at dz
      have hxy := dist_triangle4 (refPos r v (mark r b x)) (pos v (N r b) x)
        (pos v (N r b) (x+y)) (refPos r v (mark r b (x+y)))
      linear_combination hf _ hz + (C*r.h)*(vhi.trans r.h_le) +
        h.bound (mark r b x) (mark r b (x+y)) + r.cube_le +
        hxy + ha _ hx' + dz + dist_pos_add v x hy (N r b) + (extent v)*vhi

    calc
      _ ≤ r.h*(C+1+3*extent v) + (r.h^3 + r.h * extent v) := by
        refine (abs_sub_le _ (dist (A (mark r b x)) (A (far r i))) _).trans (add_le_add
          ((abs_dist_sub_le ..).trans hg0) ?_)
        exact (abs_sub_le _ (dist (refPos r v (mark r b x)) (refPos r v (far r i))) _).trans
          (add_le_add (h ..) ((abs_dist_sub_le ..).trans (ha _ hx')))
      _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h*hc
  · intro i j
    refine (mul_le_mul_of_nonneg_left (h.bound (far r i) (far r j)) hr.le).trans ?_
    simp only [far, refPos, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
    rw [mul_add, ← mul_assoc, mul_comm r.h (r.n:ℝ), r.n_mul_h, one_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_right hr.le (r.cube_le.trans r.h_le)).trans (le_tol hc ..))

lemma Net.lower [Space X] (h : Net v A)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (N r b),
      dist (f x) (A (mark r b x)) ≤ r.h^2*C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth (L r b) f D.g := by
  refine h.frame_aux (core_le ..) (core_twice ..) (L_pow ..)
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_
  rw [core_L, L_div_N]
  exact fun x hx => (hf x hx).trans_eq (by ring)

lemma Net.upper [Space X] (h : Net v A) (b : Batch)
    {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1,(one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Schanuel.Cube.Plane
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Set Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K S : Type} [Field K]

structure Base (H : Price K Plane) : Prop where
  dist : H.d = dist
  minimal (p : Price K Plane) : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H

def Homog (p : Price K Plane) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x, p.pull (t • ·) x = t * p x

private lemma minimal {D : Set (Price K S)} (h : IsCompact D) (hne : D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D, (∀ x, q x ≤ p x) → q = p := by
  let : PartialOrder (Price K S) :=
    PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_, m⟩ =>
    ⟨p, m.prop, fun _ g k => (m.eq_of_le g k).symm⟩
  intro c hc hc' y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p, hp, hp'⟩ := h.exists_mapClusterPt (f := atTop) (u := Subtype.val)
    (le_principal_iff.mpr (mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2))
  refine ⟨p, hp, fun z hz x => ?_⟩
  exact (isClosed_le (Price.continuous_eval x) (continuous_const (y := z x))).mem_of_mapClusterPt hp'
    ((eventually_ge_atTop (⟨z, hz⟩ : c)).mono fun _ g => g x)

lemma compact_plane [Geometry K] : IsCompact {p : Price K Plane | p.d = dist} :=
  Geodesic.proper.isCompact_preimage (isCompact_singleton (x := dist))

lemma base [Laws] [NumberField K] [Geometry K] : ∃ H : Price K Plane, Base H :=
  let ⟨H, h, m⟩ := minimal compact_plane (Laws.plane K)
  ⟨H, h, m⟩

lemma Homog.place {p : Price K Plane} (h : Homog p) {t : ℝ} (ht : 0 ≤ t)
    (v : S → Plane) (x) : p.pull (fun i => t • v i) x = t * p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht (Obj.map v x)

private def zoom (p : Price K Plane) {t : ℝ} (ht : 0 < t) :=
  (p.pull (t • ·)).scale t⁻¹ (by positivity)

private lemma zoom_d {p : Price K Plane} (h : p.d = dist) {t : ℝ} (ht : 0 < t) :
    (zoom p ht).d = dist := by
  funext x y
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']

section
variable [Laws] [Geometry K] {p : Price K Plane}

private lemma convex (h : p.d = dist) (f g : S → Plane)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x) :
    p.pull (fun i => (1-t) • f i + t • g i) x ≤
      (1-t) * p.pull f x + t * p.pull g x := by
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

private lemma zoom_le (h : p.d = dist) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1)
    (x) : zoom p ht x ≤ p x := by
  rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le, hle⟩ x
  rw [Geodesic.pull_id, show p.pull (fun _ => 0) x = 0 from Laws.colocate ..] at g
  simpa only [mul_zero, smul_zero, zero_add, id_eq] using g

omit [Geometry K] in
private lemma homogeneous (h : ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → zoom p ht = p) : Homog p := by
  have small (t : ℝ) (ht : 0 < t) (hle : t ≤ 1) (x) :
      p.pull (t • ·) x = t * p x := by
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (fun q : Price K Plane => q x) (h ht hle)
  intro t ht x
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_smul, zero_mul]; exact Laws.colocate ..
  rcases le_total t 1 with le|le
  · exact small t ht le x
  have g := small t⁻¹ (by positivity) (inv_le_one_of_one_le₀ le) (Obj.map (t • ·) x)
  rw [Price.pull_apply, Obj.map_map, show ((t⁻¹ • ·) ∘ (t • ·)) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm

lemma Base.homog (h : Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) (zoom_le h.dist ht hle)

lemma Homog.add (h : Homog p) (hd : p.d = dist)
    (f g : S → Plane) (x) :
    p.pull (fun i => f i + g i) x ≤ p.pull f x + p.pull g x := by
  have a := convex hd f g (t := 1/2) (by constructor <;> norm_num) x
  have b := h.place (t := 1/2) (by norm_num) (fun i => f i + g i) x
  simp_rw [smul_add] at b
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, b] at a
  linarith only [a]

end

private lemma base_edge (e : K →+* ℂ) (a b : S) :
    Obj.base e (Raw.edge K a b (Fin 2)).obj = (Raw.edge ℂ a b (Fin 2)).obj := by
  apply congrArg (fun t => (Raw.of (Layout.wire a b (Fin 2)) t).obj)
  show (fun i => e (wire _ K i)) = _
  ext; simp [wire]

private lemma extends_homog [Laws] (p : Price K Plane) (hd : p.d = dist)
    (h : Homog p) (e : K →+* ℂ) :
    ∃ q : Price ℂ Plane, q.d = dist ∧ Homog q ∧ ∀ x, q (Obj.base e x) = p x := by
  have := Geodesic.geometry (RingHom.id ℂ)
  let D := {q : Price ℂ Plane | ∀ x, q (Obj.base e x) = p x}
  have dist' (q) (hq : q ∈ D) : q.d = dist := by
    rw [← hd]
    funext a b
    rw [Price.d, ← base_edge e]; exact hq _
  have cmp : IsCompact D := compact_plane.of_isClosed_subset
    (by
      unfold D; rw [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (Price.continuous_eval _) continuous_const)
    (fun q hq => dist' q hq)
  obtain ⟨q, hq, m⟩ := minimal cmp (Laws.lift e p)
  have dq := dist' q hq
  refine ⟨q, dq, homogeneous ?_, hq⟩
  intro t ht le
  refine m _ ?_ (zoom_le dq ht le)
  intro x
  rw [zoom, Price.scale_apply, inv_mul_eq_iff_eq_mul₀ ht.ne',
    Price.pull_apply, Obj.map_base, hq]
  exact h _ ht.le _

lemma Base.profile [Laws] {p : Price K Plane} (h : Base p) (e : K →+* ℂ) :
    ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
        v.ρ L (e ∘ T) = p.ρ (Raw.of L T).obj := by
  have := Geodesic.geometry e
  obtain ⟨q, hd, hom, ext⟩ := extends_homog p h.dist h.homog e
  have cx := Geodesic.geometry (RingHom.id ℂ)
  obtain ⟨v, hv⟩ := Laws.profile q
  have log {X} [Finite X] [Nonempty X] (L : Layout Plane X) T :
      v.log L T = q (Raw.of L T).obj := by
    rw [Flat.Profile.log, hv]
    by_cases hx : (Raw.of L T).obj = 0
    · simp [hx]
    · rw [q.ρ_of hx, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro a b
    rw [← hd]
    have g := log (Layout.wire a b (Fin 2)) (wire _ ℂ)
    rw [Flat.Profile.log, v.wire_eq, Real.logb_rpow (by norm_num) (by norm_num),
      show bits (Fin 2) = 1 by norm_num [bits], mul_one] at g
    exact g
  · intro S X _ _ L T f g a b ha hb
    rw [log, log, log]
    have z := hom.add hd (fun i => a • f i) (fun i => b • g i) (Raw.of L T).obj
    rw [hom.place ha, hom.place hb] at z
    exact z
  · intro X _ _ L T
    rw [hv]
    change q.ρ (Obj.base e (Raw.of L T).obj) = _
    simp only [Price.ρ, Obj.base_eq_zero, ext]

def Certified (H : Price K Plane) (v : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (η : ℝ) : Prop :=
  ∀ q : Price K S,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L, q x ≤ H.pull v x + η) →
    H.pull v T - 1/8 ≤ q T

private lemma compactness [Geometry K] {H : Price K Plane} (h : Base H)
    (tgt : Obj K Plane) :
    ∃ (A : Finset Plane) (B : Finset (Obj K Plane)) (η : ℝ), 0 < η ∧ η ≤ 1/4 ∧
      ∀ p : Price K Plane,
        (∀ a ∈ A, ∀ b ∈ A, |p.d a b - dist a b| ≤ η) →
        (∀ x ∈ B, p x ≤ H x + η) → H tgt - 1/8 ≤ p tgt := by
  by_contra! bad

  let J := Finset Plane × Finset (Obj K Plane) × ℕ
  let F : Ultrafilter J := Ultrafilter.of (atTop ×ˢ (atTop ×ˢ atTop))
  have f : (F : Filter J) ≤ atTop ×ˢ (atTop ×ˢ atTop) := Ultrafilter.of_le _
  have ta : Tendsto (fun i : J => i.1) F atTop := tendsto_fst.mono_left f
  have tb : Tendsto (fun i : J => i.2.1) F atTop :=
    (tendsto_fst.comp tendsto_snd).mono_left f
  have tn : Tendsto (fun i : J => i.2.2) F atTop :=
    (tendsto_snd.comp tendsto_snd).mono_left f
  let η (i : J) : ℝ := min (1/(i.2.2+1 : ℝ)) (1/4)
  choose p hd hb hlo using fun i : J =>
    bad i.1 i.2.1 (η i) (by unfold η; positivity) (min_le_right ..)
  have lim : Tendsto η F (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp tn).min
      (tendsto_const_nhds (x := (1:ℝ)/4))
    rwa [min_eq_left (by norm_num : (0:ℝ) ≤ 1/4)] at this

  have limd : Tendsto Price.d (F.map p : Filter (Price K Plane)) (𝓝 dist) := by
    refine tendsto_map'_iff.mpr (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ lim))
    filter_upwards [ta.eventually (eventually_finset_mem_atTop a),
      ta.eventually (eventually_finset_mem_atTop b)] with i ha hb'
    exact hd i a ha b hb'
  obtain ⟨q, hq, lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto limd
  have l (x) := ((Price.continuous_eval x).tendsto q).comp (show Tendsto p F (𝓝 q) from lq)
  have eq : q = H := by
    refine h.minimal q hq fun x => ?_
    rw [← add_zero (H x)]
    refine le_of_tendsto_of_tendsto (l x) (tendsto_const_nhds.add lim) ?_
    filter_upwards [tb.eventually (eventually_finset_mem_atTop x)] with i hi
    exact hb i x hi
  have low := le_of_tendsto' (l tgt) fun i => (hlo i).le
  rw [eq] at low
  linarith only [low]

lemma Base.certified [Geometry K] {H : Price K Plane} (h : Base H) [Finite S]
    (s : S → Plane) (T : Obj K S) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (v : ι → Plane) (k : S → ι),
      v ∘ k = s ∧ ∃ L η, 0 < η ∧ η ≤ 1/4 ∧ Certified H v (Obj.map k T) L η := by
  obtain ⟨A, B, η, hη, le, g⟩ := compactness h (Obj.map s T)
  let D := insert (0:Plane) (range s ∪ A ∪ ⋃ x ∈ B, x.supp)
  have hd : D.Finite :=
    (((finite_range s).union A.finite_toSet).union (B.finite_toSet.biUnion
      fun x _ => x.finite_supp)).insert _
  have : Nonempty D := ⟨⟨0, mem_insert ..⟩⟩
  let v : D → Plane := Subtype.val
  let f := Function.invFun v
  have e {a} (ha : a ∈ D) : v (f a) = a := Function.invFun_eq ⟨⟨_, ha⟩, rfl⟩
  have vk : v ∘ (f ∘ s) = s :=
    funext fun i => e (.inr (.inl (.inl (mem_range_self i))))
  refine ⟨D, hd.fintype, this, v, f ∘ s, vk, B.image (Obj.map f), η, hη, le, ?_⟩
  intro q dq test
  rw [Price.pull_apply, Obj.map_map, vk, ← Obj.map_map]
  refine g (q.pull f) ?_ ?_
  · intro a ha b hb
    specialize dq (f a) (f b)
    rw [e (.inr (.inl (.inr ha))), e (.inr (.inl (.inr hb)))] at dq
    rwa [Price.d_pull]
  · intro x hx
    specialize test _ (Finset.mem_image_of_mem _ hx)
    have eq : EqOn (v ∘ f) id x.supp :=
      fun _ hi => e (.inr (.inr (mem_iUnion₂_of_mem hx hi)))
    rw [Price.pull_apply, Obj.map_map, Obj.map_congr eq, Obj.map_id] at test
    exact test

variable {ι B : Type}

abbrev Device.reindex (d : Device K ι B) (k : S → ι) : Device K S B :=
  { d with tile := fun i => d.tile i ∘ k }

lemma Device.place_map (d : Device K ι B) (k : S → ι) (i) (T) :
    d.place i (Obj.map k T) = (d.reindex k).place i T :=
  Obj.map_map ..

lemma Good.reindex {H : Price K Plane} {w : Outline H}
    {v : ι → Plane} {k : S → ι} {T : Obj K S} {L : Finset (Obj K S)}
    {L' : Finset (Obj K ι)} {d : Device K ι w.B}
    (g : Good w v (Obj.map k T) L' d)
    (h : ∀ x ∈ L, Obj.map k x ∈ L') :
    Good w (v ∘ k) T L (d.reindex k) where
  sparse := g.sparse
  lower q hq := by
    have := g.lower q hq
    simp_rw [Device.place_map] at this
    rw [Price.pull_comp]
    exact this
  upper f p hp := by
    obtain ⟨q, eq, bound, e, nn, le, tile⟩ := g.upper f p hp
    refine ⟨q, eq, bound, e, nn, le, fun i x hx => ?_⟩
    specialize tile i _ (h x hx)
    rw [Device.place_map] at tile
    rw [Price.pull_comp]
    exact tile
  rough f p := by
    obtain ⟨q, eq, bound, tile⟩ := g.rough f p
    refine ⟨q, eq, bound, fun i x => ?_⟩
    rw [← Device.place_map]
    exact tile ..

structure Challenge (K ι : Type) [Field K] where
  H : Price K Plane
  base : Base H
  v : ι → Plane
  T : Obj K ι
  L : Finset (Obj K ι)
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1/4
  cert : Certified H v T L η

def Challenge.Won (c : Challenge K ι) : Prop :=
  ∃ w : Outline c.H, ∀ t : ℕ, ∃ d : Device K ι w.B, t ≤ d.N ∧ Good w c.v c.T c.L d

lemma reduction [Geometry K]
    (win : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (c : Challenge K ι), c.Won)
    {H : Price K Plane} (h : Base H) : Square H := by
  intro S _ _ s T L
  obtain ⟨ι, _, _, v, k, rfl, B, η, pos, le, cert⟩ := h.certified s T
  let M := insert (Obj.map k T) (B ∪ L.image (Obj.map k))
  let c : Challenge K ι :=
    ⟨H, h, v, Obj.map k T, M, Finset.mem_insert_self .., η, pos, le,
      fun q g e => cert q g (fun x hx => e x
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))⟩
  obtain ⟨w, p⟩ := win c
  refine ⟨w, fun t => ?_⟩
  obtain ⟨d, large, good⟩ := p t
  exact ⟨d.reindex k, large, good.reindex fun x hx => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)

def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side

lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _

lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)

variable (K ι)

abbrev scaffold : Raw K (Sites ι r b) :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) (Fin 2)

lemma support (x : (scaffold K ι r b).X) (h : (scaffold K ι r b).val x ≠ 0) :
    (scaffold K ι r b).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = fun s _ => f s := by
  change (∏ s, shared _ _ K (x s)) ≠ 0 at h
  have k (s) : ∀ i j, x s i = x s j := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) (ite_eq_right e)
  constructor
  · apply prod_eq_one
    intro s _
    exact ite_eq_left (k s)
  · exact ⟨fun s => x s (.inl boxZero), funext fun s => funext fun _ => k ..⟩

lemma sparse : (Function.support (scaffold K ι r b).val).ncard ≤
    2 ^ (budget ι r * J ι r b) := by
  let g (f : Slots ι r b → Fin 2) : (scaffold K ι r b).X := fun s _ => f s
  have sub : Function.support (scaffold K ι r b).val ⊆ g '' Set.univ := by
    intro x hx
    obtain ⟨f, rfl⟩ := (support K ι r b x hx).2
    exact ⟨f, trivial, rfl⟩
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Slots, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, budget, mul_assoc, le_refl]

abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _
  indicator x := or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1

variable {K ι r b}

def baseline (p : Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c, p.width (pins c)

lemma baseline_nonneg (p : Price K (Boundary ι r)) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => p.width_nonneg _)

lemma continuous_baseline : Continuous (baseline : Price K (Boundary ι r) → _) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Price.continuous_eval _)

lemma expense (q : Price K (Sites ι r b)) :
    q (scaffold K ι r b).obj =
      J ι r b * (r.side * ∑ c, q.width (span b c)) := by
  unfold scaffold
  rw [Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change (∑ c, ∑ _ : Fin (r.side * J ι r b), q.width (span b c)) = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    ← mul_sum]
  ring
  exact fun _ _ => Raw.label_ne _ _ _

lemma expense_le (q : Price K (Sites ι r b))
    (h : ∀ c, q.width (span b c) ≤ (q.pull Sum.inl).width (pins c)) :
    q (scaffold K ι r b).obj ≤ J ι r b * baseline (q.pull Sum.inl) := by
  rw [expense, baseline]
  gcongr with c
  exact h c

lemma pins_le [Laws] (q : Price K (Sites ι r b)) (c) :
    (q.pull Sum.inl).width (pins c) ≤ q.width (span b c) := by
  rw [Price.width_pull]
  apply Laws.width_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨.inl z, rfl⟩

lemma expense_ge [Laws] (q : Price K (Sites ι r b)) :
    J ι r b * baseline (q.pull Sum.inl) ≤ q (scaffold K ι r b).obj := by
  rw [expense, baseline]
  gcongr with c
  exact pins_le q c

lemma width_gap [Laws] (q : Price K (Sites ι r b)) {g : ℝ}
    (h : q (scaffold K ι r b).obj ≤ J ι r b * (baseline (q.pull Sum.inl) + g)) (c) :
    q.width (span b c) - (q.pull Sum.inl).width (pins c) ≤ r.h ^ 2 * g := by
  rw [expense, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (J_pos ..)), ← sub_le_iff_le_add',
    baseline, ← mul_sub, ← sum_sub_distrib] at h
  rw [← r.inv_side, le_inv_mul_iff₀ (Nat.cast_pos.mpr r.side_pos)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  exact single_le_sum (fun i _ => sub_nonneg.mpr (pins_le q i)) (mem_univ c)

lemma rough [Laws] [Nonempty ι] {B' : Type}
    (f : Boundary ι r → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ Hidden ι r b), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q (scaffold K ι r b).obj ≤ (budget ι r:ℝ) * J ι r b * p.width f ∧
        ∀ i W, q ((device K ι r b).place i W) = 0 := by
  let a := anchor (ι := ι) r 0
  let k : B' ⊕ Hidden ι r b → B' := Sum.elim id (fun _ => f a)
  refine ⟨p.pull k, by rw [← Price.pull_comp]; exact Geodesic.pull_id p, ?_⟩
  dsimp only
  rw [← Price.pull_comp]
  let q := p.pull (k ∘ Sum.map f id)
  have hw (c : Cell ι r) : q.width (span b c) ≤ p.width f := by
    unfold q
    rw [Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨pins c z, rfl⟩
    · exact ⟨a, rfl⟩
  constructor
  · rw [expense]
    calc
      _ ≤ J ι r b * (r.side * ∑ _ : Cell ι r, p.width f) := by
        gcongr with c; exact hw c
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, budget, Nat.cast_mul]; ring
  · intro i W
    rw [Price.pull_apply, Device.place, Obj.map_map]
    exact Laws.colocate p W (f a)

namespace Challenge

variable (c : Challenge K ι)

def price : Price K ι := c.H.pull c.v

def ref (r) := c.H.pull (refPos r c.v)

structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1/8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩

abbrev outline [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r

def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T

lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

lemma Near.pins_bound [Laws] {p : Price K (Boundary ι r)} (h : c.Near p) (i) :
    p.width (pins i) ≤ r.h^2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  refine (Laws.width_star p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h^2 * extent c.v + r.h^2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Near.close [Laws] {q : Price K (Sites ι r b)} (h : c.Near (q.pull Sum.inl))
    (low : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h^2 * c.allowance := by
  let i : Cell ι r := ⟨_, cell_box b.pos x.2⟩
  have w : q.width (span b i) ≤ r.h^2 * c.allowance := by
    rw [allowance, mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width q (span b i) (.inr ⟨x, rfl⟩) (.inl boxZero)).trans w

lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..

end Challenge

def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)

variable {X : Type}

def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)

lemma tile_fill [Nonempty ι] (p : Price K X)
    (A : Boundary ι r → X) (g : Mesh ι X) (x : Tile ι r b) (T) :
    p.pull (fill b A g) ((device K ι r b).place x T) =
      p.pull (stencil g x.val) T := by
  rw [Device.place, Price.pull_apply, Obj.map_map]
  rfl

open CAT

variable [Laws] [Geometry K] [MetricSpace X] [Space X] {p : Price K X}

lemma Smooth.sum (e : p.d = dist) {l m n : ℕ} {f g : Mesh ι X}
    (h : Smooth l f g) (hm : m+l ≤ n) (T) :
    ∑ x ∈ grid ι m, p.pull (stencil g x) T ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T := by
  refine h (fun g => (∑ x ∈ grid ι m, p.pull (stencil g x) T) ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T) ?_ ?_
  · intro y hy
    calc
      _ = ∑ z ∈ (grid ι m).image (· + y), p.pull (stencil f z) T := by
        rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_congr rfl fun x _ => ?_
        rw [show stencil (fun t => f (t + y)) x = stencil f (x+y) from
          funext fun i => congrArg f (add_right_comm ..)]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Price.nonneg ..)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_grid.mpr fun i =>
          (add_lt_add_of_lt_of_le (mem_grid.mp hx i) (mem_box.mp hy i)).trans_le hm
  · intro u v hu hv
    refine (sum_le_sum (fun x _ =>
      Geodesic.chord p e (stencil u x) (stencil v x) halfTime T)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, coe_halfTime]
    linarith only [hu, hv]

omit [Laws] [Geometry K] [MetricSpace X] [Space X] in
lemma boundary_fill (b) (A : Boundary ι r → X) (g : Mesh ι X) :
    (p.pull (fill b A g)).pull Sum.inl = p.pull A :=
  (Price.pull_comp ..).symm

lemma Smooth.expense (e : p.d = dist) {A : Boundary ι r → X} {g}
    (h : Smooth b.n (A ∘ mark r b) g) :
    p.pull (fill b A g) (scaffold K ι r b).obj ≤
      J ι r b * baseline (p.pull A) := by
  refine h (fun g => p.pull (fill b A g) _ ≤ _) ?_ ?_
  · intro y hy
    rw [← boundary_fill b A (fun x => (A ∘ mark r b) (x+y))]
    apply expense_le
    intro c
    rw [boundary_fill, Price.width_pull, Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨z, rfl⟩
    · obtain ⟨z, hz, eq⟩ := cell_add b.pos x.val.val hy
      refine ⟨⟨z, hz⟩, ?_⟩
      change A (anchor r (c.val + z)) = A (anchor r (cell b.n (x.val.val+y)))
      rw [eq, x.property]
  · intro u v hu hv
    have eq : fill b A (mid u v) =
        fun i => chord (fill b A u i) (fill b A v i) halfTime := by
      ext i
      cases i with
      | inl i => exact (chord_same (A i) halfTime).symm
      | inr => rfl
    rw [eq]
    refine (Geodesic.chord p e ..).trans ?_
    rw [coe_halfTime]
    linarith only [hu, hv]

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end
