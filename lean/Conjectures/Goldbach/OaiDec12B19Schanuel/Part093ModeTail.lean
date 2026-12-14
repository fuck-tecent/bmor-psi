import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Flag
section

/-!
# Flag metric estimates

Abstract part of Schanuel K.4, lemma on window inequalities.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open ShiftedLattice Set MeasureTheory

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y] {P : ℕ}

/-- Contractive decomposition of a lattice state into an ordered
family of pieces of equal weight. -/
structure Flag (I : Fin P → X → Y) : Prop where
  mono (p) : Monotone (I p)
  map_shift (p) (x) (s) : I p (shift x s) = shift (I p x) s
  vol_sum (x) : ∑ p, vol (I p x) = P * vol x

variable {I : Fin P → X → Y}

lemma Flag.strip (h : Flag I) {x y} {s} (hxy : Strip x y s) (p) :
    Strip (I p x) (I p y) s :=
  ⟨by rw [← h.map_shift]; exact h.mono p hxy.1, by rw [← h.map_shift]; exact h.mono p hxy.2⟩

lemma Flag.call_sum_le (h : Flag I) (x y : X) (s : ℝ) :
    ∑ p, call (I p x) (I p y) s ≤ P * call x y s := by
  simp only [call, gap, ← h.map_shift, Finset.sum_sub_distrib]
  rw [h.vol_sum, mul_sub, ← h.vol_sum (y ⊔ _)]
  exact sub_le_sub_right (Finset.sum_le_sum fun p _ =>
    vol_mono (sup_le (h.mono p le_sup_left) (h.mono p le_sup_right))) _

lemma Flag.vol_early (h : Flag I) (x : X) (p : Fin P)
    (hx : Antitone fun q => I q x)
    {y : Y} {R ε : ℝ} (hxy : ∀ q, Strip (I q x) y R)
    (hp : (p.val : ℝ) * (2*R) ≤ P * ε) :
    vol x ≤ vol (I p x) + ε := by
  have hP : (0:ℝ) < P := by exact_mod_cast p.pos
  apply le_of_mul_le_mul_left _ hP
  rw [← h.vol_sum, mul_add]
  calc
    _ ≤ ∑ q : Fin P, (vol (I p x) + if q ∈ Finset.Iio p then 2*R else 0) := by
      apply Finset.sum_le_sum
      intro q _
      split
      · have h := vol_mono ((hxy q).trans (hxy p).symm).1
        rwa [vol_shift, ← two_mul] at h
      next e =>
        rw [add_zero]
        exact vol_mono (hx (by simpa using e))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        show (Finset.univ.filter fun q => q ∈ Finset.Iio p) = Finset.Iio p by ext; simp]
      simpa [Fin.card_Iio] using hp

variable [MetricSpace X] [Priced X]

private def both (x y : X) (s : ℝ) := 2 * (call x y s + call y x s)

private lemma cost (x y : X) :
    dist x y ^ 2 = ∫ s in Ioi 0, both x y s := by
  simp only [both, integral_const_mul]
  exact Priced.dist_sq x y

private lemma int (x y : X) : IntegrableOn (both x y) (Ioi 0) :=
  ((integrable_call x y).add (integrable_call y x)).const_mul _

lemma Flag.dist_sum_le [MetricSpace Y] [Priced Y] (h : Flag I) (x y : X) :
    ∑ p, dist (I p x) (I p y)^2 ≤ P * dist x y ^ 2 := by
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun p _ => int _ _), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun p _ => int _ _) ((int x y).const_mul _)
    (fun s => ?_)
  simp only [both, ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [h.call_sum_le x y s, h.call_sum_le y x s]

private lemma sum_majorant {f : Fin P → ℝ} (hf : Monotone f ∨ Antitone f)
    (h : ∀ q, 0 ≤ f q) (p : Fin P) {w : ℝ}
    (h₁ : w ≤ p.val + 1) (h₂ : w ≤ P - (p.val:ℝ)) :
    w * f p ≤ ∑ q, f q := by
  suffices ∃ s : Finset (Fin P), w ≤ s.card ∧ ∀ q ∈ s, f p ≤ f q by
    obtain ⟨s,hs,hf⟩ := this
    calc
      _ ≤ (s.card : ℝ) * f p := mul_le_mul_of_nonneg_right hs (h p)
      _ ≤ ∑ q ∈ s, f q := by simpa using Finset.sum_le_sum hf
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h _)
  rcases hf with hf|hf
  · exact ⟨Finset.Ici p, by rwa [Fin.card_Ici, Nat.cast_sub p.isLt.le],
      fun q e => hf (Finset.mem_Ici.mp e)⟩
  · exact ⟨Finset.Iic p, by simpa [Fin.card_Iic] using h₁, fun q e => hf (Finset.mem_Iic.mp e)⟩

lemma middle_le {x : Fin P → X} (hx : Monotone x ∨ Antitone x) (y : X)
    (p : Fin P) {w : ℝ} (h₁ : w ≤ p.val + 1) (h₂ : w ≤ P - (p.val:ℝ)) :
    w * dist (x p) y ^ 2 ≤ ∑ q, dist (x q) y ^ 2 := by
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun p _ => int _ _), ← integral_const_mul]
  refine integral_mono ((int _ _).const_mul _) (integrable_finsetSum _ fun p _ => int _ _)
    (fun s => ?_)
  simp only [both, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_left_comm, mul_add w]
  refine mul_le_mul_of_nonneg_left
    (add_le_add
      (sum_majorant (f := fun q => call (x q) y s) ?_ (fun _ => call_nonneg ..) p h₁ h₂)
      (sum_majorant (f := fun q => call y (x q) s) ?_ (fun _ => call_nonneg ..) p h₁ h₂))
    (by norm_num)
  · exact hx.symm.imp (fun h _ _ e => call_anti_left (h e) y s)
      (fun h _ _ e => call_anti_left (h e) y s)
  · exact hx.imp (fun h _ _ e => call_mono_right y (h e) s)
      (fun h _ _ e => call_mono_right y (h e) s)

lemma half_le_twice_avg {x : Fin P → X} (hx : Monotone x ∨ Antitone x) (y : X)
    (p : Fin P) (hp : p.val = P/2) :
    dist (x p) y ^ 2 ≤ 2 * ((∑ q, dist (x q) y ^ 2)/P) := by
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast p.pos)]
  have h₁ : (P : ℝ) ≤ p.val * 2 + 1 := by exact_mod_cast (by omega : P ≤ p.val * 2 + 1)
  have h₂ : (p.val : ℝ)*2 ≤ P := by exact_mod_cast (by omega : p.val * 2 ≤ P)
  linarith [middle_le hx y p (w := P/2) (by linarith) (by linarith)]

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Translation
section

/-!
# Localized analytic rows

Over-sampling a polynomial on the circle, we output jets at a moving point
in the disk. This is a disk version of jet evaluation in MH §C.3. The
buffer (sample count minus coefficient count) allows exponential
localization at the boundary: we can multiply by a peak polynomial of
degree up to the buffer. The resulting explicit kernel is a DFT followed
by a jet matrix, modulo the unused rows. This leaves exactly an innovation
subquotient at the *center* of the disk (see Schanuel §K.4).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix Metric Filter
open scoped Topology

/-- Taylor translation, modes to jet outputs. -/
def jetMatrix (n m : ℕ) (z : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => (j.val.choose i.val : ℂ) * z ^ (j.val - i.val)

variable {n m : ℕ}

lemma jetMatrix_zero (i : Fin m) (j : Fin n) :
    jetMatrix n m 0 i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [jetMatrix, h.ne, zero_pow (Nat.sub_pos_of_lt h).ne']
  · simp [jetMatrix, h]
  · simp [jetMatrix, h.ne', Nat.choose_eq_zero_of_lt h]

lemma analyticAt_jetMatrix (i : Fin m) (j : Fin n) (z : ℂ) :
    AnalyticAt ℂ (fun w => jetMatrix n m w i j) z :=
  analyticAt_const.mul (analyticAt_id.pow _)

private lemma tcoeff_pow (z : ℂ) (j i : ℕ) :
    tcoeff (fun w => w ^ j) z i = (j.choose i : ℂ) * z ^ (j - i) := by
  rw [tcoeff, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, smul_eq_mul, mul_assoc]
  exact inv_mul_cancel_left₀ (by exact_mod_cast i.factorial_ne_zero) _

lemma jetMatrix_inv (h : m ≤ n) (z : ℂ) :
    jetMatrix n m z * jetMatrix m n (-z) = 1 := by
  ext i j
  have hs := hasSum_tcoeff_shift (f := fun w => w ^ j.val) (by fun_prop)
    (show (0 : ℂ) ∈ ball (-z) (‖z‖+1) by simp) i.val
  simp_rw [tcoeff_pow, smul_eq_mul, sub_neg_eq_add, zero_add] at hs
  have e := hs.tsum_eq
  rw [tsum_eq_sum (s := Finset.range n), ← Fin.sum_univ_eq_sum_range] at e
  · rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans (b := jetMatrix m m 0 i j) e ?_
    simp only [jetMatrix_zero, Fin.ext_iff]
  · intro k hk
    have : j.val < k := by simp at hk; omega
    rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul, mul_zero]

lemma jetMatrix_bound {N r : ℕ} (i : Fin m) (j : Fin n) (hi : i.val < r ∨ n ≤ r)
    (hj : j.val < N) {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖jetMatrix n m z i j‖ ≤ (1 + ρ) ^ N / ρ ^ r := by
  rcases lt_or_ge j.val i.val with h|h
  · rw [jetMatrix, of_apply, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  · rw [jetMatrix, of_apply, ← tcoeff_pow]
    refine (norm_tcoeff_le hr (DifferentiableOn.diffContOnCl (by fun_prop)) (C := (1+ρ)^N)
      ?_ _).trans ?_
    · intro w hw
      rw [norm_pow]
      have : ‖w‖ ≤ 1 + ρ := by
        calc
          _ ≤ ‖z‖ + dist w z := by rw [dist_comm]; simpa using dist_triangle (0:ℂ) z w
          _ ≤ _ := add_le_add hz (mem_sphere.mp hw).le
      exact (pow_le_pow_left₀ (norm_nonneg _) this _).trans
        (pow_le_pow_right₀ (by linarith only [hr]) hj.le)
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one hr.le hu (by omega))

def sweep (w : ℂ) (j : Fin n) : ℂ :=
  ∑ l : Fin n, w ^ l.val * dft n l j

private lemma sweep_mode (w : ℂ) (i : Fin n) :
    ∑ j, sweep w j * (dft n)ᴴ j i = w ^ i.val := by
  unfold sweep
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply,
    dft_mul_conjTranspose, Matrix.one_apply]
  simp

private lemma sweep_peak (z w : ℂ) (k : ℕ) (i : Fin n) (hi : i.val + k < n) :
    ∑ j, sweep w j * (dft n)ᴴ j i * (z + sample j) ^ k =
      w ^ i.val * (z + w) ^ k := by
  induction k generalizing i with
  | zero => simpa using sweep_mode w i
  | succ k ih =>
    let i' : Fin n := ⟨i.val + 1, by omega⟩
    calc
      _ = ∑ j, (sweep w j * (dft n)ᴴ j i * (z + sample j) ^ k * z +
          sweep w j * (dft n)ᴴ j i' * (z + sample j) ^ k) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [dft_conjTranspose_apply, dft_conjTranspose_apply, show i'.val = i.val + 1 from rfl]
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ih i (by omega),
            ih i' (by dsimp [i']; omega), show i'.val = i.val + 1 from rfl]
        ring

def jetFamily (k : ℕ) (z : Circle) (j : Fin n) (w : ℂ) : ℂ :=
  sweep w j * ((z + sample j : ℂ) / (z + w)) ^ k / (sample j : ℂ) ^ k

private lemma plus_lower (z : Circle) {ρ : ℝ} {w : ℂ} (hw : dist w (z : ℂ) ≤ ρ) :
    2 - ρ ≤ ‖z + w‖ := by
  have h := norm_add_le ((z : ℂ) + w) (z - w)
  rw [show (z : ℂ) + w + (z - w) = 2 * z by ring, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_ofNat, ← dist_eq_norm, dist_comm] at h
  linarith

private lemma plus_ne (z : Circle) {w : ℂ} (hw : w ∈ closedBall (z : ℂ) 1) :
    (z : ℂ) + w ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 2 - 1).trans_le (plus_lower z hw))

private lemma analyticAt_jetFamily (k : ℕ) (z : Circle) (j : Fin n) {w : ℂ}
    (hw : w ∈ closedBall (z : ℂ) 1) :
    AnalyticAt ℂ (jetFamily k z j) w := by
  unfold jetFamily sweep
  have hz := plus_ne z hw
  have hj := Circle.coe_ne_zero (sample j)
  fun_prop (disch := simp [hz, hj])

private lemma sum_jetFamily (k : ℕ) (z : Circle) (a b : Fin n) (hb : b.val = a.val + k)
    {w : ℂ} (hw : w ∈ closedBall (z : ℂ) 1) :
    ∑ j, jetFamily k z j w * (dft n)ᴴ j b = w ^ a.val := by
  have hz := plus_ne z hw
  apply mul_right_cancel₀ (pow_ne_zero k hz)
  rw [Finset.sum_mul, ← sweep_peak _ _ _ _ (by rw [← hb]; exact b.2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [jetFamily, dft_conjTranspose_apply, dft_conjTranspose_apply, hb, pow_add, div_pow]
  have hj := Circle.coe_ne_zero (sample j)
  field_simp

/-- Rows in sample coordinates for localized Taylor evaluation after
conditioning on the zeroth through `k-1`st mode to be zero. -/
def spray (n m k : ℕ) (z : Circle) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => tcoeff (jetFamily k z j) z i.val

lemma spray_on_tail {p k : ℕ} (z : Circle) (i : Fin m) (a : Fin p) (b : Fin n)
    (hb : b.val = a.val + k) :
    (spray n m k z * (dft n)ᴴ) i b = jetMatrix p m z i a := by
  have h : (fun w => ∑ j, jetFamily k z j w * (dft n)ᴴ j b) =ᶠ[𝓝 (z : ℂ)] (fun w => w ^ a.val) :=
    (eventually_mem_set.mpr (closedBall_mem_nhds _ one_pos)).mono fun w hw => sum_jetFamily k z ⟨a.val, by omega⟩ b hb hw
  rw [jetMatrix, of_apply, ← tcoeff_pow, ← tcoeff_congr h, Matrix.mul_apply]
  simp_rw [spray, of_apply, tcoeff, smul_eq_mul]
  rw [iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_mul_const_field, Finset.mul_sum, ← mul_assoc]
  · intro j _
    have hz := analyticAt_jetFamily k z j (mem_closedBall_self zero_le_one)
    exact (hz.mul analyticAt_const).contDiffAt

open Real (exp log)

private lemma peak_est {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1) (z ξ : Circle)
    {w : ℂ} (hw : w ∈ sphere (z : ℂ) ρ) :
    ‖((z : ℂ) + ξ) / ((z : ℂ) + w)‖ ≤ exp (ρ - dist ξ z ^ 2 / 8) := by
  have hd := plus_lower z (mem_sphere.mp hw).le
  rw [norm_div, div_le_iff₀ (by linarith)]
  have h₁ : ‖(z : ℂ) + ξ‖ ≤ 2 * exp (-(dist ξ z ^ 2 / 8)) := by
    have e := parallelogram_law_with_norm ℂ (z : ℂ) (ξ : ℂ)
    rw [Circle.norm_coe, Circle.norm_coe, ← dist_eq_norm, dist_comm] at e
    change _ + dist ξ z ^ 2 = _ at e
    linarith [sq_nonneg (‖(z : ℂ) + ξ‖ - 2), Real.add_one_le_exp (-(dist ξ z ^ 2 / 8))]
  have h₂ : 2 ≤ exp ρ * ‖(z : ℂ) + w‖ := by
    calc
      _ ≤ (ρ + 1) * (2 - ρ) := by nlinarith only [hr,hu]
      _ ≤ _ := mul_le_mul (Real.add_one_le_exp _) hd (by linarith only [hu]) (by positivity)
  rw [sub_eq_add_neg, Real.exp_add, mul_right_comm]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

lemma spray_bound {k : ℕ} (hk : k ≤ n) {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    (z : Circle) (i : Fin m) (j : Fin n) :
    ‖spray n m k z i j‖ ≤ n *
      exp (2 * (n:ℝ) * ρ - m * log ρ - k * (dist (sample j) z ^ 2 / 8)) := by
  rw [spray, of_apply]
  refine (norm_tcoeff_le hr
    (DifferentiableOn.diffContOnCl (fun w hw => (analyticAt_jetFamily k z j
      (closedBall_subset_closedBall hu (closure_ball_subset_closedBall hw))).differentiableWithinAt))
    (C := n * exp ρ ^ n * exp (ρ - dist (sample j) z ^ 2 / 8) ^ k) ?_ _).trans ?_
  · intro w hw
    have hw' : ‖w‖ ≤ exp ρ := by
      calc
        _ ≤ dist w (z : ℂ) + ‖(z : ℂ)‖ := by simpa using dist_triangle w (z : ℂ) 0
        _ ≤ _ := by rw [mem_sphere.mp hw, Circle.norm_coe]; exact Real.add_one_le_exp _
    rw [jetFamily, norm_div, norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, div_one]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (peak_est hr hu z (sample j) hw) _)
      (by positivity) (by positivity)
    calc
      _ ≤ ∑ l : Fin n, ‖w ^ l.val * dft n l j‖ := norm_sum_le ..
      _ ≤ ∑ _l : Fin n, exp ρ ^ n * 1 := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, norm_pow]
        exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hw' _).trans
           (pow_le_pow_right₀ (Real.one_le_exp hr.le) l.isLt.le))
           (norm_dft_apply_le l j) (by positivity) (by positivity)
      _ = _ := by simp
  · rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      show ρ ^ i.val = exp ((i.val:ℝ) * log ρ) from by rw [Real.exp_nat_mul, Real.exp_log hr],
      mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast hk) hr.le,
      mul_le_mul_of_nonpos_right (show (i.val:ℝ) ≤ m by exact_mod_cast i.isLt.le) (Real.log_nonpos hr.le hu)]

/-- Numerical margins: jets cost ε; outside a δ-ball a spray column is
cheaper still by `2*R`. Here `t` is the small scaling parameter (λ). -/
structure Calibrated (t R ε δ : ℝ) (n m k : ℕ) : Prop where
  nozzleCost (a b : ℕ) (ha : a ≤ n) (hab : a ≤ m ∨ b ≤ m)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (i j) :
    ‖jetMatrix a b z i j‖ ≤ exp (ε / t)
  sprayCost (z : Circle) (i j) :
    ‖spray n m k z i j‖ ≤ exp (ε / t)
  sprayFar (z : Circle) (i j) (h : δ ≤ dist (sample j) z) :
    ‖spray n m k z i j‖ ≤ exp ((ε - 2*R) / t)

private lemma calibrate {t R ε δ ρ : ℝ} {k : ℕ} (hm : 0 < m) (hk : k ≤ n)
    (ht : 0 < t) (hδ : 0 < δ) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hbase : t * (3 * n * ρ - 2 * m * log ρ) ≤ ε)
    (hfar : 2*R ≤ t * k * (δ^2/8)) :
    Calibrated t R ε δ n m k := by
  have hcost := (le_div_iff₀' ht).mpr hbase
  have hpm : log ρ ≤ 0 := Real.log_nonpos hr.le hu
  have hpm' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) hpm
  have sn : (n:ℝ) ≤ exp (n * ρ - m * log ρ) := by
    calc
      _ ≤ exp (n * ρ - log ρ) := by
        rw [Real.exp_sub, Real.exp_log hr, le_div_iff₀ hr]
        linarith only [Real.add_one_le_exp (n * ρ)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonpos_right (show (1:ℝ) ≤ m by exact_mod_cast hm) hpm])
  have c (z : Circle) (i j) :
      ‖spray n m k z i j‖ ≤ exp (ε/t - k*(dist (sample j) z ^ 2 / 8)) := by
    refine (spray_bound hk hr hu z i j).trans <|
      (mul_le_mul_of_nonneg_right sn (by positivity)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hcost]
  constructor
  · intro a b ha hab z hz i j
    refine (jetMatrix_bound i j (r := m) (by omega) (j.isLt.trans_le ha) hr hu hz).trans ?_
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show 1 + ρ ≤ exp ρ by
        linarith only [Real.add_one_le_exp ρ]) n) (by positivity)).trans ?_
    rw [show ρ ^ m = exp ((m:ℝ)*log ρ) by rw [Real.exp_nat_mul, Real.exp_log hr],
      ← Real.exp_nat_mul, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hcost, hpm', show 0 ≤ n * ρ by positivity])
  · exact fun z i j => (c z i j).trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
  · intro z i j h
    rw [sub_div]
    refine (c z i j).trans (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _))
    rw [div_le_iff₀' ht, ← mul_assoc]
    exact hfar.trans (by gcongr)

/-- Choose number of windows `P` and buffer index `p`, and as a function
of the temperature parameter, a window width. The buffer is long enough
for spatial localization, but costs little in the averaging argument. -/
lemma calibration {a : ℕ} (ha : 0 < a) {R ε δ : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (P : ℕ) (p : Fin P) (M : ℝ → ℕ) (s : ℝ), a ∣ P ∧
      (p.val:ℝ) * (2*R) ≤ P * ε ∧
      (∀ t, 0 < t → 0 < M t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), t * M t ≤ s ∧
        Calibrated t R ε δ (P * M t) (M t) (p.val * M t) := by
  obtain ⟨L, hdvd, hL, hLL⟩ : ∃ L : ℕ, a ∣ L ∧ 1 < L ∧ 2*R ≤ L * ε := by
    obtain ⟨L, h⟩ := exists_nat_gt (max 1 (2*R/ε))
    have h' := h.trans_le (show (L:ℝ) ≤ (↑(a*L) : ℝ) by
      exact_mod_cast Nat.le_mul_of_pos_left L ha)
    exact ⟨a*L, dvd_mul_right _ _,
      by exact_mod_cast (le_max_left _ _).trans_lt h',
      (div_le_iff₀ hε).mp ((le_max_right _ _).trans h'.le)⟩
  obtain ⟨B,hB,hB'⟩ : ∃ B : ℝ, 0 < B ∧ 2*R ≤ B*(δ^2/8) := by
    refine ⟨2*R/(δ^2/8) + 1, by positivity, ?_⟩
    rw [← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨ρ,hr,hu,hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2*B*(3*L)*ρ ≤ ε/2 :=
    ⟨min 1 (ε/2 / (2*B*(3*L))), by positivity, min_le_left _ _,
      (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩
  obtain ⟨p,hp,hp'⟩ : ∃ p : ℕ, 0 < p ∧ 2*B*(2*(-log ρ)) ≤ p * (ε/2) := by
    obtain ⟨p,hp⟩ := exists_nat_gt (max 0 (2*B*(2*(-log ρ)) / (ε/2)))
    exact ⟨p, by exact_mod_cast (le_max_left _ _).trans_lt hp,
      (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hp.le)⟩
  have hpL : p < L*p := by simpa using (Nat.mul_lt_mul_right hp).mpr hL
  let w := B / p
  have hw : 0 < w := by unfold w; positivity
  have e : (p:ℝ) * w = B := mul_div_cancel₀ _ (by positivity)
  let M (t : ℝ) := ⌈w/t⌉₊
  have hM t (ht : 0 < t) : 0 < M t := by unfold M; positivity
  refine ⟨L*p, ⟨p,hpL⟩, M, 2*w, hdvd.trans (dvd_mul_right ..), ?_, hM, ?_⟩
  · dsimp only
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hLL (Nat.cast_nonneg (α := ℝ) p)]
  filter_upwards [Ioc_mem_nhdsGT hw] with t ht
  have ht0 := ht.1
  have ht₁ : w ≤ t * M t := (div_le_iff₀' ht0).mp (Nat.le_ceil _)
  have ht₂ : t * M t ≤ 2*w := by
    calc
      _ ≤ t * (w/t + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le ht0.le
      _ ≤ 2*w := by rw [mul_add, mul_div_cancel₀ _ ht0.ne']; linarith only [ht.2]
  have hp₁ := mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg (α := ℝ) p)
  rw [e] at hp₁
  refine ⟨ht₂, calibrate (hM t ht0) (Nat.mul_le_mul_right _ hpL.le) ht0 hδ hr hu ?_ ?_⟩
  · have e' : (p:ℝ) * (t * M t) ≤ 2*B := by
      calc
        _ ≤ p * (2*w) := mul_le_mul_of_nonneg_left ht₂ (by positivity)
        _ = _ := by rw [mul_left_comm, e]
    have h₁ := mul_le_mul_of_nonneg_right e' (show 0 ≤ 3*L*ρ by positivity)
    have h₂ : t * M t * (2 * (-log ρ)) ≤ ε/2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by positivity)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right e'
        (mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos hr.le hu)))).trans hp'
    rw [Nat.cast_mul, Nat.cast_mul]
    linarith only [h₁, hρ, h₂]
  · rw [Nat.cast_mul, mul_left_comm t]
    exact hB'.trans (mul_le_mul_of_nonneg_right hp₁ (by positivity))

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Tail
section

/-!
# Reading a window

`latRun p` on an input presentation lattice in **mode** coordinates:
condition on zero in the past, then read the present window.
Telescoping volume bound (exact here, no finite errors).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix Presentation ShiftedLattice
open scoped Kronecker

variable {ι : Type} {P : ℕ} [NeZero P] (p : Fin P)
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (X : Frame ι)

/-- Tail embedding, with the passive register. -/
def blot : Mats ((belt P m).toFrame.prod X) ((aisle p m).toFrame.prod X) :=
  fun i => cut p (m i) ⊗ₖ 1

/-- Window projection. -/
def read : Mats ((rack m).toFrame.prod X) ((aisle p m).toFrame.prod X) :=
  fun i => see p (m i) ⊗ₖ 1

lemma blot_iso (i) : (blot p m X i)ᴴ * blot p m X i = 1 := by
  rw [blot, conjTranspose_kronecker, ← mul_kronecker_mul, cut_iso]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

omit [NeZero P] in
lemma read_epi (i) : read p m X i * (read p m X i)ᴴ = 1 := by
  rw [read, conjTranspose_kronecker, ← mul_kronecker_mul, see_epi]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

lemma blot_inj (i) : Inj (blot p m X i) := Inj.of_left (blot_iso ..)
omit [NeZero P] in
lemma read_surj (i) : Surj (read p m X i) := Surj.of_right (read_epi ..)

variable {m X} {W : Env ι} {d : Bulk ι}
    (x : Lat W d ((belt P m).toFrame.prod X))

def latTail : Lat W d ((aisle p m).toFrame.prod X) :=
  x.pull _ _ (blot_inj p m X)

def latRun : Lat W d ((rack m).toFrame.prod X) :=
  (latTail p x).push _ _ (read_surj p m X)

variable [Sound]

lemma latTail_vol_first (hp : p.val = 0) : vol (latTail p x) = vol x := by
  refine Lat.vol_pull_unitary _ _ _ (blot_inj p m X) ?_ (blot_iso p m X)
  intro i
  rw [blot, conjTranspose_kronecker, ← mul_kronecker_mul, first_iso _ _ hp]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

lemma latRun_vol_last (hp : p.val + 1 = P) : vol (latRun p x) = vol (latTail p x) := by
  refine Lat.vol_push_unitary _ _ _ (read_surj p m X) (read_epi p m X) ?_
  intro i
  rw [read, conjTranspose_kronecker, ← mul_kronecker_mul, last_iso _ _ hp]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one]

section Neighbor

variable {p} {q : Fin P}

lemma latTail_vol_step (h : q.val = p.val + 1) :
    vol (latRun p x) + vol (latTail q x) = vol (latTail p x) := by
  let Q : Mats ((aisle p m).toFrame.prod X) ((aisle q m).toFrame.prod X) :=
    fun i => (rd (nextSeat (m i) h))ᴴ ⊗ₖ 1
  have comp (i) : blot p m X i * Q i = blot q m X i := by
    dsimp only [Q]
    rw [blot, ← mul_kronecker_mul, neighbor_cut, Matrix.mul_one]
    rfl
  have inj (i) : Inj (Q i) := by
    intro a b e
    apply blot_inj q m X i
    rw [← comp, ← mulVec_mulVec, ← mulVec_mulVec, e]
  let s i := (Prod.map (Sum.elim (slot p (m i)) (nextSeat (m i) h)) (id : X i → X i)) ∘
    (Equiv.sumProdDistrib ..).symm
  have bij (i) : Function.Bijective (s i) :=
    ((neighbor_bijective _ h).prodMap Function.bijective_id).comp
      (Equiv.sumProdDistrib ..).symm.bijective
  have rows (i) : fromRows (read p m X i) (Q i)ᴴ = rd (s i) := by
    dsimp only [Q]
    rw [read, see, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
      rd_tensor, rd_tensor]
    ext (a|b) j <;> rfl
  rw [show latTail q x = (latTail p x).pull _ Q inj from ?_]
  · refine Lat.vol_split_unitary _ _ _ _ _ (read_surj p m X) inj ?_ ?_
    · intro i
      rw [rows]
      exact rd_epi _ (bij i).injective
    · intro i
      rw [rows]
      exact rd_iso _ (bij i)
  · rw [latTail, latTail, Lat.pull_pull]
    exact Lat.pull_congr _ (.of_forall fun i => (comp i).symm)

end Neighbor

/-- Window volumes sum to the input volume, when computed at common scale. -/
lemma latRun_vol : ∑ q : Fin P, vol (latRun q x) = vol x := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let f := fun q : Fin (n+1) => vol (latTail q x)
    have e := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
    have h (i : Fin n) : vol (latRun i.castSucc x) = f i.castSucc - f i.succ :=
      eq_sub_of_add_eq (latTail_vol_step _ (q := i.succ) rfl)
    rw [Fin.sum_univ_castSucc, latRun_vol_last _ _ rfl, ← latTail_vol_first 0 x rfl]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, e, add_sub_cancel_right]

lemma latRun_natural {Y : Frame ι} (q : Fin P)
    (y : Lat W d ((belt P m).toFrame.prod Y))
    {M} (h : x.Arrow y M)
    {N : Mats ((rack m).toFrame.prod Y) ((rack m).toFrame.prod X)}
    (e : ∀ i, ∃ D : Matrix (aisle q m i × Y i) (aisle p m i × X i) ℂ,
      blot q m Y i * D = M i * blot p m X i ∧
      read q m Y i * D = N i * read p m X i) :
    (latRun p x).Arrow (latRun q y) N := by
  choose D hd he using e
  have t : (latTail p x).Arrow (latTail q y) D := by
    apply Lat.arrow_pull.mpr
    simp_rw [hd]
    exact h.comp (x.pull_arrow ..)
  apply Lat.push_arrow.mpr
  simp_rw [← he]
  exact ((latTail q y).arrow_push ..).comp t

lemma latRun_diagonal_arrow {y : Lat W d ((belt P m).toFrame.prod X)}
    {s : ∀ i, ((belt P m) i × X i) → ℂ}
    (h : x.Arrow y (fun i => diagonal (s i))) :
    (latRun p x).Arrow (latRun p y)
      (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id)) := by
  apply latRun_natural p x p y h
  intro i
  refine ⟨diagonal (s i ∘ Prod.map (seat p (m i)) id), ?_, ?_⟩
  · rw [blot, cut, ← conjTranspose_one, ← conjTranspose_kronecker, rd_tensor,
      diagonal_rd_adj]
  · rw [read, see, rd_tensor, rd_diagonal]
    rfl

omit [Sound] in
lemma inverse_diagonal {A : Type} [Fintype A] [DecidableEq A] {s : A → ℂ}
    (h : ∀ a, s a ≠ 0) :
    diagonal s * diagonal (fun a => (s a)⁻¹) = 1 ∧
    diagonal (fun a => (s a)⁻¹) * diagonal s = 1 := by
  simp [diagonal_mul_diagonal, h]

omit [Sound] in
lemma surj_diagonal {A : Type} [Fintype A] [DecidableEq A] {s : A → ℂ}
    (h : ∀ a, s a ≠ 0) : Surj (diagonal s) :=
  .of_right (inverse_diagonal h).1

lemma latRun_diagonal {s : ∀ i, ((belt P m) i × X i) → ℂ}
    (h : ∀ i a, s i a ≠ 0) :
    latRun p (x.push ((belt P m).toFrame.prod X) _ (fun i => surj_diagonal (h i))) =
      (latRun p x).push ((rack m).toFrame.prod X)
        (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id))
        (fun i => surj_diagonal (fun _ => h i _)) := by
  symm
  apply Lat.push_eq_of_inverse
    (N := fun i => diagonal ((fun a => (s i a)⁻¹) ∘ Prod.map (port p (m i)) id))
  · intro i
    exact (inverse_diagonal (s := s i ∘ _) (fun _ => h i _)).1
  · exact latRun_diagonal_arrow (s := s) p x (x.arrow_push ..)
  · apply latRun_diagonal_arrow
    apply Lat.push_arrow.mpr
    exact x.arrow_one.congr (.of_forall fun i => (inverse_diagonal (h i)).2.symm)

lemma latRun_monotone (h : x.Arrow x (fun i => slide P (m i) ⊗ₖ 1)) :
    Monotone (fun p : Fin P => latRun p x) := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun j => ?_
    rw [← Lat.arrow_one_iff]
    apply latRun_natural _ x _ x h
    intro i
    obtain ⟨D,hD,hd⟩ := slide_cut (p := j.castSucc) (q := j.succ) (m i) rfl
    refine ⟨D ⊗ₖ 1, ?_, ?_⟩
    · rw [blot, blot, ← mul_kronecker_mul, ← mul_kronecker_mul, hD]
    · rw [read, read, Pi.one_apply, Matrix.one_mul, ← mul_kronecker_mul,
        hd, Matrix.one_mul]

lemma latRun_antitone (h : x.Arrow x (fun i => spin P (m i) ⊗ₖ 1)) :
    Antitone (fun p : Fin P => latRun p x) := by
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    refine Fin.antitone_iff_succ_le.mpr fun j => ?_
    rw [← Lat.arrow_one_iff]
    apply latRun_natural _ x _ x h
    intro i
    obtain ⟨D,hD,hd⟩ := spin_cut (p := j.castSucc) (q := j.succ) (m i) rfl
    refine ⟨D ⊗ₖ 1, ?_, ?_⟩
    · rw [blot, blot, ← mul_kronecker_mul, ← mul_kronecker_mul, hD]
    · rw [read, read, Pi.one_apply, Matrix.one_mul, ← mul_kronecker_mul,
        hd, Matrix.one_mul]

lemma latRun_arrow {Y : Frame ι} (a : Lat W d Y)
    {M} (h : a.Arrow x M)
    (hz : ∀ i j b c, j.val < p.val * m i → M i (j,b) c = 0) :
    a.Arrow (latRun p x)
      (fun i => (M i).submatrix (Prod.map (port p (m i)) id) id) := by
  choose D h₁ h₂ using fun i => factor p (m i) (M i) (hz i)
  have htail : a.Arrow (latTail p x) D := by
    apply Lat.arrow_pull.mpr
    exact h.congr (.of_forall fun i => (h₁ i).symm)
  exact (((latTail p x).arrow_push _ _ (read_surj p m X)).comp htail).congr
    (.of_forall h₂)

lemma latRun_rescale {e} (h : W.Fits d e) :
    (latRun p x).rescale h = latRun p (x.rescale h) := by
  rw [latRun, Lat.rescale_push, latTail, Lat.rescale_pull]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellMaps
section

/-!
# Arrow rules on Cell

Rules for Sends, Pushes and Pulls; also changing floor scale via Cell.plate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Matrix

variable {ι : Type} [Sound] {W : Env ι} {d : Bulk ι}
    {X Y Z : ThermalReg W.thermalScale} {x x' : Cell W X} {y y' : Cell W Y} {z : Cell W Z}
    {M M' : Mats Y.toFrame X} {N : Mats Z.toFrame Y}

namespace Cell

def plate (x : Cell W X) (p : W.Fits X.bulk d) : Lat W d X.toFrame :=
  x.val.rescale p

lemma plate_self (x : Cell W X) (p : W.Fits X.bulk X.bulk) : x.plate p = x.val :=
  Lat.rescale_self ..

lemma rescale_plate {e : Bulk ι} (x : Cell W X) (p : W.Fits X.bulk d) (q : W.Fits d e) :
    (x.plate p).rescale q = x.plate (p.trans q) :=
  Lat.rescale_rescale ..

lemma plate_le (p : W.Fits X.bulk d) (q : W.Fits d X.bulk) :
    x.plate p ≤ x'.plate p ↔ x ≤ x' :=
  Lat.rescale_le p q

lemma plate_mono (h : x ≤ x') (p : W.Fits X.bulk d) : x.plate p ≤ x'.plate p :=
  Lat.rescale_mono h p

lemma plate_injective (p : W.Fits X.bulk d) (q : W.Fits d X.bulk) :
    Function.Injective (fun x : Cell W X => x.plate p) :=
  (Lat.rescale_injective p q).comp val_injective

lemma plate_sup (x x' : Cell W X) (p : W.Fits X.bulk d) :
    (x ⊔ x').plate p = x.plate p ⊔ x'.plate p :=
  Lat.rescale_sup ..

lemma plate_inf (x x' : Cell W X) (p : W.Fits X.bulk d) :
    (x ⊓ x').plate p = x.plate p ⊓ x'.plate p :=
  Lat.rescale_inf ..

lemma plate_shift (x : Cell W X) (s : ℝ) (p : W.Fits X.bulk d) :
    (shift x s).plate p = shift (x.plate p) s :=
  Lat.rescale_shift ..

lemma small_plate (x : Cell W X) (p : W.Fits X.bulk d) : (x.plate p).Small :=
  x.small.rescale p

lemma vol_plate (x : Cell W X) (p : W.Fits X.bulk d) :
    vol (x.plate p) = liftH (vol x * W.ratio X.bulk d) :=
  Lat.vol_rescale p x.liftH_vol.symm

lemma gap_plate (x x' : Cell W X) (p : W.Fits X.bulk d) :
    gap (x.plate p) (x'.plate p) = liftH (gap x x' * W.ratio X.bulk d) :=
  Lat.gap_rescale p (x.liftH_gap x').symm

lemma call_plate (x x' : Cell W X) (p : W.Fits X.bulk d) (s : ℝ) :
    call (x.plate p) (x'.plate p) s = liftH (call x x' s * W.ratio X.bulk d) :=
  Lat.call_rescale p (x.liftH_call x' s).symm

end Cell

namespace Sends

lemma plate (h : Sends x y M) (q : W.Fits Y.bulk d) :
    (x.plate (h.peer.fits.trans q)).Arrow (y.plate q) M := by
  simpa only [Cell.plate, Lat.rescale_rescale] using h.arrow.rescale q

lemma plate' (h : Sends x y M) (p : W.Fits X.bulk d) :
    (x.plate p).Arrow (y.plate (h.peer.back.trans p)) M :=
  h.plate _

lemma of_plate (k : ComparableDims W.thermalScale X Y) {p : W.Fits X.bulk d} {q : W.Fits Y.bulk d}
    (r : W.Fits d Y.bulk) (h : (x.plate p).Arrow (y.plate q) M) : Sends x y M :=
  ⟨k, by simpa [Cell.plate] using h.rescale r⟩

lemma arrow' (h : Sends x y M) :
    x.val.Arrow (y.val.rescale h.peer.back) M := by
  simpa [Cell.plate] using h.plate h.peer.back

lemma of_arrow' (k : ComparableDims W.thermalScale X Y) (h : x.val.Arrow (y.val.rescale k.back) M) :
    Sends x y M :=
  ⟨k, by simpa using h.rescale k.fits⟩

end Sends

lemma sends_one : Sends x x' 1 ↔ x ≤ x' :=
  ⟨fun h => by simpa only [Lat.rescale_self, Lat.arrow_one_iff, Cell.val_le] using h.arrow, fun h =>
    ⟨ComparableDims.refl _, by simpa only [Lat.rescale_self, Lat.arrow_one_iff, Cell.val_le]⟩⟩

namespace Sends

lemma of_le (h : x ≤ x') : Sends x x' 1 := sends_one.mpr h

lemma refl (x : Cell W X) : Sends x x 1 := of_le le_rfl

lemma trans (h : Sends x y M) (k : Sends y z N) : Sends x z (fun i => N i * M i) :=
  ⟨h.peer.trans k.peer, k.arrow.comp (h.plate k.peer.fits)⟩

lemma pre (h : Sends x y M) (e : x' ≤ x) : Sends x' y M :=
  of_arrow' h.peer (h.arrow'.pre e)

lemma post (h : Sends x y M) (e : y ≤ y') : Sends x y' M :=
  ⟨h.peer, h.arrow.post e⟩

lemma mono (h : Sends x y M) (e : x' ≤ x) (f : y ≤ y') : Sends x' y' M :=
  (h.pre e).post f

lemma congr' (h : Sends x y M) (e : ∀ᶠ i in W.U, M i = M' i) : Sends x y M' :=
  ⟨h.peer, h.arrow.congr e⟩

lemma congr (h : Sends x y M) (e : ∀ i, M i = M' i) : Sends x y M' :=
  h.congr' (.of_forall e)

lemma zero (x : Cell W X) (y : Cell W Y) (k : ComparableDims W.thermalScale X Y) : Sends x y 0 :=
  ⟨k, Lat.arrow_zero ..⟩

lemma add (h : Sends x y M) (k : Sends x y M') : Sends x y (fun i => M i + M' i) :=
  ⟨h.peer, h.arrow.add k.arrow⟩

lemma neg (h : Sends x y M) : Sends x y (fun i => - M i) :=
  ⟨h.peer, h.arrow.neg⟩

lemma sub (h : Sends x y M) (k : Sends x y M') : Sends x y (fun i => M i - M' i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma shift (h : Sends x y M) (s : ℝ) : Sends (ShiftedLattice.shift x s) (ShiftedLattice.shift y s) M :=
  ⟨h.peer, by
    rw [Cell.val_shift, Cell.val_shift, Lat.rescale_shift]
    exact h.arrow.shift s⟩

end Sends

lemma shift_sends {s : ℝ} : Sends (shift x s) y M ↔ Sends x (shift y (-s)) M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma sends_shift {s : ℝ} : Sends x (shift y s) M ↔ Sends (shift x (-s)) y M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma sup_sends : Sends (x ⊔ x') y M ↔ Sends x y M ∧ Sends x' y M :=
  ⟨fun h => ⟨h.pre le_sup_left, h.pre le_sup_right⟩, fun h =>
    .of_arrow' h.1.peer (Lat.sup_arrow.mpr ⟨h.1.arrow', h.2.arrow'⟩)⟩

lemma sends_inf : Sends x (y ⊓ y') M ↔ Sends x y M ∧ Sends x y' M :=
  ⟨fun h => ⟨h.post inf_le_left, h.post inf_le_right⟩, fun h =>
    ⟨h.1.peer, Lat.arrow_inf.mpr ⟨h.1.arrow, h.2.arrow⟩⟩⟩

lemma Sends.sup (h : Sends x y M) (k : Sends x' y' M) : Sends (x ⊔ x') (y ⊔ y') M :=
  sup_sends.mpr ⟨h.post le_sup_left, k.post le_sup_right⟩

lemma Sends.inf (h : Sends x y M) (k : Sends x' y' M) : Sends (x ⊓ x') (y ⊓ y') M :=
  sends_inf.mpr ⟨h.pre inf_le_left, k.pre inf_le_right⟩

namespace Pushes

lemma plate (h : Pushes x y M) (q : W.Fits Y.bulk d) :
    (x.plate (h.peer.fits.trans q)).push Y.toFrame M h.surj = y.plate q := by
  rw [Cell.plate, Cell.plate, ← h.push, Lat.rescale_push, Lat.rescale_rescale]

lemma of_plate (k : ComparableDims W.thermalScale X Y) {p : W.Fits X.bulk d} {q : W.Fits Y.bulk d}
    {hs : ∀ i, Surj (M i)} (r : W.Fits d Y.bulk)
    (h : (x.plate p).push Y.toFrame M hs = y.plate q) : Pushes x y M := by
  refine ⟨k, hs, ?_⟩
  simpa [Cell.plate, Lat.rescale_push] using congrArg (fun u => u.rescale r) h

lemma push' (h : Pushes x y M) :
    x.val.push Y.toFrame M h.surj = y.val.rescale h.peer.back := by
  simpa [Cell.plate] using h.plate h.peer.back

lemma of_push' (k : ComparableDims W.thermalScale X Y) {hs : ∀ i, Surj (M i)}
    (h : x.val.push Y.toFrame M hs = y.val.rescale k.back) : Pushes x y M := by
  refine ⟨k, hs, ?_⟩
  rw [← Lat.rescale_push, h, Lat.rescale_rescale, Lat.rescale_self]

lemma sends (h : Pushes x y M) : Sends x y M :=
  ⟨h.peer, Lat.push_le.mp h.push.le⟩

lemma refl (x : Cell W X) : Pushes x x 1 :=
  ⟨ComparableDims.refl _, fun _ => .one, by rw [Lat.rescale_self, Lat.push_one]⟩

lemma trans (h : Pushes x y M) (k : Pushes y z N) : Pushes x z (fun i => N i * M i) := by
  refine ⟨h.peer.trans k.peer, fun i => (k.surj i).mul (h.surj i), ?_⟩
  rw [← k.push, ← h.push, Lat.rescale_push, Lat.rescale_rescale, Lat.push_push]

lemma congr' (h : Pushes x y M) (hs : ∀ i, Surj (M' i)) (e : ∀ᶠ i in W.U, M i = M' i) :
    Pushes x y M' :=
  ⟨h.peer, hs, (Lat.push_congr _ e).symm.trans h.push⟩

lemma congr (h : Pushes x y M) (e : ∀ i, M i = M' i) : Pushes x y M' :=
  funext e ▸ h

lemma out (h : Pushes x y M) (s : Sends x z (fun i => N i * M i)) : Sends y z N := by
  refine ⟨h.peer.symm.trans s.peer, ?_⟩
  rw [← h.push, Lat.rescale_push, Lat.rescale_rescale, Lat.push_arrow]
  exact s.arrow

lemma sends_iff (h : Pushes x y M) :
    Sends y z N ↔ Sends x z (fun i => N i * M i) :=
  ⟨h.sends.trans, h.out⟩

lemma le (h : Pushes x y M) (s : Sends x y' M) : y ≤ y' := by
  rw [← Cell.val_le, ← h.push, Lat.push_le]
  exact s.arrow

lemma le_iff (h : Pushes x y M) : y ≤ y' ↔ Sends x y' M :=
  ⟨h.sends.post, h.le⟩

lemma unique (h : Pushes x y M) (k : Pushes x y' M) : y = y' :=
  Cell.ext (h.push.symm.trans k.push)

lemma mono (h : Pushes x y M) (k : Pushes x' y' M) (e : x ≤ x') : y ≤ y' :=
  h.le (k.sends.pre e)

lemma shift (h : Pushes x y M) (s : ℝ) : Pushes (ShiftedLattice.shift x s) (ShiftedLattice.shift y s) M := by
  refine ⟨h.peer, h.surj, ?_⟩
  rw [Cell.val_shift, Lat.rescale_shift, Lat.push_shift, h.push, Cell.val_shift]

lemma sup (h : Pushes x y M) (k : Pushes x' y' M) : Pushes (x ⊔ x') (y ⊔ y') M := by
  refine ⟨h.peer, h.surj, ?_⟩
  rw [Cell.val_sup, Lat.rescale_sup, Lat.push_sup, h.push, k.push, Cell.val_sup]

lemma of_inverse {U : Mats X.toFrame Y} (e : ∀ i, M i * U i = 1)
    (s : Sends x y M) (t : Sends y x U) : Pushes x y M :=
  ⟨s.peer, fun i => Surj.of_right (e i),
   Lat.push_eq_of_inverse e s.arrow t.arrow'⟩

lemma inverse_sends (h : Pushes x y M) {U : Mats X.toFrame Y}
    (e : ∀ i, U i * M i = 1) : Sends y x U :=
  h.out ((Sends.refl x).congr fun i => (e i).symm)

end Pushes

namespace Pulls

lemma plate (h : Pulls x y M) (p : W.Fits X.bulk d) :
    (y.plate (h.peer.back.trans p)).pull X.toFrame M h.inj = x.plate p := by
  rw [Cell.plate, Cell.plate, ← h.pull, Lat.rescale_pull, Lat.rescale_rescale]

lemma of_plate (k : ComparableDims W.thermalScale X Y) {p : W.Fits X.bulk d} {q : W.Fits Y.bulk d}
    {hs : ∀ i, Inj (M i)} (r : W.Fits d X.bulk)
    (h : (y.plate q).pull X.toFrame M hs = x.plate p) : Pulls x y M := by
  refine ⟨k, hs, ?_⟩
  simpa [Cell.plate, Lat.rescale_pull] using congrArg (fun u => u.rescale r) h

lemma pull' (h : Pulls x y M) :
    y.val.pull X.toFrame M h.inj = x.val.rescale h.peer.fits := by
  simpa [Cell.plate] using h.plate h.peer.fits

lemma of_pull' (k : ComparableDims W.thermalScale X Y) {hs : ∀ i, Inj (M i)}
    (h : y.val.pull X.toFrame M hs = x.val.rescale k.fits) : Pulls x y M := by
  refine ⟨k, hs, ?_⟩
  rw [← Lat.rescale_pull, h, Lat.rescale_rescale, Lat.rescale_self]

lemma sends (h : Pulls x y M) : Sends x y M :=
  .of_arrow' h.peer (Lat.le_pull.mp h.pull.ge)

lemma refl (x : Cell W X) : Pulls x x 1 :=
  ⟨ComparableDims.refl _, fun _ => .one, by rw [Lat.rescale_self, Lat.pull_one]⟩

lemma trans (h : Pulls x y M) (k : Pulls y z N) : Pulls x z (fun i => N i * M i) := by
  refine ⟨h.peer.trans k.peer, fun i => (k.inj i).mul (h.inj i), ?_⟩
  rw [← h.pull, ← k.pull, Lat.rescale_pull, Lat.rescale_rescale, Lat.pull_pull]

lemma congr' (h : Pulls x y M) (hs : ∀ i, Inj (M' i)) (e : ∀ᶠ i in W.U, M i = M' i) :
    Pulls x y M' :=
  ⟨h.peer, hs, (Lat.pull_congr _ e).symm.trans h.pull⟩

lemma congr (h : Pulls x y M) (e : ∀ i, M i = M' i) : Pulls x y M' :=
  funext e ▸ h

lemma via (h : Pulls y z N) (s : Sends x z (fun i => N i * M i)) : Sends x y M := by
  apply Sends.of_arrow' (s.peer.trans h.peer.symm)
  rw [← h.pull, Lat.rescale_pull, Lat.rescale_rescale, Lat.arrow_pull]
  exact s.arrow'

lemma sends_iff (h : Pulls y z N) :
    Sends x y M ↔ Sends x z (fun i => N i * M i) :=
  ⟨fun e => e.trans h.sends, h.via⟩

lemma le (h : Pulls x y M) (s : Sends x' y M) : x' ≤ x := by
  rw [← Cell.val_le, ← h.pull, Lat.le_pull]
  exact s.arrow'

lemma le_iff (h : Pulls x y M) : x' ≤ x ↔ Sends x' y M :=
  ⟨h.sends.pre, h.le⟩

lemma unique (h : Pulls x y M) (k : Pulls x' y M) : x = x' :=
  Cell.ext (h.pull.symm.trans k.pull)

lemma mono (h : Pulls x y M) (k : Pulls x' y' M) (e : y ≤ y') : x ≤ x' :=
  k.le (h.sends.post e)

lemma shift (h : Pulls x y M) (s : ℝ) : Pulls (ShiftedLattice.shift x s) (ShiftedLattice.shift y s) M := by
  refine ⟨h.peer, h.inj, ?_⟩
  rw [Cell.val_shift, Lat.rescale_shift, Lat.pull_shift, h.pull, Cell.val_shift]

lemma inf (h : Pulls x y M) (k : Pulls x' y' M) : Pulls (x ⊓ x') (y ⊓ y') M := by
  refine ⟨h.peer, h.inj, ?_⟩
  rw [Cell.val_inf, Lat.rescale_inf, Lat.pull_inf, h.pull, k.pull, Cell.val_inf]

lemma of_inverse {U : Mats X.toFrame Y} (e : ∀ i, U i * M i = 1)
    (s : Sends x y M) (t : Sends y x U) : Pulls x y M :=
  ⟨s.peer, fun i => Inj.of_left (e i),
   Lat.pull_eq_of_inverse e s.arrow' t.arrow⟩

lemma inverse_sends (h : Pulls x y M) {U : Mats X.toFrame Y}
    (e : ∀ i, M i * U i = 1) : Sends y x U :=
  h.via ((Sends.refl y).congr fun i => (e i).symm)

end Pulls

variable {U : Mats X.toFrame Y}

lemma Pushes.pulls (h : Pushes x y M) (e : ∀ i, U i * M i = 1) : Pulls x y M :=
  .of_inverse e h.sends (h.inverse_sends e)

lemma Pushes.inverse (h : Pushes x y M) (e : ∀ i, U i * M i = 1) : Pushes y x U :=
  .of_inverse e (h.inverse_sends e) h.sends

lemma Pulls.pushes (h : Pulls x y M) (e : ∀ i, M i * U i = 1) : Pushes x y M :=
  .of_inverse e h.sends (h.inverse_sends e)

lemma Pulls.inverse (h : Pulls x y M) (e : ∀ i, M i * U i = 1) : Pulls y x U :=
  .of_inverse e (h.inverse_sends e) h.sends

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellPush
section

/-!
# Gates as pushes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Circuit

variable {ι : Type}

lemma MatrixIso.peer {w : ThermalScale ι} {A B : ThermalReg w} (g : (GateSystem.Gate A B)) :
    ComparableDims w A B :=
  ⟨Pace.fits_of_eq g.bulk_eq, Pace.fits_of_eq g.bulk_eq.symm⟩

variable {W : Env ι} [Sound] [HasCellAction] {A B : ThermalReg W.thermalScale}

lemma Cell.pushes_run (g : (GateSystem.Gate A B)) (x : Cell W A) :
    Pushes x (run g x) g.mat where
  peer := g.peer
  surj := g.surj
  push := (Cell.run_val g x).symm

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.PushPull
section

/-!
# Existence and metric behavior of Pushes and Pulls

* Given one push pair for a matrix, pushes exist for all source cells,
  nonexpanding with dimension factor.
* In particular, `BoundedSurj` suffices, via the action at the origin.
* Similarly for pull.

Key: push on lattices shrinks calls, and thus preserves the Same relation
(relation of belonging to the same L²-component).
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Matrix MeasureTheory

variable {ι : Type} [Sound] {W : Env ι}

namespace Lat
variable {d e : Bulk ι} {X Y : Frame ι} {x x' : Lat W d X} {y y' : Lat W d Y}

lemma thin_rescale (h : Thin x x') (p : W.Fits d e) :
    Thin (x.rescale p) (x'.rescale p) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨_, hf.mul_const _, fun s hs => call_rescale_le p (b s hs)⟩

lemma same_rescale (h : Same x x') (p : W.Fits d e) :
    Same (x.rescale p) (x'.rescale p) :=
  ⟨thin_rescale h.1 p, thin_rescale h.2 p⟩

lemma thin_push (h : Thin x x') (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    Thin (x.push Y M hs) (x'.push Y M hs) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨f,hf,fun s hs => (call_push ..).trans (b s hs)⟩

lemma same_push (h : Same x x') (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    Same (x.push Y M hs) (x'.push Y M hs) :=
  ⟨thin_push h.1 _ _ _, thin_push h.2 _ _ _⟩

lemma thin_pull (h : Thin y y') (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    Thin (y.pull X M hs) (y'.pull X M hs) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨f,hf,fun s hs => (call_pull ..).trans (b s hs)⟩

lemma same_pull (h : Same y y') (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    Same (y.pull X M hs) (y'.pull X M hs) :=
  ⟨thin_pull h.1 _ _ _, thin_pull h.2 _ _ _⟩

lemma thin_sum (h : Thin x x') (k : Thin y y') : Thin (x.sum y) (x'.sum y') := by
  obtain ⟨f,hf,b⟩ := h
  obtain ⟨g,hg,c⟩ := k
  refine ⟨fun s => f s + g s, hf.add hg, fun s hs => ?_⟩
  rw [call_sum, map_add]
  exact add_le_add (b s hs) (c s hs)

lemma same_sum (h : Same x x') (k : Same y y') : Same (x.sum y) (x'.sum y') :=
  ⟨thin_sum h.1 k.1, thin_sum h.2 k.2⟩

end Lat

variable {X Y : ThermalReg W.thermalScale} {x x' : Cell W X} {y y' : Cell W Y}
    {M : Mats Y.toFrame X} {N : Mats X.toFrame Y} {r : ℝ}

namespace Sends

lemma of_shift (h : ∀ s : ℝ, 0 < s → Sends x (ShiftedLattice.shift y s) M) : Sends x y M :=
  ⟨(h 1 one_pos).peer, Lat.Arrow.of_shift fun s hs => (h s hs).arrow⟩

lemma of_shift_gt (h : ∀ s, r < s → Sends x (ShiftedLattice.shift y s) M) :
    Sends x (ShiftedLattice.shift y r) M :=
  ⟨(h _ (lt_add_one r)).peer, Lat.Arrow.of_shift_gt fun s hs => (h s hs).arrow⟩

lemma smul (h : Sends x y M) {c : ι → ℂ} (hc : Toll W (fun i => ‖c i‖) r) :
    Sends x (ShiftedLattice.shift y r) (fun i => c i • M i) :=
  ⟨h.peer, h.arrow.of_toll hc⟩

lemma smul_zero (h : Sends x y M) {c : ι → ℂ} (hc : Toll W (fun i => ‖c i‖) 0) :
    Sends x y (fun i => c i • M i) := by simpa using h.smul hc

lemma origin (p : ComparableDims W.thermalScale X Y) (h : Fare W M r) :
    Sends (cellO W X) (ShiftedLattice.shift (cellO W Y) r) M := by
  refine ⟨p, ?_⟩
  rw [Cell.val_shift, val_cellO, val_cellO]
  exact Floor.arrow_origin (W := W) X Y p.fits h

end Sends

namespace Pushes

lemma of_same (x : Cell W X) (p : ComparableDims W.thermalScale X Y) (hs : ∀ i, Surj (M i))
    (h : Same (origin W Y) ((x.plate p.fits).push Y.toFrame M hs)) :
    ∃ y : Cell W Y, Pushes x y M :=
  ⟨⟨⟨_, h⟩, (x.small_plate p.fits).push _ _ _⟩, p, hs, rfl⟩

lemma exists_all (h : Pushes x y M) (x' : Cell W X) : ∃ y' : Cell W Y, Pushes x' y' M := by
  refine of_same x' h.peer h.surj (y.same.trans ?_)
  rw [← h.push]
  exact Lat.same_push (Lat.same_rescale (x.same.symm.trans x'.same) _) _ _ _

/-- Existence given witnesses bounding the image above and below. -/
lemma exists_sandwich (e : ∀ i, M i * N i = 1) (u : Sends x y M) (l : Sends y' x' N)
    (a : Cell W X) : ∃ b : Cell W Y, Pushes a b M := by
  let hs := fun i => Surj.of_right (e i)
  let f (t : Cell W X) := (t.plate u.peer.fits).push Y.toFrame M hs
  have s (t t' : Cell W X) : Same (f t) (f t') :=
    Lat.same_push (Lat.same_rescale (t.same.symm.trans t'.same) _) _ _ _
  have U : f x ≤ y.val := Lat.push_le.mpr u.arrow
  have L : y'.val ≤ f x' :=
    ((Lat.arrow_push _ Y.toFrame M hs).comp l.arrow').congr (.of_forall e)
  exact of_same a u.peer hs
    ⟨(y.same.1.trans (.of_le U)).trans (s x a).1,
      (s a x').1.trans ((Thin.of_le L).trans y'.same.2)⟩

lemma strip_sandwich (h : Pushes x y M)
    (e : ∀ i, M i * N i = 1)
    (u : Sends x (ShiftedLattice.shift y' r) M)
    (l : Sends y' (ShiftedLattice.shift x r) N) :
    Strip y y' r :=
  ⟨h.le u, sends_one.mp ((l.trans (h.shift r).sends).congr e)⟩

lemma strip (h : Pushes x y M) (k : Pushes x' y' M)
    (L : Strip x x' r) : Strip y y' r :=
  ⟨h.mono (k.shift r) L.1, k.mono (h.shift r) L.2⟩

end Pushes

namespace Pulls

lemma of_same (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) (hs : ∀ i, Inj (M i))
    (h : Same (origin W X) ((y.plate p.back).pull X.toFrame M hs)) :
    ∃ x : Cell W X, Pulls x y M :=
  ⟨⟨⟨_, h⟩, (y.small_plate p.back).pull _ _ _⟩, p, hs, rfl⟩

lemma exists_all (h : Pulls x y M) (y' : Cell W Y) : ∃ x' : Cell W X, Pulls x' y' M := by
  refine of_same y' h.peer h.inj (x.same.trans ?_)
  rw [← h.pull]
  exact Lat.same_pull (Lat.same_rescale (y.same.symm.trans y'.same) _) _ _ _

lemma exists_sandwich (e : ∀ i, N i * M i = 1) (l : Sends x y M) (u : Sends y' x' N)
    (b : Cell W Y) : ∃ a : Cell W X, Pulls a b M := by
  let hs := fun i => Inj.of_left (e i)
  let f (t : Cell W Y) := (t.plate l.peer.back).pull X.toFrame M hs
  have s (t t' : Cell W Y) : Same (f t) (f t') :=
    Lat.same_pull (Lat.same_rescale (t.same.symm.trans t'.same) _) _ _ _
  have L : x.val ≤ f y := Lat.le_pull.mpr l.arrow'
  have U : f y' ≤ x'.val :=
    (u.arrow.comp (Lat.pull_arrow _ X.toFrame M hs)).congr (.of_forall e)
  exact of_same b l.peer hs
    ⟨(x'.same.1.trans (.of_le U)).trans (s y' b).1,
      (s b y).1.trans ((Thin.of_le L).trans x.same.2)⟩

lemma strip_sandwich (h : Pulls x y M)
    (e : ∀ i, N i * M i = 1)
    (l : Sends x' (ShiftedLattice.shift y r) M)
    (u : Sends y (ShiftedLattice.shift x' r) N) :
    Strip x x' r :=
  ⟨sends_one.mp ((h.sends.trans u).congr e), (h.shift r).le l⟩

lemma strip (h : Pulls x y M) (k : Pulls x' y' M)
    (L : Strip y y' r) : Strip x x' r :=
  ⟨h.mono (k.shift r) L.1, k.mono (h.shift r) L.2⟩

end Pulls

namespace BoundedSurj

lemma exists_push (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) :
    ∃ y : Cell W Y, Pushes x y M := by
  obtain ⟨N,e,H⟩ := h.has_right
  exact Pushes.exists_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H) x

/-- Pushforward of a cell. -/
def push (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) : Cell W Y :=
  (h.exists_push x).choose

lemma pushes (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) : Pushes x (h.push x) M :=
  (h.exists_push x).choose_spec

lemma push_mono (h : BoundedSurj W.thermalScale X Y M r) : Monotone h.push :=
  fun _ _ => (h.pushes _).mono (h.pushes _)

lemma strip_origin (h : BoundedSurj W.thermalScale X Y M r) :
    Strip (h.push (cellO W X)) (cellO W Y) r := by
  obtain ⟨N,e,H⟩ := h.has_right
  exact (h.pushes _).strip_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H)

lemma push_sup (h : BoundedSurj W.thermalScale X Y M r) (x x' : Cell W X) :
    h.push (x ⊔ x') = h.push x ⊔ h.push x' :=
  (h.pushes _).unique ((h.pushes _).sup (h.pushes _))

lemma push_shift (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) (s : ℝ) :
    h.push (shift x s) = shift (h.push x) s :=
  (h.pushes _).unique ((h.pushes _).shift s)

lemma push_origin (h : BoundedSurj W.thermalScale X Y M 0) : h.push (cellO W X) = cellO W Y :=
  strip_zero.mp h.strip_origin

lemma pushes_origin (h : BoundedSurj W.thermalScale X Y M 0) :
    Pushes (cellO W X) (cellO W Y) M :=
  h.push_origin ▸ h.pushes _

end BoundedSurj

namespace BoundedInj

lemma exists_pull (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) :
    ∃ x : Cell W X, Pulls x y M := by
  obtain ⟨N,e,H⟩ := h.has_left
  exact Pulls.exists_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H) y

/-- Pullback of a cell. -/
def pull (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) : Cell W X :=
  (h.exists_pull y).choose

lemma pulls (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) : Pulls (h.pull y) y M :=
  (h.exists_pull y).choose_spec

lemma pull_mono (h : BoundedInj W.thermalScale X Y M r) : Monotone h.pull :=
  fun _ _ => (h.pulls _).mono (h.pulls _)

lemma strip_origin (h : BoundedInj W.thermalScale X Y M r) :
    Strip (h.pull (cellO W Y)) (cellO W X) r := by
  obtain ⟨N,e,H⟩ := h.has_left
  exact (h.pulls _).strip_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H)

lemma pull_inf (h : BoundedInj W.thermalScale X Y M r) (y y' : Cell W Y) :
    h.pull (y ⊓ y') = h.pull y ⊓ h.pull y' :=
  (h.pulls _).unique ((h.pulls _).inf (h.pulls _))

lemma pull_shift (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) (s : ℝ) :
    h.pull (shift y s) = shift (h.pull y) s :=
  (h.pulls _).unique ((h.pulls _).shift s)

lemma pull_origin (h : BoundedInj W.thermalScale X Y M 0) : h.pull (cellO W Y) = cellO W X :=
  strip_zero.mp h.strip_origin

lemma pulls_origin (h : BoundedInj W.thermalScale X Y M 0) :
    Pulls (cellO W X) (cellO W Y) M :=
  h.pull_origin ▸ h.pulls _

end BoundedInj

/-! ## Metric estimates -/

lemma Pushes.call_le (h : Pushes x y M) (k : Pushes x' y' M) (s : ℝ) :
    call y y' s ≤ call x x' s * W.ratio X.bulk Y.bulk := by
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ h.peer.fits,
    ← h.push, ← k.push]
  exact Lat.call_push ..

lemma Pulls.call_le (h : Pulls x y M) (k : Pulls x' y' M) (s : ℝ) :
    call x x' s ≤ call y y' s * W.ratio Y.bulk X.bulk := by
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ h.peer.back,
    ← h.pull, ← k.pull]
  exact Lat.call_pull ..

private lemma dist_sq_of_call (h : ∀ s, call y y' s ≤ call x x' s * r)
    (k : ∀ s, call y' y s ≤ call x' x s * r) :
    dist y y' ^ 2 ≤ dist x x' ^ 2 * r := by
  rw [Priced.dist_sq, Priced.dist_sq, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine integral_mono ((integrable_call ..).add (integrable_call ..))
    (((integrable_call ..).add (integrable_call ..)).mul_const _) ?_
  intro s
  exact (add_le_add (h s) (k s)).trans_eq (add_mul ..).symm

lemma Pushes.dist_sq_le (h : Pushes x y M) (k : Pushes x' y' M) :
    dist y y' ^ 2 ≤ dist x x' ^ 2 * W.ratio X.bulk Y.bulk :=
  dist_sq_of_call (h.call_le k) (k.call_le h)

lemma Pulls.dist_sq_le (h : Pulls x y M) (k : Pulls x' y' M) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk :=
  dist_sq_of_call (h.call_le k) (k.call_le h)

lemma Pushes.dist_le (h : Pushes x y M) (k : Pushes x' y' M) :
    dist y y' ≤ Real.sqrt (W.ratio X.bulk Y.bulk) * dist x x' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h.peer.ratio_pos.le, mul_comm]
  exact h.dist_sq_le k

lemma Pulls.dist_le (h : Pulls x y M) (k : Pulls x' y' M) :
    dist x x' ≤ Real.sqrt (W.ratio Y.bulk X.bulk) * dist y y' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h.peer.symm.ratio_pos.le, mul_comm]
  exact h.dist_sq_le k

lemma BoundedSurj.lipschitz_push (h : BoundedSurj W.thermalScale X Y M r) :
    LipschitzWith ⟨Real.sqrt (W.ratio X.bulk Y.bulk), Real.sqrt_nonneg _⟩ h.push :=
  .of_dist_le_mul fun _ _ => (h.pushes _).dist_le (h.pushes _)

lemma BoundedInj.lipschitz_pull (h : BoundedInj W.thermalScale X Y M r) :
    LipschitzWith ⟨Real.sqrt (W.ratio Y.bulk X.bulk), Real.sqrt_nonneg _⟩ h.pull :=
  .of_dist_le_mul fun _ _ => (h.pulls _).dist_le (h.pulls _)

lemma BoundedSurj.continuous_push (h : BoundedSurj W.thermalScale X Y M r) : Continuous h.push :=
  h.lipschitz_push.continuous

lemma BoundedInj.continuous_pull (h : BoundedInj W.thermalScale X Y M r) : Continuous h.pull :=
  h.lipschitz_pull.continuous

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Scan
section

/-!
# Window innovation

Input x in `Cell W`, post `beltP P m ◇ X` (mode coordinates).
`scan p x` reads the p-th window, conditioning on the past being zero;
an element in post `rackP m ◇ X`.

* Dimensions, window definition, floor computation
* `scan_flag`: volume decomposition (hence call, L² estimates)
* Monotonicity (both senses)
* Transport and diagonal equivariance

Supports K.4 estimates, K.5 actual readout, and disk design.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation Matrix Circuit ShiftedLattice
open scoped Kronecker

variable {ι : Type} {w : ThermalScale ι}

abbrev rackP (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (rack m).post w

abbrev beltP (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (belt P m).post w

abbrev aisleP {P : ℕ} (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (aisle p m).post w

variable {P : ℕ} [NeZero P] (p : Fin P)
    (m : ι → ℕ) [∀ i, NeZero (m i)]

section Dims

lemma belt_dim (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (i) :
    (belt P m).dim i = P * (rack m).dim i := by
  rw [rack_dim, rack_dim, Nat.cast_mul]

omit [NeZero P] in
lemma span_eq (k : ℕ) : span p k = (P - p.val) * k := by
  rw [Nat.sub_mul]; rfl

omit [NeZero P] in
lemma aisle_dim (i) :
    (aisle p m).dim i = ((P - p.val : ℕ) : ℝ) * (rack m).dim i := by
  rw [rack_dim, rack_dim, span_eq, Nat.cast_mul]

lemma belt_peer (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] :
    ComparableDims w (belt P m) (rack m) :=
  .of_mul (Nat.cast_pos.mpr (NeZero.pos P)) (belt_dim P m)

omit [NeZero P] in
lemma aisle_peer : ComparableDims w (aisle p m) (rack m) :=
  .of_mul (Nat.cast_pos.mpr (Nat.sub_pos_of_lt p.isLt)) (aisle_dim p m)

lemma scan_peer (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (X : ThermalReg w) :
    ComparableDims w ((GateSystem.pair (beltP P m) X)).toReg ((GateSystem.pair (rackP m) X)).toReg :=
  (belt_peer P m).prod (.refl _)

lemma scan_ratio (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (X : ThermalReg w) :
    w.pace.ratio ((GateSystem.pair (beltP P m) X)).bulk ((GateSystem.pair (rackP m) X)).bulk = P := by
  apply tendsto_nhds_unique (scan_peer P m X).limit
  refine tendsto_const_nhds.congr (fun i => ?_)
  symm
  erw [div_eq_iff (((GateSystem.pair (rackP m) X)).dim_pos i).ne',
    Frame.dim_prod, Frame.dim_prod, belt_dim, mul_assoc]

lemma boundedInj_cut :
    BoundedInj w (aisle p m) (belt P m) (fun i => cut p (m i)) 0 :=
  .orth ((aisle_peer p m).trans (belt_peer P m).symm) fun _ => cut_iso ..

omit [NeZero P] in
lemma boundedSurj_see :
    BoundedSurj w (aisle p m) (rack m) (fun i => see p (m i)) 0 :=
  .orth (aisle_peer p m) fun _ => see_epi ..

lemma boundedInj_blot (X : ThermalReg w) :
    BoundedInj w ((GateSystem.pair (aisleP p m) X)).toReg ((GateSystem.pair (beltP P m) X)).toReg (blot p m X) 0 :=
  (boundedInj_cut p m).kron_one X

omit [NeZero P] in
lemma boundedSurj_read (X : ThermalReg w) :
    BoundedSurj w ((GateSystem.pair (aisleP p m) X)).toReg ((GateSystem.pair (rackP m) X)).toReg (read p m X) 0 :=
  (boundedSurj_see p m).kron_one X

end Dims

variable [Sound] {m} {W : Env ι} {X : ThermalReg W.thermalScale}
    (x : Cell W ((GateSystem.pair (beltP P m) X)))

/-- Condition on the past. -/
def scanTail : Cell W ((GateSystem.pair (aisleP p m) X)) :=
  (boundedInj_blot p m X).pull x

/-- Condition on the past and forget the future. -/
def scan : Cell W ((GateSystem.pair (rackP m) X)) :=
  (boundedSurj_read p m X).push (scanTail p x)

lemma scanTail_pulls : Pulls (scanTail p x) x (blot p m X) :=
  (boundedInj_blot p m X).pulls x

lemma scan_pushes : Pushes (scanTail p x) (scan p x) (read p m X) :=
  (boundedSurj_read p m X).pushes (scanTail p x)

lemma scanTail_plate {d} (h : W.Fits ((GateSystem.pair (aisleP p m) X)).bulk d) :
    (scanTail p x).plate h =
      latTail p (x.plate ((boundedInj_blot p m X).peer.back.trans h)) :=
  ((scanTail_pulls p x).plate h).symm

lemma scan_plate {d} (h : W.Fits ((GateSystem.pair (rackP m) X)).bulk d) :
    (scan p x).plate h = latRun p (x.plate ((scan_peer P m X).fits.trans h)) := by
  rw [← (scan_pushes p x).plate h, scanTail_plate]; rfl

lemma scan_val :
    (scan p x).val = latRun p (x.plate (scan_peer P m X).fits) := by
  rw [← Cell.plate_self _ (Pace.fits_refl ..), scan_plate]

lemma scan_scale :
    (scan p x).plate (scan_peer P m X).back = latRun p x.val := by
  rw [scan_plate, Cell.plate_self]

lemma scan_mono : Monotone (scan (W := W) (m := m) (X := X) p) :=
  (boundedSurj_read p m X).push_mono.comp (boundedInj_blot p m X).pull_mono

lemma scan_continuous : Continuous (scan (W := W) (m := m) (X := X) p) :=
  (boundedSurj_read p m X).continuous_push.comp (boundedInj_blot p m X).continuous_pull

lemma scan_shift (s : ℝ) : scan p (shift x s) = shift (scan p x) s := by
  unfold scan scanTail
  rw [BoundedInj.pull_shift, BoundedSurj.push_shift]

lemma scan_origin :
    scan p (cellO W ((GateSystem.pair (beltP P m) X))) = cellO W ((GateSystem.pair (rackP m) X)) := by
  unfold scan scanTail
  rw [BoundedInj.pull_origin, BoundedSurj.push_origin]

lemma scan_flag :
    Flag (fun p : Fin P => scan (W := W) (m := m) (X := X) p) where
  mono p := scan_mono p
  map_shift p := scan_shift p
  vol_sum x := by
    rw [← liftH_inj (H := OAI.Analysis.RealGerm W.U), map_sum]
    simp_rw [Cell.liftH_vol, scan_val]
    rw [latRun_vol, Cell.vol_plate,
      show W.ratio _ _ = _ from scan_ratio P m X, mul_comm (vol x)]

lemma scan_monotone (h : Sends x x (fun i => slide P (m i) ⊗ₖ 1)) :
    Monotone (fun q : Fin P => scan q x) := by
  intro a b e
  rw [← Cell.val_le, scan_val, scan_val]
  exact latRun_monotone _ (h.plate (scan_peer P m X).fits) e

lemma scan_antitone (h : Sends x x (fun i => spin P (m i) ⊗ₖ 1)) :
    Antitone (fun q : Fin P => scan q x) := by
  intro a b e
  rw [← Cell.val_le, scan_val, scan_val]
  exact latRun_antitone _ (h.plate (scan_peer P m X).fits) e

lemma scan_sends {Y : ThermalReg W.thermalScale} {y : Cell W Y}
    {M} (h : Sends y x M)
    (hz : ∀ i j b c, j.val < p.val * m i → M i (j,b) c = 0) :
    Sends y (scan p x) (fun i => (M i).submatrix (Prod.map (port p (m i)) id) id) := by
  refine ⟨h.peer.trans (scan_peer P m X), ?_⟩
  rw [scan_val]
  exact latRun_arrow p _ _ (h.plate (scan_peer P m X).fits) hz

lemma scan_natural {Y : ThermalReg W.thermalScale} (q : Fin P)
    (y : Cell W ((GateSystem.pair (beltP P m) Y))) {M} (h : Sends x y M)
    {N : Mats ((GateSystem.pair (rackP m) Y)).toFrame ((GateSystem.pair (rackP m) X)).toFrame}
    (e : ∀ i, ∃ D : Matrix (aisle q m i × Y i) (aisle p m i × X i) ℂ,
      blot q m Y i * D = M i * blot p m X i ∧
      read q m Y i * D = N i * read p m X i) :
    Sends (scan p x) (scan q y) N := by
  refine ⟨(scan_peer P m X).symm.trans (h.peer.trans (scan_peer P m Y)), ?_⟩
  change ((scan p x).plate _).Arrow _ _
  rw [scan_plate, scan_val]
  exact latRun_natural p _ q _ (h.plate (scan_peer P m Y).fits) e

lemma scan_passive {Y : ThermalReg W.thermalScale} (y : Cell W ((GateSystem.pair (beltP P m) Y)))
    (U : Mats Y.toFrame X) (h : Sends x y (fun i => 1 ⊗ₖ U i)) :
    Sends (scan p x) (scan p y) (fun i => 1 ⊗ₖ U i) :=
  scan_natural p x p y h fun i => ⟨1 ⊗ₖ U i, by
    simp only [blot, read, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, and_self]
    constructor <;> erw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]⟩

variable {s : ∀ i, (belt P m i × X i) → ℂ}
    (y : Cell W ((GateSystem.pair (beltP P m) X)))

lemma scan_diagonal_sends (h : Sends x y (fun i => diagonal (s i))) :
    Sends (scan p x) (scan p y)
      (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id)) := by
  refine ⟨.refl _, ?_⟩
  rw [Lat.rescale_self, scan_val, scan_val]
  exact latRun_diagonal_arrow p _ (h.plate (scan_peer P m X).fits)

lemma scan_diagonal (h : Pushes x y (fun i => diagonal (s i))) (hs : ∀ i a, s i a ≠ 0) :
    Pushes (scan p x) (scan p y)
      (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id)) := by
  refine ⟨.refl _, fun i => surj_diagonal (fun _ => hs i _), ?_⟩
  rw [Lat.rescale_self, scan_val, scan_val, ← h.plate (scan_peer P m X).fits]
  exact (latRun_diagonal p _ hs).symm

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellSum
section

/-!
# Direct sum of cells
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Matrix

variable {ι : Type}

abbrev ThermalReg.combine {w : ThermalScale ι} (X Y : ThermalReg w) : ThermalReg w :=
  (X.toReg.sum Y).post w

section

variable {w : ThermalScale ι} {X Y Z : Reg ι}

lemma BoundedSurj.cols {M : Mats Z.toFrame X} {N : Mats Z.toFrame Y} {r : ℝ}
    (h : BoundedSurj w X Z M r) (k : BoundedSurj w Y Z N r) :
    BoundedSurj w (X.sum Y) Z (fun i => fromCols (M i) (N i)) r := by
  obtain ⟨R,e,H⟩ := h.has_right
  refine ⟨h.peer.sums k.peer, h.fare.fromCols k.fare, (fun i => fromRows (R i) 0),
    ?_, H.fromRows .zero⟩
  intro i
  rw [fromCols_mul_fromRows, e, Matrix.mul_zero, add_zero]

end

variable [Sound] {W : Env ι} {X Y Z : ThermalReg W.thermalScale}
    {x x' : Cell W X} {y y' : Cell W Y} {z z' : Cell W Z}

lemma Sends.origin_zero (p : ComparableDims W.thermalScale X Y) {M : Mats Y.toFrame X} (h : Fare W M 0) :
    Sends (cellO W X) (cellO W Y) M := by simpa using origin p h

namespace Cell

private lemma origin_sum (p : ComparableDims W.thermalScale X Y) :
    ((cellO W X).plate p.left.fits).sum ((cellO W Y).plate p.right.fits) =
      (cellO W (X.combine Y)).val := by
  have l : ComparableDims W.thermalScale X (X.combine Y) := p.left
  have r : ComparableDims W.thermalScale Y (X.combine Y) := p.right
  apply le_antisymm
  · exact Lat.sum_le.mpr ⟨(Sends.origin_zero l (Fare.one.fromRows .zero)).arrow,
      (Sends.origin_zero r (Fare.zero.fromRows .one)).arrow⟩
  · exact Lat.le_sum.mpr ⟨(Sends.origin_zero l.symm (Fare.one.fromCols .zero)).arrow',
      (Sends.origin_zero r.symm (Fare.zero.fromCols .one)).arrow'⟩

def plus (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) : Cell W (X.combine Y) where
  point := {
    val := (x.plate p.left.fits).sum (y.plate p.right.fits)
    same := by
      rw [← val_cellO, ← origin_sum p]
      exact Lat.same_sum (Lat.same_rescale x.same _) (Lat.same_rescale y.same _) }
  small := (x.small_plate p.left.fits).sum (y.small_plate p.right.fits)

lemma plus_plate (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y)
    {d} (s : W.Fits (X.combine Y).bulk d) :
    (x.plus y p).plate s =
      (x.plate (p.left.fits.trans s)).sum (y.plate (p.right.fits.trans s)) := by
  change ((x.plate _).sum (y.plate _)).rescale s = _
  rw [Lat.rescale_sum, rescale_plate, rescale_plate]

lemma plus_val (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) :
    (x.plus y p).val = (x.plate p.left.fits).sum (y.plate p.right.fits) := rfl

lemma plus_origin (p : ComparableDims W.thermalScale X Y) :
    (cellO W X).plus (cellO W Y) p = cellO W (X.combine Y) :=
  Cell.ext (origin_sum p)

lemma plus_mono (p : ComparableDims W.thermalScale X Y) (h : x ≤ x') (k : y ≤ y') :
    x.plus y p ≤ x'.plus y' p :=
  Lat.sum_mono (plate_mono h _) (plate_mono k _)

lemma plus_shift (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) (s : ℝ) :
    shift (x.plus y p) s = (shift x s).plus (shift y s) p := by
  apply Cell.ext
  rw [val_shift, plus_val, plus_val, Lat.shift_sum, plate_shift, plate_shift]

lemma vol_plus (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) :
    vol (x.plus y p) = vol x * W.ratio X.bulk (X.combine Y).bulk +
      vol y * W.ratio Y.bulk (X.combine Y).bulk := by
  rw [← liftH_inj (H := OAI.Analysis.RealGerm W.U), liftH_vol, plus_val, Lat.vol_sum, map_add,
    vol_plate, vol_plate]

end Cell

variable {M : Mats Z.toFrame X} {N : Mats Z.toFrame Y}

lemma sends_cols {p : ComparableDims W.thermalScale X Y} :
    Sends (x.plus y p) z (fun i => fromCols (M i) (N i)) ↔ Sends x z M ∧ Sends y z N := by
  constructor
  · intro h
    have a := h.plate (W.fits_refl Z.bulk)
    rw [Cell.plate_self, Cell.plus_plate, Lat.arrow_cols] at a
    exact ⟨⟨p.left.trans h.peer, a.1⟩, ⟨p.right.trans h.peer, a.2⟩⟩
  · rintro ⟨h,k⟩
    refine ⟨h.peer.sums k.peer, ?_⟩
    change ((x.plus y p).plate _).Arrow _ _
    rw [Cell.plus_plate, Lat.arrow_cols]
    exact ⟨h.arrow, k.arrow⟩

lemma Pushes.cols (h : Pushes x z M) (k : Pushes y z' N) :
    Pushes (x.plus y (h.peer.trans k.peer.symm)) (z ⊔ z') (fun i => fromCols (M i) (N i)) := by
  have hs (i) : Surj (fromCols (M i) (N i)) := by
    obtain ⟨R,e⟩ := (h.surj i).right
    apply Surj.of_right (N := fromRows R 0)
    rw [fromCols_mul_fromRows, e, Matrix.mul_zero, add_zero]
  refine ⟨h.peer.sums k.peer, hs, ?_⟩
  change ((x.plus y _).plate _).push _ _ _ = _
  rw [Cell.plus_plate, Cell.val_sup, ← h.push, ← k.push]
  apply eq_of_forall_ge_iff
  intro l
  rw [Lat.push_le, Lat.arrow_cols, sup_le_iff, Lat.push_le, Lat.push_le]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.BlockMaps
section

/-!
# Patching a finite block sum

`patch_sum` starts with a baseline y in which certain row blocks
carry x. For the blocks b of a finite set, replace x there by
`X b ≥ x`. Output:

* additive volume gain w.r.t. baseline
* universal property for maps out (test on the baseline and
  the new summands)

Used for building certain direct sums, without needing the row
blocks to even cover the whole matrix.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Matrix

variable {ι : Type} [Sound] {W : Env ι} {A B : ThermalReg W.thermalScale}
    {x x' : Cell W A} {y : Cell W B}
    {M : Mats B.toFrame A} {N : Mats A.toFrame B}

lemma patch_one (u : Sends x y M) (v : Sends y x N)
    (e : ∀ i, N i * M i = 1) (h : x ≤ x') :
    ∃ z : Cell W B,
      vol z = vol y + (vol x' - vol x) * W.ratio A.bulk B.bulk ∧
      ∀ {C} {t : Cell W C} {T},
        Sends z t T ↔ Sends y t T ∧ Sends x' t (fun i => T i * M i) := by
  let f := x'.plate u.peer.fits
  let g := x.plate u.peer.fits
  let l := y.val
  have he : g.merge l M = l :=
    le_antisymm (Lat.merge_le.mpr ⟨u.arrow, le_rfl⟩) (Lat.merge_le.mp le_rfl).2
  have same : Same (origin W B) (f.merge l M) := by
    refine Same.trans (y := g.merge l M) (he.symm ▸ y.same) ?_
    exact Lat.same_push (Lat.same_sum (Lat.same_rescale (x.same.symm.trans x'.same) _)
      (Same.refl l)) _ _ _
  let z : Cell W B := ⟨⟨_, same⟩, (x'.small_plate u.peer.fits).merge y.small _⟩
  have guard_eq : f.guardAlong l M = g := by
    refine le_antisymm ?_ (Lat.le_guardAlong.mpr ⟨Cell.plate_mono h _, u.arrow⟩)
    exact (v.arrow'.comp ((Lat.le_guardAlong (x := f) (M := M)).mp le_rfl).2).congr
      (.of_forall e)
  obtain ⟨a,b⟩ := (Lat.merge_le (x := f) (y := l) (M := M)).mp le_rfl
  have in1 : Sends x' z M := ⟨u.peer,a⟩
  have in2 : y ≤ z := b
  refine ⟨z, ?_, fun r => ⟨r.pre in2, in1.trans r⟩, ?_⟩
  · rw [sub_mul, add_comm, sub_add_eq_add_sub, eq_sub_iff_add_eq,
      ← liftH_inj (H := RealGerm W.U), map_add, Cell.liftH_vol,
      ← Cell.vol_plate _ u.peer.fits, map_add,
      ← Cell.vol_plate _ u.peer.fits, Cell.liftH_vol]
    change vol (f.merge l M) + vol g = vol f + vol l
    rw [← guard_eq, Lat.defect]
  · rintro ⟨a,b⟩
    exact .of_arrow' a.peer (Lat.merge_arrow.mpr ⟨b.plate a.peer.back, a.arrow'⟩)

/-- Adding blocks on any baseline on which they split as x. -/
lemma patch_sum {κ : Type*} (s : Finset κ)
    (X : κ → Cell W A)
    (I : κ → Mats B.toFrame A) (P : κ → Mats A.toFrame B)
    (u : ∀ b, Sends x y (I b)) (v : ∀ b, Sends y x (P b))
    (e : ∀ b i, P b i * I b i = 1)
    (cross : ∀ b c, b ≠ c → ∀ i, P b i * I c i = 0)
    (h : ∀ b, x ≤ X b) :
    ∃ z : Cell W B,
      vol z = vol y + (∑ b ∈ s, (vol (X b) - vol x)) * W.ratio A.bulk B.bulk ∧
      ∀ {C} {t : Cell W C} {T},
        Sends z t T ↔ Sends y t T ∧ ∀ b ∈ s, Sends (X b) t (fun i => T i * I b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨z,e_z,out⟩ := ih
    have hy : y ≤ z := sends_one.mp (out.mp (.refl z)).1
    have vv : Sends z x (P b) := out.mpr ⟨v b, by
      intro c hc
      exact (Sends.zero _ _ (.refl _)).congr fun i => (cross b c (ne_of_mem_of_not_mem hc hb).symm i).symm⟩
    obtain ⟨w,e_w,out'⟩ := patch_one ((u b).post hy) vv (e b) (h b)
    refine ⟨w, ?_, ?_⟩
    · rw [e_w, e_z, Finset.sum_insert hb, add_mul, add_assoc]
      exact congrArg _ (add_comm ..)
    · intros C t T
      rw [out', out, Finset.forall_mem_insert, and_assoc]
      exact and_congr_right' and_comm

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorMaps
section

/-!
# Cell arrows under tensor product

Extension rules `Sends.pack`, `Pushes.pack`, `Pulls.pack`.
We work with the circuit symbol (and `HasCellAction`) as this is what
downstream applications such as `Window` need.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Circuit Matrix
open scoped Kronecker

variable {ι : Type} [Sound] [HasCellAction] {W : Env ι} {d e : Bulk ι}
  {X Y Z T : ThermalReg W.thermalScale} {x : Cell W X} {y : Cell W Y}
  {z : Cell W Z} {t : Cell W T} {M : Mats Y.toFrame X} {N : Mats T.toFrame Z}

section

omit [Sound] [HasCellAction]

lemma pack_fits (W : Env ι) (X Y : ThermalReg W.thermalScale) (p : W.Fits X.bulk d) (q : W.Fits Y.bulk e) :
    W.Fits ((GateSystem.pair X Y)).bulk (d * e) :=
  (Pace.fits_of_eq (Reg.bulk_prod ..)).trans (p.mul q)

lemma pack_fits' (W : Env ι) (X Y : ThermalReg W.thermalScale) (p : W.Fits d X.bulk) (q : W.Fits e Y.bulk) :
    W.Fits (d * e) ((GateSystem.pair X Y)).bulk :=
  (p.mul q).trans (Pace.fits_of_eq (Reg.bulk_prod ..).symm)

end

lemma Cell.pack_plate
    {a : Rep W d X.toFrame} {b : Rep W e Y.toFrame}
    {p : W.Fits X.bulk d} {q : W.Fits Y.bulk e}
    (r : W.Fits d X.bulk) (s : W.Fits e Y.bulk)
    (ha : a.Small) (hb : b.Small)
    (hx : a.lat = x.plate p) (hy : b.lat = y.plate q) :
    ((Wiring.pack x y)).plate (pack_fits W X Y p q) = (a.prod b).lat := by
  have hx' : x.val = (a.rescale r).lat := by
    rw [Rep.rescale_lat, hx, rescale_plate, plate_self]
  have hy' : y.val = (b.rescale s).lat := by
    rw [Rep.rescale_lat, hy, rescale_plate, plate_self]
  rw [plate, pack_val x y (ha.rescale r) (hb.rescale s) hx' hy',
    ← Rep.rescale_lat, ← Rep.rescale_lat]


lemma Cell.pulls_run (g : (GateSystem.Gate X Y)) (x : Cell W X) :
    Pulls x (run g x) g.mat :=
  (x.pushes_run g).pulls (U := g.back) g.backward

lemma Cell.pushes_swap (x : Cell W X) (y : Cell W Y) :
    Pushes ((Wiring.pack x y)) ((Wiring.pack y x)) (swapG : (GateSystem.Gate (GateSystem.pair X Y) _)).mat :=
  run_swap x y ▸ Cell.pushes_run swapG ((Wiring.pack x y))

lemma Cell.pulls_swap (x : Cell W X) (y : Cell W Y) :
    Pulls ((Wiring.pack x y)) ((Wiring.pack y x)) (swapG : (GateSystem.Gate (GateSystem.pair X Y) _)).mat :=
  run_swap x y ▸ Cell.pulls_run swapG ((Wiring.pack x y))

omit [Sound] [HasCellAction] in
private lemma swap_kron (U : ThermalReg W.thermalScale) (M : Mats Y.toFrame X) (i : ι) :
    (swapG : (GateSystem.Gate (GateSystem.pair Y U) _)).mat i *
      ((M i ⊗ₖ 1) * (swapG : (GateSystem.Gate (GateSystem.pair U X) _)).mat i) =
    (1 : Matrix (U i) (U i) ℂ) ⊗ₖ M i := by
  rw [MatrixIso.mat_swapG, MatrixIso.mat_swapG, Equiv.pmat_mul, Equiv.mul_pmat]
  ext a b
  exact mul_comm _ _

lemma Pulls.pack_left (h : Pulls x y M) (z : Cell W Z) :
    Pulls ((Wiring.pack x z)) ((Wiring.pack y z)) (fun i => M i ⊗ₖ 1) := by
  have r := W.fits_refl X.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨b,hb,eb⟩ := y.small_plate h.peer.back
  obtain ⟨c,hc,ec⟩ := z.small_plate s
  have ea : (b.pull _ M h.inj).lat = x.plate r := by
    rw [Rep.pull_lat, eb]
    exact h.plate r
  apply Pulls.of_plate (h.peer.prod (.refl _)) (pack_fits' W X Z r s)
    (hs := fun i => (h.inj i).kron .one)
    (p := pack_fits W X Z r s) (q := pack_fits W Y Z h.peer.back s)
  rw [Cell.pack_plate r s (hb.pull ..) hc ea ec,
    Cell.pack_plate h.peer.fits s hb hc eb ec]
  exact (Rep.prod_pull ..).symm

lemma Pulls.pack_right (h : Pulls x y M) (z : Cell W Z) :
    Pulls ((Wiring.pack z x)) ((Wiring.pack z y)) (fun i => 1 ⊗ₖ M i) :=
  (((Cell.pulls_swap z x).trans (h.pack_left z)).trans (Cell.pulls_swap y z)).congr
    (swap_kron Z M)

lemma Pulls.pack (h : Pulls x y M) (k : Pulls z t N) :
    Pulls ((Wiring.pack x z)) ((Wiring.pack y t)) (fun i => M i ⊗ₖ N i) :=
  ((h.pack_left z).trans (k.pack_right y)).congr fun i => by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable [HasInterchange]

lemma Pushes.pack_left (h : Pushes x y M) (z : Cell W Z) :
    Pushes ((Wiring.pack x z)) ((Wiring.pack y z)) (fun i => M i ⊗ₖ 1) := by
  have r := W.fits_refl Y.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨a,ha,ea⟩ := x.small_plate h.peer.fits
  obtain ⟨c,hc,ec⟩ := z.small_plate s
  have eb : (a.push _ M h.surj).lat = y.plate r := by
    rw [Rep.push_lat, ea]
    exact h.plate r
  apply Pushes.of_plate (h.peer.prod (.refl _)) (pack_fits' W Y Z r s)
    (hs := fun i => (h.surj i).kron .one)
    (p := pack_fits W X Z h.peer.fits s) (q := pack_fits W Y Z r s)
  rw [Cell.pack_plate h.peer.back s ha hc ea ec,
    Cell.pack_plate r s (ha.push ..) hc eb ec]
  exact (ha.prod_push hc (.reg ..) _ M h.surj).symm

lemma Pushes.pack_right (h : Pushes x y M) (z : Cell W Z) :
    Pushes ((Wiring.pack z x)) ((Wiring.pack z y)) (fun i => 1 ⊗ₖ M i) :=
  (((Cell.pushes_swap z x).trans (h.pack_left z)).trans (Cell.pushes_swap y z)).congr
    (swap_kron Z M)

lemma Pushes.pack (h : Pushes x y M) (k : Pushes z t N) :
    Pushes ((Wiring.pack x z)) ((Wiring.pack y t)) (fun i => M i ⊗ₖ N i) :=
  ((h.pack_left z).trans (k.pack_right y)).congr fun i => by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma Sends.pack (h : Sends x y M) (k : Sends z t N) :
    Sends ((Wiring.pack x z)) ((Wiring.pack y t)) (fun i => M i ⊗ₖ N i) := by
  have r := W.fits_refl X.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨a,ha,ea⟩ := x.small_plate r
  obtain ⟨b,hb,eb⟩ := y.small_plate h.peer.back
  obtain ⟨c,hc,ec⟩ := z.small_plate s
  obtain ⟨d,hd,ed⟩ := t.small_plate k.peer.back
  apply Sends.of_plate (h.peer.prod k.peer)
    (pack_fits' W Y T h.peer.fits k.peer.fits)
    (p := pack_fits W X Z r s) (q := pack_fits W Y T h.peer.back k.peer.back)
  rw [Cell.pack_plate r s ha hc ea ec,
    Cell.pack_plate h.peer.fits k.peer.fits hb hd eb ed]
  apply Rep.prod_lat_arrow (ha.accurate hc) (.reg ..) (.reg ..)
  · rw [ea, eb]
    exact h.plate _
  · rw [ec, ed]
    exact k.plate _

lemma Sends.pack_left (h : Sends x y M) (z : Cell W Z) :
    Sends ((Wiring.pack x z)) ((Wiring.pack y z)) (fun i => M i ⊗ₖ 1) :=
  h.pack (.refl z)

lemma Sends.pack_right (h : Sends x y M) (z : Cell W Z) :
    Sends ((Wiring.pack z x)) ((Wiring.pack z y)) (fun i => 1 ⊗ₖ M i) :=
  (Sends.refl z).pack h

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Jets
section

/-!
# Choosing localized windows for a Presentation

Pick sample fineness and window such that:

* the averaging loss from using an early window is at most ε
* jetMatrix cost at most ε, uniformly
* sample spray cost at most ε and cheaper by 2R except near the given
  point; hence at most two coarse labels can contribute at full cost.

We make choices as a function of temperature; valid for any thermalScale,
even if `temp` is extremely small compared to `eps` (which will not enter).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Matrix Metric
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type}

namespace Presentation

variable {w : ThermalScale ι}

lemma Toll.of_temp_mul {f : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in w.U, w.temp i * f i ≤ C) :
    Toll w f 0 := by
  intro s hs
  filter_upwards [h, Toll.const (w := w) (C / (s / 2)) _ (half_pos hs)] with i hi hk
  calc
    _ ≤ C / w.temp i := (le_div_iff₀' (w.temp_pos i)).mpr hi
    _ = C / (s / 2) * (s / 2 / w.temp i) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ (half_pos hs).ne']
    _ ≤ Real.exp _ * Real.exp _ :=
      mul_le_mul hk ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (div_nonneg (half_pos hs).le (w.temp_pos i).le)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← add_div, add_halves]

lemma Fare.of_entries (X Y : Reg ι) (hx : Toll w X.dim 0) (hy : Toll w Y.dim 0)
    {M : Mats Y.toFrame X} {r : ℝ}
    (h : ∀ᶠ i in w.U, ∀ a b, ‖M i a b‖ ≤ Real.exp (r / w.temp i)) :
    Fare w M r := by
  have e := (hy.mul hx (fun i => (X.dim_pos i).le)).mul (Toll.exp r)
    (fun i => (Real.exp_pos _).le)
  rw [zero_add, zero_add] at e
  exact e.of_eventually_le (h.mono fun i hi => l2_opNorm_le_of_entry _ hi)

end Presentation

namespace Window

open Presentation

/-- Block indexing of a grid of n samples, k per coarse label. -/
def tag {n a k : ℕ} (h : a*k=n) (b : Fin a) (j : Fin k) : Fin n :=
  (finProdFinEquiv (b,j)).cast h

lemma tag_eq {n a k : ℕ} (h : a*k=n) (b c : Fin a) (j l : Fin k) :
    tag h b j = tag h c l ↔ b = c ∧ j = l := by
  subst n; simp [tag]

lemma tag_inj {n a k : ℕ} (h : a*k=n) (b : Fin a) : Function.Injective (tag h b) :=
  fun _ _ e => ((tag_eq ..).mp e).2

def inject {n a k : ℕ} (h : a*k=n) (b : Fin a) : Matrix (Fin n) (Fin k) ℂ :=
  (rd (tag h b))ᴴ

lemma inject_iso {n a k : ℕ} (h : a*k=n) (b : Fin a) :
    (inject h b)ᴴ * inject h b = 1 := by
  rw [inject, conjTranspose_conjTranspose, rd_epi _ (tag_inj ..)]

lemma inject_cross {n a k : ℕ} (h : a*k=n) {b c : Fin a} (e : b ≠ c) :
    (inject h b)ᴴ * inject h c = 0 := by
  ext i j
  rw [inject, inject, conjTranspose_conjTranspose, mul_rd_adj, rd_apply]
  simp only [tag_eq, e, false_and, ↓reduceIte, Matrix.zero_apply]

lemma inject_diagonal {n a k : ℕ} (h : a*k=n) (b : Fin a) (d : Fin n → ℂ) :
    diagonal d * inject h b = inject h b * diagonal (d ∘ tag h b) :=
  diagonal_rd_adj _ _

variable {P : ℕ} (p : Fin P) (m : ι → ℕ)

def jets (z : ι → ℂ) (i : ι) : Matrix (Fin (m i)) (Fin (span p (m i))) ℂ :=
  jetMatrix _ _ (z i)

lemma jets_zero (i : ι) : jets p m 0 i = see p (m i) := by
  ext a b
  simp [jets, jetMatrix_zero, see, rd_apply, Fin.ext_iff]

def jetsBack (z : ι → ℂ) (i : ι) : Matrix (Fin (span p (m i))) (Fin (m i)) ℂ :=
  jetMatrix _ _ (-(z i))

lemma jets_inv (z : ι → ℂ) (i : ι) : jets p m z i * jetsBack p m z i = 1 :=
  jetMatrix_inv (le_span ..) _

def rimSpray (z : ι → Circle) (i : ι) : Matrix (Fin (m i)) (Fin (P * m i)) ℂ :=
  spray _ _ (p.val * m i) (z i)

lemma rimSpray_eq (z : ι → Circle) (i : ι) :
    rimSpray p m z i * (dft (P * m i))ᴴ * cut p (m i) =
      jets p m (fun i => z i) i := by
  ext a b
  rw [cut, mul_rd_adj]
  exact spray_on_tail _ _ _ _ (by rw [val_seat, Nat.add_comm])

/-- Calibration and separation data for a cloud. -/
structure Tune (w : ThermalScale ι) (a : ℕ) (R ε δ : ℝ) {P : ℕ} (p : Fin P)
    (m k : ι → ℕ) : Prop where
  block (i : ι) : a * k i = P * m i
  early : (p.val : ℝ) * (2*R) ≤ P * ε
  fine : Toll w (fun i => m i) 0
  cal : ∀ᶠ i in w.U, Calibrated (w.temp i) R ε δ (P * m i) (m i) (p.val * m i)
  margin : 0 < δ
  sep (z : Circle) : ∃ i j : Fin a,
    dist (sample i) z ≤ 10/a ∧ dist (sample j) z ≤ 10/a ∧
    ∀ (b : Fin a) (j' : ι) (l : Fin (k j')), b ≠ i → b ≠ j →
      2*δ ≤ dist (sample (tag (block j') b l)) z

variable {w : ThermalScale ι} {a : ℕ} {R ε δ : ℝ}

lemma exists_tune (w : ThermalScale ι) (ha : 0 < a) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (P : ℕ) (p : Fin P) (m k : ι → ℕ) (δ : ℝ),
      (∀ i, NeZero (m i)) ∧ (∀ i, NeZero (k i)) ∧ Tune w a R ε δ p m k := by
  obtain ⟨r,hr,separate⟩ := sample_block_separation ha
  obtain ⟨P,p,M,s,⟨b, hb⟩,early,pos,data⟩ := calibration ha hR hε (half_pos hr)
  have ht : Tendsto w.temp w.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim,
      .of_forall w.temp_pos⟩
  let m i := M (w.temp i)
  let k i := b * m i
  have block i : a * k i = P * m i := by unfold k; rw [← mul_assoc, ← hb]
  have mp i : 0 < m i := pos _ (w.temp_pos i)
  have kp i : 0 < k i := Nat.pos_of_mul_pos_left (by rw [block]; exact mul_pos p.pos (mp i))
  obtain ⟨hs,hcal⟩ := eventually_and.mp (ht.eventually data)
  refine ⟨P,p,m,k,r/2,fun i => ⟨(mp i).ne'⟩,fun i => ⟨(kp i).ne'⟩,block,early,
    Toll.of_temp_mul hs,hcal,half_pos hr,?_⟩
  intro z
  obtain ⟨i,j,hi,hj,H⟩ := separate z
  refine ⟨i,j,hi,hj,fun c u l h₁ h₂ => ?_⟩
  have cast (n n' : ℕ) (f : n = n') (v : Fin n) : sample (v.cast f) = sample v := by
    subst n'; rfl
  rw [tag, cast, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_of_not_gt fun e => h₂ ((H c _ l e).resolve_left h₁)

namespace Tune

variable {p m} {k : ι → ℕ} (h : Tune w a R ε δ p m k)
    [∀ i, NeZero (m i)]

include h

lemma rack_toll : Toll w (rack m).dim 0 :=
  h.fine.of_le fun _ => (rack_dim ..).le

variable [NeZero P]

lemma belt_toll : Toll w (belt P m).dim 0 := by
  have e := (Toll.const (P : ℝ)).mul h.rack_toll (fun i => ((rack m).dim_pos i).le)
  rw [add_zero] at e
  exact e.of_le fun _ => (belt_dim ..).le

lemma aisle_toll : Toll w (aisle p m).dim 0 :=
  h.belt_toll.of_le fun i => by rw [rack_dim, rack_dim]; exact_mod_cast span_le ..

lemma boundedSurj (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    BoundedSurj w (aisle p m) (rack m) (jets p m z) ε :=
  ⟨aisle_peer p m,
   Fare.of_entries _ _ h.aisle_toll h.rack_toll (h.cal.mono fun i c =>
    c.nozzleCost _ _ (span_le ..) (.inr le_rfl) _ (hz i)),
   jetsBack p m z, jets_inv p m z,
   Fare.of_entries _ _ h.rack_toll h.aisle_toll (h.cal.mono fun i c =>
    c.nozzleCost _ _ ((le_span p _).trans (span_le ..)) (.inl le_rfl) _ (by simpa using hz i))⟩

lemma rim_fare (z : ι → Circle) : Fare w (rimSpray p m z) ε :=
  Fare.of_entries _ _ h.belt_toll h.rack_toll (h.cal.mono fun _ c => c.sprayCost _)

lemma rim_beat (z : ι → Circle) (b : Fin a) :
    Fare w (fun i => rimSpray p m z i * inject (h.block i) b) ε := by
  have e := (h.rim_fare z).mul (Fare.isometry (fun i => inject_iso (h.block i) b))
  rwa [add_zero] at e

variable [∀ i, NeZero (k i)]

lemma block_dim (i) :
    (belt P m).dim i = a * (rack k).dim i := by
  rw [rack_dim, rack_dim, ← h.block, Nat.cast_mul]

lemma block_peer (ha : 0 < a) : ComparableDims w (belt P m) (rack k) :=
  .of_mul (Nat.cast_pos.mpr ha) h.block_dim

lemma rim_far (ha : 0 < a) (z₀ : Circle) (z : ι → Circle)
    (hz : Tendsto z w.U (𝓝 z₀)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      ∀ d, d ≠ b → d ≠ c →
        Fare w (fun i => rimSpray p m z i * inject (h.block i) d) (ε - 2*R) := by
  obtain ⟨b,c,hb,hc,far⟩ := h.sep z₀
  have hk : Toll w (rack k).dim 0 :=
    h.belt_toll.of_le fun i => by
      rw [h.block_dim]
      exact le_mul_of_one_le_left ((rack k).dim_pos i).le (by exact_mod_cast ha)
  refine ⟨b,c,hb,hc,fun d h₁ h₂ => Fare.of_entries _ _ hk h.rack_toll ?_⟩
  filter_upwards [h.cal, Metric.tendsto_nhds.mp hz δ h.margin] with i hi hz'
  intro j l
  rw [inject, mul_rd_adj]
  apply hi.sprayFar
  linarith only [hz', (far d i l h₁ h₂).trans (dist_triangle _ (z i) _)]

end Tune

end Window

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Frame
section

/-!
# Framing a scan

`scan_pack`, `scan_repeat`, `scan_run` (passive factor).
Also `dftGate` to move from samples to modes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation Circuit Matrix
open scoped Kronecker

variable {ι : Type}

section

variable {w : ThermalScale ι}
  (n : ι → ℕ) [∀ i, NeZero (n i)]

def dftGate : (GateSystem.Gate (rackP n : ThermalReg w) (rackP n)) :=
  MatrixIso.unitary _ _ (fun i => dft_mul_conjTranspose (n i))

lemma dftGate_mat (i : ι) : (dftGate (w := w) n).mat i = dft (n i) := rfl

lemma dftGate_back (i : ι) : (dftGate (w := w) n).back i = (dft (n i))ᴴ := rfl

private lemma frame_mat (A B X Y : ThermalReg w) (M : Mats B.toFrame A) (i : ι) :
    (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair B X))) Y) _)).mat i *
      (((M i ⊗ₖ 1) ⊗ₖ 1) * (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair A X))) Y) _)).back i)
        = M i ⊗ₖ (1 : Matrix (X i × Y i) _ ℂ) := by
  rw [← one_kronecker_one (m := X i) (n := Y i), ← Matrix.kronecker_assoc,
    Equiv.reindex_pmat, Matrix.mul_assoc]
  rfl

end

variable [Sound] [HasCellAction] {W : Env ι}
    {P : ℕ} [NeZero P] (p : Fin P) {m : ι → ℕ} [∀ i, NeZero (m i)]
    {X Y : ThermalReg W.thermalScale}
    (x : Cell W ((GateSystem.pair (beltP P m) X)))

lemma scanTail_pack (y : Cell W Y) :
    scanTail p (run assocG ((Wiring.pack x y))) = run assocG ((Wiring.pack (scanTail p x) y)) := by
  apply (scanTail_pulls p _).unique
  let g : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair (aisleP p m) X))) Y) _) := assocG
  exact ((((Cell.pulls_run g ((Wiring.pack (scanTail p x) y))).inverse g.forward).trans
    ((scanTail_pulls p x).pack_left y)).trans (Cell.pulls_run assocG _)).congr
    (frame_mat (aisleP p m) (beltP P m) X Y (fun i => cut p (m i)))

lemma scan_pack [HasInterchange] (y : Cell W Y) :
    scan p (run assocG ((Wiring.pack x y))) = run assocG ((Wiring.pack (scan p x) y)) := by
  apply (scan_pushes p _).unique
  rw [scanTail_pack]
  let g : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair (aisleP p m) X))) Y) _) := assocG
  exact ((((Cell.pushes_run g ((Wiring.pack (scanTail p x) y))).inverse g.backward).trans
    ((scan_pushes p x).pack_left y)).trans (Cell.pushes_run assocG _)).congr
    (frame_mat (aisleP p m) (rackP m) X Y (fun i => see p (m i)))

lemma scanTail_repeat (y : Cell W Y) :
    scanTail p ((Wiring.pack (cellO W (beltP P m)) y)) = (Wiring.pack (cellO W (aisleP p m)) y) :=
  (scanTail_pulls p _).unique ((boundedInj_cut (w := W.thermalScale) p m).pulls_origin.pack_left y)

lemma scan_repeat [HasInterchange] (y : Cell W Y) :
    scan p ((Wiring.pack (cellO W (beltP P m)) y)) = (Wiring.pack (cellO W (rackP m)) y) := by
  apply (scan_pushes p _).unique
  rw [scanTail_repeat]
  exact (boundedSurj_see (w := W.thermalScale) p m).pushes_origin.pack_left y

lemma scan_run (g : (GateSystem.Gate X Y)) :
    scan p (run ((GateSystem.par idG g)) x) = run ((GateSystem.par idG g)) (scan p x) := by
  let g₁ : (GateSystem.Gate (GateSystem.pair (beltP P m) X) (GateSystem.pair (beltP P m) Y)) := (GateSystem.par idG g)
  let g₂ : (GateSystem.Gate (GateSystem.pair (rackP m) X) (GateSystem.pair (rackP m) Y)) := (GateSystem.par idG g)
  have h := Cell.pushes_run g₁ x
  exact (Cell.pushes_run g₂ (scan p x)).unique
    (Pushes.of_inverse g₂.forward
      (scan_passive p x (run g₁ x) g.mat h.sends)
      (scan_passive p (run g₁ x) x g.back (h.inverse_sends g₁.backward)))
    |>.symm

lemma run_dft_repeat (n : ι → ℕ) [∀ i, NeZero (n i)] (y : Cell W Y) :
    run ((GateSystem.par (dftGate n) idG)) ((Wiring.pack (cellO W (rackP n)) y)) = (Wiring.pack (cellO W (rackP n)) y) := by
  rw [run_par, run_id, ← Cell.base_eq, dftGate, MatrixIso.run_unitary_base]

/-- DFT turns sample-wise phase invariance into one-step rotation invariance. -/
lemma dft_spin
    (h : Sends x x (fun i => diagonal (fun j => ((sample j : ℂ) ^ m i)⁻¹) ⊗ₖ 1)) :
    let y := run ((GateSystem.par (dftGate (fun i => P * m i)) idG)) x
    Sends y y (fun i => spin P (m i) ⊗ₖ 1) := by
  let g : (GateSystem.Gate (GateSystem.pair (beltP P m) X) (GateSystem.pair (beltP P m) X)) := (GateSystem.par (dftGate (fun i => P * m i)) idG)
  have e := Cell.pushes_run g x
  apply e.out
  exact (h.trans e.sends).congr fun i => by
    dsimp only [g]
    rw [MatrixIso.mat_par, MatrixIso.mat_idG, dftGate_mat]
    erw [← mul_kronecker_mul, ← mul_kronecker_mul]
    rw [spin_dft]


end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Blocks
section

/-!
# A packed sample state

Pack the coarse arcs by `patch_sum`. Weights uniform, in a grid
'block' per arc of length k. Volume and transport under phase
and spray.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Filter Matrix Metric Presentation ShiftedLattice Circuit
open scoped Topology Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}

open Circuit.LatticeAction

section
variable {A B : ThermalReg W.thermalScale} {M : Mats B.toFrame A} {x y : Cell W X} {r : ℝ}

lemma send_cost (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale M r)
    (e : shift x r ≤ y) :
    Sends ((Wiring.pack (cellO W A) x)) ((Wiring.pack (cellO W B) y)) (fun i => M i ⊗ₖ 1) :=
  ((Sends.origin p h).pack_left x).post (by rwa [shift_pack, ← pack_shift, le_pack_left])

lemma send_free (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale M 0)
    (e : x ≤ y) :
    Sends ((Wiring.pack (cellO W A) x)) ((Wiring.pack (cellO W B) y)) (fun i => M i ⊗ₖ 1) :=
  send_cost p h (by rwa [shift_zero])

end

namespace Tune

variable {a P : ℕ} [NeZero P] {p : Fin P}
  {m k : ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (k i)]
  {R ε δ : ℝ} (t : Tune W.thermalScale a R ε δ p m k)

structure Blocked (x : Fin a → Cell W X) (base : Cell W X)
    (s : Cell W ((GateSystem.pair (beltP P m) X))) : Prop where
  volume : vol s = (∑ i, vol (x i)) / a
  out : ∀ {C} {z : Cell W C} {T},
    Sends s z T ↔ Sends ((Wiring.pack (cellO W (beltP P m)) base)) z T ∧
      ∀ b, Sends ((Wiring.pack (cellO W (rackP k)) (x b))) z
        (fun i => T i * (inject (t.block i) b ⊗ₖ 1))

omit [Sound] [HasCellAction] [HasInterchange] [NeZero P] [∀ i, NeZero (m i)] [∀ i, NeZero (k i)] in
lemma fareInject (b : Fin a) :
    Fare W.thermalScale (fun i => inject (t.block i) b) 0 :=
  .isometry (fun _ => inject_iso ..)

lemma exists_blocked (ha : 0 < a) (x : Fin a → Cell W X) (base : Cell W X)
    (hx : ∀ b, base ≤ x b) :
    ∃ s, t.Blocked x base s := by
  have peer := (t.block_peer ha).symm
  have ha' : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have ratio : W.ratio ((GateSystem.pair (rackP k) X)).bulk ((GateSystem.pair (beltP P m) X)).bulk = 1 / a := by
    apply tendsto_nhds_unique (peer.prod (.refl X.toReg)).limit
    refine tendsto_const_nhds.congr fun i => ?_
    symm
    erw [div_eq_iff (((GateSystem.pair (beltP P m) X)).dim_pos i).ne',
        Frame.dim_prod, Frame.dim_prod, t.block_dim]
    rw [mul_assoc (↑a : ℝ), one_div, inv_mul_cancel_left₀ ha']
  obtain ⟨s,v,o⟩ := patch_sum Finset.univ (fun b => (Wiring.pack (cellO W (rackP k)) (x b)))
    _ _
    (y := (Wiring.pack (cellO W (beltP P m)) base))
    (fun b => send_free peer (t.fareInject b) (le_refl base))
    (fun b => send_free peer.symm (t.fareInject b).conjTranspose le_rfl)
    (fun b i => by rw [← mul_kronecker_mul, inject_iso, Matrix.one_mul, one_kronecker_one])
    (fun b c h i => by rw [← mul_kronecker_mul, inject_cross _ h, zero_kronecker])
    (fun b => le_pack le_rfl (hx b))
  refine ⟨s,?_,by simpa only [Finset.mem_univ, forall_true_left] using @o⟩
  rw [v, ratio]
  simp [Finset.sum_sub_distrib]
  rw [sub_mul, mul_comm _ (vol base), mul_assoc (vol base), mul_inv_cancel₀ ha', mul_one, add_sub_cancel, div_eq_mul_inv]

namespace Blocked

variable {t} {x : Fin a → Cell W X} {base : Cell W X}
    {s : Cell W ((GateSystem.pair (beltP P m) X))}

omit [HasInterchange] in
lemma base_le (h : t.Blocked x base s) : (Wiring.pack (cellO W (beltP P m)) base) ≤ s :=
  sends_one.mp (h.out.mp (.refl s)).1

omit [HasInterchange] in
lemma summand (h : t.Blocked x base s) (b : Fin a) :
    Sends ((Wiring.pack (cellO W (rackP k)) (x b))) s (fun i => inject (t.block i) b ⊗ₖ 1) :=
  ((h.out.mp (.refl s)).2 b).congr fun _ => Matrix.one_mul _

lemma le (h : t.Blocked x base s) (ha : 0 < a) {z : Cell W X}
    (hb : base ≤ z) (hx : ∀ b, x b ≤ z) :
    s ≤ (Wiring.pack (cellO W (beltP P m)) z) := by
  rw [← sends_one, h.out, sends_one, le_pack_left]
  exact ⟨hb, fun b => (send_free (t.block_peer ha).symm (t.fareInject b) (hx b)).congr
    fun i => (Matrix.one_mul _).symm⟩

lemma strip (ha : 0 < a) {y : Cell W X}
    (h : t.Blocked x (shift y (-R)) s) (hx : ∀ b, Strip (x b) y R) :
    Strip s ((Wiring.pack (cellO W (beltP P m)) y)) R := by
  rw [Strip, ← pack_shift, ← shift_neg_le_iff, ← pack_shift]
  have hy := hx ⟨0,ha⟩
  exact ⟨h.le ha (hy.lower.trans hy.1) (fun b => (hx b).1), h.base_le⟩

private lemma contract (A : ThermalReg W.thermalScale) (z : Cell W X) (d : ∀ i, A i → ℂ)
    (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    Sends ((Wiring.pack (cellO W A) z)) ((Wiring.pack (cellO W A) z)) (fun i => diagonal (d i) ⊗ₖ 1) :=
  send_free (.refl _) (.of_bdd (.of_forall fun i => by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hd i))) le_rfl

lemma phase (h : t.Blocked x base s) (d : ∀ i, Fin (P * m i) → ℂ)
    (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    Sends s s (fun i => diagonal (d i) ⊗ₖ 1) := by
  refine h.out.mpr ⟨(contract _ _ d hd).post h.base_le, fun b => ?_⟩
  exact ((contract (rackP k) (x b) (fun i => d i ∘ tag (t.block i) b)
    (fun i _ => hd i _)).trans (h.summand b)).congr fun i => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, inject_diagonal]

lemma rim (ha : 0 < a) {y : Cell W X}
    (h : t.Blocked x (shift y (-R)) s) (hx : ∀ b, Strip (x b) y R)
    (z₀ : Circle) (z : ι → Circle) (hz : Tendsto z W.U (𝓝 z₀)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      Sends s (shift ((Wiring.pack (cellO W (rackP m)) (x b ⊔ x c))) ε)
        (fun i => rimSpray p m z i ⊗ₖ 1) := by
  obtain ⟨b,c,hb,hc,f⟩ := t.rim_far ha z₀ z hz
  refine ⟨b,c,hb,hc,?_⟩
  rw [← pack_shift, h.out]
  have peer := belt_peer (w := W.thermalScale) P m
  refine ⟨send_cost peer (t.rim_fare z) (shift_le_shift_iff.mpr ((hx b).lower.trans le_sup_left)),
    fun d => ?_⟩
  have p' := (t.block_peer ha).symm.trans peer
  refine Sends.congr (M := fun i => (rimSpray p m z i * inject (t.block i) d) ⊗ₖ 1) ?_
    (fun i => by erw [← mul_kronecker_mul, Matrix.one_mul])
  rcases eq_or_ne d b with rfl|e
  · exact send_cost p' (t.rim_beat z d) (shift_le_shift_iff.mpr le_sup_left)
  rcases eq_or_ne d c with rfl|e'
  · exact send_cost p' (t.rim_beat z d) (shift_le_shift_iff.mpr le_sup_right)
  apply send_cost p' (f d e e')
  rw [show ε - 2*R = -(R+R) + ε by ring, ← shift_shift, shift_le_shift_iff]
  exact (((hx b).trans (hx d).symm).lower.trans le_sup_left)

end Blocked

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.ModeTail
section

/-!
# Disk supports from mode tails
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Filter Matrix Metric Presentation ShiftedLattice Circuit
open scoped Topology Kronecker

section

variable {ι : Type} [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}
  {a P : ℕ} [NeZero P] {p : Fin P}
  {m k : ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (k i)]
  {R ε δ : ℝ} (t : Tune W.thermalScale a R ε δ p m k)
  (s : Cell W ((GateSystem.pair (beltP P m) X)))

namespace Tune

abbrev gate : (GateSystem.Gate (((GateSystem.pair (beltP P m) X) : ThermalReg W.thermalScale)) (GateSystem.pair (beltP P m) X)) :=
  (GateSystem.par (dftGate (fun i => P * m i)) idG)

abbrev modes : Cell W ((GateSystem.pair (beltP P m) X)) :=
  run gate s

variable {t} {s}
  (ha : 0 < a) {x : Fin a → Cell W X} {y : Cell W X}
  (hx : ∀ b, Strip (x b) y R)
  (h : t.Blocked x (shift y (-R)) s)
include ha hx h

lemma strip_modes :
    Strip (modes s) ((Wiring.pack (cellO W (beltP P m)) y)) R := by
  rw [← run_dft_repeat, modes, LatticeAction.strip_run]
  exact h.strip ha hx

lemma strip_disk (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) {v : Cell W ((GateSystem.pair (rackP m) X))}
    (hv : Pushes (scanTail p (modes s)) v (fun i => jets p m z i ⊗ₖ 1)) :
    Strip v ((Wiring.pack (cellO W (rackP m)) y)) (R+ε) := by
  let f := t.boundedSurj z hz
  have ht : Strip (scanTail p (modes s)) ((Wiring.pack (cellO W (aisleP p m)) y)) R := by
    rw [← scanTail_repeat]
    exact (scanTail_pulls p _).strip (scanTail_pulls p _) (strip_modes ha hx h)
  exact (hv.strip ((f.pushes _).pack_left y) ht).trans
    ((LatticeAction.strip_pack_right ..).mpr f.strip_origin)

lemma center_disk {v : Cell W ((GateSystem.pair (rackP m) X))}
    (hv : Pushes (scanTail p (modes s)) v (fun i => jets p m 0 i ⊗ₖ 1)) :
    (∑ b, vol (x b)) / a - ε ≤ vol v := by
  have vs : v = scan p (modes s) :=
    hv.unique ((scan_pushes ..).congr fun i => by rw [jets_zero]; rfl)
  rw [← h.volume, vs, ← LatticeAction.vol_run gate s, sub_le_iff_le_add]
  have mono : Antitone (fun q : Fin P => scan q (modes s)) :=
    scan_antitone _ (dft_spin s (h.phase _ (by simp)))
  exact scan_flag.vol_early (modes s) p mono
    (fun q => by simpa only [scan_repeat] using scan_flag.strip (strip_modes ha hx h) q) t.early

lemma rim_disk (z₀ : Circle) (z : ι → Circle) (hz : Tendsto z W.U (𝓝 z₀))
    {v : Cell W ((GateSystem.pair (rackP m) X))}
    (hv : Pushes (scanTail p (modes s)) v (fun i => jets p m (fun i => z i) i ⊗ₖ 1)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      v ≤ shift ((Wiring.pack (cellO W (rackP m)) (x b ⊔ x c))) ε := by
  obtain ⟨b,c,hb,hc,step⟩ := h.rim ha hx z₀ z hz
  refine ⟨b,c,hb,hc,hv.le ?_⟩
  have back := (Cell.pushes_run gate s).inverse_sends gate.backward
  have back_eq (i) :
      (gate (P := P) (m := m) (X := X)).back i = (dft (P * m i))ᴴ ⊗ₖ 1 := rfl
  exact ((scanTail_pulls p _).sends.trans (back.trans step)).congr fun i => by
    rw [blot, back_eq, ← mul_kronecker_mul, ← mul_kronecker_mul,
      rimSpray_eq, Matrix.one_mul, Matrix.one_mul]

end Tune

end

theorem Supports.of_estimates : HasInterchange → Supports := by
  classical
  intro _
  constructor
  intro ι _ _ W X a ha x y R hx ε hε
  obtain ⟨P,p,m,k,δ,pm,pk,t⟩ := exists_tune W.thermalScale ha (hx ⟨0,ha⟩).nonneg hε
  have : NeZero P := ⟨p.pos.ne'⟩
  obtain ⟨s,h⟩ := t.exists_blocked ha x _ (fun b => (hx b).lower)
  let v := scanTail p (Tune.modes s)
  let S : Disk.Pad W ((GateSystem.pair (rackP m) X)) := {
    src := (GateSystem.pair (aisleP p m) X)
    x := v
    mat := fun _ w => jetMatrix _ _ w ⊗ₖ 1
    hol := fun _ _ _ _ _ => (analyticAt_jetMatrix ..).mul analyticAt_const
    cost := ε
    boundedSurj := fun z hz => (t.boundedSurj z hz).kron_one X
    val := fun z =>
      if hz : ∀ i, ‖z i‖ ≤ 1 then
        ((t.boundedSurj z hz).kron_one X).push v
      else cellO W _
    pushes := fun z hz => by
      rw [dite_eq_left hz]
      exact ((t.boundedSurj z hz).kron_one X).pushes v
  }
  exact ⟨_,S,fun z hz => Tune.strip_disk ha hx h z hz (S.pushes z hz),
    Tune.center_disk ha hx h (S.pushes 0 (by simp)),
    fun z₀ z hz => Tune.rim_disk ha hx h z₀ z hz (S.pushes _ (by simp))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end
