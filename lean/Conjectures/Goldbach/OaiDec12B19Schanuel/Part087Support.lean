import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix

/-- Equally spaced circle samples. -/
def sample {n : ℕ} (j : Fin n) : Circle :=
  Circle.exp (2 * Real.pi * j.val / n)

/-- Unitary transform, from samples to modes. -/
def dft (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((sample j : ℂ) ^ i.val)⁻¹ / (Real.sqrt n : ℂ)

variable {n : ℕ}

lemma coe_sample (j : Fin n) :
    (sample j : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ^ j.val := by
  rw [sample, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma sample_injective : Function.Injective (@sample n) := by
  intro i j h
  apply Fin.ext
  apply (Complex.isPrimitiveRoot_exp n j.pos.ne').pow_inj i.isLt j.isLt
  rw [← coe_sample i, ← coe_sample j, h]

lemma coe_sample_pow (j : Fin n) : (sample j : ℂ) ^ n = 1 := by
  rw [coe_sample, pow_right_comm, (Complex.isPrimitiveRoot_exp n j.pos.ne').pow_eq_one,
      one_pow]

lemma sample_pow (j : Fin n) : sample j ^ n = 1 := Subtype.ext (coe_sample_pow j)

lemma dft_apply (i j : Fin n) :
    dft n i j = ((sample j : ℂ) ^ i.val)⁻¹ / (Real.sqrt n : ℂ) := rfl

lemma dft_conjTranspose_apply (j i : Fin n) :
    (dft n)ᴴ j i = (sample j : ℂ) ^ i.val / (Real.sqrt n : ℂ) := by
  rw [conjTranspose_apply, dft_apply]
  simp [← Circle.coe_inv_eq_conj]

lemma norm_dft_apply_le (i j : Fin n) : ‖dft n i j‖ ≤ 1 := by
  simp [dft_apply, abs_of_nonneg]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from j.pos)))

lemma norm_dft_conjTranspose_apply_le (j i : Fin n) : ‖(dft n)ᴴ j i‖ ≤ 1 := by
  simpa using norm_dft_apply_le i j

lemma dft_conjTranspose_mul (n : ℕ) : (dft n)ᴴ * dft n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hn := i.pos
  have hsq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  simp_rw [dft_conjTranspose_apply, dft_apply, div_mul_div_comm, hsq, ← div_eq_mul_inv,
    ← div_pow, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => _ ^ k)]
  split
  next h =>
    subst j
    rw [div_self (Circle.coe_ne_zero _)]
    simp [hn.ne']
  next h =>
    rw [geom_sum_eq, div_pow, coe_sample_pow, coe_sample_pow, div_one, sub_self,
        zero_div, zero_div]
    exact fun e => h (sample_injective (Subtype.ext
      ((div_eq_one_iff_eq (Circle.coe_ne_zero _)).mp e)))

lemma dft_mul_conjTranspose (n : ℕ) : dft n * (dft n)ᴴ = 1 :=
  mul_eq_one_comm.mpr (dft_conjTranspose_mul n)

lemma dft_add (i k j : Fin n) :
    dft n (i + k) j = dft n i j * ((sample j : ℂ) ^ k.val)⁻¹ := by
  rw [dft_apply, dft_apply, Fin.val_add, ← pow_eq_pow_mod _ (coe_sample_pow j), pow_add]
  ring

lemma dft_mul_pow_add (i j k : Fin n) :
    dft n (i + k) j * (sample j : ℂ) ^ k.val = dft n i j := by
  rw [dft_add, inv_mul_cancel_right₀ (pow_ne_zero _ (Circle.coe_ne_zero _))]

lemma dft_mul_pow (i j k : Fin n) [NeZero n] :
    dft n i j * (sample j : ℂ) ^ k.val = dft n (i - k) j := by
  simpa using dft_mul_pow_add (i - k) j k

lemma dft_mul_diag_pow [NeZero n] (k : ℕ) :
    dft n * diagonal (fun j => (sample j : ℂ) ^ k) =
    (dft n).submatrix (fun i => i - (Fin.ofNat n k)) id := by
  ext i j
  rw [mul_diagonal, submatrix_apply, id_eq, ← dft_mul_pow, Fin.val_ofNat,
      ← pow_eq_pow_mod _ (coe_sample_pow j)]

lemma dft_mul_diag_pow_mul_conjTranspose [NeZero n] (k : ℕ) :
    dft n * diagonal (fun j => (sample j : ℂ) ^ k) * (dft n)ᴴ =
    Matrix.of fun i j => if i - (Fin.ofNat n k) = j then 1 else 0 := by
  rw [dft_mul_diag_pow]
  ext i j
  exact congrArg (fun M => M (i - (Fin.ofNat n k)) j) (dft_mul_conjTranspose n)

lemma sample_add (i j : Fin n) : sample (i + j) = sample i * sample j := by
  apply Subtype.ext
  rw [Circle.coe_mul, coe_sample, coe_sample, coe_sample, Fin.val_add,
      ← pow_eq_pow_mod _ (Complex.isPrimitiveRoot_exp n j.pos.ne').pow_eq_one, pow_add]

open Set Filter Topology

lemma rot_dist (a b c : Circle) : dist (a * b) (a * c) = dist b c := by
  change dist ((a : ℂ) * b) ((a : ℂ) * c) = dist (b : ℂ) c
  rw [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, dist_eq_norm]

/-! ## Circle geometry -/

private def late (i : Fin n) (t : ℝ) : Circle :=
  sample i * Circle.exp (t / n)

private lemma late_bound (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    dist (sample i) (late i t) ≤ 8/n := by
  calc
    _ = dist (Circle.exp (t / n)) 1 := by
      rw [← rot_dist (sample i) (Circle.exp _) 1, mul_one, dist_comm]
      rfl
    _ ≤ ‖t / (n : ℝ)‖ := by
      change dist (_ : ℂ) (1 : ℂ) ≤ _
      rw [Circle.coe_exp, dist_eq_norm, mul_comm]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ 8 / n := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 (by positivity))]
      gcongr
      exact ht.2.trans (by linarith [Real.pi_lt_four])

private lemma late_fine {m : ℕ} (i : Fin n) (j : Fin m) :
    ∃ t ∈ Icc 0 (2 * Real.pi), sample (finProdFinEquiv (i, j)) = late i t := by
  have hn := i.pos
  have hm := j.pos
  refine ⟨2 * Real.pi * j.val / m, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    gcongr
    exact j.isLt.le
  rw [late, sample, sample, ← Circle.exp_add]
  congr 1
  dsimp [finProdFinEquiv]
  push_cast
  field_simp
  ring

/-- Net property of equally spaced samples. -/
lemma sample_net (hn : 0 < n) (z : Circle) : ∃ i : Fin n, dist (sample i) z ≤ 8/n := by
  let θ := Circle.angleDiff 1 z
  have hθ : 0 ≤ θ := Circle.angleDiff_nonneg ..
  have hθ' : θ < 2 * Real.pi := Circle.angleDiff_lt_two_pi ..
  have hx : θ * n / (2 * Real.pi) < n := by
    rw [div_lt_iff₀ (by positivity), mul_comm (n : ℝ)]
    gcongr
  let i : Fin n := ⟨⌊θ * n / (2 * Real.pi)⌋₊, (Nat.floor_lt (by positivity)).mpr hx⟩
  let t := θ * n - 2 * Real.pi * i.val
  have e : late i t = z := by
    have hz : Circle.exp θ = z := by simpa using Circle.exp_angleDiff_mul (x := 1) (y := z)
    rw [late, sample, ← Circle.exp_add]
    refine (congrArg Circle.exp ?_).trans hz
    dsimp [t]
    field_simp
    ring
  refine ⟨i, e ▸ late_bound i ⟨?_, ?_⟩⟩
  · dsimp [t]
    rw [sub_nonneg, mul_comm (2 * _), ← le_div_iff₀ (by positivity)]
    apply Nat.floor_le (by positivity)
  · have h : θ * n / (2 * Real.pi) < (i.val : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at h
    dsimp [t]
    linarith only [h]

private lemma late_pow (i : Fin n) (t : ℝ) : late i t ^ n = Circle.exp t := by
  have hn := i.pos
  rw [late, mul_pow, sample_pow, one_mul, ← Circle.exp_natCast_mul]
  congr 1
  field_simp

private lemma late_sep (n : ℕ) {a b : ℝ} (h : b - a < 2 * Real.pi) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
        dist (late i t) (late j u) < δ → i = j := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ _ _ _ _ => he
  obtain ⟨ε, hε, heps⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    (f := fun p : ℝ × ℝ => dist (late i p.1) (late j p.2))
    (by
      have hlate (k : Fin n) : Continuous (late k) :=
        continuous_const.mul (Circle.exp.continuous.comp (continuous_id.div_const _))
      exact (((hlate i).comp continuous_fst).dist
        ((hlate j).comp continuous_snd)).continuousOn)
    (show ∀ p ∈ Icc a b ×ˢ Icc a b, 0 < dist (late i p.1) (late j p.2) from by
      rintro ⟨t,u⟩ ⟨ht,hu⟩
      apply dist_pos.mpr
      intro e
      have e' := congrArg (· ^ n) e
      dsimp only at e'
      rw [late_pow, late_pow] at e'
      have : t = u := Circle.exp_injOn_Icc h ht hu e'
      subst u
      exact he (sample_injective (mul_right_cancel e)))
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ t ht u hu e
  exact False.elim ((heps (t,u) ⟨ht,hu⟩).not_gt (e.trans_le hδ.2))

/-- At any point, at most two coarse arcs interfere, independently of
the fineness of the sample mesh within each arc; with a uniform margin. -/
lemma sample_block_separation (hn : 0 < n) :
    ∃ δ > 0, ∀ z : Circle, ∃ i j : Fin n,
      dist (sample i) z ≤ 10/n ∧ dist (sample j) z ≤ 10/n ∧
      ∀ (k : Fin n) (m : ℕ) (b : Fin m),
        dist (sample (finProdFinEquiv (k,b))) z < δ → k = i ∨ k = j := by
  have hpi := Real.pi_pos
  obtain ⟨δ, h₁, h₂, hδ, hd⟩ := ((late_sep n (a := 0) (b := Real.pi) (by linarith)).and <|
    (late_sep n (a := Real.pi) (b := 2 * Real.pi) (by linarith)).and
      (Ioc_mem_nhdsGT (show 0 < 2 / (n:ℝ) by positivity))).exists
  refine ⟨δ/2, by positivity, fun z => ?_⟩
  have main (I : Set ℝ) (hI : I ⊆ Icc 0 (2 * Real.pi))
      (h : ∀ i j : Fin n, ∀ t ∈ I, ∀ u ∈ I, dist (late i t) (late j u) < δ → i = j) :
      ∃ i : Fin n, dist (sample i) z ≤ 10 / n ∧
        ∀ j : Fin n, ∀ t ∈ I, dist (late j t) z < δ/2 → j = i := by
    by_cases hc : ∃ i : Fin n, ∃ t ∈ I, dist (late i t) z < δ/2
    · obtain ⟨i, t, ht, hd'⟩ := hc
      refine ⟨i, (dist_triangle _ (late i t) _).trans ?_, ?_⟩
      · calc
          _ ≤ 8 / (n:ℝ) + 2 / (n:ℝ) := add_le_add (late_bound i (hI ht)) (hd'.le.trans (by linarith only [hd,hδ]))

          _ = _ := by ring
      · intro j u hu e
        exact h j i u hu t ht ((dist_triangle _ z _).trans_lt (by
          rw [dist_comm z]
          linarith only [e,hd']))
    · obtain ⟨i, hi⟩ := sample_net hn z
      exact ⟨i, hi.trans (by gcongr; norm_num), fun j t ht h => (hc ⟨j,t,ht,h⟩).elim⟩
  obtain ⟨i,hi,hi'⟩ := main _ (Icc_subset_Icc le_rfl (by linarith)) h₁
  obtain ⟨j,hj,hj'⟩ := main _ (Icc_subset_Icc hpi.le le_rfl) h₂
  refine ⟨i,j,hi,hj,?_⟩
  intro k m b h
  obtain ⟨t,ht,e⟩ := late_fine k b
  rw [e] at h
  exact (le_total t Real.pi).imp (fun ht' => hi' k t ⟨ht.1,ht'⟩ h) (fun ht' => hj' k t ⟨ht',ht.2⟩ h)

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates
section

/-!
# Flat window coordinates

`P` windows of `m` coordinates each. At window `p`, the tail has
`span p m` coordinates and is embedded from `p*m` onwards.

* `cut` tail → full (image conditions: the past vanishes)
* `see` tail → window
* `slide` forward one window, cutting off the end
* `spin` backward one window, cyclically

Uses complex matrices throughout.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix Presentation
open scoped Kronecker

/-- Extract coordinates. Same entries as a PEquiv matrix in the injective case. -/
def rd {I J : Type} [DecidableEq I] (f : J → I) : Matrix J I ℂ :=
  (1 : Matrix I I ℂ).submatrix f id

section
variable {I J K : Type} [DecidableEq I] (f : J → I)

lemma rd_apply (j i) : rd f j i = (if f j = i then 1 else 0) := Matrix.one_apply

lemma rd_adjoint_apply (i j) : (rd f)ᴴ i j = (if f j = i then 1 else 0) := by
  simp [rd_apply]

lemma rd_tensor [DecidableEq K] :
    rd f ⊗ₖ (1 : Matrix K K ℂ) = rd (Prod.map f id) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [kroneckerMap_apply, rd_apply, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma rd_mul [Fintype I] (M : Matrix I K ℂ) (j k) : (rd f * M) j k = M (f j) k := by
  simp [Matrix.mul_apply, rd_apply]

lemma mul_rd_adj [Fintype I] (M : Matrix K I ℂ) (k j) : (M * (rd f)ᴴ) k j = M k (f j) := by
  simp [Matrix.mul_apply, rd_apply]

lemma mul_rd [Fintype J] (M : Matrix K J ℂ) {i} (h : i ∉ Set.range f) (k) : (M * rd f) k i = 0 := by
  simp [Matrix.mul_apply, rd_apply, show ∀ j, f j ≠ i from fun _ e => h ⟨_,e⟩]

lemma rd_epi [Fintype I] [DecidableEq J] (h : Function.Injective f) : rd f * (rd f)ᴴ = 1 := by
  ext i j
  simp only [mul_rd_adj, rd_apply, Matrix.one_apply, h.eq_iff]

lemma rd_iso [Fintype J] (h : Function.Bijective f) : (rd f)ᴴ * rd f = 1 := by
  classical
  ext i j
  obtain ⟨i,rfl⟩ := h.surjective i
  obtain ⟨j,rfl⟩ := h.surjective j
  simp [Matrix.mul_apply, rd_apply, h.injective.eq_iff, Matrix.one_apply]
  simp only [eq_comm (a := j)]

lemma rd_diagonal [Fintype I] [Fintype J] [DecidableEq J] (d : I → ℂ) :
    rd f * diagonal d = diagonal (d ∘ f) * rd f := by
  ext i j
  by_cases h : f i = j <;> simp [rd_apply, h]

lemma diagonal_rd_adj [Fintype I] [Fintype J] [DecidableEq J] (d : I → ℂ) :
    diagonal d * (rd f)ᴴ = (rd f)ᴴ * diagonal (d ∘ f) := by
  ext i j
  by_cases h : f j = i <;> simp [rd_apply, h]

end

variable {P : ℕ} (p : Fin P) (m : ℕ)

def span : ℕ := P*m - p.val*m

lemma onward : p.val * m + m ≤ P * m := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ p.isLt

lemma le_span : m ≤ span p m := by unfold span; have := onward p m; omega

lemma span_le : span p m ≤ P*m := Nat.sub_le ..

instance [NeZero m] : NeZero (span p m) :=
  ⟨((NeZero.pos m).trans_le (le_span p m)).ne'⟩

def prior (i : Fin (p.val*m)) : Fin (P*m) :=
  i.castLE (Nat.mul_le_mul_right _ p.isLt.le)

def seat (i : Fin (span p m)) : Fin (P*m) :=
  ⟨p.val*m + i.val, by have := i.isLt; unfold span at *; omega⟩

def slot (i : Fin m) : Fin (span p m) :=
  i.castLE (le_span p m)

def port (i : Fin m) : Fin (P*m) :=
  seat p m (slot p m i)

def cut : Matrix (Fin (P*m)) (Fin (span p m)) ℂ := (rd (seat p m))ᴴ
def see : Matrix (Fin m) (Fin (span p m)) ℂ := rd (slot p m)

@[simp] lemma val_prior (i) : (prior p m i).val = i.val := rfl
@[simp] lemma val_seat (i) : (seat p m i).val = p.val*m + i.val := rfl
@[simp] lemma val_slot (i) : (slot p m i).val = i.val := rfl
@[simp] lemma val_port (i) : (port p m i).val = p.val*m + i.val := rfl

lemma prior_inj : Function.Injective (prior p m) := Fin.castLE_injective (Nat.mul_le_mul_right _ p.isLt.le)
lemma seat_inj : Function.Injective (seat p m) := by
  intro i j he
  simpa [Fin.ext_iff] using he
lemma slot_inj : Function.Injective (slot p m) := Fin.castLE_injective (le_span ..)
lemma port_inj : Function.Injective (port p m) := (seat_inj ..).comp (slot_inj ..)

lemma cut_iso : (cut p m)ᴴ * cut p m = 1 := by
  rw [cut, conjTranspose_conjTranspose, rd_epi _ (seat_inj ..)]

lemma see_epi : see p m * (see p m)ᴴ = 1 := rd_epi _ (slot_inj ..)

lemma first_iso (hp : p.val = 0) : cut p m * (cut p m)ᴴ = 1 := by
  rw [cut, conjTranspose_conjTranspose]
  exact rd_iso _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨seat_inj .., by simp [span,hp]⟩)

lemma last_iso (hp : p.val + 1 = P) : (see p m)ᴴ * see p m = 1 := by
  have : p.val*m + m = P*m := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp]
  exact rd_iso _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨slot_inj .., by simp [span, ← this]⟩)

lemma see_cut : see p m * (cut p m)ᴴ = rd (port p m) := by
  rw [see,cut,conjTranspose_conjTranspose]
  ext i j
  rw [rd_mul]
  rfl

lemma suffix_bijective : Function.Bijective (Sum.elim (prior p m) (seat p m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i) (j|j) he <;> simp [Fin.ext_iff] at * <;> omega
  · rw [Fintype.card_sum]
    simp only [Fintype.card_fin]
    exact Nat.add_sub_of_le (Nat.mul_le_mul_right _ p.isLt.le)

lemma cut_mul_prior {I : Type} (M : Matrix (Fin (span p m)) I ℂ) (i j) :
    (cut p m * M) (prior p m i) j = 0 := by
  have ne (k) : seat p m k ≠ prior p m i := by simp [Fin.ext_iff]; omega
  simp [cut,Matrix.mul_apply,rd_apply,ne]

lemma cut_mul_seat {I : Type} (M : Matrix (Fin (span p m)) I ℂ) (i j) :
    (cut p m * M) (seat p m i) j = M i j := by
  simp [cut,Matrix.mul_apply,rd_apply,(seat_inj ..).eq_iff]

/-- Shift towards higher modes by one window, padding with zeros. -/
def slide (P m : ℕ) : Matrix (Fin (P*m)) (Fin (P*m)) ℂ :=
  Matrix.of fun i j => if i.val = j.val + m then 1 else 0

/-- Shift towards lower modes by one window, wrapping around cyclically. -/
def spin (P m : ℕ) [NeZero P] [NeZero m] : Matrix (Fin (P*m)) (Fin (P*m)) ℂ :=
  rd fun i => i + Fin.ofNat (P*m) m

lemma spin_dft (P m : ℕ) [NeZero P] [NeZero m] :
    spin P m * dft (P*m) =
      dft (P*m) * diagonal (fun j => ((sample j : ℂ)^m)⁻¹) := by
  ext i j
  rw [spin, rd_mul, mul_diagonal, dft_add, Fin.val_ofNat,
      ← pow_eq_pow_mod _ (coe_sample_pow j)]

section Neighbor

variable {p} {q : Fin P}

private lemma d_eq (h : q.val = p.val+1) :
    q.val*m = p.val*m + m := by rw [h,Nat.add_mul,one_mul]

lemma span_neighbor (h : q.val = p.val+1) :
    span p m = m + span q m := by
  have := onward q m
  have := d_eq m h
  unfold span
  omega

def nextSeat (h : q.val = p.val+1) (i : Fin (span q m)) : Fin (span p m) :=
  ⟨m + i.val, by rw [span_neighbor _ h]; omega⟩

@[simp] lemma val_nextSeat (h : q.val = p.val+1) (i) :
    (nextSeat m h i).val = m + i.val := rfl

lemma neighbor_bijective (h : q.val = p.val+1) :
    Function.Bijective (Sum.elim (slot p m) (nextSeat m h)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i) (j|j) e <;> simp [Fin.ext_iff] at e ⊢ <;> omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    exact (span_neighbor m h).symm

lemma neighbor_cut (h : q.val = p.val+1) :
    cut p m * (rd (nextSeat m h))ᴴ = cut q m := by
  ext i j
  rw [mul_rd_adj]
  simp only [cut, rd_adjoint_apply, Fin.ext_iff, val_seat, val_nextSeat, d_eq m h,
    Nat.add_assoc]

private def atopSlot (h : q.val = p.val+1) (i : Fin (span q m)) : Fin (span p m) :=
  ⟨i.val, by rw [span_neighbor _ h]; omega⟩

private lemma val_atopSlot (h : q.val = p.val+1) (i) :
    (atopSlot m h i).val = i.val := rfl

lemma slide_cut (h : q.val = p.val+1) :
    ∃ D : Matrix (Fin (span q m)) (Fin (span p m)) ℂ,
      slide P m * cut p m = cut q m * D ∧ see q m * D = see p m := by
  refine ⟨rd (atopSlot m h), ?_, ?_⟩
  · ext i j
    rw [cut,mul_rd_adj]
    obtain ⟨i|i,rfl⟩ := (suffix_bijective q m).surjective i
    · rw [Sum.elim_inl, cut_mul_prior, slide, of_apply, ite_eq_right]
      rw [val_prior,val_seat]
      have := d_eq m h
      omega
    · simp only [Sum.elim_inr, cut_mul_seat, slide, of_apply, val_seat, rd_apply,
        Fin.ext_iff, val_atopSlot]
      congr 1
      apply propext
      rw [d_eq m h]
      omega
  · ext i j
    rw [see,rd_mul]
    rfl

lemma spin_cut [NeZero P] [NeZero m] (h : q.val = p.val+1) :
    ∃ D : Matrix (Fin (span p m)) (Fin (span q m)) ℂ,
      spin P m * cut q m = cut p m * D ∧ see p m * D = see q m := by
  refine ⟨(rd (atopSlot m h))ᴴ, ?_, ?_⟩
  · ext i j
    rw [spin,cut, mul_rd_adj, rd_apply, mul_rd_adj, cut, rd_adjoint_apply]
    have e : seat q m j = seat p m (atopSlot m h j) + Fin.ofNat (P*m) m := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,val_seat p,val_atopSlot]
      have : p.val*m + j.val + m = (seat q m j).val := by
        rw [val_seat,d_eq m h]
        omega
      rw [this, Nat.mod_eq_of_lt (seat q m j).isLt]
    simp [e, eq_comm (a := i)]
  · ext i j
    rw [see,rd_mul,rd_adjoint_apply,see,rd_apply]
    simp [Fin.ext_iff,val_atopSlot,eq_comm (a := j.val)]

end Neighbor

/-- If the rows of `F` in the past vanish, factor through the tail.
The window of the factored matrix is simply the window rows of `F`. -/
lemma factor {I X : Type} [Fintype X] [DecidableEq X]
    (F : Matrix (Fin (P*m) × X) I ℂ)
    (h : ∀ i x j, i.val < p.val*m → F (i,x) j = 0) :
    ∃ D : Matrix (Fin (span p m) × X) I ℂ,
      (cut p m ⊗ₖ 1) * D = F ∧
      (see p m ⊗ₖ 1) * D = F.submatrix (Prod.map (port p m) id) id := by
  refine ⟨F.submatrix (Prod.map (seat p m) id) id, ?_, ?_⟩
  · ext ⟨i,x⟩ j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply,Matrix.one_apply,cut,rd_apply]
    obtain ⟨i|i,rfl⟩ := (suffix_bijective p m).surjective i
    · have ne (k) : seat p m k ≠ prior p m i := by simp [Fin.ext_iff]; omega
      simp [ne,h (prior p m i) x j i.isLt]
    · simp [(seat_inj ..).eq_iff]
  · rw [see, rd_tensor]
    ext i j
    rw [rd_mul]
    rfl

variable {ι : Type}

/-- Register of indices `0` through `n-1`. -/
abbrev rack (n : ι → ℕ) [∀ i, NeZero (n i)] : Reg ι :=
  .mkOf fun i => Fin (n i)

/-- Register of indices over all windows, width `m`. -/
abbrev belt (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] : Reg ι :=
  rack fun i => P * m i

/-- Register for the tail. -/
abbrev aisle (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] : Reg ι :=
  rack fun i => span p (m i)

lemma rack_dim (n : ι → ℕ) [∀ i, NeZero (n i)] (i) :
    (rack n).dim i = n i := by
  show (Fintype.card (Fin (n i)) : ℝ) = _
  rw [Fintype.card_fin]

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Average
section

/-!
# Sample averages
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Window
open MeasureTheory Filter Topology

variable {f : Circle → ℝ}

/-- Error controlled by oscillation at scale 8/n. -/
lemma sample_mean_dist_le (hf : Continuous f) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (h : ∀ x y : Circle, dist x y ≤ 8/n → dist (f x) (f y) ≤ ε) :
    dist ((∑ i : Fin n, f (sample i))/n) (∫ z, f z ∂circleMeasure) ≤ ε := by
  have hn' : 0 < (n:ℝ) := by positivity
  have : NeZero n := ⟨hn.ne'⟩
  let a := (∑ i : Fin n, f (sample i))/n
  let g z := (∑ i : Fin n, f (sample i * z))/n
  have hi (p : Circle → ℝ) (hp : Continuous p) : Integrable p circleMeasure :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ z, (a - g z) ∂circleMeasure) = a - ∫ z, f z ∂circleMeasure := by
    rw [integral_sub (integrable_const _) (hi _ (by unfold g; fun_prop)), integral_const]
    unfold g
    rw [integral_div, integral_finsetSum _ (fun i _ => hi _ (by fun_prop))]
    simp [integral_mul_left_eq_self, hn.ne']
  rw [dist_eq_norm, ← e]
  simpa using (norm_integral_le_of_norm_le_const (μ := circleMeasure) (C := ε)
    (Eventually.of_forall fun z => show ‖a - g z‖ ≤ ε from by
      obtain ⟨j,hj⟩ := sample_net hn z
      have ea : a = (∑ i : Fin n, f (sample i * sample j))/n := by
        simp_rw [← sample_add]
        exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight j) (fun i => f (sample i))).symm
      dsimp only [g]
      rw [ea, ← sub_div, norm_div, Real.norm_of_nonneg hn'.le,
        div_le_iff₀ hn', ← dist_eq_norm]
      refine (dist_sum_sum_le ..).trans <|
        (Finset.sum_le_sum (g := fun _ => ε) (fun i _ => h _ _ (by simpa [rot_dist]))).trans ?_
      simp [mul_comm]))

lemma sample_mean (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ i : Fin n, f (sample i))/n) atTop
      (𝓝 (∫ z, f z ∂circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).eventually (gt_mem_nhds hδ)]
    with n hn h
  exact (sample_mean_dist_le hf hn (fun _ _ he => (hu (he.trans_lt h)).le)).trans_lt
    (half_lt_self hε)

/-- Same estimate uniformly in the grid rotation. -/
lemma sample_mean_rot_dist_le (hf : Continuous f) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (h : ∀ x y : Circle, dist x y ≤ 8/n → dist (f x) (f y) ≤ ε) (w : Circle) :
    dist ((∑ i : Fin n, f (w * sample i))/n) (∫ z, f z ∂circleMeasure) ≤ ε := by
  rw [← integral_mul_left_eq_self f w]
  exact sample_mean_dist_le (f := fun z => f (w * z)) (by fun_prop) hn
    (fun _ _ he => h _ _ (by rwa [rot_dist]))

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh
section

/-!
# Binary structure, controlled swap and Walsh involution

For template interpolation we work with registers coordinatized by
bits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Circuit Presentation

/-- A bit-string identification of a finite label set. -/
structure Config (X : Type) where
  n : ℕ
  encode : X ≃ (Fin n → Bool)

namespace Config

variable {X Y : Type} (c : Config X)

/-- Bitwise addition modulo two. -/
def xor (x y : X) : X :=
  c.encode.symm fun i => (c.encode x i) ^^ (c.encode y i)

@[simp]
theorem encode_xor (x y : X) :
    c.encode (c.xor x y) = fun i => (c.encode x i) ^^ (c.encode y i) :=
  c.encode.apply_symm_apply _

theorem xor_comm (x y : X) : c.xor x y = c.xor y x := by
  apply c.encode.injective
  ext i
  simp [Bool.xor_comm]

@[simp]
theorem xor_xor (x y : X) : c.xor x (c.xor x y) = y := by
  apply c.encode.injective
  ext i
  simp

/-- Add the first label onto the second. -/
def shear : X × X ≃ X × X :=
  let f (p : X × X) := (p.1, c.xor p.1 p.2)
  have h : Function.Involutive f := by rintro ⟨x,y⟩; simp [f]
  ⟨f, f, h, h⟩

@[simp]
theorem shear_pair (x y : X) : c.shear (x, y) = (x, c.xor x y) := rfl

@[simp] theorem symm_shear : c.shear.symm = c.shear := rfl

/-- The character table. -/
def phase (x y : X) : ℂ :=
  ∏ i, if c.encode x i && c.encode y i then -1 else 1

theorem phase_comm (x y : X) : c.phase x y = c.phase y x := by
  simp_rw [phase, Bool.and_comm]

@[simp]
theorem phase_xor (x y z : X) : c.phase (c.xor x y) z = c.phase x z * c.phase y z := by
  rw [phase, phase, phase, ← Finset.prod_mul_distrib, encode_xor]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (show ∀ a b c : Bool, (if ((a ^^ b) && c) then (-1 : ℂ) else 1) =
    (if a && c then -1 else 1) * (if b && c then -1 else 1) from by
    rintro (_|_) (_|_) (_|_) <;> simp) _ _ _

@[simp]
theorem phase_xor' (x y z : X) : c.phase x (c.xor y z) = c.phase x y * c.phase x z := by
  rw [c.phase_comm x (c.xor y z), c.phase_comm x y, c.phase_comm x z, phase_xor]

@[simp]
theorem phase_mul_self (x y : X) : c.phase x y * c.phase x y = 1 := by
  rw [phase, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split <;> simp

theorem phase_sign (x y : X) : c.phase x y = 1 ∨ c.phase x y = -1 :=
  (sq_eq_one_iff).mp <| by rw [pow_two, phase_mul_self]

theorem phase_ne (x y : X) : c.phase x y ≠ 0 := by
  rcases c.phase_sign x y with h|h <;> rw [h] <;> simp

variable [Fintype X]

omit [Fintype X] in
private theorem phase_single (x : X) (i : Fin c.n) :
    c.phase x (c.encode.symm fun j => i == j) =
      if c.encode x i then -1 else 1 := by
  rw [phase, c.encode.apply_symm_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem autocorrelation [DecidableEq X] (x y : X) :
    ∑ z, c.phase x z * c.phase y z = if x = y then (Fintype.card X : ℂ) else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (c.encode.injective.ne h)
    let a := c.encode.symm fun j => i == j
    have ha : c.phase x a * c.phase y a = -1 := by
      rw [phase_single, phase_single]
      revert hi
      cases c.encode x i <;> cases c.encode y i <;> simp
    let f (z : X) := c.phase x z * c.phase y z
    have hh : ∑ z, f z = -∑ z, f z := by
      conv_lhs =>
        rw [← Equiv.sum_comp ((show Function.Involutive (c.xor a) from c.xor_xor a).toPerm) f]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      change f (c.xor a z) = _
      unfold f
      rw [phase_xor', phase_xor', mul_mul_mul_comm, ha, neg_one_mul]
    exact neg_eq_self.mp hh.symm

open Matrix

/-- The normalized Walsh matrix. -/
def walsh : Matrix X X ℂ :=
  Matrix.of fun x y => c.phase x y / Real.sqrt (Fintype.card X)

theorem walsh_apply (x y : X) :
    c.walsh x y = c.phase x y / Real.sqrt (Fintype.card X) := rfl

@[simp]
theorem conjTranspose_walsh : c.walshᴴ = c.walsh := by
  ext x y
  rw [conjTranspose_apply, walsh_apply, walsh_apply, c.phase_comm x]
  rcases c.phase_sign y x with h|h <;> simp [h]

variable [DecidableEq X]

@[simp]
theorem walsh_mul : c.walsh * c.walsh = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [walsh_apply]
  have e : (Real.sqrt (Fintype.card X) : ℂ) * Real.sqrt (Fintype.card X) =
      Fintype.card X := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have : Nonempty X := ⟨x⟩
  simp_rw [div_mul_div_comm, e, show ∀ z, c.phase z y = c.phase y z from fun z => c.phase_comm z y]
  rw [← Finset.sum_div, autocorrelation]
  split <;> simp

open scoped Matrix.Norms.L2Operator

theorem walsh_norm_le : ‖c.walsh‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_walsh, walsh_mul]
  exact Matrix.l2_opNorm_one_le

end Config

variable {ι : Type}

/-- Walsh gate on a register coordinatized by bits. -/
def wing {w : ThermalScale ι} (X : ThermalReg w) (c : ∀ i, Config (X i)) : (GateSystem.Gate X X) :=
  let tight : MatrixIso.Tight w.U w.temp (X:=X.toFrame) (Y:=X.toFrame) (fun i => (c i).walsh) :=
    MatrixIso.Tight.of_norm_le (fun i => (w.temp_pos i).le)
      (.of_forall fun i => (c i).walsh_norm_le)
  ⟨_, _, .tight (fun i => (c i).walsh_mul) (fun i => (c i).walsh_mul) tight tight⟩

section
variable {w : ThermalScale ι} (X : ThermalReg w) (c : ∀ i, Config (X i))

@[simp]
theorem mat_wing (i : ι) : (wing X c).mat i = (c i).walsh := rfl

theorem invG_wing : invG (wing X c) = wing X c := rfl

end

namespace Config

/-- Standard bit string encoding. -/
def bits (n : ℕ) : Config (Fin n → Bool) := ⟨n, .refl _⟩

variable {X Y : Type} (c : Config X) (d : Config Y)

/-- Concatenate bit strings. -/
abbrev prod : Config (X × Y) :=
  ⟨c.n + d.n, (c.encode.prodCongr d.encode).trans (Fin.appendEquiv ..)⟩

theorem encode_prod (p : X × Y) :
    (c.prod d).encode p = Fin.append (c.encode p.1) (d.encode p.2) := rfl

@[simp]
theorem phase_prod (p q : X × Y) :
    (c.prod d).phase p q = c.phase p.1 q.1 * d.phase p.2 q.2 := by
  unfold phase
  change (∏ i, if Fin.append (c.encode p.1) (d.encode p.2) i &&
    Fin.append (c.encode q.1) (d.encode q.2) i then (-1 : ℂ) else 1) = _
  rw [Fin.prod_univ_add]
  simp

variable [Fintype X] [Fintype Y]

open scoped Kronecker in
@[simp]
theorem walsh_prod : (c.prod d).walsh = c.walsh ⊗ₖ d.walsh := by
  ext p q
  rw [Matrix.kroneckerMap_apply, walsh_apply, walsh_apply, walsh_apply, phase_prod,
    Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul, div_mul_div_comm]

theorem walsh_bits (x y : X) :
    (bits c.n).walsh (c.encode x) (c.encode y) = c.walsh x y := by
  rw [walsh_apply, walsh_apply, Fintype.card_congr c.encode]; rfl

theorem card_eq : Fintype.card X = 2 ^ c.n := by
  rw [Fintype.card_congr c.encode]
  simp

theorem nonempty (h : ∃ n : ℕ, Fintype.card X = 2 ^ n) : Nonempty (Config X) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨⟨n, Fintype.equivOfCardEq (by simp [hn])⟩⟩

end Config

end GHZ

theorem Presentation.Reg.Dyadic.nonempty_config {ι : Type} {X : Presentation.Reg ι}
    (h : X.Dyadic) (i : ι) : Nonempty (GHZ.Config (X i)) :=
  GHZ.Config.nonempty (h i)

/-! Another binary-register specification used in the engine. -/

open Circuit Presentation

/-- A template can control a unitary action on a wire. -/
def ThermalSystem.UnitCtrl {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) : Prop :=
  ∀ {X Y : ThermalReg w} (_hX : X.Warm) (_hY : Y.Warm)
    {a b c : ℝ} (_ha : a ≤ b) (_hb : b ≤ c)
    (g : (GateSystem.Gate (GateSystem.pair X Y) (GateSystem.pair X Y))),
    (∀ i, (g.mat i).conjTranspose * g.mat i = 1) →
    (∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) →
    run g ((Wiring.pack (E.ghz X a c) (E.ghz Y b b))) = (Wiring.pack (E.ghz X a c) (E.ghz Y b b))

end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Rates
section

/-!
# Widths and bit rates

Canonical posts indexed by bit sequences, translation between card-based
rates and bit rates, arithmetic, floor construction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Filter Topology

variable {ι : Type}

/-- Bit register of the specified width sequence. -/
abbrev post (w : ThermalScale ι) (n : ι → ℕ) : ThermalReg w :=
  ThermalReg.mkOf w fun i => Fin (n i) → Bool

/-- The tautological config on `post`. -/
abbrev config (w : ThermalScale ι) (n : ι → ℕ) (i : ι) : Config (post w n i) :=
  Config.bits _

/-- Rate cost per bit. -/
def unit (eps : ℝ) := eps ^ 2 * Real.log 2

lemma unit_pos {eps : ℝ} (h : 0 < eps) : 0 < unit eps :=
  mul_pos (pow_pos h _) (Real.log_pos (by norm_num))

/-- Asymptotic width in rate units. -/
def Rate (w : ThermalScale ι) (n : ι → ℕ) (r : ℝ) : Prop :=
  Tendsto (fun i => (n i : ℝ) * unit (w.eps i)) w.U (𝓝 r)

variable {w : ThermalScale ι} {X : ThermalReg w} {n m : ι → ℕ} {r s : ℝ}

theorem rate_iff (c : ∀ i, Config (X i)) :
    Rate w (fun i => (c i).n) r ↔ X.HasRate r := by
  unfold Rate ThermalReg.HasRate
  have h i : ((c i).n : ℝ) * unit (w.eps i) =
      w.eps i ^ 2 * Real.log (X.dim i) := by
    unfold unit Frame.dim
    rw [(c i).card_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_left_comm]
  simp_rw [h]

theorem rate_of_warm (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Rate w (fun i => (c i).n) X.rate :=
  (rate_iff c).mpr hX.hasRate

lemma unit_lim (w : ThermalScale ι) :
    Tendsto (fun i => unit (w.eps i)) w.U (𝓝 0) := by
  simpa [unit] using (w.eps_lim.pow 2).mul_const (Real.log 2)

lemma rate_const (w : ThermalScale ι) (k : ℕ) : Rate w (fun _ => k) 0 := by
  simpa [Rate] using (unit_lim w).const_mul (k : ℝ)

namespace Rate

theorem hasRate (h : Rate w n r) : (post w n).HasRate r :=
  (rate_iff (X := post w n) (config w n)).mp h

theorem warm (h : Rate w n r) : (post w n).Warm :=
  h.hasRate.warm fun i => ⟨n i, (config w n i).card_eq⟩

theorem add (h : Rate w n r) (h' : Rate w m s) :
    Rate w (fun i => n i + m i) (r + s) := by
  simpa only [Rate, Nat.cast_add, add_mul] using Tendsto.add h h'

/-- Positive excess of one width over another. -/
theorem sub (h : Rate w n r) (h' : Rate w m s) :
    Rate w (fun i => n i - m i) (max (r - s) 0) := by
  rw [← sub_self s, max_sub_sub_right]
  refine ((Tendsto.max h h').sub h').congr fun i => ?_
  rw [sub_eq_iff_eq_add, ← add_mul, ← Nat.cast_add, Nat.sub_add_eq_max, Nat.cast_max,
    max_mul_of_nonneg _ _ (unit_pos (w.eps_pos i)).le]

lemma rate_zero_of_bounded (k : ℕ) (hn : ∀ i, n i ≤ k) : Rate w n 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rate_const w k)
    (fun i => mul_nonneg (Nat.cast_nonneg _) (unit_pos (w.eps_pos i)).le)
    (fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (unit_pos (w.eps_pos i)).le)

lemma half (h : Rate w n r) : Rate w (fun i => n i / 2) (r / 2) := by
  have hmod : Rate w (fun i => n i % 2) 0 :=
    rate_zero_of_bounded 2 fun i => (Nat.mod_lt _ (by decide)).le
  rw [← sub_zero r]
  refine ((Tendsto.sub h hmod).div_const _).congr fun i => ?_
  have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (n i) 2)
  push_cast at this
  rw [← sub_mul, ← this, add_sub_cancel_left]
  ring

end Rate

/-- A warm register has the same bit count as two copies of a
warm register together with a rate-zero remainder. -/
lemma halves (hX : X.Warm) (c : ∀ i, Config (X i)) :
    ∃ (Y Z : ThermalReg w) (d : ∀ i, Config (Y i)) (e : ∀ i, Config (Z i)),
      Y.Warm ∧ Z.Warm ∧ Z.rate = 0 ∧ ∀ i, (c i).n = (d i).n + (d i).n + (e i).n := by
  have h := rate_of_warm hX c
  have r : Rate w (fun i => (c i).n % 2) 0 :=
    Rate.rate_zero_of_bounded 2 fun i => (Nat.mod_lt _ (by decide)).le
  refine ⟨_, _, config w _, config w _, h.half.warm, r.warm, r.hasRate.rate, fun i => ?_⟩
  change (c i).n = (c i).n / 2 + (c i).n / 2 + (c i).n % 2
  omega

/-- Bit count corresponding to target rate `r`. -/
def tally (r eps : ℝ) : ℕ := ⌊r * (unit eps)⁻¹⌋₊

/-- The tally hits its target rate. -/
theorem rate_tally (w : ThermalScale ι) {r : ℝ} (hr : 0 ≤ r) :
    Rate w (fun i => tally r (w.eps i)) r := by
  have hu : Tendsto (fun i => (unit (w.eps i))⁻¹) w.U atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨unit_lim w, .of_forall fun i => unit_pos (w.eps_pos i)⟩)
  simpa only [Rate, tally, Function.comp_def, div_inv_eq_mul] using
    (tendsto_nat_floor_mul_div_atTop hr).comp hu

/-- Commonize two width sequences by adding the excess bits on
each side (at every index, not just eventually). -/
lemma common (hX : X.Warm) {Y : ThermalReg w} (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i)) :
    ∃ (E F : ThermalReg w) (e : ∀ i, Config (E i)) (f : ∀ i, Config (F i)),
      E.Warm ∧ F.Warm ∧ E.rate = max (Y.rate - X.rate) 0 ∧
      F.rate = max (X.rate - Y.rate) 0 ∧
      ∀ i, (c i).n + (e i).n = (d i).n + (f i).n := by
  have hc := rate_of_warm hX c
  have hd := rate_of_warm hY d
  exact ⟨_, _, config w _, config w _, (hd.sub hc).warm, (hc.sub hd).warm,
    (hd.sub hc).hasRate.rate, (hc.sub hd).hasRate.rate, fun i => by
      change (c i).n + ((d i).n - (c i).n) = (d i).n + ((c i).n - (d i).n)
      omega⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.BoundedInverse
section

/-!
# One-sided inverses at bounded cost

`BoundedSurj w X Y M r`: between peer registers, M costs at most r and
admits a right inverse also costing at most r. This will ensure
push on lattices sends the origin within r of the origin; in particular
there will be no issue with forming the image on the principal component.

`BoundedInj`: dually, for pull.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- A split surjection of bounded cost both ways. -/
structure BoundedSurj (w : ThermalScale ι) (X Y : Reg ι) (M : Mats Y.toFrame X) (r : ℝ) : Prop where
  peer : ComparableDims w X Y
  fare : Fare w M r
  has_right : ∃ N : Mats X.toFrame Y, (∀ i, M i * N i = 1) ∧ Fare w N r

/-- A split injection of bounded cost both ways. -/
structure BoundedInj (w : ThermalScale ι) (X Y : Reg ι) (M : Mats Y.toFrame X) (r : ℝ) : Prop where
  peer : ComparableDims w X Y
  fare : Fare w M r
  has_left : ∃ N : Mats X.toFrame Y, (∀ i, N i * M i = 1) ∧ Fare w N r

variable {w : ThermalScale ι} {X Y Z T : Reg ι} {M : Mats Y.toFrame X} {r s : ℝ}

lemma BoundedSurj.conjTranspose (h : BoundedSurj w X Y M r) :
    BoundedInj w Y X (fun i => (M i)ᴴ) r := by
  obtain ⟨N,hN,hF⟩ := h.has_right
  exact ⟨h.peer.symm, h.fare.conjTranspose, (fun i => (N i)ᴴ),
    fun i => by rw [← conjTranspose_mul, hN, conjTranspose_one], hF.conjTranspose⟩

lemma BoundedInj.conjTranspose (h : BoundedInj w X Y M r) :
    BoundedSurj w Y X (fun i => (M i)ᴴ) r := by
  obtain ⟨N,hN,hF⟩ := h.has_left
  exact ⟨h.peer.symm, h.fare.conjTranspose, (fun i => (N i)ᴴ),
    fun i => by rw [← conjTranspose_mul, hN, conjTranspose_one], hF.conjTranspose⟩

namespace BoundedSurj

lemma surj (h : BoundedSurj w X Y M r) (i) : Surj (M i) := by
  obtain ⟨N,hN,_⟩ := h.has_right
  exact fun y => ⟨N i *ᵥ y, by rw [mulVec_mulVec, hN, one_mulVec]⟩

lemma mono (h : BoundedSurj w X Y M r) (e : r ≤ s) : BoundedSurj w X Y M s := by
  obtain ⟨N,hN,hF⟩ := h.has_right
  exact ⟨h.peer, h.fare.mono e, N, hN, hF.mono e⟩

lemma one : BoundedSurj w X X (fun _ => 1) 0 :=
  ⟨.refl _, .one, (fun _ => 1), fun _ => Matrix.mul_one _, .one⟩

lemma trans (h : BoundedSurj w X Y M r) {N} (k : BoundedSurj w Y Z N s) :
    BoundedSurj w X Z (fun i => N i * M i) (r+s) := by
  obtain ⟨M',hM,hF⟩ := h.has_right
  obtain ⟨N',hN,hG⟩ := k.has_right
  refine ⟨h.peer.trans k.peer, ?_, (fun i => M' i * N' i), ?_, hF.mul hG⟩
  · rw [add_comm]; exact k.fare.mul h.fare
  · intro i
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M i), hM, Matrix.one_mul, hN]

lemma kron (h : BoundedSurj w X Y M r) {N} (k : BoundedSurj w Z T N s) :
    BoundedSurj w (X.prod Z) (Y.prod T) (fun i => M i ⊗ₖ N i) (r+s) := by
  obtain ⟨M',hM,hF⟩ := h.has_right
  obtain ⟨N',hN,hG⟩ := k.has_right
  refine ⟨h.peer.prod k.peer, h.fare.kron k.fare, (fun i => M' i ⊗ₖ N' i), ?_, hF.kron hG⟩
  intro i
  rw [← mul_kronecker_mul, hM, hN, one_kronecker_one]

lemma blocks (h : BoundedSurj w X Y M r) {N} (k : BoundedSurj w Z T N r) :
    BoundedSurj w (X.sum Z) (Y.sum T) (fun i => fromBlocks (M i) 0 0 (N i)) r := by
  obtain ⟨M',hM,hF⟩ := h.has_right
  obtain ⟨N',hN,hG⟩ := k.has_right
  refine ⟨h.peer.sum k.peer, h.fare.fromBlocks .zero .zero k.fare,
    (fun i => fromBlocks (M' i) 0 0 (N' i)), ?_, hF.fromBlocks .zero .zero hG⟩
  intro i
  simp [fromBlocks_multiply, hM, hN]

lemma orth (p : ComparableDims w X Y) (h : ∀ i, M i * (M i)ᴴ = 1) : BoundedSurj w X Y M 0 := by
  have f : Fare w M 0 := .orth h
  exact ⟨p, f, _, h, f.conjTranspose⟩

end BoundedSurj

namespace BoundedInj

lemma of_conjTranspose (h : BoundedSurj w Y X (fun i => (M i)ᴴ) r) : BoundedInj w X Y M r := by
  simpa using h.conjTranspose

lemma inj (h : BoundedInj w X Y M r) (i) : Inj (M i) := by
  obtain ⟨N,hN,_⟩ := h.has_left
  have : Function.LeftInverse (N i).mulVec (M i).mulVec := fun x => by
    rw [mulVec_mulVec, hN, one_mulVec]
  exact this.injective

lemma mono (h : BoundedInj w X Y M r) (e : r ≤ s) : BoundedInj w X Y M s :=
  of_conjTranspose (h.conjTranspose.mono e)

lemma one : BoundedInj w X X (fun _ => 1) 0 :=
  ⟨.refl _, .one, (fun _ => 1), fun _ => Matrix.mul_one _, .one⟩

lemma trans (h : BoundedInj w X Y M r) {N} (k : BoundedInj w Y Z N s) :
    BoundedInj w X Z (fun i => N i * M i) (r+s) := by
  rw [add_comm]
  apply of_conjTranspose
  simpa using k.conjTranspose.trans h.conjTranspose

lemma kron (h : BoundedInj w X Y M r) {N} (k : BoundedInj w Z T N s) :
    BoundedInj w (X.prod Z) (Y.prod T) (fun i => M i ⊗ₖ N i) (r+s) := by
  apply of_conjTranspose
  simpa only [conjTranspose_kronecker] using h.conjTranspose.kron k.conjTranspose

lemma blocks (h : BoundedInj w X Y M r) {N} (k : BoundedInj w Z T N r) :
    BoundedInj w (X.sum Z) (Y.sum T) (fun i => fromBlocks (M i) 0 0 (N i)) r := by
  apply of_conjTranspose
  simpa [fromBlocks_conjTranspose] using h.conjTranspose.blocks k.conjTranspose

lemma orth (p : ComparableDims w X Y) (h : ∀ i, (M i)ᴴ * M i = 1) : BoundedInj w X Y M 0 :=
  of_conjTranspose (.orth p.symm fun i => by simpa using h i)

end BoundedInj

lemma BoundedSurj.nonneg (h : BoundedSurj w X Y M r) : 0 ≤ r := by
  obtain ⟨N,hN,hF⟩ := h.has_right
  have hr := h.fare.mul hF
  simp only [hN] at hr
  linarith [hr.one_nonneg]

lemma BoundedInj.nonneg (h : BoundedInj w X Y M r) : 0 ≤ r :=
  h.conjTranspose.nonneg

lemma BoundedSurj.kron_one (h : BoundedSurj w X Y M r) (Z : Reg ι) :
    BoundedSurj w (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ 1) r := by
  simpa only [add_zero] using h.kron (.one (X := Z))

lemma BoundedInj.kron_one (h : BoundedInj w X Y M r) (Z : Reg ι) :
    BoundedInj w (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ 1) r := by
  simpa only [add_zero] using h.kron (.one (X := Z))

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations
section

/-!
# Arrows on the cell space

`Sends x y M`: x maps into y by M.
`Pushes x y M`: M surjective, y the image lattice.
`Pulls x y M`: M injective, x the pullback lattice.
Always the same argument order (as `Lat.Arrow`), M is in the direction x to y.
Always include `ComparableDims` (mutual dimension ratio bound).

Import `Basic` for universal properties; further modules for e.g.
existence of pushes for all x if the map satisfies `BoundedSurj`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} [Sound] {W : Env ι} {X Y : ThermalReg W.thermalScale}

structure Sends (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  arrow : (x.val.rescale peer.fits).Arrow y.val M

structure Pushes (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  surj : ∀ i, Surj (M i)
  push : (x.val.rescale peer.fits).push Y.toFrame M surj = y.val

structure Pulls (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  inj : ∀ i, Inj (M i)
  pull : (y.val.rescale peer.back).pull X.toFrame M inj = x.val

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
section

/-!
# Tensor product and gate action on cells

The two operations are

* parallel product via small representative product
* gate action via literal matrix push.

These are characterized by `Cell.pack_val` and `Cell.run_val`.

Implementation detail: `vac` and `basePt` are definitionally `cellO`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Circuit ShiftedLattice

variable {ι : Type} {W : Env ι} {A B : ThermalReg W.thermalScale}

section
variable {w : ThermalScale ι}

lemma MatrixIso.bulk_eq {X Y : ThermalReg w} (g : (GateSystem.Gate X Y)) : X.bulk = Y.bulk := by
  apply Bulk.ext; intro i
  exact congrArg (fun n : ℕ => (n:ℝ)) (g.card_eq i)

lemma MatrixIso.surj {X Y : ThermalReg w} (g : (GateSystem.Gate X Y)) (i) : Surj (g.mat i) :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨g.back i, g.forward i⟩
end

section
variable [Sound]

/-- Floor formula specifying gate action. -/
def MatrixIso.act (g : (GateSystem.Gate A B)) (x : Floor W A) : Floor W B :=
  (x.rescale (Pace.fits_of_eq g.bulk_eq)).push _ g.mat g.surj

structure CellActionLaws (W : Env ι) [Wires (Cell W)] : Prop where
  market : LatticeAction (Cell W)
  vacuum : vac = cellO W unitR
  base_pair (A B : ThermalReg W.thermalScale) : cellO W ((GateSystem.pair A B)) = (Wiring.pack (cellO W A) (cellO W B))
  balanced {A B : ThermalReg W.thermalScale} (g : (GateSystem.Gate A B)) :
    Balanced (cellO W B) (run g (cellO W A))
  span : MatrixIso.SpanLaw (Cell W)
  origin : MatrixIso.OriginLaw (Cell W) (cellO W)
  run_val {A B : ThermalReg W.thermalScale} (g : (GateSystem.Gate A B)) (x : Cell W A) :
    (run g x).val = g.act x.val
  pack_val {A B : ThermalReg W.thermalScale} (x : Cell W A) (y : Cell W B)
    {p : Rep W A.bulk A.toFrame} {q : Rep W B.bulk B.toFrame}
    (hp : p.Small) (hq : q.Small) (ex : x.val = p.lat) (ey : y.val = q.lat) :
    ((Wiring.pack x y)).val = (p.prod q).lat.rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm)
end

/-- Assembly proposition. -/
class HasCellAction : Prop where
  exists_wired {ι : Type} (W : Env ι) [Sound] : ∃ _ : Wires (Cell W), CellActionLaws W

namespace HasCellAction

section
variable {R : Type*} [GateSystem R] {X : R → Type*}

abbrev changeVac (w : Wires X) (e : X unitR) (h : vac = e) : Wires X :=
  { w with
    vac := e
    run_left := by subst e; exact run_left
    run_right := by subst e; exact run_right }

lemma changeVac_eq (w : Wires X) (e) (h) : changeVac w e h = w := by
  subst e; rfl
end

variable (W) [Sound] [HasCellAction]

instance wires : Wires (Cell W) :=
  letI w := (exists_wired W).choose
  changeVac w (cellO W unitR) (exists_wired W).choose_spec.vacuum

lemma wired : CellActionLaws W := by
  rw [wires, changeVac_eq]
  exact (exists_wired W).choose_spec

instance : LatticeAction (Cell W) := (wired W).market
instance : IsometricGates (Cell W) := LatticeAction.rig

instance : Anchor (Cell W) where
  basePt := cellO W
  base_unit := rfl
  base_pair := (wired W).base_pair
  run_balanced := (wired W).balanced

instance : MatrixIso.Gallery (Cell W) where
  span := (wired W).span
  origin := (wired W).origin
end HasCellAction

namespace Cell

variable [Sound] [HasCellAction]

lemma base_eq (A : ThermalReg W.thermalScale) : basePt A = cellO W A := rfl
lemma vac_eq (W : Env ι) : vac = cellO W unitR := rfl

lemma run_val (g : (GateSystem.Gate A B)) (x : Cell W A) :
    (run g x).val = g.act x.val :=
  (HasCellAction.wired W).run_val g x

lemma pack_val (x : Cell W A) (y : Cell W B)
    {p : Rep W A.bulk A.toFrame} {q : Rep W B.bulk B.toFrame}
    (hp : p.Small) (hq : q.Small) (ex : x.val = p.lat) (ey : y.val = q.lat) :
    ((Wiring.pack x y)).val = (p.prod q).lat.rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm) :=
  (HasCellAction.wired W).pack_val x y hp hq ex ey

end Cell
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry
section

/-!
# CAT instances for presentations
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Presentation

variable [Sound] {ι : Type} {W : Env ι}

instance {X : Reg ι} : CAT.Space (Space W X) := ShiftedLattice.isCAT

variable {X : ThermalReg W.thermalScale}

instance : CAT.Space (Cell W X) := ShiftedLattice.isCAT

@[simp]
theorem Cell.point_chord (x y : Cell W X) (t) :
    (CAT.chord x y t).point = CAT.chord x.point y.point t :=
  Cell.isometry_point.map_chord x y t

end Presentation
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.Supports
section

/-!
# Pads

A pad is a holomorphic family, obtained from a fixed cell by holomorphic
output matrices. These will serve as approximate supports of the solution
of a disk problem.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Disk
open Presentation Metric

variable {ι : Type} [Sound]

/-- A family of cells on the closed disk.

The output matrix at each index must be holomorphic through the boundary.
It must also map the fixed source cell onto the output cell, with bounded
fare and bounded-fare right inverse. The latter conditions on the matrix
are cloud conditions, imposed allowing even index-dependent disk arguments.
-/
structure Pad (W : Env ι) (A : ThermalReg W.thermalScale) where
  val : (ι → ℂ) → Cell W A
  src : ThermalReg W.thermalScale
  x : Cell W src
  mat : ∀ i, ℂ → Matrix (A i) (src i) ℂ
  hol : ∀ i j k, AnalyticOnNhd ℂ (fun z => mat i z j k) (closedBall 0 1)
  cost : ℝ
  boundedSurj : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → BoundedSurj W.thermalScale src A (fun i => mat i (z i)) cost
  pushes : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes x (val z) (fun i => mat i (z i))

namespace Pad
variable {W : Env ι} {A : ThermalReg W.thermalScale} (S : Pad W A)

instance : CoeFun (Pad W A) (fun _ => (ι → ℂ) → Cell W A) := ⟨val⟩

theorem diff_entry (i j k) :
    DiffContOnCl ℂ (fun z => S.mat i z j k) (ball 0 1) :=
  (S.hol i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl

theorem peer : ComparableDims W.thermalScale S.src A :=
  (S.pushes 0 (by simp)).peer

theorem surj (i) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Surj (S.mat i z) :=
  (S.pushes (fun _ => z) (fun _ => hz)).surj i

/-- Pull back by a family of disks. -/
def comp (f : ι → ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ i, Set.MapsTo (f i) (closedBall 0 1) (closedBall 0 1)) :
    Pad W A where
  val z := S (fun i => f i (z i))
  src := S.src
  x := S.x
  mat i := S.mat i ∘ f i
  hol i j k := (S.hol i j k).comp (hf i) (hm i)
  cost := S.cost
  boundedSurj _ h := S.boundedSurj _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (h i))))
  pushes _ h := S.pushes _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (h i))))

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end

-- GHZ system
section

/-!
# The GHZ templates interface

Finite-rate templates in the core cells of selected thermal environments.
Temperatures here are in units of `eps`.
`PlaceSystem` is the template theory on the positive half-plane, as used by
the engine and calibration; `Select` the existence claim with local
high-probability tests.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ
open Presentation Circuit ShiftedLattice

variable {ι : Type}

theorem mildPos (W : Env ι) (a : ℝ) :
    W.Mild (fun i => |a * W.eps i| / W.eps i) := by
  simp_rw [abs_mul, abs_of_pos (W.eps_pos _), mul_div_cancel_right₀ _ (W.eps_pos _).ne']
  exact W.mild_const _

/-- XOR shear door. -/
def shear {w : ThermalScale ι} (X : ThermalReg w) (c : ∀ i, Config (X i)) : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X)) :=
  MatrixIso.perm fun i => (c i).shear

open scoped unitInterval

/-- The template system in the cells. -/
structure PlaceSystem (W : Env ι) [Sound] [HasCellAction] where
  ghz (X : ThermalReg W.thermalScale) (b t : ℝ) : Cell W X

  ghz_zero (X) : ghz X 0 0 = cellO W X

  val_wire {X : ThermalReg W.thermalScale} (hX : X.Warm) (a : ℝ) :
    (ghz X a a).val = (Rep.wire W X _ (mildPos W a)).lat

  balanced_ghz (X) (b t : ℝ) : Balanced (cellO W X) (ghz X b t)

  pack_ghz {X Y : ThermalReg W.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    {b t : ℝ} (h : b ≤ t) :
    (Wiring.pack (ghz X b t) (ghz Y b t)) = ghz ((GateSystem.pair X Y)) b t

  dist_ghz_sq {X : ThermalReg W.thermalScale} (hX : X.Warm)
    {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') :
    dist (ghz X b t) (ghz X b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2)

  run_ghz {X Y : ThermalReg W.thermalScale} (e : ∀ i, X i ≃ Y i) (hX : X.Warm)
    {b t : ℝ} (h : b ≤ t) :
    run (MatrixIso.perm e) (ghz X b t) = ghz Y b t

  /-- The longer interval controls a permutation on the shorter. -/
  ghz_ctrl {X Y : ThermalReg W.thermalScale} (e : ∀ i, (X i × Y i) ≃ (X i × Y i))
    (he : ∀ i p, (e i p).1 = p.1)
    (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (MatrixIso.perm e) ((Wiring.pack (ghz X a d) (ghz Y b c))) = (Wiring.pack (ghz X a d) (ghz Y b c))

  /-- A wire allows unitary changes of basis. -/
  ghz_unitary {X : ThermalReg W.thermalScale} (g : (GateSystem.Gate X X))
    (he : ∀ i, (g.mat i).conjTranspose * g.mat i = 1)
    (hX : X.Warm) (b : ℝ) :
    run g (ghz X b b) = ghz X b b

  unit_ctrl {X Y : ThermalReg W.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (g : (GateSystem.Gate (GateSystem.pair X Y) (GateSystem.pair X Y)))
    (hu : ∀ i, (g.mat i).conjTranspose * g.mat i = 1)
    (hz : ∀ i (p q : X i × Y i), p.1 ≠ q.1 → g.mat i p q = 0) :
    run g ((Wiring.pack (ghz X a c) (ghz Y b b))) = (Wiring.pack (ghz X a c) (ghz Y b b))

  call_decay {X : ThermalReg W.thermalScale} (hX : X.Warm)
    {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t')
    {s : ℝ} (hs : 0 ≤ s) :
    call (ghz X b t) (ghz X b' t') s ≤
      let d := dist (ghz X b t) (ghz X b' t')
      2 * d * Real.exp (-s / d)

  shear_chord {X : ThermalReg W.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord ((Wiring.pack (ghz X a a) (ghz X b b)))
      (run (shear X c) ((Wiring.pack (ghz X a a) (ghz X b b)))) p =
    (Wiring.pack (ghz X a (a + p * (b-a))) (run (wing X c) (ghz X (b - p * (b-a)) b)))

  /-- The underlying prices come from samples. -/
  sampled : ∃ v : Tensor.Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
    ∀ i, ∃ sample : Places.Sample v (W.t i), sample.P = W.price i

def Ready (W : Env ι) : Prop :=
  ∀ [Sound] [HasCellAction], Nonempty (PlaceSystem W)

open Tensor Tensor.Flat Places Filter Topology

/-- The prescription of local high-probability tests.
Passing them ensures applicability of templates in the limit. -/
structure Selection (v : Profile) where
  good (t : ℝ) : Set (Sample v t)
  mass {μ : Law} (h : Source v μ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ b : JointMean μ v t, 1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))
  ready {ι : Type} (W : Env ι) (he : W.t = W.eps) (s : ∀ i, Sample v (W.t i))
    (hs : ∀ i, W.price i = (s i).P) (hg : ∀ᶠ i in (W.U : Filter ι), s i ∈ good (W.t i)) :
    Ready W

/-- Selection assertion for GHZ templates. -/
def Select : Prop :=
  ∀ v : Profile, v.Tight → PeriodRelations.Score.Conic v → Nonempty (Selection v)

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellInstances
section

/-!
# Fallback instance match for spaces

Instance search for a register with reducible constructor (e.g. product)
can fail due to reduction of a structure projection pointwise.
Here we explicitly suppress discrimination on such a parameter.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Presentation

open ShiftedLattice

variable {ι : Type} [Sound]

instance (priority := low) originFlex (W : Env ι) (X : Reg ι) :
    IsOrigin (X := no_index (Floor W X)) (origin W X) :=
  inferInstanceAs (IsOrigin (origin W X))

instance (priority := low) spaceFlex (W : Env ι) (X : Reg ι) :
    CAT.Space (Component (X := no_index (Floor W X)) (origin W X)) :=
  inferInstanceAs (CAT.Space (Space W X))

instance (priority := low) completeFlex (W : Env ι) (X : Reg ι) :
    CompleteSpace (Component (X := no_index (Floor W X)) (origin W X)) :=
  inferInstanceAs (CompleteSpace (Space W X))

end Presentation
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Window.Support
section

/-!
# Support principle for disks

Given values x on a *finite* circle grid, uniformly strip-bounded,
make a pad interpolating these data, in an auxiliary tensor register:

* controlled by two nearby values at any boundary point
  (even allowing an ultrafamily z of points tending to it)
* nearly the average volume or better at 0
* nearly the same strip bound throughout

Supports the metric disk theory; cf. MH C.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation ShiftedLattice Circuit Disk Filter
open scoped Topology

class Supports : Prop where
  exists_pad : ∀ {ι : Type} [Sound] [HasCellAction] {W : Env ι}
    {X : ThermalReg W.thermalScale} {a : ℕ}, 0 < a →
    ∀ (x : Fin a → Cell W X) (y : Cell W X) {R : ℝ},
    (∀ b, Strip (x b) y R) →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ (A : ThermalReg W.thermalScale) (S : Pad W ((GateSystem.pair A X))),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        Strip (S z) ((Wiring.pack (cellO W A) y)) (R+ε)) ∧
      (∑ b, vol (x b)) / a - ε ≤ vol (S 0) ∧
      ∀ (z₀ : Circle) (z : ι → Circle), Tendsto z W.U (𝓝 z₀) →
        ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
          S (fun i => z i) ≤ shift ((Wiring.pack (cellO W A) (x b ⊔ x c))) ε

end OAI.NumberTheory.Transcendence.Schanuel.Window

end
end
