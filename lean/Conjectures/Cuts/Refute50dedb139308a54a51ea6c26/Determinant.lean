import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.Interpolation

section
open Finset Matrix
namespace OeisA113258.Direct
open LaurentTwoLog
/- The small rectangle uses only powers of two. The large rectangle has
distinct linear arguments because its second side is at most p. -/
private theorem DirectRank_distinct_arguments {J S p H : ℕ} (hp : 0<p) (hcop : p.Coprime H)
    (hs : S ≤ p) : Function.Injective (fun z : Fin J × Fin S =>
        z.1.val*p+z.2.val*H) := by
  intro z w hw
  have hh : z.2.val*H ≡ w.2.val*H [MOD p] := by
    have he := congrArg (· % p) hw
    simpa [Nat.add_mod, Nat.ModEq] using he
  have hy := (Nat.ModEq.cancel_right_of_coprime hcop hh).eq_of_lt_of_lt
    (z.2.isLt.trans_le hs) (w.2.isLt.trans_le hs)
  have hx : z.1.val = w.1.val := by
    have he : z.1.val*p = w.1.val*p := Nat.add_right_cancel (m := w.2.val*H) (by simpa only [hy] using hw)
    exact Nat.eq_of_mul_eq_mul_right hp he
  exact Prod.ext (Fin.ext hx) (Fin.ext hy)

theorem direct_minor {J L H p b : ℕ} (hJ : 0<J) (hL : 0<L) (hp : 0<p)
    (hb : b ≠ 0) (hcop : p.Coprime H) (hs : 2*L ≤ p) :
    ∃ col : (Fin (2*J) × Fin L) ↪ (Fin (L+J-1) × Fin (2*L)),
      integerMinor 2 b H p
        (fun i : Fin (2*J) × Fin L => i.2.val) (fun i => i.1.val)
        (fun i => (col i).1.val) (fun i => (col i).2.val) ≠ 0 := by
  classical
  have hfir : Function.Injective (fun z : Fin L × Fin 1 =>
      2^z.1.val*b^z.2.val) := by
    intro z w he
    have hz := z.2.isLt
    have hw := w.2.isLt
    have he' : (2:ℕ)^z.1.val = 2^w.1.val := by
      simpa [show z.2.val=0 by omega, show w.2.val=0 by omega] using he
    exact Prod.ext (Fin.ext (Nat.pow_right_injective (by decide : 1<2) he')) (Subsingleton.elim _ _)
  have hc1 : L ≤ (univ.image fun z : Fin L × Fin 1 => 2^z.1.val*b^z.2.val).card := by
    rw [card_image_of_injective _ hfir]; simp
  have hc2 : L*(2*J-1) < (univ.image fun z : Fin J × Fin (2*L) => z.1.val*p+z.2.val*H).card := by
    rw [card_image_of_injective _ (DirectRank_distinct_arguments hp hcop hs)]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    have e : (2*J-1)+1=2*J := by omega
    nlinarith [congrArg (L*·) e]
  have h := integer_interpolation_minor 2 b H p (2*J) L L J 1 (2*L) (by decide) hb hc1 hc2
  rw [show 1+2*L-1 = 2*L by omega] at h
  obtain ⟨f,hn⟩ := h
  let e := Equiv.prodComm (Fin (2*J)) (Fin L)
  refine ⟨e.toEmbedding.trans f,?_⟩
  have hd := Matrix.det_submatrix_equiv_self e (Matrix.of fun (i j : Fin L × Fin (2*J)) =>
      ((((f j).1.val*p+(f j).2.val*H).choose i.2.val : ℕ) : ℤ) *
      ((2:ℤ)^(i.1.val*(f j).1.val)*(b:ℤ)^(i.1.val*(f j).2.val)))
  exact fun hz => hn (hd.symm.trans hz)

end OeisA113258.Direct
end

section
/- # The two-sided grid exponent bound for Laurent's analytic Lemma 4 -/
open Finset
namespace LaurentTwoLog

/- Laurent's `G₁` for the first coordinate of an `R × S` grid. -/
noncomputable def gridCorrection (L R S N : ℕ) : ℝ :=
  (L:ℝ)*R*N/8-(L:ℝ)*(N:ℝ)^2/(24*S)

private theorem LaurentGridGrowth_reflected_val {L : ℕ} (v : Fin L) :
    (v.rev.val:ℝ) = (L:ℝ)-1-v.val := by
  rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt v.isLt)]
  push_cast
  ring

/- Reflection in the row levels supplies the opposite direction of the
centered exponent estimate with precisely the same grid correction. -/
theorem abs_grid_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L R S : ℕ} (row : ι ≃ Fin L × Fin K) (r : ι → ℕ)
    (hK : 0 < K) (hS : 0 < S) (hr : ∀ i, r i < R)
    (hcol : ∀ j, (univ.filter fun i => r i=j).card ≤ S) :
    |∑ i, (((row i).1.val:ℝ)-((L:ℝ)-1)/2)*(r i:ℝ)| ≤
       gridCorrection L R S (Fintype.card ι) := by
  let flip := row.trans ((Fin.revPerm : Equiv.Perm (Fin L)).prodCongr (Equiv.refl (Fin K)))
  have hc : Fintype.card ι = K*L := by simpa [Nat.mul_comm] using Fintype.card_congr row
  have low (p : ι ≃ Fin L × Fin K) := centered_exponent (fun i => (p i).1.val) r
      K L R S hc hK hS (fun i => (p i).1.isLt) hr (grid_fiber p p.injective) hcol
  have h₁ := low row
  have h₂ := low flip
  have hh (i : ι) : ((flip i).1.val:ℝ) = (L:ℝ)-1-(row i).1.val := LaurentGridGrowth_reflected_val (row i).1
  simp_rw [hh,sub_mul] at h₂
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h₂
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum,abs_le]
  dsimp [gridCorrection]
  constructor <;> linarith

theorem centered_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : ℕ} (row : ι ≃ Fin L × Fin K) :
    (∑ i, (((row i).1.val:ℝ)-((L:ℝ)-1)/2)) = 0 := by
  let flip := row.trans ((Fin.revPerm : Equiv.Perm (Fin L)).prodCongr (Equiv.refl (Fin K)))
  let f (j : Fin L × Fin K) := (j.1.val:ℝ)-((L:ℝ)-1)/2
  have h : (∑ i, f (flip i)) = ∑ i, f (row i) := (Equiv.sum_comp flip f).trans
    (Equiv.sum_comp row f).symm
  have hh (i : ι) : f (flip i) = -f (row i) := by
    change (((row i).1.rev.val:ℝ)-((L:ℝ)-1)/2) = -(((row i).1.val:ℝ)-((L:ℝ)-1)/2)
    rw [LaurentGridGrowth_reflected_val]
    ring
  simp_rw [hh] at h
  rw [sum_neg_distrib] at h
  change (∑ i, f (row i)) = 0
  linarith

/- The real phase in the exponential factors of Laurent (2008), p.333, after
centering at any `η`. The bound is valid for any injection of chosen columns,
so it applies after every permutation in the determinant expansion. -/
theorem abs_phase_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L R S : ℕ} (row : ι ≃ Fin L × Fin K) (col : ι ↪ Fin R × Fin S)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S) (β η : ℝ) (hβ : 0 ≤ β) :
    |∑ i, (((row i).1.val:ℝ)-((L:ℝ)-1)/2)*
        ((col i).1.val+β*(col i).2.val-η)| ≤
         gridCorrection L R S (Fintype.card ι)+β*gridCorrection L S R (Fintype.card ι) := by
  let w (i : ι) := ((row i).1.val:ℝ)-((L:ℝ)-1)/2
  let r (i : ι) : ℝ := (col i).1.val
  let s (i : ι) : ℝ := (col i).2.val
  have h₁ := abs_grid_exponent row (fun i => (col i).1.val) hK hS
    (fun i => (col i).1.isLt) (grid_fiber col col.injective)
  have h₂ := abs_grid_exponent row (fun i => (col i).2.val) hK hR
    (fun i => (col i).2.isLt) (grid_fiber (fun i => (col i).swap) (Prod.swap_injective.comp col.injective))
  have hz : ∑ i, w i = 0 := centered_sum_zero row
  change |∑ i, w i*(r i+β*s i-η)| ≤ _
  have h (i : ι) : w i*(r i+β*s i-η) = w i*r i + β*(w i*s i) - w i*η := by ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hz,zero_mul,sub_zero]
  exact (abs_add_le _ _).trans (add_le_add h₁ (by rw [abs_mul,abs_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left h₂ hβ))

end LaurentTwoLog
end

section
/-
# Divisibility of a finite Taylor interpolation determinant

For every truncation of the Taylor series in Laurent's proof of Lemma 4,
the full determinant is divisible by the power predicted by the sizes of the
exponent classes. This result works over arbitrary commutative coefficient rings.
-/

namespace LaurentTwoLog

/- Specializing `x` to the indeterminate proves the order of vanishing bound
for a determinant whose entries have been Taylor-expanded to any fixed degree. -/
theorem pow_dvd_truncated_det {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] (D : ℕ) (x : R)
    (label : ι → κ) (coef : ι → Fin D → R) (row : κ → ℕ → ι → R) :
    x ^ (∑ k, ((Finset.univ.filter fun i => label i = k).card.choose 2)) ∣
      (Matrix.of (fun i j => ∑ h : Fin D, x^h.val * (coef i h * row (label i) h.val j))).det := by
  classical
  let T := ∑ k, ((Finset.univ.filter fun i => label i = k).card.choose 2)
  let g (i : ι) (h : Fin D) (j : ι) := x^h.val * (coef i h * row (label i) h.val j)
  let A := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
  have hexpand : (Matrix.of (fun i j => ∑ h : Fin D, g i h j)).det =
      ∑ d : ι → Fin D, (Matrix.of fun i j => g i (d i) j).det := by
    convert A.map_sum g using 1
    change (Matrix.of (fun i j => ∑ h, g i h j)).det =
      (Matrix.of (fun i => ∑ h, g i h)).det
    congr 1
    ext i j
    simp
    rfl
  change x^T ∣ (Matrix.of (fun i j => ∑ h : Fin D, g i h j)).det
  rw [hexpand]
  apply Finset.dvd_sum
  intro d _
  let M := Matrix.of (fun i j => coef i (d i) * row (label i) (d i).val j)
  change x^T ∣ (Matrix.of (fun i j => x^(d i).val * M i j)).det
  rw [Matrix.det_mul_column]
  by_cases hM : M.det = 0
  · simp [hM]
  have hT := taylor_degree_of_det_ne_zero label (fun i => (d i).val) (fun i => coef i (d i)) row hM
  rw [Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_left (pow_dvd_pow x hT) M.det

end LaurentTwoLog
end

section
/-
# Order of vanishing for Laurent's interpolation determinant

For the coefficient shape used in the proof of Lemma 4 of Laurent (2008), the
determinant of the formal Taylor expansions vanishes to order at least the sum
of the binomial occupancy numbers. Individual power series may be infinite.
-/

open scoped PowerSeries

namespace LaurentTwoLog

theorem dvd_det_of_entry_congr {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {d : R} {A B : Matrix ι ι R}
    (h : ∀ i j, d ∣ A i j - B i j) (hb : d ∣ B.det) : d ∣ A.det := by
  let f : R →+* R ⧸ Ideal.span ({d} : Set R) := Ideal.Quotient.mk _
  have hab : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    change f (A i j) = f (B i j)
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (h i j)
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change f A.det = 0
  rw [f.map_det, hab, ← f.map_det]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hb

/- Every formal interpolation determinant with Laurent's grouped row
coefficients vanishes through Taylor degree `∑ choose 2 - 1`. -/
end LaurentTwoLog
end

section
/- # Taylor divisibility and the Schwarz bound for entire interpolation determinants

For the coefficient determinant in Laurent's 2008 Lemma 4, we work in the
ring of entire functions. Repeated divided differences give a finite Taylor
expansion with an entire remainder. This gives a global analytic factor,
to which the maximum modulus principle applies directly.
-/

open Finset Metric Set
open scoped Topology
namespace LaurentTwoLog

noncomputable section

/- The ring of entire complex functions. -/
def entireRing : Subring (ℂ → ℂ) :=
  { carrier := {f | Differentiable ℂ f}
    zero_mem' := differentiable_const _
    one_mem' := differentiable_const _, add_mem' := fun hf hg => hf.add hg
    mul_mem' := fun hf hg => hf.mul hg
    neg_mem' := fun hf => hf.neg }

abbrev Entire := ↥entireRing

namespace Entire

def C (a : ℂ) : Entire := ⟨fun _ => a, differentiable_const _⟩
def X : Entire := ⟨id, differentiable_id⟩
def E (z : ℂ) : Entire →+* ℂ where
  toFun f := f.val z
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem E_C (z a : ℂ) : E z (C a) = a := rfl
@[simp] theorem E_X (z : ℂ) : E z X = z := rfl

def dilate (f : Entire) (c : ℂ) : Entire :=
  ⟨fun z => f.val (z*c), (f.property : Differentiable ℂ _).comp
    (differentiable_id.mul_const c)⟩

@[simp] theorem E_dilate (z c : ℂ) (f : Entire) : E z (dilate f c) = E (z*c) f := rfl

def next (f : Entire) : Entire :=
  ⟨dslope f.val 0, differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (s := univ) (c := 0) Filter.univ_mem).mpr (f.property : Differentiable ℂ _).differentiableOn)⟩

theorem split (f : Entire) (z : ℂ) : E z f = E 0 f + z*E z (next f) := by
  have h := sub_smul_dslope f.val 0 z
  simp only [sub_zero,smul_eq_mul] at h
  change f.val z = f.val 0 + z * dslope f.val 0 z
  linear_combination -h

def tail (f : Entire) : ℕ → Entire
  | 0 => f
  | n+1 => next (tail f n)

theorem expand (f : Entire) (z : ℂ) (n : ℕ) :
    E z f = (∑ t ∈ range n, z^t*E 0 (tail f t)) + z^n*E z (tail f n) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [sum_range_succ, ih, split (tail f n) z]
    simp only [tail, pow_succ]
    ring

/- Sharp Schwarz estimate at 1 for an entire function divisible by (X^t).
Here it follows by maximum modulus applied to the entire quotient. -/
theorem bound_one_of_dvd {f : Entire} {ρ B : ℝ} (t : ℕ) (hρ : 1 < ρ)
    (hd : X^t ∣ f) (hB : ∀ z : ℂ, ‖z‖ = ρ → ‖E z f‖ ≤ B) :
    ‖E 1 f‖ ≤ B/ρ^t := by
  obtain ⟨g,hg⟩ := hd
  have he (z : ℂ) : E z f = z^t * E z g := by simp [hg]
  rw [he]
  simp only [one_pow,one_mul]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 ρ) isBounded_ball
    (g.property : Differentiable ℂ _).diffContOnCl
  · intro z hz
    have hs := frontier_ball_subset_sphere hz
    rw [mem_sphere_iff_norm, sub_zero] at hs
    have hu := hB z hs
    rw [he,norm_mul,norm_pow,hs,mul_comm] at hu
    exact (le_div_iff₀ (pow_pos (lt_trans zero_lt_one hρ) t)).mpr hu
  · apply subset_closure
    simpa [mem_ball_iff_norm] using hρ

end Entire

/- `A(z)` is the determinant appearing in Laurent Lemma 4, with arbitrary
entire row functions and arbitrary scalar, column and grouped row factors. -/
theorem entire_interpolation_dvd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι → Entire) (z scale : ι → ℂ)
    (label : ι → κ) (w : κ → ι → ℂ) :
    Entire.X ^ (∑ k, ((univ.filter fun i => label i=k).card.choose 2)) ∣
      (Matrix.of fun i j => Entire.C (scale i * w (label i) j) *
        Entire.dilate (f i) (z j)).det := by
  classical
  let T := ∑ k, ((univ.filter fun i => label i=k).card.choose 2)
  let c (i : ι) (h : Fin T) := Entire.C (scale i * Entire.E 0 (Entire.tail (f i) h.val))
  let v (k : κ) (h : ℕ) (j : ι) := Entire.C (w k j * (z j)^h)
  let B : Matrix ι ι Entire := Matrix.of fun i j => ∑ h : Fin T, Entire.X^h.val * (c i h * v (label i) h.val j)
  have hb : Entire.X^T ∣ B.det := pow_dvd_truncated_det T Entire.X label c v
  apply dvd_det_of_entry_congr (B := B) _ hb
  intro i j
  refine ⟨Entire.C (scale i * w (label i) j * (z j)^T) * Entire.dilate (Entire.tail (f i) T) (z j), ?_⟩
  apply Subtype.ext
  funext x
  change Entire.E x (_ - B i j) = Entire.E x (Entire.X^T * _)
  simp only [B,c,v,Matrix.of_apply,map_sub,map_mul,map_sum,map_pow,Entire.E_X,
    Entire.E_C,Entire.E_dilate]
  rw [Entire.expand (f i) (x*z j) T]
  have eq : (∑ h : Fin T, x^h.val * ((scale i * Entire.E 0 (Entire.tail (f i) h.val)) *
      (w (label i) j * z j ^ h.val))) = scale i * w (label i) j *
      ∑ t ∈ range T, (x*z j)^t*Entire.E 0 (Entire.tail (f i) t) := by
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro h _
    rw [mul_pow]
    ring
  rw [eq,mul_pow]
  ring

/- Schwarz's factor (ρ^{-T}) for the actual analytic interpolation determinant. -/
theorem entire_interpolation_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι → Entire) (z scale : ι → ℂ)
    (label : ι → κ) (w : κ → ι → ℂ) {ρ B : ℝ} (hρ : 1 < ρ)
    (hB : ∀ x : ℂ, ‖x‖ = ρ → ‖(Matrix.of fun i j =>
      scale i * w (label i) j * Entire.E (x*z j) (f i)).det‖ ≤ B) :
    ‖(Matrix.of fun i j => scale i * w (label i) j * Entire.E (z j) (f i)).det‖ ≤
      B/ρ^(∑ k, ((univ.filter fun i => label i=k).card.choose 2)) := by
  let A := Matrix.of fun i j => Entire.C (scale i * w (label i) j) * Entire.dilate (f i) (z j)
  have he (x : ℂ) : Entire.E x A.det = (Matrix.of fun i j =>
      scale i * w (label i) j * Entire.E (x*z j) (f i)).det := by
    rw [(Entire.E x).map_det]
    congr 1
  have hh := Entire.bound_one_of_dvd _ hρ (entire_interpolation_dvd f z scale label w)
    (fun x hx => (congrArg norm (he x)).trans_le (hB x hx))
  change ‖Entire.E 1 A.det‖ ≤ _ at hh
  simpa only [he, one_mul] using hh

end
end LaurentTwoLog
end

section
/- # Boundary estimate for the determinant in Laurent's analytic Lemma 4 -/

open Finset
namespace LaurentTwoLog

theorem norm_det_le_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (A : ℝ)
    (h : ∀ π : Equiv.Perm ι, (∏ i, ‖M (π i) i‖) ≤ A) :
    ‖M.det‖ ≤ ((Fintype.card ι).factorial:ℝ)*A := by
  classical
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _π : Equiv.Perm ι, A := by
      apply sum_le_sum
      intro π _
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e|e <;> simpa [e,norm_prod] using h π
    _ = _ := by simp [Fintype.card_perm]

end LaurentTwoLog
end

section
/-
# Laurent's interpolation determinant occupancy bound

This is Lemma 3 of Michel Laurent, *Linear forms in two logarithms and
interpolation determinants II*, Acta Arithmetica 133 (2008), 330–331.
The zero-based index `i` here is the paper's `k-1`. Completing squares in
the first two coordinates avoids using the existence of a constrained minimizer.
-/

namespace LaurentTwoLog

/- With the tail mass (z), the first two coordinates control the entire bound. -/
private theorem LaurentOccupancy_first_two (μ N x y z : ℝ) (hμ : 1/3 ≤ μ) (hN : 0 ≤ N)
    (hz : 0 ≤ z) (hmass : N = x+y+z) :
    ((1+2*μ-μ^2)/2)*N^2 ≤ x^2 + y^2 + 2*μ*N*(y+2*z) := by
  have hcoef : 0 ≤ 3*μ-1 := by linarith
  have hrest := mul_nonneg (mul_nonneg hcoef hN) hz
  have hx := sq_nonneg (x - N*(1+μ)/2)
  have hy := sq_nonneg (y - N*(1-μ)/2)
  rw [hmass] at *
  nlinarith only [hx,hy,hrest]

/- A real-valued form that also permits zero occupancies. -/
theorem occupancy_squares (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : ℝ) (hμ : 1/3 ≤ μ) (_hμ' : μ ≤ 1) :
    ((1 + 2*μ - μ^2)/2)*(∑ i, a i)^2 ≤
      (∑ i, (a i)^2) + 2*μ*(∑ i, a i)* ∑ i, (i.val:ℝ)*a i := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp
      nlinarith only [sq_nonneg ((1-μ)*a 0)]
    | succ n =>
      let x := a 0
      let y := a (Fin.succ 0)
      let t := fun (j : Fin n) => a j.succ.succ
      let z := ∑ j, t j
      let N := ∑ j, a j
      have hz : 0 ≤ z := Finset.sum_nonneg (fun j _ => ha j.succ.succ)
      have hn : 0 ≤ N := Finset.sum_nonneg (fun j _ => ha j)
      have hmass : N = x+y+z := by
        dsimp [N,x,y,z,t]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => a j.succ)]
        simp [Fin.succ_zero_eq_one, add_assoc]
      have hsquare : x^2 + y^2 ≤ ∑ j, (a j)^2 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => (a j.succ)^2)]
        dsimp [x,y]
        have ht : 0 ≤ ∑ j : Fin n, (a j.succ.succ)^2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        linarith
      have htail : 2*z ≤ ∑ j : Fin n, ((j.succ.succ.val:ℕ):ℝ) * t j := by
        dsimp [z]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (ha j.succ.succ)
        exact_mod_cast (show 2 ≤ j.val+1+1 by omega)
      have hweight : y + 2*z ≤ ∑ j, (j.val:ℝ)*a j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => (j.succ.val:ℝ)*a j.succ)]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ,
          Nat.cast_add, Nat.cast_one, one_mul] at *
        exact add_le_add (le_refl _) htail
      have hfactor : 0 ≤ 2*μ*N := by
        have : 0 ≤ μ := by linarith
        positivity
      exact (LaurentOccupancy_first_two μ N x y z hμ hn hz hmass).trans
        (add_le_add hsquare (mul_le_mul_of_nonneg_left hweight hfactor))

/- Laurent's Lemma 3, including its exact coefficient σ and the binomial terms. -/
theorem occupancy (m : ℕ) (ν : Fin m → ℕ) (μ : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) :
    let N : ℝ := ∑ i, (ν i : ℝ)
    (((1 + 2*μ - μ^2)/2)*N^2 - N)/2 ≤
      (∑ i, ((ν i).choose 2 : ℝ)) + μ*N*∑ i, (i.val:ℝ)*(ν i : ℝ) := by
  dsimp only
  have h := occupancy_squares m (fun i => (ν i : ℝ)) (fun i => Nat.cast_nonneg _)
    μ hμ hμ'
  have hchoose : 2*(∑ i, ((ν i).choose 2 : ℝ)) =
      ∑ i, (ν i : ℝ)^2 - ∑ i, (ν i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_choose_two]
    ring
  linarith

end LaurentTwoLog
end

section
/- # A direct summation of Laurent's analytic determinant terms

Taking one occupancy class for every Taylor degree, including empty classes,
allows the entire gain to be taken before summing reciprocal factorials.
-/

open Finset
namespace LaurentTwoLog

noncomputable def gainExponent (N : ℕ) (μ : ℝ) : ℝ :=
  (((1+2*μ-μ^2)/2)*(N:ℝ)^2-N)/2

def collisions {ι : Type*} [Fintype ι] (D : ℕ) (d : ι → Fin D) : ℕ :=
  ∑ j, ((univ.filter fun i => d i=j).card.choose 2)

/- Empty degree classes may be left in the table, giving an exact raw-degree
bound for every rectangular truncation of the multivariate Taylor expansion. -/
theorem raw_degree_gain {ι : Type*} [Fintype ι] (D : ℕ) (d : ι → Fin D)
    (μ : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) :
    gainExponent (Fintype.card ι) μ ≤ (collisions D d:ℝ)+
      μ*(Fintype.card ι)*(∑ i, ((d i).val:ℝ)) := by
  classical
  let ν (j : Fin D) := (univ.filter fun i => d i=j).card
  have hN : ∑ j, (ν j:ℝ) = (Fintype.card ι:ℝ) := by
    dsimp [ν]
    exact_mod_cast (card_eq_sum_card_fiberwise (s := (univ : Finset ι)) (t := univ)
      (f := d) (fun _ _ => mem_univ _)).symm.trans (card_univ)
  have hW : ∑ j, (j.val:ℝ)*(ν j:ℝ) = ∑ i, ((d i).val:ℝ) := by
    rw [← sum_fiberwise univ d (fun i => ((d i).val:ℝ))]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _i ∈ univ.filter (fun i => d i=j), (j.val:ℝ) := by simp [ν,mul_comm]
      _ = _ := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  have h := occupancy D ν μ hμ hμ'
  dsimp only at h
  rw [hN,hW] at h
  simpa [gainExponent,collisions,ν] using h

theorem raw_term_gain {ι : Type*} [Fintype ι] (D : ℕ) (d : ι → Fin D)
    (μ ρ a : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) (hρ : 1 < ρ) (ha : 0 ≤ a)
    (hsmall : a ≤ ρ^(-μ*(Fintype.card ι))) :
    a^(∑ i, (d i).val)/ρ^(collisions D d) ≤ ρ^(-gainExponent (Fintype.card ι) μ) := by
  have hp : 0 < ρ := lt_trans zero_lt_one hρ
  have h := raw_degree_gain D d μ hμ hμ'
  calc
    _ ≤ (ρ^(-μ*(Fintype.card ι)))^(∑ i, (d i).val)/ρ^(collisions D d) := by gcongr
    _ = ρ^((-μ*(Fintype.card ι))*((∑ i, (d i).val:ℕ):ℝ)-(collisions D d:ℝ)) := by
      rw [Real.rpow_sub hp,Real.rpow_mul_natCast hp.le (-μ*(Fintype.card ι)) _,Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hρ.le
      push_cast
      linarith

theorem factorial_weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ) :
    (∑ d : ι → Fin D, ∏ i, ((d i).val.factorial:ℝ)⁻¹) ≤
      (Real.exp 1)^(Fintype.card ι) := by
  classical
  rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin D) => (j.val.factorial:ℝ)⁻¹), prod_const,card_univ]
  have hle := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) D
  apply pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
  rw [Fin.sum_univ_eq_sum_range (fun j => (j.factorial:ℝ)⁻¹)]
  simpa only [one_pow,one_div] using hle

/- Uniform truncation estimate, with the cost `e^N` from the sum of
reciprocal factorials. The term bound is exactly the output of the analytic
interpolation determinant estimate before summing the outer Taylor indices. -/
theorem sum_row_terms_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ)
    (μ ρ a Ω : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) (hρ : 1 < ρ) (ha : 0 ≤ a)
    (hΩ : 0 ≤ Ω) (hs : a ≤ ρ^(-μ*(Fintype.card ι))) (term : (ι → Fin D) → ℂ)
    (ht : ∀ d, ‖term d‖ ≤ Ω*(a^(∑ i,(d i).val)/ρ^(collisions D d))*
      (∏ i, ((d i).val.factorial:ℝ)⁻¹)) :
    ‖∑ d, term d‖ ≤ Ω*ρ^(-gainExponent (Fintype.card ι) μ)*(Real.exp 1)^(Fintype.card ι) := by
  classical
  calc
    _ ≤ ∑ d, ‖term d‖ := norm_sum_le _ _
    _ ≤ ∑ d : ι → Fin D, Ω*ρ^(-gainExponent (Fintype.card ι) μ)*
          (∏ i, ((d i).val.factorial:ℝ)⁻¹) := by
      apply sum_le_sum
      intro d _
      exact (ht d).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (raw_term_gain D d μ ρ a hμ hμ' hρ ha hs) hΩ)
        (prod_nonneg (fun _ _ => by positivity)))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left (factorial_weight_sum D)
      exact mul_nonneg hΩ (Real.rpow_nonneg (by linarith) _)

end LaurentTwoLog
end

section
/- # A uniform analytic upper bound for the two-variable interpolation determinant

This is the analytic mechanism of Laurent (2008), pp.332–335. The phase
and polynomial growth of the chosen entire row functions are summarized
by their product bound on the boundary circle. The second-variable
exponentials are expanded diagonally through finite rectangular truncations,
so no rearrangement of an infinite multivariate series is necessary.
-/

open Finset Filter
open scoped Topology
namespace LaurentTwoLog

private theorem LaurentAnalyticUpper_det_sum_rows {ι τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [CommRing R] (g : ι → τ → ι → R) :
    (Matrix.of (fun i j => ∑ h, g i h j)).det =
      ∑ d : ι → τ, (Matrix.of fun i j => g i (d i) j).det := by
  classical
  let A := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
  convert A.map_sum g using 1
  · change (Matrix.of (fun i j => ∑ h, g i h j)).det = (Matrix.of (fun i => ∑ h, g i h)).det
    congr 1
    ext i j
    simp
  · rfl

/- The uniform product bound for the unperturbed row functions controls the
full exponential determinant with the exact `ρ^{-gainExponent N μ}` saving. -/
theorem analytic_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Entire) (z b w : ι → ℂ) (ρ a H μ : ℝ)
    (hρ : 1 < ρ) (ha : 0 ≤ a) (hH : 0 ≤ H) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1)
    (hsmall : a ≤ ρ^(-μ*(Fintype.card ι)))
    (hbw : ∀ i j, ‖b i * w j‖ ≤ a)
    (hbase : ∀ x : ℂ, ‖x‖ = ρ → ∀ π : Equiv.Perm ι,
      (∏ i, ‖Entire.E (x*z i) (f (π i))‖) ≤ H) :
    ‖(Matrix.of fun i j => Complex.exp (b i*w j)*Entire.E (z j) (f i)).det‖ ≤
      ((Fintype.card ι).factorial:ℝ)*H*ρ^(-gainExponent (Fintype.card ι) μ)*
        (Real.exp 1)^(Fintype.card ι) := by
  classical
  let g (i : ι) (h : ℕ) (j : ι) := (b i*w j)^h/(h.factorial:ℂ)*Entire.E (z j) (f i)
  let M (D : ℕ) : Matrix ι ι ℂ := Matrix.of fun i j => ∑ h : Fin D, g i h.val j
  have finite_bound (D : ℕ) : ‖(M D).det‖ ≤
      ((Fintype.card ι).factorial:ℝ)*H*ρ^(-gainExponent (Fintype.card ι) μ)*
        (Real.exp 1)^(Fintype.card ι) := by
    change ‖(Matrix.of fun i j => ∑ h : Fin D, g i h.val j).det‖ ≤ _
    rw [LaurentAnalyticUpper_det_sum_rows (fun i (h : Fin D) j => g i h.val j)]
    apply sum_row_terms_bound D μ ρ a (((Fintype.card ι).factorial:ℝ)*H) hμ hμ' hρ ha
      (mul_nonneg (Nat.cast_nonneg _) hH) hsmall
    intro d
    let C (i : ι) := (b i)^(d i).val/((d i).val.factorial:ℂ)
    let W (h : Fin D) (j : ι) := (w j)^h.val
    let fac : ℝ := ∏ i, ((d i).val.factorial:ℝ)⁻¹
    let P := a^(∑ i,(d i).val)*fac
    have hprod (π : Equiv.Perm ι) :
        (∏ i, ‖C (π i)*W (d (π i)) i‖) ≤ P := by
      dsimp only [P,fac]
      conv_rhs => rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← Equiv.prod_comp π]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simp only [C,W,norm_mul,norm_pow,div_eq_mul_inv,norm_inv,Complex.norm_natCast]
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hbw (π i) i) (d (π i)).val
      rw [norm_mul,mul_pow] at hh
      calc
        _ = (‖b (π i)‖ ^ (d (π i)).val * ‖w i‖ ^ (d (π i)).val) * ((d (π i)).val.factorial:ℝ)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
    have hB (x : ℂ) (hx : ‖x‖ = ρ) :
      ‖(Matrix.of fun i j => C i*W (d i) j*Entire.E (x*z j) (f i)).det‖ ≤
        ((Fintype.card ι).factorial:ℝ)*(P*H) := by
      apply norm_det_le_factorial
      intro π
      simp only [Matrix.of_apply,norm_mul,prod_mul_distrib]
      have hleft : (∏ i, ‖C (π i)‖) * (∏ i, ‖W (d (π i)) i‖) ≤ P := by
        simpa only [norm_mul,prod_mul_distrib] using hprod π
      exact mul_le_mul hleft (hbase x hx π) (prod_nonneg (fun _ _ => norm_nonneg _))
        ((prod_nonneg (fun _ _ => norm_nonneg _)).trans (hprod π))
    have hbound := entire_interpolation_bound f z C d W hρ hB
    have hmatrix : (Matrix.of fun i j => g i (d i).val j) =
        (Matrix.of fun i j => C i*W (d i) j*Entire.E (z j) (f i)) := by
      ext i j
      simp only [Matrix.of_apply,g,C,W,mul_pow]
      ring
    rw [hmatrix]
    convert hbound using 1
    dsimp [P,fac,collisions]
    ring
  let A := Matrix.of fun i j => Complex.exp (b i*w j)*Entire.E (z j) (f i)
  have hmat : Tendsto M atTop (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (NormedSpace.expSeries_div_hasSum_exp (b i*w j)).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at h
    have ee (D : ℕ) : (∑ h : Fin D, (b i*w j)^h.val/(h.val.factorial:ℂ)) =
        ∑ h ∈ range D, (b i*w j)^h/(h.factorial:ℂ) :=
      Fin.sum_univ_eq_sum_range (fun h => (b i*w j)^h/(h.factorial:ℂ)) D
    simpa only [M,A,g,Matrix.of_apply,← sum_mul,ee] using
      h.mul (tendsto_const_nhds (x := Entire.E (z j) (f i)))
  have hd : Tendsto (fun D => ‖(M D).det‖) atTop (𝓝 ‖A.det‖) :=
    ((continuous_id.matrix_det.continuousAt.tendsto).comp hmat).norm
  exact le_of_tendsto' hd finite_bound

end LaurentTwoLog
end

section
/- # The centered analytic grid estimate for Laurent's real logarithms -/
open Finset
namespace LaurentTwoLog

noncomputable section

/- The exact finite-product version of the upper bound for Laurent's centered
grid determinant. The perturbation coefficient is `δ = Λ/b₂`. The choice
`c_i=b₂^k_i/k_i!` gives Laurent's polynomial normalization. -/
theorem centered_grid_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {K L R S : ℕ}
    (row : ι ≃ Fin L × Fin K) (col : ι ↪ Fin R × Fin S)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S) (β η γ ρ Z μ : ℝ)
    (δ : ℂ) (c : ι → ℂ) (hβ : 0 ≤ β) (hρ : 1 < ρ) (hZ₀ : 0 ≤ Z)
    (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1)
    (hsmall : ‖δ‖*((L:ℝ)/2)*S ≤ ρ^(-μ*(Fintype.card ι)))
    (hZ : ∀ j, |((col j).1.val:ℝ)+β*(col j).2.val-η| ≤ Z) :
    let z (j : ι) := ((col j).1.val:ℝ)+β*(col j).2.val-η
    let ell (i : ι) := ((row i).1.val:ℝ)-((L:ℝ)-1)/2
    let k (i : ι) := (row i).2.val
    let G := gridCorrection L R S (Fintype.card ι)+β*gridCorrection L S R (Fintype.card ι)
    ‖(Matrix.of fun i j => Complex.exp (δ*(ell i:ℂ)*((col j).2.val:ℂ))*
      (c i*(z j:ℂ)^(k i)*Complex.exp ((γ*ell i:ℝ)*(z j:ℂ)))).det‖ ≤
      ((Fintype.card ι).factorial:ℝ)*((∏ i, ‖c i‖*(ρ*Z)^k i)*Real.exp (ρ*(|γ| *G)))*
       ρ^(-gainExponent (Fintype.card ι) μ)*(Real.exp 1)^(Fintype.card ι) := by
  classical
  intro z ell k G
  let f (i : ι) : Entire := ⟨fun y => c i*y^k i * Complex.exp ((γ*ell i:ℝ)*y), by
    change Differentiable ℂ (fun y : ℂ => c i*y^k i * Complex.exp ((γ*ell i:ℝ)*y))
    fun_prop⟩
  have hρ₀ : 0 ≤ ρ := by linarith
  apply analytic_upper f (fun j => (z j:ℂ)) (fun i => δ*(ell i:ℂ))
    (fun j => ((col j).2.val:ℂ)) ρ (‖δ‖*((L:ℝ)/2)*S) _ μ hρ (by positivity)
    (by positivity) hμ hμ' hsmall
  · intro i j
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    have hb : |ell i| ≤ (L:ℝ)/2 := by
      have hi := (row i).1.isLt
      have hf : ((row i).1.val:ℝ)+1 ≤ L := by exact_mod_cast hi
      dsimp only [ell]
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (row i).1.val]
    gcongr
    exact_mod_cast (col j).2.isLt.le
  · intro x hx π
    have he (i : ι) : ‖Entire.E (x*(z i:ℂ)) (f (π i))‖ =
        (‖c (π i)‖*(ρ*|z i|)^k (π i)) *
        Real.exp ((γ*ell (π i)*z i)*x.re) := by
      change ‖c (π i)*(x*(z i:ℂ))^k (π i)*Complex.exp _‖ = _
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
        Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero,hx]
      congr 2
      ring
    simp_rw [he]
    rw [prod_mul_distrib,← Real.exp_sum]
    apply mul_le_mul _ _ (Real.exp_pos _).le (prod_nonneg (fun _ _ => by positivity))
    · conv_rhs => rw [← Equiv.prod_comp π]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      gcongr
      exact hZ i
    · apply Real.exp_le_exp.mpr
      have hph := abs_phase_bound (π.trans row) col hK hR hS β η hβ
      have eq : (∑ i, γ*ell (π i)*z i*x.re) = x.re*γ*∑ i, ell (π i)*z i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [eq]
      calc
        _ ≤ |x.re*γ*∑ i, ell (π i)*z i| := le_abs_self _
        _ = |x.re| * |γ| * |∑ i, ell (π i)*z i| := by rw [abs_mul,abs_mul]
        _ ≤ ‖x‖ * |γ| * G := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
            hph (abs_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        _ = _ := by rw [hx]; ring

end
end LaurentTwoLog
end

section
/- # Monic row changes for Laurent's binomial interpolation determinant -/
open Finset Polynomial
namespace LaurentTwoLog

/- Replace each monic polynomial of degree `k` by the monomial of degree
`k` inside each fixed exponent block of interpolation rows. Arbitrary
column factors for that block are allowed. -/
theorem det_monic_blocks {R : Type*} [CommRing R] (K L : ℕ)
    (p : Fin K → R[X]) (hdeg : ∀ k, (p k).natDegree=k.val) (hmon : ∀ k, (p k).Monic)
    (z : Fin K × Fin L → R) (w : Fin L → Fin K × Fin L → R) :
    (Matrix.of (fun (i j : Fin K × Fin L) => (p i.1).eval (z j)*w i.2 j)).det =
    (Matrix.of (fun (i j : Fin K × Fin L) => (z j)^i.1.val*w i.2 j)).det := by
  classical
  let P : Matrix (Fin K) (Fin K) R := (Matrix.of fun (i j : Fin K) => (p j).coeff i.val).transpose
  let B := Matrix.blockDiagonal (fun _ : Fin L => P)
  let V := Matrix.of (fun (i j : Fin K × Fin L) => (z j)^i.1.val*w i.2 j)
  have hP : P.det = 1 := by
    rw [show P = (Matrix.of fun (i j : Fin K) => (p j).coeff i.val).transpose from rfl,
      Matrix.det_transpose, Matrix.det_matrixOfPolynomials p hdeg hmon]
  have hB : B.det = 1 := by simp [B,Matrix.det_blockDiagonal,hP]
  have he : (Matrix.of (fun (i j : Fin K × Fin L) => (p i.1).eval (z j)*w i.2 j)) = B*V := by
    ext i j
    simp only [Matrix.of_apply,Matrix.mul_apply,B,V,Matrix.blockDiagonal_apply,Fintype.sum_prod_type]
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    rw [(p i.1).eval_eq_sum_range' (show (p i.1).natDegree < K by rw [hdeg]; exact i.1.isLt),
      ← Fin.sum_univ_eq_sum_range, sum_mul]
    apply sum_congr rfl
    intro m _
    change (p i.1).coeff m.val * (z j)^m.val * w i.2 j =
      (p i.1).coeff m.val * ((z j)^m.val * w i.2 j)
    ring
  rw [he,Matrix.det_mul,hB,one_mul]

/- Laurent's replacement of `choose(t,k)` by `(t−η)^k/k!` in the chosen
minor. The translation parameter may be arbitrary and complex. -/
theorem det_binomial_recenter (K L : ℕ) (t : Fin K × Fin L → ℕ) (η : ℂ)
    (w : Fin L → Fin K × Fin L → ℂ) :
    (Matrix.of (fun (i j : Fin K × Fin L) => ((t j).choose i.1.val:ℂ)*w i.2 j)).det =
    (Matrix.of (fun (i j : Fin K × Fin L) => ((t j:ℂ)-η)^i.1.val/(i.1.val.factorial:ℂ)*w i.2 j)).det := by
  let p (k : Fin K) := taylor η (descPochhammer ℂ k.val)
  have hd (k : Fin K) : (p k).natDegree = k.val := by
    simp [p,natDegree_taylor,descPochhammer_natDegree]
  have hm (k : Fin K) : (p k).Monic := by
    change (taylor η (descPochhammer ℂ k.val)).leadingCoeff = 1
    rw [leadingCoeff_taylor]
    exact monic_descPochhammer ℂ _
  have h := det_monic_blocks K L p hd hm (fun j => (t j:ℂ)-η) w
  have hev (k : Fin K) (j : Fin K × Fin L) :
     (p k).eval ((t j:ℂ)-η) = (k.val.factorial:ℂ)*((t j).choose k.val:ℂ) := by
    rw [show p k = _ from rfl,taylor_eval,sub_add_cancel,descPochhammer_eval_eq_descFactorial]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (t j) k.val
  simp_rw [hev] at h
  let d (i : Fin K × Fin L) : ℂ := (i.1.val.factorial:ℂ)
  have hd₀ : (∏ i, d i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => by dsimp [d]; exact_mod_cast Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hd₀
  rw [← Matrix.det_mul_column d, ← Matrix.det_mul_column d]
  convert h using 2
  · congr 1
    ext i j
    change (i.1.val.factorial:ℂ)*(((t j).choose i.1.val:ℂ)*w i.2 j) =
      (i.1.val.factorial:ℂ)*((t j).choose i.1.val:ℂ)*w i.2 j
    ring
  · congr 1
    ext i j
    change (i.1.val.factorial:ℂ)*(((t j:ℂ)-η)^i.1.val/(i.1.val.factorial:ℂ)*w i.2 j) = _
    have hf : (i.1.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hf]

end LaurentTwoLog
end
