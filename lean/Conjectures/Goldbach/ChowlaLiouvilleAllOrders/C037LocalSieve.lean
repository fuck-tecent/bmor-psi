import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C032Minimax

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.LocalSieve.Kernel
/-! # A finite dual large sieve estimate

A square of side twice the length gives a triangular majorant for the
interval. The scalar product on this square is the nonnegative square
of a geometric sum, so a uniform row sum bound suffices.
-/

noncomputable section
noncomputable section

open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The nonnegative kernel obtained by averaging on a square. -/
def kernel (m : ℕ) (x y : ℂ) : ℝ :=
  ‖∑ k ∈ range m, (x * conj y)^k‖^2

theorem kernel_nonneg (m : ℕ) (x y : ℂ) : 0 ≤ kernel m x y := sq_nonneg _

theorem kernel_symm (m : ℕ) (x y : ℂ) : kernel m x y = kernel m y x := by
  unfold kernel
  rw [← Complex.norm_conj (∑ k ∈ range m, (x * conj y)^k)]
  simp only [map_sum, map_pow, map_mul, starRingEnd_self_apply, mul_comm (conj x)]

variable {ι : Type*} [Fintype ι]

private def wave (z c : ι → ℂ) (u : ℕ × ℕ) : ℂ :=
  ∑ i, c i * (z i)^u.1 * conj ((z i)^u.2)

private theorem square_expand (c : ι → ℂ) :
    ‖∑ i, c i‖^2 = ∑ a : ι × ι, (c a.1 * conj (c a.2)).re := by
  rw [Fintype.sum_prod_type]
  simp only [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem grid_eq (m : ℕ) (z c : ι → ℂ) :
    ∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2 =
      ∑ i, ∑ j, (c i * conj (c j)).re * kernel m (z i) (z j) := by
  simp only [wave, square_expand]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let w := z i * conj (z j)
  have h : ∀ k l : ℕ,
      (c i * (z i)^k * conj ((z i)^l)) * conj (c j * (z j)^k * conj ((z j)^l)) =
        c i * conj (c j) * (w^k * conj (w^l)) := by
    intro k l
    simp only [w, map_mul, map_pow, mul_pow, starRingEnd_self_apply]
    ring
  rw [sum_product]
  simp only [h, ← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
  rw [Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
  rfl

private theorem grid_lower (N : ℕ) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (N : ℝ) * (∑ n ∈ range N, ‖∑ i, c i * z i^n‖^2) ≤
      ∑ u ∈ range (2*N) ×ˢ range (2*N), ‖wave z c u‖^2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun u => (u.1 + u.2,u.2)
  have hi : Function.Injective f := by
    rintro ⟨n,l⟩ ⟨n',l'⟩ h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel he) rfl
  have hs : (range N ×ˢ range N).image f ⊆ range (2*N) ×ˢ range (2*N) := by
    intro u hu
    obtain ⟨⟨n,l⟩,hnl,rfl⟩ := mem_image.mp hu
    have hn : n < N := mem_range.mp (mem_product.mp hnl).1
    have hl : l < N := mem_range.mp (mem_product.mp hnl).2
    simp only [f, mem_product, mem_range]
    omega
  have he (n l : ℕ) : wave z c (f (n,l)) = ∑ i, c i * z i^n := by
    refine sum_congr rfl fun i _ => ?_
    change c i * z i^(n+l) * conj (z i^l) = _
    rw [pow_add, ← mul_assoc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun u => ‖wave z c u‖^2) (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn, sum_product, mul_sum]
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]

private theorem grid_upper (m : ℕ) (z c : ι → ℂ) (A : ℝ)
    (hA : ∀ i, (∑ j, kernel m (z i) (z j)) ≤ A) :
    (∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2) ≤ A * ∑ i, ‖c i‖^2 := by
  let f (i j : ι) := ‖c i‖^2 * kernel m (z i) (z j)
  have h (i j : ι) :
      2 * ((c i * conj (c j)).re * kernel m (z i) (z j)) ≤ f i j + f j i := by
    have he := Complex.re_le_norm (c i * conj (c j))
    rw [norm_mul, Complex.norm_conj] at he
    unfold f
    rw [kernel_symm m (z j) (z i), ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ..)
    nlinarith only [he, sq_nonneg (‖c i‖ - ‖c j‖)]
  have hu : ∑ i, ∑ j, f i j ≤ A * ∑ i, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← mul_sum, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [← mul_sum, sum_add_distrib] at hc
  rw [sum_comm (f := fun i j => f j i)] at hc
  rw [grid_eq]
  linarith only [hc,hu]

/-- Duality for the finite matrix of powers. -/
theorem large_sieve_of_kernel {N : ℕ} (hN : 0 < N) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ i, (∑ j, kernel (2*N) (z i) (z j)) ≤ (N : ℝ)*A)
    (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * z i^n‖^2) ≤ A * ∑ n ∈ range N, ‖f n‖^2 := by
  let u := fun i => ∑ n ∈ range N, f n * z i^n
  let S := ∑ i, ‖u i‖^2
  let c := fun i => conj (u i)
  let g := fun n : ℕ => ∑ i, c i * z i^n
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : (S : ℂ) = ∑ n ∈ range N, f n * g n := by
    unfold S
    rw [Complex.ofReal_sum]
    simp only [g,mul_sum]
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ n ∈ range N, f n * z i^n) * c i = _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hg : (∑ n ∈ range N, ‖g n‖^2) ≤ A*S := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    rw [← mul_assoc]
    have h := (grid_lower N z c hz).trans (grid_upper (2*N) z c _ hA)
    simpa only [c, Complex.norm_conj] using h
  have hh : S ≤ ∑ n ∈ range N, ‖f n‖ * ‖g n‖ := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real, he]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  change S ≤ _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hA₀ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    S * S ≤ (∑ n ∈ range N, ‖f n‖ * ‖g n‖)^2 :=
      (sq S).symm.le.trans (pow_le_pow_left₀ hs hh _)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ (fun n => ‖f n‖) (fun n => ‖g n‖)
    _ ≤ (∑ n ∈ range N, ‖f n‖^2) * (A*S) :=
      mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Spacing
/-! # A large sieve for spaced real frequencies

The square of the geometric sum is bounded by a multiple of
(m / (1 + m |t|))², where t is reduced to the nearest integer.
In either direction the sum telescopes by a reciprocal difference.
-/

noncomputable section
noncomputable section

open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- Additive character, with frequencies measured in turns. -/
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ))

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  rw [e,e,e,← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem e_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    4 * |x| ≤ ‖e x - 1‖ := by
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : |2*Real.pi*x / 2| = Real.pi*|x| := by
    rw [show 2*Real.pi*x / 2 = Real.pi*x by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin (x := 2*Real.pi*x/2) (by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
  rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hsin
  linarith only [hsin]

variable {ι : Type*}

private def weight (m t : ℝ) : ℝ := m / (1 + m*t)

private theorem kernel_bound (m : ℕ) (x y : ℝ) {t : ℝ} (ht : |t| ≤ 1/2)
    (he : e t = e x * conj (e y)) :
    kernel m (e x) (e y) ≤ 4 * weight m |t| ^ 2 := by
  let W := ∑ k ∈ range m, e t^k
  have h₁ : ‖W‖ ≤ m := by
    unfold W
    exact (norm_sum_le _ _).trans (by simp)
  have h₂ : ‖W‖ * ‖e t - 1‖ ≤ 2 := by
    rw [← norm_mul, show W * (e t - 1) = e t^m - 1 from geom_sum_mul _ _]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have h₃ : ‖W‖ * |t| ≤ 1 := by
    linarith only [h₂, mul_le_mul_of_nonneg_left (e_lower ht) (norm_nonneg W)]
  have h : ‖W‖ ≤ 2 * weight m |t| := by
    rw [weight, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rw [kernel, ← he, show (4:ℝ) = 2^2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

private theorem weight_gap {m D x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hgap : 1 ≤ D * (y-x)) :
    weight m y ^ 2 ≤ D * (weight m x - weight m y) := by
  have hy := hx.trans hxy
  have hw : 0 ≤ weight m y := by unfold weight; positivity
  have h : weight m y ≤ weight m x := div_le_div_of_nonneg_left hm (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hm))
  have he : weight m x - weight m y = (y-x) * (weight m x * weight m y) := by
    unfold weight
    field_simp
    ring
  rw [he, ← mul_assoc, sq]
  exact (mul_le_mul_of_nonneg_right h hw).trans
    (le_mul_of_one_le_left (mul_nonneg (hw.trans h) hw) hgap)

private theorem weight_sum_max (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (S : Finset ι) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ D * |t i-t j|)
    (i : ι) (hi : i ∈ S) (hmax : ∀ j ∈ S, t j ≤ t i) :
    (∑ j ∈ S, weight m (t j)^2) + D * weight m (t i) ≤ m^2 + D*m := by
  classical
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    rw [← sum_erase_add _ _ hi]
    rcases (S.erase i).eq_empty_or_nonempty with h | h
    · have hp := ht i hi
      have hw : weight m (t i) ≤ m :=
        div_le_self hm (le_add_of_nonneg_right (mul_nonneg hm hp))
      rw [h, sum_empty, zero_add]
      exact add_le_add (pow_le_pow_left₀ (by unfold weight; positivity) hw _)
        (mul_le_mul_of_nonneg_left hw hD)
    · obtain ⟨j,hj,hj'⟩ := exists_max_image (S.erase i) t h
      have hsub : S.erase i ⊆ S := erase_subset _ _
      have hu := ih _ (erase_ssubset hi) (fun a ha => ht a (hsub ha))
        (fun a ha b hb => hg a (hsub ha) b (hsub hb)) j hj hj'
      have hij := hmax j (hsub hj)
      have hgap := hg i hi j (hsub hj) (mem_erase.mp hj).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hgap
      linarith only [hu, weight_gap hm (ht j (hsub hj)) hij hgap]

private theorem weight_sum (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (S : Finset ι) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ D * |t i-t j|) :
    (∑ j ∈ S, weight m (t j)^2) ≤ m^2 + D*m := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  obtain ⟨i,hi,hmax⟩ := exists_max_image S t h
  have h₁ := ht i hi
  exact (le_add_of_nonneg_right
    (mul_nonneg hD (show 0 ≤ weight m (t i) by unfold weight; positivity))).trans
      (weight_sum_max t hD hm S ht hg i hi hmax)

private theorem weight_sum_both [Fintype ι] (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hg : ∀ i j, i ≠ j → 1 ≤ D * |t i-t j|) :
    (∑ j, weight m |t j| ^ 2) ≤ 2*(m^2 + D*m) := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => 0 ≤ t j), two_mul]
  refine add_le_add (weight_sum _ hD hm _ (fun _ _ => abs_nonneg _) ?_)
    (weight_sum _ hD hm _ (fun _ _ => abs_nonneg _) ?_)
  · intro i hi j hj hij
    rw [abs_of_nonneg (mem_filter.mp hi).2, abs_of_nonneg (mem_filter.mp hj).2]
    exact hg i j hij
  · intro i hi j hj hij
    rw [abs_of_neg (not_le.mp (mem_filter.mp hi).2), abs_of_neg (not_le.mp (mem_filter.mp hj).2),
      neg_sub_neg]
    exact hg j i hij.symm

/-- A separated set of frequencies, with D the reciprocal spacing. -/
def Spaced (D : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ k : ℤ, 1 ≤ D * |x i - x j - k|

theorem large_sieve [Fintype ι] {D : ℝ} (hD : 0 ≤ D) {x : ι → ℝ} (hs : Spaced D x)
    {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * e (x i)^n‖^2) ≤
      (32*N + 16*D) * ∑ n ∈ range N, ‖f n‖^2 := by
  refine large_sieve_of_kernel hN (fun i => e (x i)) (fun _ => norm_e _) (by positivity) ?_ f
  intro i
  let t (j : ι) := x i - x j - round (x i-x j)
  have hg (j k : ι) (hjk : j ≠ k) : 1 ≤ D * |t j-t k| := by
    have he : t j - t k = x k - x j - ((round (x i-x j) - round (x i-x k) : ℤ) : ℝ) := by
      unfold t
      push_cast
      ring
    rw [he]
    exact hs k j hjk.symm _
  have he (j : ι) : e (t j) = e (x i) * conj (e (x j)) := by
    rw [show t j = _ from rfl, e_sub, e_int, map_one, mul_one, e_sub]
  calc
    _ ≤ ∑ j, 4 * weight (2*N : ℕ) |t j| ^ 2 :=
      sum_le_sum fun j _ => kernel_bound _ _ _ (abs_sub_round _) (he j)
    _ ≤ 4 * (2*(((2*N : ℕ) : ℝ)^2 + D*(2*N : ℕ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_sum_both t hD (by positivity) hg) (by norm_num)
    _ = _ := by push_cast; ring

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Prime
/-! # Spacing of the nontrivial prime frequencies -/

noncomputable section
noncomputable section

open Finset Chowla.Law
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The prime character of index a. -/
def root (p a : ℕ) : ℂ := e ((a : ℝ) / p)

private abbrev Index (P : ℕ) :=
  (p : primes P) × ↥((range p.val).erase 0)

private def frequency {P : ℕ} (i : Index P) : ℝ := (i.2.val : ℝ) / i.1.val

private theorem fraction_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a < p) (hb : b < q) (ha₀ : a ≠ 0) (k : ℤ)
    (h : (a : ℤ)*q - b*p - k*p*q = 0) : p = q ∧ a = b := by
  have hd : (p : ℤ) ∣ (a : ℤ)*q := ⟨b+k*q, by linarith only [h]⟩
  have hd' : p ∣ a*q := by exact_mod_cast hd
  have hnp : ¬ p ∣ a := fun h => ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) h)
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd').resolve_left hnp)
  subst q
  have he : (a : ℤ) - b = p*k := by
    apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linarith only [h]
  have hmod : b ≡ a [MOD p] := Nat.modEq_iff_dvd.mpr ⟨k,he⟩
  exact ⟨rfl,(hmod.eq_of_lt_of_lt hb ha).symm⟩

private theorem prime_spacing (P : ℕ) :
    Spaced (4*(P : ℝ)^2) (frequency (P := P)) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ hne k
  obtain ⟨⟨_,hp⟩,hp'⟩ := mem_primes.mp p.property
  obtain ⟨⟨_,hq⟩,hq'⟩ := mem_primes.mp q.property
  obtain ⟨ha₀,ha⟩ := mem_erase.mp a.property
  have hb := mem_range.mp (mem_erase.mp b.property).2
  let num := (a.val : ℤ)*q.val - b.val*p.val - k*p.val*q.val
  have hnum : num ≠ 0 := by
    intro he
    obtain ⟨hpq,hab⟩ := fraction_eq hp' hq' (mem_range.mp ha) hb ha₀ k he
    have h : p = q := Subtype.ext hpq
    subst q
    exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hab)))
  have hnum' := abs_pos.mpr hnum
  have hn : (1 : ℝ) ≤ |(num : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |num| by omega)
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp'.pos
  have hq₀ : (0 : ℝ) < q.val := by exact_mod_cast hq'.pos
  have hfrac : (num : ℝ) = ((p.val : ℝ)*q.val) *
      ((a.val : ℝ)/p.val - (b.val : ℝ)/q.val - k) := by
    unfold num
    push_cast
    field_simp
  have hu : (p.val : ℝ)*q.val ≤ 4*(P : ℝ)^2 := by
    have hb' : (p.val : ℝ)*q.val ≤ 2*(P : ℝ)*(2*P) :=
      by exact_mod_cast Nat.mul_le_mul hp.le hq.le
    linarith only [hb']
  rw [hfrac, abs_mul, abs_of_pos (mul_pos hp₀ hq₀)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- The finite large sieve over all prime denominators in one dyadic band.
The zero frequency is omitted for each prime. -/
theorem prime_sieve (P : ℕ) {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ p : primes P, ∑ a ∈ (range p.val).erase 0,
      ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2) ≤
      (32*(N : ℝ) + 64*(P : ℝ)^2) * ∑ n ∈ range N, ‖f n‖^2 := by
  have h := large_sieve (by positivity) (prime_spacing P) hN f
  rw [Fintype.sum_sigma, show (16:ℝ) * (4*(P:ℝ)^2) = 64 * P^2 by ring] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_coe_sort ((range p.val).erase 0)
    (fun a => ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2)).symm

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Parseval
/-! # Prime Parseval with the actual line lengths -/

noncomputable section
noncomputable section

open Finset Chowla.Law Chowla.Minimax
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

variable {p P N : ℕ}

@[simp] theorem norm_root (p a : ℕ) : ‖root p a‖ = 1 := norm_e _

private theorem primitive (hp : 0 < p) : IsPrimitiveRoot (root p 1) p := by
  have he : root p 1 = Complex.exp (2 * Real.pi * Complex.I / p) := by
    unfold root e
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp _ hp.ne'

private theorem root_pow (p a : ℕ) : root p a = (root p 1)^a := by
  unfold root e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem root_period (hp : 0 < p) (a : ℕ) : (root p a)^p = 1 := by
  rw [root_pow, ← pow_mul, mul_comm, pow_mul, (primitive hp).pow_eq_one, one_pow]

private theorem root_conj (p a b : ℕ) :
    (root p a)^b * conj ((root p a)^b) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_root, one_pow, one_pow,
    Complex.ofReal_one]

private theorem orthogonal (hp : 0 < p) (b c : Fin p) :
    (∑ a ∈ range p, root p a ^ b.val * conj (root p a ^ c.val)) =
      if b = c then (p : ℂ) else 0 := by
  by_cases h : b = c
  · subst c
    simp only [root_conj, sum_const, card_range, nsmul_eq_mul, mul_one, ite_true]
  let r := root p 1
  let w := r ^ b.val * conj (r ^ c.val)
  have hw : w ≠ 1 := by
    intro he
    have hc : conj (r^c.val) * r^c.val = 1 := (mul_comm _ _).trans (root_conj p 1 c.val)
    have hb : r^b.val = r^c.val := by
      calc
        _ = w * r^c.val := by unfold w; rw [mul_assoc, hc, mul_one]
        _ = _ := by rw [he, one_mul]
    exact h (Fin.ext ((primitive hp).pow_inj b.isLt c.isLt hb))
  have hw' : w^p = 1 := by
    unfold w r
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm b.val, mul_comm c.val, pow_mul,
      pow_mul, root_period hp, one_pow, one_pow, map_one, one_mul]
  have hg : (∑ a ∈ range p, w^a) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hw)
    rw [geom_sum_mul,hw', sub_self,zero_mul]
  rw [ite_eq_right h, ← hg]
  refine sum_congr rfl fun a _ => ?_
  unfold w r
  rw [root_pow, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm a b.val, mul_comm a c.val]

private theorem parseval_finite (hp : 0 < p) (c : Fin p → ℝ) :
    (∑ a ∈ range p, ‖∑ b, (c b : ℂ) * root p a ^ b.val‖^2) =
      (p : ℝ) * ∑ b, (c b)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  have he (b d : Fin p) :
      (∑ a ∈ range p, (c b : ℂ) * root p a ^ b.val *
        ((c d : ℂ) * conj (root p a ^ d.val))) =
      if b = d then (p : ℂ) * (c b : ℂ)^2 else 0 := by
    calc
      _ = (c b : ℂ)*c d * ∑ a ∈ range p, root p a ^ b.val * conj (root p a ^ d.val) := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by
        rw [orthogonal hp]
        split
        next h => subst d; ring
        next => rw [mul_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [he, sum_ite_eq', mem_univ, ite_true, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]

private theorem sum_residues_complex (hp : 0 < p) (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range N, f n = ∑ b : Fin p, ∑ i ∈ range (length N b), f (b.val+p*i) := by
  apply Complex.ext
  · simpa only [Complex.re_sum] using sum_residues hp N (fun n => (f n).re)
  · simpa only [Complex.im_sum] using sum_residues hp N (fun n => (f n).im)

theorem parseval_lines (hp : 0 < p) (N : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range p, ‖∑ n ∈ range N, (f n : ℂ) * root p a ^ n‖^2) =
      (p : ℝ) * ∑ b : Fin p, (∑ i ∈ range (length N b), f (b.val+p*i))^2 := by
  rw [← parseval_finite hp (fun b => ∑ i ∈ range (length N b), f (b.val+p*i))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_residues_complex hp]
  simp only [pow_add, pow_mul, root_period hp, one_pow, mul_one, Complex.ofReal_sum, sum_mul]

/-- Difference between the normalized line mean and the full mean. -/
def error (N : ℕ) (f : ℕ → ℝ) (b : Fin p) : ℝ :=
  (𝔼 i ∈ range (length N b), f (b.val+p*i)) - (𝔼 n ∈ range N, f n)

private def centered (N : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - (𝔼 m ∈ range N, f m)

private theorem centered_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, centered N f n) = 0 := by
  simp only [centered,sum_sub_distrib,sum_const, card_smul_expect, sub_self]

private theorem centered_sq (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, centered N f n ^ 2) ≤ ∑ n ∈ range N, f n ^ 2 := by
  let A := 𝔼 n ∈ range N, f n
  have he : (∑ n ∈ range N, f n) = N * A := by
    rw [← card_mul_expect, card_range]
  simp only [centered, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [he]
  change _ - 2 * (N * A) * A + N * A^2 ≤ _
  linarith only [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (sq_nonneg A)]

private theorem line_lower (hpN : p ≤ N) (b : Fin p) :
    N ≤ 2*p*length N b := by
  have h := length_pos hpN b
  have hl : N ≤ b.val + p*length N b := not_lt.mp (fun h => (lt_irrefl _ (lt_length.mpr h)))
  have h' := Nat.le_mul_of_pos_right p h
  rw [mul_assoc]
  omega

private theorem line_scaled (hpN : p ≤ N) (f : ℕ → ℝ) (b : Fin p) :
    (N : ℝ)^2 * error N f b ^ 2 ≤
      (2*(p : ℝ))^2 * (∑ i ∈ range (length N b), centered N f (b.val+p*i))^2 := by
  have he : (∑ i ∈ range (length N b), centered N f (b.val+p*i)) =
      length N b * error N f b := by
    have hc := card_mul_expect (range (length N b)) (fun i => f (b.val+p*i))
    rw [card_range] at hc
    rw [error, mul_sub, hc]
    simp only [centered, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
  rw [he, mul_pow (length N b : ℝ) (error N f b), ← mul_assoc,
    ← mul_pow (2*(p:ℝ)) (length N b : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast line_lower hpN b) _) (sq_nonneg _)

private theorem line_sum (hp : 0 < p) (hpN : p ≤ N) (f : ℕ → ℝ) :
    (N : ℝ)^2 * ((∑ b : Fin p, error N f b ^ 2) / p) ≤
      4 * ∑ a ∈ (range p).erase 0,
        ‖∑ n ∈ range N, (centered N f n : ℂ) * root p a ^ n‖^2 := by
  have h₀ : (∑ n ∈ range N, (centered N f n : ℂ) * root p 0 ^ n) = 0 := by
    have hr : root p 0 = 1 := (root_pow p 0).trans (pow_zero _)
    simp only [hr, one_pow, mul_one, ← Complex.ofReal_sum, centered_sum, Complex.ofReal_zero]
  rw [sum_erase_eq_sub (mem_range.mpr hp), h₀, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, parseval_lines hp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h := sum_le_sum (s := univ) (fun b _ => line_scaled hpN f b)
  rw [← mul_sum, ← mul_sum] at h
  exact h.trans_eq (by ring)

/-- A uniform large sieve estimate for normalized prime trajectories.
There is no rounding error from replacing the length by N/p. -/
theorem line_sieve (hN : 0 < N) (hPN : 2*P ≤ N) (f : ℕ → ℝ) :
    (N : ℝ)^2 * ∑ p : primes P, ((∑ b : Fin p.val, error N f b ^ 2) / p.val) ≤
      (128*(N : ℝ) + 256*(P : ℝ)^2) * ∑ n ∈ range N, f n ^ 2 := by
  have h (p : primes P) := line_sum (mem_primes.mp p.property).2.pos
    ((mem_primes.mp p.property).1.2.le.trans hPN) f
  rw [mul_sum]
  apply (sum_le_sum fun p _ => h p).trans
  rw [← mul_sum]
  have hs := prime_sieve P hN (fun n => (centered N f n : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_assoc, show 4 * (32*(N : ℝ) + 64*(P : ℝ)^2) =
    (128*(N : ℝ) + 256*(P : ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left (centered_sq N f) (by positivity)

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Cells
/-! # Simultaneous comparison of all weights on a finite partition

Sum the large sieve bound over the indicators before discarding any
line. The energies of the disjoint cells sum to N. A single exceptional
set then handles every possible choice of bounded weights.
-/

noncomputable section
noncomputable section

open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p P N : ℕ}

/-- Indicator of one cell along the fixed trajectory. -/
def indicator (c : ℕ → ι) (j : ι) (n : ℕ) : ℝ := if c n = j then 1 else 0

/-- Total absolute difference between the empirical cell masses. -/
def variation (N : ℕ) (c : ℕ → ι) (b : Fin p) : ℝ :=
  ∑ j, |error N (indicator c j) b|

theorem error_weighted (N : ℕ) (c : ℕ → ι) (b : Fin p) (w : ι → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    |error N (fun n => w (c n)) b| ≤ variation N c b := by
  have he : (fun n => w (c n)) = fun n => ∑ j, indicator c j n * w j := by
    funext n
    simp [indicator,ite_mul]
  rw [he]
  simp only [error, expect_sum_comm, ← expect_mul, ← sum_sub_distrib, ← sub_mul, variation]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw j))

private theorem indicator_energy (N : ℕ) (c : ℕ → ι) :
    (∑ j, ∑ n ∈ range N, indicator c j n ^ 2) = (N : ℝ) := by
  rw [sum_comm]
  simp [indicator, ite_pow]

private theorem variation_sq (N : ℕ) (c : ℕ → ι) (b : Fin p) :
    variation N c b ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, error N (indicator c j) b ^ 2 := by
  simpa only [variation, one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
      (fun j => |error N (indicator c j) b|)

private theorem swap_energies (N : ℕ) (c : ℕ → ι) (p : ℕ) :
    (∑ b : Fin p, variation N c b ^ 2) / p ≤
      (Fintype.card ι : ℝ) *
      ∑ j, ((∑ b : Fin p, error N (indicator c j) b ^ 2) / p) := by
  rw [← sum_div, ← mul_div_assoc, sum_comm (s := (univ : Finset ι)), mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => variation_sq N c b)
    (Nat.cast_nonneg _)

/-- Weighted second moment of the entire variation, using the exact
length at each residue. Only one factor of the number of cells is lost. -/
theorem variation_sieve (hN : 0 < N) (hPN : 2*P ≤ N) (c : ℕ → ι) :
    (N : ℝ) * ∑ p : primes P, ((∑ b : Fin p.val, variation N c b ^ 2) / p.val) ≤
      (Fintype.card ι : ℝ) * (128*(N : ℝ) + 256*(P : ℝ)^2) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
  rw [← mul_assoc, ← sq]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset ↥(primes P))) fun p _ => swap_energies N c p.val)
      (sq_nonneg (N:ℝ))).trans
  rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
  have h := sum_le_sum (s := univ) (fun j _ => line_sieve hN hPN (indicator c j))
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card ι))).trans
  rw [← mul_sum, indicator_energy]
  exact le_of_eq (by ring)

private def highVariation (N : ℕ) (c : ℕ → ι) (τ : ℝ) (p : ℕ) : Finset (Fin p) :=
  univ.filter fun b => τ < variation N c b

private theorem highVariation_le (N : ℕ) (c : ℕ → ι) {τ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    τ^2 * ((highVariation N c τ p).card / (p : ℝ)) ≤
      (∑ b : Fin p, variation N c b ^ 2) / p := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _ ∈ highVariation N c τ p, τ^2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ highVariation N c τ p, variation N c b ^ 2 :=
      sum_le_sum fun b hb => pow_le_pow_left₀ hτ (mem_filter.mp hb).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The cost per cell after thresholding at a prescribed total variation. -/
def cost (P N : ℕ) (τ : ℝ) : ℝ :=
  (128*(N : ℝ) + 256*(P : ℝ)^2) / (N * τ^2) / (primes P).card

theorem cell_selection (hN : 0 < N) (hPN : 2*P ≤ N) (c : ℕ → ι)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card ι * cost P N τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → variation N c b ≤ τ := by
  refine ⟨fun p => highVariation N c τ p.val, ?_, fun p b hb =>
    not_lt.mp fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [fraction, cost, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc, mul_sum (a := τ^2)]
  exact (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => highVariation_le N c hτ.le p.val) (Nat.cast_nonneg _)).trans
      (variation_sieve hN hPN c)

/-- A whole list of finite partitions can be handled at once. -/
theorem simultaneous {σ : Type*} [Fintype σ] (hN : 0 < N) (hPN : 2*P ≤ N)
    (c : σ → ℕ → ι) {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card σ * (Fintype.card ι * cost P N τ) ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ a, variation N (c a) b ≤ τ := by
  classical
  let E := fun a => (cell_selection hN hPN (c a) hτ).choose
  refine ⟨Minimax.union E, (fraction_union _ E).trans ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : σ, Fintype.card ι * cost P N τ :=
        sum_le_sum fun a _ => (cell_selection hN hPN (c a) hτ).choose_spec.1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · intro p b hb a
    exact (cell_selection hN hPN (c a) hτ).choose_spec.2 p b
      (fun h => hb (mem_biUnion.mpr ⟨a,mem_univ _,h⟩))

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Allowed
/-! # Piecewise Lipschitz test families on an interval

An interval partition on the real parameter induces a labelling of
the integers by order-connected fibres. Empty fibres are permitted.
The distance function may be a pseudometric on lifted coordinates.
-/

noncomputable section

namespace Chowla.LocalSieve

/-- An admissible test with at most Q intervals, period at most Q, and
joint Lipschitz bound Q on each interval and residue class. -/
def Allowed {X : Type*} (N Q : ℕ) (d : X → X → ℝ) (F : ℕ → X → ℂ) : Prop :=
  (∀ n < N, ∀ x, ‖F n x‖ ≤ 1) ∧
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ c : ℕ → Fin Q,
    (∀ i, (c ⁻¹' {i}).OrdConnected) ∧
    ∀ n < N, ∀ m < N, c n = c m → n % q = m % q → ∀ x y,
      ‖F n x - F m y‖ ≤ (Q : ℝ) * (|(n : ℝ) / N - (m : ℝ) / N| + d x y)

end Chowla.LocalSieve
end

-- Chowla.LocalSieve.Intervals
/-! # Uniform control of interval endpoints

A real mesh on [0,1] is evaluated at the integers divided by N.
In a partition with order-connected fibres, every mesh cell meeting
more than one interval contains the first integer of some interval.
This controls all choices of endpoints after the good lines are fixed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.LocalSieve

variable {N J Q : ℕ}

/-- Mesh index of n/N, evaluated by integer arithmetic. -/
def grid (N : ℕ) (hJ : 0 < J) (n : ℕ) : Fin J :=
  ⟨(n*J/N) % J, Nat.mod_lt _ hJ⟩

theorem grid_val (hJ : 0 < J) {n : ℕ} (hn : n < N) :
    (grid N hJ n).val = n*J/N := by
  have hN := Nat.zero_lt_of_lt hn
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hN).mpr
    ((Nat.mul_lt_mul_of_pos_right hn hJ).trans_eq (mul_comm _ _)))

private theorem grid_diff (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) : n*J < m*J+N := by
  have e := congrArg Fin.val he
  rw [grid_val hJ hn, grid_val hJ hm] at e
  have hn' := Nat.mod_add_div (n*J) N
  have hm' := Nat.mod_add_div (m*J) N
  have ht := Nat.mod_lt (n*J) (Nat.zero_lt_of_lt hn)
  rw [e] at hn'
  omega

theorem grid_width (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) :
    |(n : ℝ)/N - (m : ℝ)/N| ≤ 1/(J : ℝ) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have h₁ : (n : ℝ)*J < m*J+N := by exact_mod_cast grid_diff hJ hn hm he
  have h₂ : (m : ℝ)*J < n*J+N := by exact_mod_cast grid_diff hJ hm hn he.symm
  rw [← sub_div, abs_div, abs_of_pos hN', div_le_div_iff₀ hN' hJ',
    show |(n : ℝ)-m| * J = |((n : ℝ)-m)*J| by rw [abs_mul, abs_of_pos hJ'], abs_le]
  constructor <;> linarith only [h₁,h₂]

private theorem grid_count (N : ℕ) (hJ : 0 < J) (j : Fin J) :
    ((range N).filter fun n => grid N hJ n = j).card ≤ N/J + 1 := by
  let S := (range N).filter fun n => grid N hJ n = j
  rcases S.eq_empty_or_nonempty with h | h
  · change S.card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  let k := S.min' h
  obtain ⟨hk, he⟩ := mem_filter.mp (show k ∈ S from S.min'_mem h)
  have hmap : Set.MapsTo (fun n => n-k) (↑S) (↑(range (N/J+1))) := by
    intro n hn
    have hkn : k ≤ n := S.min'_le _ hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    have hd := grid_diff hJ (mem_range.mp hn) (mem_range.mp hk) (hn'.trans he.symm)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hJ).mpr
    rw [Nat.sub_mul]
    omega
  have hi : Set.InjOn (fun n => n-k) (↑S) := by
    intro x hx y hy hxy
    have hx' : k ≤ x := S.min'_le _ hx
    have hy' : k ≤ y := S.min'_le _ hy
    change x-k = y-k at hxy
    omega
  exact (card_le_card_of_injOn _ hmap hi).trans_eq (card_range _)

def first (c : ℕ → Fin Q) (i : Fin Q) : ℕ :=
  open Classical in if h : ∃ n, c n = i then Nat.find h else 0

private theorem first_spec (c : ℕ → Fin Q) (n : ℕ) :
    c (first c (c n)) = c n ∧ first c (c n) ≤ n := by
  classical
  have h : ∃ m, c m = c n := ⟨n,rfl⟩
  rw [first, dite_eq_left h]
  exact ⟨Nat.find_spec h, Nat.find_min' h rfl⟩

/-- At most one possible exceptional mesh cell per interval label. -/
def boundaries (N : ℕ) (hJ : 0 < J) (c : ℕ → Fin Q) : Finset (Fin J) :=
  univ.image (fun i => grid N hJ (first c i))

private theorem ordered_agree (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c)
    (hnm : n ≤ m) : c n = c m := by
  let k := first c (c m)
  obtain ⟨hk,hkm⟩ := first_spec c m
  by_cases hkn : k ≤ n
  · exact (hc (c m)).out (show k ∈ c ⁻¹' {c m} from hk)
      (show m ∈ c ⁻¹' {c m} from rfl) (show n ∈ Set.Icc k m from ⟨hkn,hnm⟩)
  have hk' : k < N := hkm.trans_lt hm
  have he' : grid N hJ k = grid N hJ n := by
    apply Fin.ext
    have hv := congrArg Fin.val he
    rw [grid_val hJ hn,grid_val hJ hm] at hv
    rw [grid_val hJ hk',grid_val hJ hn]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right J hkm)).trans_eq hv.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right J (not_le.mp hkn).le))
  exact (hgood (mem_image.mpr ⟨c m, mem_univ _, he'⟩)).elim

theorem agree_off_boundaries (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c) :
    c n = c m := by
  rcases le_total n m with h | h
  · exact ordered_agree hJ c hc hn hm he hgood h
  · exact (ordered_agree hJ c hc hm hn he.symm (he ▸ hgood) h).symm

theorem boundary_mass (hN : 0 < N) (hJ : 0 < J) (c : ℕ → Fin Q) :
    (𝔼 n ∈ range N, if grid N hJ n ∈ boundaries N hJ c then (1 : ℝ) else 0) ≤
      (Q : ℝ)*(1/(J : ℝ) + 1/(N : ℝ)) := by
  let E := boundaries N hJ c
  let S (j : Fin J) := (range N).filter (fun n => grid N hJ n = j)
  have he : E.card ≤ Q := card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
  have hs : (range N).filter (fun n => grid N hJ n ∈ E) ⊆ E.biUnion S := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨_, hn', mem_filter.mpr ⟨hn,rfl⟩⟩
  have hcard : ((range N).filter (fun n => grid N hJ n ∈ E)).card ≤ Q*(N/J + 1) := by
    apply ((card_le_card hs).trans card_biUnion_le).trans
    exact (sum_le_sum (fun j _ => grid_count N hJ j)).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ he)
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_range]
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (Q : ℝ) * ((N : ℝ)/J + 1) / N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by field_simp

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Trajectory
/-! # Uniform comparison along a fixed trajectory

We maximize the real part on each occupied cell after choosing the test.
This bounds the local mean from above. Consequently the endpoint error
is charged only to the full interval, where its mass is deterministic.
-/

noncomputable section

noncomputable section
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {ι X : Type*} {N J Q p P : ℕ} {r τ ε : ℝ}

/-- A partition of the trajectory into cells with a given diameter. -/
def Cover (N : ℕ) (d : X → X → ℝ) (traj : ℕ → X) (y : ℕ → ι) (r : ℝ) : Prop :=
  ∀ n < N, ∀ m < N, y n = y m → d (traj n) (traj m) ≤ r

/-- Cell of a trajectory position, including the real mesh and the
residue modulo the selected period a+1. -/
def key (N : ℕ) (hJ : 0 < J) (y : ℕ → ι) (a : Fin Q) (n : ℕ) :
    ι × Fin J × Fin Q :=
  (y n, grid N hJ n, ⟨n % (a.val+1), (Nat.mod_lt _ (Nat.succ_pos _)).trans_le a.isLt⟩)

private theorem majorant (c : ℕ → ι) (f : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1) :
    ∃ w : ι → ℝ, (∀ i, |w i| ≤ 1) ∧
    ∀ n < N, f n ≤ w (c n) ∧ ∃ m < N, c n = c m ∧ w (c n) = f m := by
  classical
  have h (i : ι) : ∃ t : ℝ, |t| ≤ 1 ∧ ∀ n < N, c n = i →
      f n ≤ t ∧ ∃ m < N, c n = c m ∧ t = f m := by
    let S := (range N).filter (fun n => c n = i)
    by_cases hs : S.Nonempty
    · obtain ⟨m,hm,hm'⟩ := exists_max_image S f hs
      have hmN := mem_range.mp (mem_filter.mp hm).1
      exact ⟨f m, hf m hmN, fun n hn he =>
        ⟨hm' _ (mem_filter.mpr ⟨mem_range.mpr hn,he⟩), m, hmN,
          he.trans (mem_filter.mp hm).2.symm, rfl⟩⟩
    · exact ⟨0,by norm_num, fun n hn he =>
        (hs ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,he⟩⟩).elim⟩
  choose w hw hw' using h
  exact ⟨w,hw,fun n hn => hw' (c n) n hn rfl⟩

private theorem compare_cells [Fintype ι] [DecidableEq ι] (b : Fin p)
    (c : ℕ → ι) (f B : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1)
    (hc : ∀ n < N, ∀ m < N, c n = c m → f m - f n ≤ B n)
    (hv : variation N c b ≤ τ) :
    error N f b ≤ τ + (𝔼 n ∈ range N, B n) := by
  obtain ⟨w,hw,h⟩ := majorant c f hf
  have hu : (𝔼 i ∈ range (length N b), f (b.val+p*i)) ≤
      𝔼 i ∈ range (length N b), w (c (b.val+p*i)) :=
    expect_le_expect fun i hi => (h _ (lt_length.mp (mem_range.mp hi))).1
  have ht : (𝔼 n ∈ range N, w (c n)) - (𝔼 n ∈ range N, f n) ≤
      𝔼 n ∈ range N, B n := by
    rw [← expect_sub_distrib]
    refine expect_le_expect fun n hn => ?_
    obtain ⟨m,hm,he,hf⟩ := (h n (mem_range.mp hn)).2
    rw [hf]
    exact hc n (mem_range.mp hn) m hm he
  have hw' := (abs_le.mp ((error_weighted N c b w hw).trans hv)).2
  unfold error at hw' ⊢
  linarith only [hu,ht,hw']

/-- Deterministic cost of the mesh, trajectory cover, and endpoints. -/
def approximation (N Q J : ℕ) (r : ℝ) : ℝ :=
  Q * (1/(J : ℝ) + r) + 2*(Q * (1/(J : ℝ) + 1/(N : ℝ)))

variable {d : X → X → ℝ} {traj : ℕ → X} {y : ℕ → ι}

private theorem allowed_compare [Fintype ι] [DecidableEq ι]
    (hN : 0 < N) (hJ : 0 < J) (hr : 0 ≤ r) (cov : Cover N d traj y r)
    (b : Fin p) (hv : ∀ a : Fin Q, variation N (key N hJ y a) b ≤ τ)
    {F : ℕ → X → ℂ} (hF : Allowed N Q d F) :
    error N (fun n => (F n (traj n)).re) b ≤ τ + approximation N Q J r := by
  obtain ⟨hf, q, hq, hq', c, hc, hL⟩ := hF
  let a : Fin Q := ⟨q-1, by omega⟩
  have ha : a.val + 1 = q := Nat.sub_add_cancel hq
  let f := fun n => (F n (traj n)).re
  have hf' (n : ℕ) (hn : n < N) : |f n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf n hn _)
  let A := Q * (1/(J : ℝ) + r)
  let B (n : ℕ) := A + 2 * (if grid N hJ n ∈ boundaries N hJ c then (1:ℝ) else 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB (n : ℕ) (hn : n < N) (m : ℕ) (hm : m < N)
      (he : key N hJ y a n = key N hJ y a m) : f m - f n ≤ B n := by
    unfold B
    split
    next =>
      linarith only [hA, (abs_le.mp (hf' n hn)).1, (abs_le.mp (hf' m hm)).2]
    next hg =>
      obtain ⟨hy,ht⟩ := Prod.mk.inj he
      obtain ⟨hmesh,hr'⟩ := Prod.mk.inj ht
      have hq' : n % q = m % q := by
        rw [← ha]
        exact congrArg Fin.val hr'
      have he' := agree_off_boundaries hJ c hc hn hm hmesh hg
      rw [mul_zero,add_zero]
      calc
        _ ≤ ‖F m (traj m) - F n (traj n)‖ :=
          Complex.re_le_norm (F m (traj m) - F n (traj n))
        _ ≤ _ := (hL m hm n hn he'.symm hq'.symm _ _).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (grid_width hJ hm hn hmesh.symm) (cov m hm n hn hy.symm))
            (Nat.cast_nonneg _))
  apply (compare_cells b _ f B hf' hB (hv a)).trans
  apply add_le_add le_rfl
  unfold B
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hN.ne'), ← mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (boundary_mass hN hJ c) (by norm_num))

/-- A simple upper bound on the total exceptional fraction. -/
def price (P N Q J C : ℕ) (τ : ℝ) : ℝ :=
  Q * ((C * ((J : ℝ)*Q)) * cost P N τ)

/-- A single set of exceptional lines works for all the test families.
Only the trajectory and the mesh are fixed in advance. -/
theorem comparison [Fintype ι] (hN : 0 < N) (hPN : 2*P ≤ N)
    (hJ : 0 < J) (hτ : 0 < τ) (hr : 0 ≤ r) (cov : Cover N d traj y r) (Q : ℕ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ price P N Q J (Fintype.card ι) τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + (τ + approximation N Q J r) := by
  classical
  obtain ⟨E,he,hgood⟩ := simultaneous hN hPN (key (Q := Q) N hJ y) hτ
  refine ⟨E, ?_, fun p b hb F hF => ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, price] using he
  · have hu := allowed_compare hN hJ hr cov b (hgood p b hb) hF
    unfold error at hu
    exact (sub_le_iff_le_add'.mp hu)

theorem approximation_le (hJ : 0 < J) (hJN : J ≤ N)
    (hmesh : 20*(Q : ℝ) ≤ ε*J) (hr : 4*Q*r ≤ ε) :
    approximation N Q J r ≤ ε/2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hm : 20 * (Q * (1/(J : ℝ))) ≤ ε := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ hJ']
    exact hmesh
  have ht := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hJ' (Nat.cast_le.mpr hJN)) (Nat.cast_nonneg Q)
  unfold approximation
  linarith only [hm,hr,ht]

/-- Base case of the local-to-global lift argument. When the kernel has
dimension zero, the fixed trajectory is the unique lift and every local
lift is its restriction. The inverse tolerance is 1/ε. -/
theorem zero_kernel [Fintype ι] (hPN : 2*P ≤ N) (hε : 0 < ε)
    (hJ : 0 < J) (hJN : J ≤ N) (hmesh : 20*(Q : ℝ) ≤ ε*J)
    (hr : 0 ≤ r) (hd : 4*Q*r ≤ ε) (cov : Cover N d traj y r)
    (hcost : price P N Q J (Fintype.card ι) (ε/2) ≤ ε) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ ε ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + ε := by
  obtain ⟨E,he,h⟩ := comparison (hJ.trans_le hJN) hPN hJ (half_pos hε) hr cov Q
  exact ⟨E, he.trans hcost, fun p b hb F hF =>
    (h p b hb F hF).trans (add_le_add le_rfl
      ((add_le_add le_rfl (approximation_le hJ hJN hmesh hd)).trans_eq (add_halves _)))⟩

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Budget
/-! # Exceptional fraction in terms of the original lengths

The prime count is supplied by the elementary dyadic lower bound.
All constants and numerical size hypotheses are explicit.
-/

noncomputable section

noncomputable section
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {P N Q J H H₀ C : ℕ} {T : ℝ}

private theorem card_pos (hP : 200^4 ≤ P) : (0 : ℝ) < (primes P).card := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hc := Sieve.prime_count hP
  by_contra! h
  have he := le_antisymm h (Nat.cast_nonneg _)
  rw [he, mul_zero] at hc
  exact hp.not_ge hc

/-- The large sieve contribution per cell has order
log P / P + log P / H before thresholding. -/
theorem cost_bound (hP : 200^4 ≤ P) (hH : 0 < H) (hT : 0 < T) :
    cost P (P*H) (T⁻¹/2) ≤
      8192*T^2 * (Real.log P / P + Real.log P / H) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hc := card_pos hP
  have h₁ : 1/((primes P).card : ℝ) ≤ 8*Real.log P/P := by
    rw [div_le_div_iff₀ hc hp, one_mul]
    exact Sieve.prime_count hP
  have h₂ : (0:ℝ) ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  calc
    _ = ((512 + 1024 * ((P : ℝ)/H)) * T^2) * (1/((primes P).card : ℝ)) := by
      rw [cost, Nat.cast_mul]
      field_simp
      ring
    _ ≤ ((512 + 1024 * ((P : ℝ)/H)) * T^2) * (8*Real.log P/P) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg hh.le h₂]

theorem price_bound (hP : 200^4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) (Q J C : ℕ) :
    price P (P*H) Q J C (T⁻¹/2) ≤
      16384 * (Q : ℝ)^2 * J * C * T^2 * Real.log P / H₀ := by
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1:ℝ) ≤ P)
  have h₀' : (0:ℝ) < H₀ := by exact_mod_cast h₀
  have h₁ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hp)
  have h₂ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hh)
  have hc := (cost_bound hP (h₀.trans_le hh) hT).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
  unfold price
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ C * ((J:ℝ)*Q)))
      (Nat.cast_nonneg Q)).trans_eq (by ring)

theorem price_small (hP : 200^4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) {C' : ℝ} (hC : (C : ℝ) ≤ C')
    (hs : 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀) :
    price P (P*H) Q J C (T⁻¹/2) ≤ T⁻¹ := by
  apply (price_bound hP h₀ hp hh hT Q J C).trans
  rw [← one_div, div_le_div_iff₀ (by positivity) hT, one_mul]
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1:ℝ) ≤ P)
  apply le_trans _ hs
  rw [mul_right_comm _ (Real.log P), mul_assoc _ (T^2) T, ← pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
      (by positivity)) hl

/-- Sufficient numerical room when the trajectory has at most C cells
of diameter 1/(4QT). -/
def Room (P H₀ Q : ℕ) (C T : ℝ) : Prop :=
  524288 * (Q : ℝ)^3 * C * T^4 * Real.log P ≤ H₀

private theorem mesh_room (hP : 200^4 ≤ P) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    {C' : ℝ} (hC : 1 ≤ C') (hs : Room P H₀ Q C' T) :
    let J := ⌈20*(Q : ℝ)*T⌉₊
    J ≤ H₀ ∧ 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀ := by
  let J := ⌈20*(Q : ℝ)*T⌉₊
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hc : 0 < C' := zero_lt_one.trans_le hC
  have hl : 1 ≤ Real.log P := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < P by omega))).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ P by omega))
  have hu : (J : ℝ) ≤ 32*Q*T := by
    have hu' : (J : ℝ) < 20*Q*T+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu',one_le_mul_of_one_le_of_one_le hq hT]
  have he : 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀ := by
    apply le_trans _ hs
    calc
      _ ≤ 16384 * (Q : ℝ)^2 * (32*Q*T) * C' * T^3 * Real.log P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
            hc.le) (by positivity)) (zero_le_one.trans hl)
      _ = _ := by ring
  have h₁ : 1 ≤ 16384 * (Q : ℝ)^2 * C' * T^3 * Real.log P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)) hC)
      (one_le_pow₀ hT)) hl
  have hj : (J : ℝ) ≤ H₀ := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J)]
  exact ⟨Nat.cast_le.mp hj,he⟩

/-- The comparison statement for all admissible tests on a fixed path. -/
def Uniform {X : Type*} (P N Q : ℕ) (T : ℝ) (d : X → X → ℝ) (traj : ℕ → X) : Prop :=
  ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ T⁻¹ ∧
    ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
      (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
        (𝔼 n ∈ range N, (F n (traj n)).re) + T⁻¹

theorem uniform_of_cover {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {traj : ℕ → X}
    {y : ℕ → ι} {C' : ℝ} (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hC : (Fintype.card ι : ℝ) ≤ C')
    (hs : Room P H₀ Q C' T)
    (cov : Cover (P*H) d traj y (1/(4*(Q : ℝ)*T))) :
    Uniform P (P*H) Q T d traj := by
  let J := ⌈20*(Q : ℝ)*T⌉₊
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hC₀ : 1 ≤ C' := by
    have : Nonempty ι := ⟨y 0⟩
    exact le_trans (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)) hC
  obtain ⟨hJ,hb⟩ := mesh_room hP hQ hT hC₀ hs
  have h₁ : 2*P ≤ P*H := (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (h₀.trans hh))
  have h₂ : J ≤ P*H := hJ.trans (hp.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h₁))
  have hmesh : 20*(Q : ℝ) ≤ T⁻¹*J := by
    rw [inv_mul_eq_div, le_div_iff₀ ht]
    exact Nat.le_ceil _
  exact zero_kernel h₁ (inv_pos.mpr ht) hj h₂ hmesh (by positivity)
    (by field_simp; exact le_rfl) cov (price_small hP (by omega) hp hh ht hC hb)

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Bounds
/-! # A single enlargement for the large sieve budget

When Q and the inverse tolerance are bounded by exp u, the log of the
required base length is bounded by a fixed polynomial in u. The prime
band only enters through its logarithm.
-/

noncomputable section

noncomputable section
open Real
namespace Chowla.LocalSieve

variable {u T : ℝ} {D H₀ Q P : ℕ}

theorem radius_bound (hu : 0 ≤ u) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u)
    (ht' : 0 ≤ T) : 8*(Q:ℝ)*T ≤ exp ((u+2)^3) := by
  calc
    _ ≤ exp 8 * exp u * exp u :=
      mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp 8]) hq
        (Nat.cast_nonneg _) (exp_pos _).le) ht ht' (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hu,sq_nonneg u,pow_nonneg hu 3]

private theorem enlarge (hu : 0 ≤ u) (hD : 2 ≤ D) :
    2 * (524288 + 7*u + (u+D)^D) ≤ (u + (D+10 : ℕ))^(D+10) := by
  let w := u + (D+10 : ℕ)
  have hw : 10 ≤ w := by unfold w; push_cast; linarith only [hu,Nat.cast_nonneg D (α := ℝ)]
  have hw' : 1 ≤ w := by linarith only [hw]
  have h₁ : 1 ≤ w^D := one_le_pow₀ hw'
  have h₂ : u ≤ w^D :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (D+10))).trans
      (le_self_pow₀ hw' (by omega))
  have h₃ : (u+D)^D ≤ w^D :=
    pow_le_pow_left₀ (by positivity)
      (by unfold w; push_cast; linarith) _
  have h₄ : 2000000 ≤ w^10 :=
    (by norm_num : (2000000:ℝ) ≤ 10^10).trans (pow_le_pow_left₀ (by norm_num) hw _)
  change _ ≤ w^(D+10)
  rw [pow_add]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁)]

theorem room_of_power (hu : 0 ≤ u) (hD : 2 ≤ D)
    (h₀ : 1 ≤ H₀) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u) (ht' : 0 ≤ T)
    (hl : log P ≤ (H₀:ℝ)^(1/5:ℝ))
    (hsize : exp ((u + (D+10 : ℕ))^(D+10)) ≤ H₀) :
    Room P H₀ Q (exp ((u+D)^D)) T := by
  let A := 524288*(Q:ℝ)^3 * exp ((u+D)^D) * T^4
  have hA : A ≤ exp (524288 + 7*u + (u+D)^D) := by
    have hnum : 524288 ≤ exp (524288 : ℝ) := by linarith only [add_one_le_exp 524288]
    calc
      _ ≤ exp 524288 * (exp u)^3 * exp ((u+D)^D) * (exp u)^4 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hnum (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity)
              (exp_pos _).le) (exp_pos _).le)
          (pow_le_pow_left₀ ht' ht _) (by positivity) (by positivity)
      _ = _ := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
  have hsq : A^2 ≤ (H₀:ℝ) := by
    apply (pow_le_pow_left₀ (by unfold A; positivity) hA 2).trans
    rw [← exp_nat_mul, Nat.cast_ofNat]
    exact (exp_le_exp.mpr (enlarge hu hD)).trans hsize
  have hlog : log P ≤ √(H₀:ℝ) := by
    rw [sqrt_eq_rpow]
    exact hl.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast h₀) (by norm_num))
  have hA' : 0 ≤ A := by unfold A; positivity
  have hroot : A ≤ √(H₀:ℝ) := (le_sqrt hA' (Nat.cast_nonneg _)).mpr hsq
  exact ((mul_le_mul_of_nonneg_left hlog hA').trans
    (mul_le_mul_of_nonneg_right hroot (sqrt_nonneg _))).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))

end Chowla.LocalSieve
end
end

-- Chowla.LocalLift.Families
/-! # Changing an allowed family

The two constructions are a time-dependent pullback (periodic right
factor and smooth left factor) and descent of a fibre-constant family
to a quotient. Neither construction adds any break points.
-/

noncomputable section
noncomputable section

namespace Chowla.LocalLift

open LocalSieve

variable {X Y : Type*} {N Q Q' r K : ℕ} {d : X → X → ℝ} {e : Y → Y → ℝ}
  {F : ℕ → X → ℂ}

private lemma recode (h : Q ≤ Q') (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) :
    ∃ c' : ℕ → Fin Q', (∀ i, (c' ⁻¹' {i}).OrdConnected) ∧
      ∀ n m, c' n = c' m → c n = c m := by
  let c' (n : ℕ) := (c n).castLE h
  have hinj : ∀ n m, c' n = c' m → c n = c m :=
    fun _ _ he => Fin.ext (congrArg (fun z : Fin Q' => z.val) he)
  refine ⟨c',fun i => ⟨?_⟩,hinj⟩
  intro n hn m hm k hk
  have eq : c n = c m := hinj n m (Eq.trans hn (Eq.symm hm))
  have hh : c k = c m := (hc (c m)).out (show c n = c m from eq) rfl hk
  change (c k).castLE h = i
  rw [hh]
  exact hm

/-- Uniform distortion on any fixed residue, measured on the original
real-parameter scale. No continuity is needed across different residues. -/
def Distortion (N r K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ)
    (φ : ℕ → Y → X) : Prop :=
  ∀ n < N, ∀ m < N, n % r = m % r → ∀ x y,
    d (φ n x) (φ m y) ≤ K * (|(n : ℝ) / N - (m : ℝ) / N| + e x y)

theorem pullback (hF : Allowed N Q d F) (φ : ℕ → Y → X)
    (hr : 0 < r) (he : ∀ x y, 0 ≤ e x y) (hφ : Distortion N r K d e φ)
    (hsize : Q * r ≤ Q') (hLip : Q * (K+1) ≤ Q') :
    Allowed N Q' e (fun n x => F n (φ n x)) := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q hr).trans hsize
  obtain ⟨c',hc',hEq⟩ := recode hQQ c hc
  refine ⟨fun n hn x => hu n hn _, q*r, Nat.mul_pos hq hr,
    (Nat.mul_le_mul_right r hqQ).trans hsize,c',hc',?_⟩
  intro n hn m hm hnm hres x y
  have hqr : n % q = m % q := Nat.ModEq.of_dvd (dvd_mul_right _ _) hres
  have hrr : n % r = m % r := Nat.ModEq.of_dvd (dvd_mul_left _ _) hres
  refine (h n hn m hm (hEq n m hnm) hqr (φ n x) (φ m y)).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have ht : (Q:ℝ) * (K+1) ≤ Q' := by exact_mod_cast hLip
  calc
    _ ≤ (Q:ℝ) * ((K+1) * (u + e x y)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hd : d (φ n x) (φ m y) ≤ K * (u + e x y) := hφ n hn m hm hrr x y
      change u + _ ≤ _
      linarith only [hd, he x y]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (add_nonneg (abs_nonneg _) (he x y))

theorem enlarge (hF : Allowed N Q d F) (he : ∀ x y, 0 ≤ d x y)
    (hQ : Q ≤ Q') : Allowed N Q' d F := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  obtain ⟨c',hc',hEq⟩ := recode hQ c hc
  refine ⟨hu,q,hq,hqQ.trans hQ,c',hc',?_⟩
  intro n hn m hm hnm hres x y
  exact (h n hn m hm (hEq n m hnm) hres x y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) (add_nonneg (abs_nonneg _) (he x y)))

/-- Quantitative lifting of two nearby points. The representatives
may depend on both points and an arbitrary positive slack. -/
def QuotientMetric (K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ) (π : X → Y) : Prop :=
  ∀ x y, ∀ δ : ℝ, 0 < δ → ∃ a b, π a = x ∧ π b = y ∧ d a b ≤ K * e x y + δ

theorem quotient (π : X → Y) (G : ℕ → Y → ℂ)
    (hF : Allowed N Q d F) (hag : ∀ n < N, ∀ x, G n (π x) = F n x)
    (hd : QuotientMetric K d e π) (he : ∀ x y, 0 ≤ e x y)
    (hLip : Q * (K+1) ≤ Q') :
    Allowed N Q' e G := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q (Nat.succ_pos K)).trans hLip
  obtain ⟨c',hc',hEq⟩ := recode hQQ c hc
  refine ⟨?_,q,hq,hqQ.trans hQQ,c',hc',?_⟩
  · intro n hn x
    obtain ⟨a,_,rfl,_,_⟩ := hd x x 1 zero_lt_one
    rw [hag _ hn]
    exact hu _ hn _
  intro n hn m hm hnm hres x y
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (hq.trans_le hqQ)
  have ht : (Q:ℝ) * (K+1) ≤ Q' := by exact_mod_cast hLip
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨a,b,rfl,rfl,hab⟩ := hd x y (δ / Q) (div_pos hδ hQ)
  rw [hag _ hn, hag _ hm]
  refine (h n hn m hm (hEq n m hnm) hres a b).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have hu₀ : 0 ≤ u := abs_nonneg _
  calc
    _ ≤ (Q:ℝ) * ((K+1) * (u + e (π a) (π b)) + δ / Q) := by
      refine mul_le_mul_of_nonneg_left ?_ hQ.le
      change u + _ ≤ _
      linarith only [hab, he (π a) (π b), mul_nonneg (Nat.cast_nonneg K) hu₀]
    _ ≤ _ := by
      rw [mul_add, mul_div_cancel₀ _ hQ.ne', ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (add_nonneg hu₀ (he _ _))) le_rfl

end Chowla.LocalLift
end
end

-- Chowla.Vertical.Fibre
/-! # A long subprogression with a large mean -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Vertical

/-- Retaining half of a bounded mean costs at most the reciprocal
of the number of cells times one quarter of that mean. -/
theorem dense_fibre {Ω K : Type*} [Fintype K] [DecidableEq K] {S : Finset Ω}
    (hs : S.Nonempty) (c : Ω → K) (g : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i ∈ S, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ S, g i) :
    ∃ k : K, let U := S.filter (fun i => c i = k)
      U.Nonempty ∧ δ * S.card ≤ 4 * (Fintype.card K:ℝ) * U.card ∧
      δ/2 ≤ 𝔼 i ∈ U, g i := by
  have hS : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hK : Nonempty K := ⟨c hs.choose⟩
  have hk : (0:ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_eq_sum_div_card, le_div_iff₀ hS] at havg
  let t := (δ * S.card / 2) / Fintype.card K
  have ht : 0 < t := by unfold t; positivity
  have hmap : ∀ i ∈ S, c i ∈ univ := fun _ _ => mem_univ _
  have hsum : (∑ _k : K, t) ≤
      ∑ k : K, ∑ i ∈ S.filter (fun i => c i = k), (g i - δ/2) := by
    rw [sum_fiberwise_of_maps_to hmap, sum_const, card_univ, nsmul_eq_mul,
      show (Fintype.card K:ℝ)*t = δ*S.card/2 from mul_div_cancel₀ _ hk.ne',
      sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨k,_,h⟩ := exists_le_of_sum_le univ_nonempty hsum
  let U := S.filter (fun i => c i = k)
  change t ≤ ∑ i ∈ U, (g i - δ/2) at h
  have hu : t ≤ (U.card:ℝ)*2 := calc
    t ≤ _ := h
    _ ≤ ∑ _i ∈ U, (2:ℝ) := sum_le_sum fun i hi =>
      (sub_le_self _ (by positivity)).trans (hg i (mem_filter.mp hi).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp : (0:ℝ) < U.card := by linarith
  refine ⟨k,card_pos.mp (Nat.cast_pos.mp hp),?_,?_⟩
  · unfold t at hu
    linarith only [(div_le_iff₀ hk).mp hu]
  · rw [expect_eq_sum_div_card, le_div_iff₀ hp]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h,ht]

/-- An interval inside a fixed residue class has no holes on that class. -/
theorem progression_of_mid {S : Finset ℕ} {q : ℕ} (hs : S.Nonempty) (hq : 0 < q)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i % q = j % q)
    (hm : ∀ i ∈ S, ∀ j ∈ S, ∀ t, i ≤ t → t ≤ j → t % q = i % q → t ∈ S) :
    ∃ a M : ℕ, 0 < M ∧ S = (range M).image (fun t => a + q*t) := by
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := S.min'_mem hs
  have hb : b ∈ S := S.max'_mem hs
  have hab : a ≤ b := S.min'_le _ hb
  refine ⟨a,(b-a)/q+1, Nat.succ_pos _, ?_⟩
  ext i
  constructor
  · intro hi
    have hai : a ≤ i := S.min'_le _ hi
    have hib : i ≤ b := S.le_max' _ hi
    have hd : q ∣ i - a := (Nat.modEq_iff_dvd' hai).mp (hc a ha i hi)
    refine mem_image.mpr ⟨(i-a)/q, mem_range.mpr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hib a))
    · exact (congrArg (a+·) (Nat.mul_div_cancel' hd)).trans (Nat.add_sub_of_le hai)
  · intro hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    have htb : q*t ≤ b-a := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ (mem_range.mp ht))
    exact hm a ha b hb _ (Nat.le_add_right _ _) (by omega) (Nat.add_mul_mod_self_left ..)

theorem ap_injective {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Function.Injective (fun i : ℕ => a + q*i) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)

end Chowla.Vertical
end
end

-- Chowla.Vertical.Progression
/-! # Freezing the arithmetic, interval and residue parameters -/

noncomputable section
noncomputable section
open Finset Chowla.LocalSieve Chowla.Minimax
open scoped BigOperators
namespace Chowla.Vertical

variable {N J Q p q : ℕ} (b : Fin p) (hJ : 0 < J) (hq : 0 < q) (c : ℕ → Fin Q)

/-- Subdivide the local indices themselves into residue classes.
This also fixes the global residue and does not require that p be prime. -/
def cell (i : ℕ) : Fin Q × Fin J × Fin q :=
  (c (b.val + p*i), grid N hJ (b.val+p*i), ⟨i % q, Nat.mod_lt i hq⟩)

theorem cell_middle (hc : ∀ d, (c ⁻¹' {d}).OrdConnected) {i j m : ℕ}
    (hj : j < length N b) (he : cell (N:=N) b hJ hq c i = cell (N:=N) b hJ hq c j)
    (hi : i ≤ m) (hm : m ≤ j) (hr : m % q = i % q) :
    cell (N:=N) b hJ hq c m = cell (N:=N) b hJ hq c i := by
  have hn := lt_length.mp hj
  have h₁ := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) b.val
  have h₂ := Nat.add_le_add_left (Nat.mul_le_mul_left p hm) b.val
  have ha : b.val+p*m < N := h₂.trans_lt hn
  have hb : b.val+p*i < N := h₁.trans_lt ha
  simp only [cell, Prod.mk.injEq] at he ⊢
  refine ⟨?_,Fin.ext ?_, Fin.ext hr⟩
  · exact (hc _).out (show b.val+p*i ∈ c ⁻¹' {c (b.val+p*i)} from rfl)
      (show b.val+p*j ∈ c ⁻¹' {c (b.val+p*i)} from he.1.symm) ⟨h₁,h₂⟩
  · have hh := congrArg Fin.val he.2.1
    rw [grid_val hJ hb, grid_val hJ hn] at hh
    rw [grid_val hJ ha, grid_val hJ hb]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right _ h₂)).trans_eq hh.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h₁))

theorem cell_progression (hc : ∀ d, (c ⁻¹' {d}).OrdConnected)
    (hp : 0 < length N b) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i < length N b, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ range (length N b), g i) :
    ∃ a M : ℕ, 0 < M ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a+q*t < length N b ∧
        cell (N:=N) b hJ hq c (a+q*t) = cell (N:=N) b hJ hq c a) ∧
      δ/2 ≤ 𝔼 t ∈ range M, g (a+q*t) := by
  let e := cell (N:=N) b hJ hq c
  obtain ⟨k,hk,hu,hv⟩ := dense_fibre (nonempty_range_iff.mpr hp.ne') e g hδ
    (fun i hi => hg i (mem_range.mp hi)) havg
  let S := (range (length N b)).filter (fun i => e i = k)
  have hsame (i) (hi : i ∈ S) (j) (hj : j ∈ S) : e i = e j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hres (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i % q = j % q :=
    congrArg (fun e : Fin Q × Fin J × Fin q => e.2.2.val) (hsame i hi j hj)
  have hmid (i) (hi : i ∈ S) (j) (hj : j ∈ S) (t) (h₁ : i ≤ t)
      (h₂ : t ≤ j) (h₃ : t % q = i % q) : t ∈ S := by
    have hj' := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hj'), ?_⟩
    exact (cell_middle b hJ hq c hc hj' (hsame i hi j hj) h₁ h₂ h₃).trans (mem_filter.mp hi).2
  obtain ⟨a,M,hM,he⟩ := progression_of_mid hk hq hres hmid
  have hs (t : ℕ) (ht : t < M) : a+q*t ∈ S :=
    by
      unfold S
      rw [he]
      exact mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  refine ⟨a,M,hM,?_,?_,?_⟩
  · rw [he, card_image_of_injective _ (ap_injective hq a)] at hu
    simp only [card_range, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hu
    convert hu using 1
    ring
  · intro t ht
    have ha : a ∈ S := by simpa using hs 0 hM
    exact ⟨mem_range.mp (mem_filter.mp (hs t ht)).1, hsame _ (hs t ht) _ ha⟩
  · rwa [he, expect_image (ap_injective hq a).injOn] at hv

end Chowla.Vertical
end
end
