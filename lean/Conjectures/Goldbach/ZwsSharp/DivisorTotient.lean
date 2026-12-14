import Conjectures.Goldbach.ZwsSharp.LargeSieveBilinear
import Conjectures.Goldbach.ZwsSharp.Liouville
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: DivisorParseval, DivisorDyadic, DivisorBlock, DivisorTotient. Grouped and scoped for this proof. -/
/- DivisorParseval.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
variable {q : ℕ} [NeZero q]

theorem residue_delta (χ ψ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, χ a * conj (ψ a)) = if χ = ψ then (q.totient:ℂ) else 0 := by
  simp_rw [conj_char, ← MulChar.mul_apply]
  split
  · next h =>
    rw [h, mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · next h => exact MulChar.sum_eq_zero_of_ne_one (mt mul_inv_eq_one.mp h)

def synthesis (S : Finset (DirichletCharacter ℂ q)) (b : DirichletCharacter ℂ q → ℂ)
    (a : ZMod q) : ℂ := ∑ χ ∈ S, b χ * χ a

theorem synthesis_parseval (S : Finset (DirichletCharacter ℂ q))
    (b : DirichletCharacter ℂ q → ℂ) :
    ∑ a : ZMod q, ‖synthesis S b a‖ ^ 2 = (q.totient:ℝ) * ∑ χ ∈ S, ‖b χ‖^2 := by
  have he (a : ZMod q) :
      ((‖synthesis S b a‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ ∈ S, ∑ ψ ∈ S, χ a * conj (ψ a) * (b χ * conj (b ψ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, synthesis, map_sum, sum_mul]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun χ hχ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, residue_delta]
  simp [ite_mul, hχ, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem block_fiber (D : ℕ) (a : ZMod q) :
    (((Ico D (2*D)).filter (fun d : ℕ => (d : ZMod q) = a)).card : ℝ) ≤ 1 + (D:ℝ)/q := by
  have hcard : ((Ico D (2*D)).filter (fun d : ℕ => (d : ZMod q) = a)).card ≤ D/q + 1 := by
    rw [← card_range (D/q+1)]
    apply card_le_card_of_injOn (fun d => (d-D)/q)
    · intro d hd
      have h := mem_Ico.mp (mem_filter.mp hd).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro x hx y hy hxy
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx
      obtain ⟨hy,hya⟩ := mem_filter.mp hy
      have he : ((x-D : ℕ) : ZMod q) = ((y-D : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (mem_Ico.mp hx).1, Nat.cast_sub (mem_Ico.mp hy).1, hxa, hya]
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      have hsub : x-D = y-D := by
        change (x-D)/q = (y-D)/q at hxy
        calc
          _ = (x-D) % q + q*((x-D)/q) := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [hv, hxy, Nat.mod_add_div]
      have h₁ := (mem_Ico.mp hx).1
      have h₂ := (mem_Ico.mp hy).1
      omega
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  exact (le_div_iff₀ (by exact_mod_cast NeZero.pos q)).mpr (by
    exact_mod_cast Nat.div_mul_le_self D q)

theorem block_sampling (D : ℕ) (F : ZMod q → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ d ∈ Ico D (2*D), F d ≤ (1 + (D:ℝ)/q) * ∑ a : ZMod q, F a := by
  rw [← sum_fiberwise _ (fun d : ℕ => (d:ZMod q)), mul_sum]
  refine sum_le_sum fun a _ => ?_
  have he : (∑ d ∈ Ico D (2*D) with (Nat.cast d:ZMod q) = a, F d) =
      ∑ d ∈ Ico D (2*D) with (Nat.cast d:ZMod q) = a, F a := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [he, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (block_fiber D a) (hF a)

def divisorValue (S : Finset (DirichletCharacter ℂ q)) (N : ℕ)
    (b : DirichletCharacter ℂ q → ℂ) (d : ℕ) : ℂ :=
  synthesis S (fun χ => conj (χ N) * b χ) d / q.totient

theorem dParseval (S : Finset (DirichletCharacter ℂ q)) (N D : ℕ)
    (b : DirichletCharacter ℂ q → ℂ) :
    ∑ d ∈ Ico D (2*D) with d.Coprime q, ‖divisorValue S N b d‖ ^ 2 ≤
      (1 + (D:ℝ)/q) / q.totient * ∑ χ ∈ S, ‖b χ‖ ^ 2 := by
  let F := synthesis S (fun χ => conj (χ N) * b χ)
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have he (d : ℕ) : ‖divisorValue S N b d‖ ^ 2 = ‖F d‖^2 / (q.totient:ℝ)^2 := by
    simp [divisorValue, F, div_pow]
  have hc : ∑ χ ∈ S, ‖conj (χ N) * b χ‖ ^ 2 ≤ ∑ χ ∈ S, ‖b χ‖ ^ 2 := by
    apply sum_le_sum
    intro χ _
    rw [norm_mul, RCLike.norm_conj]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) _
  simp_rw [he]
  rw [← Finset.sum_div]
  have hb := block_sampling D (fun a => ‖F a‖^2) (fun _ => sq_nonneg _)
  have hfull := (Finset.sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun d => d.Coprime q) (Ico D (2*D))) (fun _ _ _ => sq_nonneg _)).trans hb
  unfold F at hfull
  rw [synthesis_parseval] at hfull
  apply le_trans (div_le_div_of_nonneg_right hfull (by positivity))
  calc
    _ = (1 + (D:ℝ)/q) / q.totient * ∑ χ ∈ S, ‖conj (χ N) * b χ‖ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

def quotientCoeff (N : ℕ) (J : Finset ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ J with n.Coprime N, (ArithmeticFunction.liouville n : ℂ) * χ n

def primitiveQuotient {r : ℕ} (N h : ℕ) (J : Finset ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ J with n.Coprime (N*h), (ArithmeticFunction.liouville n : ℂ) * χ n

omit [NeZero q] in
theorem quotient_induced {r h : ℕ} (N : ℕ) (J : Finset ℕ)
    (ξ : DirichletCharacter ℂ r) (hq : q = r*h) :
    quotientCoeff N J (changeLevel (show r ∣ q from ⟨h,hq⟩) ξ) =
      primitiveQuotient N h J ξ := by
  unfold quotientCoeff primitiveQuotient
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [induced_nat ξ hq]
  split_ifs <;> simp_all [Nat.coprime_mul_iff_right]

def conductorBlock (q : ℕ) (C : Finset ℕ) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor ∈ C)

theorem quotient_block_norm (N : ℕ) (J C : Finset ℕ) :
    (∑ χ ∈ conductorBlock q C, ‖quotientCoeff N J χ‖^2) =
      ∑ r ∈ q.divisors.attach, if r.val ∈ C then
        ∑ ξ ∈ primitiveChars r.val, ‖primitiveQuotient N (q/r.val) J ξ‖^2 else 0 := by
  rw [conductorBlock, sum_filter, conductor_sum]
  refine sum_congr rfl fun r _ => ?_
  have hd := Nat.dvd_of_mem_divisors r.property
  have hq := (Nat.mul_div_cancel' hd).symm
  by_cases hc : r.val ∈ C
  · rw [ite_eq_left hc]
    refine sum_congr rfl fun ξ hξ => ?_
    have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
    rw [induced_conductor ξ hp hd, quotient_induced N J ξ hq, ite_eq_left hc]
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro ξ hξ
    have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
    rw [induced_conductor ξ hp hd, ite_eq_right hc]

theorem dParseval_quotient (N D : ℕ) (J C : Finset ℕ) :
    ∑ d ∈ Ico D (2*D) with d.Coprime q,
        ‖divisorValue (conductorBlock q C) N (quotientCoeff N J) d‖ ^ 2 ≤
      (1 + (D:ℝ)/q) / q.totient * ∑ r ∈ q.divisors.attach, if r.val ∈ C then
        ∑ ξ ∈ primitiveChars r.val, ‖primitiveQuotient N (q/r.val) J ξ‖^2 else 0 := by
  rw [← quotient_block_norm]
  exact dParseval _ _ _ _

omit [NeZero q] in
theorem divisor_additive (S : Finset (DirichletCharacter ℂ q)) (N d : ℕ)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    divisorValue S N (quotientCoeff N (Ico i j)) d +
    divisorValue S N (quotientCoeff N (Ico j k)) d =
    divisorValue S N (quotientCoeff N (Ico i k)) d := by
  have he (χ : DirichletCharacter ℂ q) :
      quotientCoeff N (Ico i j) χ + quotientCoeff N (Ico j k) χ =
        quotientCoeff N (Ico i k) χ := by
    simp only [quotientCoeff, sum_filter]
    exact sum_Ico_consecutive _ hij hjk
  simp only [divisorValue, synthesis, ← add_div, ← sum_add_distrib,
    ← add_mul, ← mul_add, he]

end SpectralChen.LargeSieve
end
end


/- DivisorDyadic.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical

def treeSum (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, a => f a (a+1)
  | k+1, a => f a (a+2^(k+1)) + treeSum f k a + treeSum f k (a+2^k)

theorem tree_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) (k a : ℕ) :
    0 ≤ treeSum f k a := by
  induction k generalizing a with
  | zero => exact hf _ _
  | succ k ih => rw [treeSum]; exact add_nonneg (add_nonneg (hf _ _) (ih _)) (ih _)

theorem tree_root {f : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) (k a : ℕ) :
    f a (a+2^k) ≤ treeSum f k a := by
  cases k with
  | zero => simp [treeSum]
  | succ k =>
    rw [treeSum]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (tree_nonneg hf _ _))
      (tree_nonneg hf _ _)

def Consecutive (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → F i j + F j k = F i k

def energy (F : ℕ → ℕ → ℂ) (i j : ℕ) : ℝ := ‖F i j‖ ^ 2

theorem energy_nonneg (F : ℕ → ℕ → ℂ) (i j : ℕ) : 0 ≤ energy F i j := sq_nonneg _

private theorem norm_pair {x y : ℂ} {L R t : ℝ} (ht : 0 < t)
    (hx : ‖x‖^2 ≤ L) (hy : ‖y‖^2 ≤ t * R) :
    ‖x+y‖^2 ≤ (t+1)*(L+R) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [sq_nonneg (t * ‖x‖ - ‖y‖),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ t*(t+1) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ t+1 by positivity)]

theorem tree_prefix {F : ℕ → ℕ → ℂ} (hf : Consecutive F) (k a n : ℕ)
    (ha : a ≤ n) (hn : n ≤ a+2^k) :
    energy F a n ≤ ((k:ℝ)+1)*treeSum (energy F) k a := by
  induction k generalizing a n with
  | zero =>
    rw [pow_zero] at hn
    rcases ha.eq_or_lt with h|h
    · have he := hf a a a le_rfl le_rfl
      have h0 : F a a = 0 := add_left_cancel (he.trans (add_zero _).symm)
      subst n
      simpa [energy, h0] using tree_nonneg (energy_nonneg F) 0 a
    · have : n = a+1 := by omega
      simp [this, treeSum]
  | succ k ih =>
    rw [treeSum, Nat.cast_succ]
    have hleft := tree_nonneg (energy_nonneg F) k a
    have hright := tree_nonneg (energy_nonneg F) k (a+2^k)
    have hroot := energy_nonneg F a (a+2^(k+1))
    by_cases h : n ≤ a+2^k
    · exact (ih a n ha h).trans (mul_le_mul (by linarith) (by linarith)
        hleft (by positivity))
    · rw [pow_succ] at hn
      have h' : a+2^k ≤ n := by omega
      have h'' := ih (a+2^k) n h' (by omega)
      unfold energy at h'' ⊢
      rw [← hf a (a+2^k) n (by omega) h']
      apply le_trans (norm_pair (by positivity : (0:ℝ) < k+1)
        (tree_root (energy_nonneg F) k a) h'')
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (le_add_of_nonneg_left hroot) _) (by positivity)

theorem tree_interval {F : ℕ → ℕ → ℂ} (hf : Consecutive F) (k a m n : ℕ)
    (ha : a ≤ m) (hm : m ≤ n) (hn : n ≤ a+2^k) :
    energy F m n ≤ 4*((k:ℝ)+1)*treeSum (energy F) k a := by
  have h₁ := tree_prefix hf k a n (ha.trans hm) hn
  have h₂ := tree_prefix hf k a m ha (hm.trans hn)
  have he : F m n = F a n - F a m := (eq_sub_iff_add_eq.mpr (by
    rw [add_comm, hf a m n ha hm]))
  unfold energy at h₁ h₂ ⊢
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [h₁, h₂, sq_nonneg (‖F a m‖ - ‖F a n‖)]

theorem tree_compare {f g : ℕ → ℕ → ℝ} (k a : ℕ)
    (hfg : ∀ i j, a ≤ i → i < j → j ≤ a + 2^k → f i j ≤ g i j) :
    treeSum f k a ≤ treeSum g k a := by
  induction k generalizing a with
  | zero => simpa [treeSum] using hfg a (a+1) le_rfl (by omega) (by simp)
  | succ k ih =>
    rw [treeSum, treeSum]
    refine add_le_add (add_le_add (hfg _ _ le_rfl (by simp) le_rfl) ?_) ?_
    · apply ih
      intro i j ha hij hj
      apply hfg i j ha hij
      rw [pow_succ]
      omega
    · apply ih
      intro i j ha hij hj
      apply hfg i j (by omega) hij
      rw [pow_succ]
      omega

theorem tree_sum_comm {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) (k a : ℕ) :
    (∑ i ∈ s, treeSum (f i) k a) = treeSum (fun x y => ∑ i ∈ s, f i x y) k a := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih => simp only [treeSum, sum_add_distrib, ih]

theorem tree_scale (c : ℝ) (f : ℕ → ℕ → ℝ) (k a : ℕ) :
    treeSum (fun x y => c * f x y) k a = c * treeSum f k a := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih => simp only [treeSum, ih, mul_add]

theorem tree_lengths (k a : ℕ) :
    treeSum (fun i j => (j:ℝ)-i) k a = (k+1:ℝ)*2^k := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih => rw [treeSum, ih, ih]; push_cast; rw [pow_succ]; ring

theorem tree_consolidation {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℂ)
    (hf : ∀ i ∈ s, Consecutive (F i)) (k a : ℕ) (m n : ι → ℕ)
    (hm : ∀ i ∈ s, a ≤ m i ∧ m i ≤ n i ∧ n i ≤ a+2^k)
    (C : ℝ) (hc : ∀ x y, a ≤ x → x < y → y ≤ a+2^k →
      ∑ i ∈ s, energy (F i) x y ≤ C*((y:ℝ)-x)) :
    ∑ i ∈ s, energy (F i) (m i) (n i) ≤ 4*((k:ℝ)+1)^2 * C * 2^k := by
  calc
    _ ≤ ∑ i ∈ s, 4*((k:ℝ)+1) * treeSum (energy (F i)) k a := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨ha,hmi,hni⟩ := hm i hi
      exact tree_interval (hf i hi) _ _ _ _ ha hmi hni
    _ = 4*((k:ℝ)+1) * treeSum (fun x y => ∑ i ∈ s, energy (F i) x y) k a := by
      rw [← mul_sum, tree_sum_comm s (fun i => energy (F i))]
    _ ≤ 4*((k:ℝ)+1) * treeSum (fun x y => C*((y:ℝ)-x)) k a :=
      mul_le_mul_of_nonneg_left (tree_compare k a hc) (by positivity)
    _ = _ := by rw [tree_scale C (fun i j => (j:ℝ)-i), tree_lengths]; ring

variable {q : ℕ} [NeZero q]

def blockKernel (q N : ℕ) (C : Finset ℕ) (d i j : ℕ) : ℂ :=
  divisorValue (conductorBlock q C) N (quotientCoeff N (Ico i j)) d

def blockMoment (q N : ℕ) (C : Finset ℕ) (i j : ℕ) : ℝ :=
  ∑ r ∈ q.divisors.attach, if r.val ∈ C then
    ∑ ξ ∈ primitiveChars r.val, ‖primitiveQuotient N (q/r.val) (Ico i j) ξ‖^2 else 0

theorem dParseval_moving (N D k a : ℕ) (C : Finset ℕ) (m n : ℕ → ℕ)
    (hm : ∀ d ∈ Ico D (2*D), d.Coprime q →
      a ≤ m d ∧ m d ≤ n d ∧ n d ≤ a+2^k) :
    ∑ d ∈ Ico D (2*D) with d.Coprime q, ‖blockKernel q N C d (m d) (n d)‖^2 ≤
      4*((k:ℝ)+1)*((1+(D:ℝ)/q)/q.totient) * treeSum (blockMoment q N C) k a := by
  let S := (Ico D (2*D)).filter (fun d : ℕ => d.Coprime q)
  let F := blockKernel q N C
  have hF (d : ℕ) : Consecutive (F d) := fun _ _ _ h₁ h₂ =>
    divisor_additive _ _ _ h₁ h₂
  let U := (1+(D:ℝ)/q)/q.totient
  have hc : treeSum (fun i j => ∑ d ∈ S, energy (F d) i j) k a ≤
      treeSum (fun i j => U * blockMoment q N C i j) k a := by
    exact tree_compare k a (fun i j _ _ _ => dParseval_quotient N D (Ico i j) C)
  rw [tree_scale] at hc
  calc
    _ ≤ ∑ d ∈ S, 4*((k:ℝ)+1) * treeSum (energy (F d)) k a := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hq⟩ := mem_filter.mp hd
      obtain ⟨ha,hm',hn⟩ := hm d hd hq
      exact tree_interval (hF d) _ _ _ _ ha hm' hn
    _ ≤ _ := by
      rw [← mul_sum, tree_sum_comm S (fun d => energy (F d)), mul_assoc (4*((k:ℝ)+1))]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

end SpectralChen.LargeSieve
end
end


/- DivisorBlock.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical

def liouvilleCoeff (N h n : ℕ) : ℂ :=
  if n.Coprime (N*h) then (ArithmeticFunction.liouville n : ℂ) else 0

theorem liouvilleCoeff_bound (N h n : ℕ) : ‖liouvilleCoeff N h n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [liouvilleCoeff, hn]
  simp [liouvilleCoeff, ArithmeticFunction.liouville_apply hn, norm_pow, apply_ite norm]
  split <;> norm_num

theorem quotient_twisted {r : ℕ} (N h : ℕ) (s : Finset ℕ) (χ : DirichletCharacter ℂ r) :
    primitiveQuotient N h s χ = twisted s (liouvilleCoeff N h) χ := by
  simp [primitiveQuotient, sum_filter, twisted, liouvilleCoeff, ite_mul]

def primitiveMoment (N h i j r : ℕ) : ℝ :=
  ∑ χ ∈ primitiveChars r, ‖primitiveQuotient N h (Ico i j) χ‖^2

theorem primitiveMoment_nonneg (N h i j r : ℕ) : 0 ≤ primitiveMoment N h i j r :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem primitiveMoment_bound (T : Finset ℕ+) {P M : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hT : ∀ r ∈ T, (r:ℕ) ≤ P) (N h : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M+1) :
    (∑ r ∈ T, ((r:ℕ):ℝ) / (r:ℕ).totient * primitiveMoment N h i j r) ≤
      ((P:ℝ)^2 + 4*Real.pi*M) * ((j:ℝ) - i) := by
  simp only [primitiveMoment, quotient_twisted]
  refine (multiplicative hP hT (Ico i j) (liouvilleCoeff N h) hM
    (fun n hn => by have := mem_Ico.mp hn; omega)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ Ico i j, (1:ℝ) := sum_le_sum fun n _ =>
      by simpa using pow_le_pow_left₀ (norm_nonneg _) (liouvilleCoeff_bound N h n) 2
    _ = _ := by simp [Nat.cast_sub hij]

abbrev DivisorPair := Σ q : ℕ+, {r // r ∈ (q:ℕ).divisors}

def splitPair (p : DivisorPair) : ℕ × ℕ+ :=
  ((p.1:ℕ) / p.2.val, ⟨p.2.val, Nat.pos_of_mem_divisors p.2.property⟩)

theorem recover_pair (p : DivisorPair) :
    ((splitPair p).2:ℕ) * (splitPair p).1 = (p.1:ℕ) :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors p.2.property)

theorem splitPair_injective : Function.Injective splitPair := by
  intro p p' he
  have hq : p.1 = p'.1 := PNat.coe_injective (by
    rw [← recover_pair p, ← recover_pair p', he])
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := p'
  change a = c at hq
  subst c
  have hd : b.val = d.val := congrArg (fun z : ℕ × ℕ+ => (z.2:ℕ)) he
  exact congrArg (Sigma.mk a) (Subtype.ext hd)

def levelPairs (Q T : Finset ℕ+) : Finset DivisorPair :=
  Q.sigma (fun q => (q:ℕ).divisors.attach.filter (fun d =>
    d.val ∈ T.image (fun r : ℕ+ => (r:ℕ))))

def coeffWeight (D q : ℕ) : ℝ := (1 + (D:ℝ)/q)/q.totient

def pairCost (N D i j : ℕ) (p : DivisorPair) : ℝ :=
  coeffWeight D p.1 * primitiveMoment N ((p.1:ℕ)/p.2.val) i j p.2.val

theorem sum_pairCost (Q T : Finset ℕ+) (N D i j : ℕ) :
    (∑ q ∈ Q, coeffWeight D q * blockMoment q N (T.image (fun r : ℕ+ => (r:ℕ))) i j) =
    ∑ p ∈ levelPairs Q T, pairCost N D i j p := by
  rw [levelPairs, sum_sigma]
  apply sum_congr rfl
  intro q _
  unfold blockMoment
  rw [← sum_filter, mul_sum]
  rfl

theorem splitPair_maps {Q T : Finset ℕ+} {p : DivisorPair} (hp : p ∈ levelPairs Q T) :
    (splitPair p).2 ∈ T := by
  obtain ⟨r,hr,he⟩ := mem_image.mp (mem_filter.mp (mem_sigma.mp hp).2).2
  have he' : r = (splitPair p).2 := PNat.coe_injective he
  rwa [← he']

theorem splitPair_bound {Q T : Finset ℕ+} {p : DivisorPair} (hp : p ∈ levelPairs Q T)
    {D : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A) (hT : ∀ r ∈ T, R ≤ (r:ℕ)) :
    coeffWeight D p.1 ≤ (A / R) * (1 / ((splitPair p).1.totient:ℝ)) *
        (((splitPair p).2:ℕ):ℝ) / ((splitPair p).2:ℕ).totient := by
  let r := ((splitPair p).2:ℕ)
  let h := (splitPair p).1
  have he : r*h = (p.1:ℕ) := recover_pair p
  have hr : 0 < r := (splitPair p).2.pos
  have hh : 0 < h := Nat.pos_of_ne_zero fun e =>
    (p.1.pos.ne' (by rw [← he, e, mul_zero]))
  have hφ : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hψ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have ht : (r.totient:ℝ) * h.totient ≤ ((p.1:ℕ).totient:ℝ) := by
    exact_mod_cast (he ▸ Nat.totient_super_multiplicative r h :
      r.totient * h.totient ≤ (p.1:ℕ).totient)
  have hm : R ≤ (r:ℝ) := hT _ (splitPair_maps hp)
  calc
    _ ≤ A / ((r.totient:ℝ) * h.totient) :=
      div_le_div₀ hA (hQ _ (mem_sigma.mp hp).1) (by positivity) ht
    _ ≤ A / ((r.totient:ℝ) * h.totient) * ((r:ℝ)/R) :=
      le_mul_of_one_le_right (by positivity) ((one_le_div hR).mpr hm)
    _ = _ := by
      change _ = A / R * (1 / (h.totient:ℝ)) * r / r.totient
      ring

theorem modulus_block (Q T : Finset ℕ+) (H : Finset ℕ)
    {N D P M : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hP : 0 < P) (hM : 0 < M)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ)) (hT' : ∀ r ∈ T, (r:ℕ) ≤ P)
    (hH : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) → (q:ℕ)/(r:ℕ) ∈ H)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M+1) :
    (∑ q ∈ Q, coeffWeight D q * blockMoment q N (T.image (fun r : ℕ+ => (r:ℕ))) i j) ≤
    (A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*M) * ((j:ℝ) - i) := by
  rw [sum_pairCost]
  let G (z : ℕ × ℕ+) :=
    (A / R) * (1/(z.1.totient:ℝ)) * ((((z.2:ℕ):ℝ) / (z.2:ℕ).totient) *
      primitiveMoment N z.1 i j z.2)
  calc
    _ ≤ ∑ z ∈ H ×ˢ T, G z := by
      apply sum_le_sum_of_injOn splitPair splitPair_injective.injOn
      · intro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        have hrt := splitPair_maps hp
        exact mem_product.mpr ⟨hH p.1 (mem_sigma.mp hp).1 _ hrt
          (Nat.dvd_of_mem_divisors p.2.property), hrt⟩
      · intro p hp
        unfold pairCost G
        have he := mul_le_mul_of_nonneg_right (splitPair_bound hp hA hR hQ hT)
          (primitiveMoment_nonneg N (splitPair p).1 i j (splitPair p).2)
        apply le_trans he
        exact le_of_eq (by simp only [mul_assoc, mul_div_assoc])
      · intro z _ _
        unfold G
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (primitiveMoment_nonneg _ _ _ _ _))
    _ ≤ _ := by
      rw [sum_product, mul_sum, sum_mul, sum_mul]
      apply sum_le_sum
      intro h _
      dsimp only [G]
      rw [← mul_sum, mul_assoc (A / R * (1/(h.totient:ℝ)))]
      exact mul_le_mul_of_nonneg_left (primitiveMoment_bound T hP hM hT' N h hij hj)
        (by positivity)

theorem rectangle_moment (Q T : Finset ℕ+) (H : Finset ℕ) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ)
    {P : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hP : 0 < P)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ)) (hT' : ∀ r ∈ T, (r:ℕ) ≤ P)
    (hH : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) → (q:ℕ)/(r:ℕ) ∈ H)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k) :
    (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
        ‖blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2) ≤
    4*((k:ℝ)+1)^2 * ((A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*2^k)) * 2^k := by
  let C := T.image (fun r : ℕ+ => (r:ℕ))
  let S := Q.sigma (fun q => (Ico D (2*D)).filter fun d : ℕ => d.Coprime (q:ℕ))
  let F (x : Σ _ : ℕ+, ℕ) := blockKernel x.1 N C x.2
  let cost := (A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*2^k)
  have hf : ∀ x ∈ S, Consecutive (F x) := fun _ _ _ _ _ h₁ h₂ =>
    divisor_additive _ _ _ h₁ h₂
  have ht : ∀ x ∈ S, 1 ≤ m x.1 x.2 ∧ m x.1 x.2 ≤ n x.1 x.2 ∧ n x.1 x.2 ≤ 1+2^k := by
    intro x hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    exact hm _ hq _ (mem_filter.mp hd).1 (mem_filter.mp hd).2
  have hc : ∀ i j, 1 ≤ i → i < j → j ≤ 1+2^k →
      ∑ x ∈ S, energy (F x) i j ≤ cost * ((j:ℝ)-i) := by
    intro i j _ hij hj
    have hb := modulus_block Q T H (N:=N) hA hR hP (M:=2^k)
      (by positivity) hQ hT hT' hH hij.le (by omega)
    push_cast at hb
    unfold S
    rw [sum_sigma]
    exact (sum_le_sum (fun q (_ : q ∈ Q) => dParseval_quotient (q:=(q:ℕ)) N D
      (Ico i j) C)).trans hb
  have h := tree_consolidation S F hf k 1 (fun x => m x.1 x.2) (fun x => n x.1 x.2) ht cost hc
  unfold S at h
  rw [sum_sigma] at h
  exact h

end SpectralChen.LargeSieve
end
end


/- DivisorTotient.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset

theorem totient_card_lower (n : ℕ) : n ≤ n.divisors.card * n.totient := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _ ∈ n.divisors, n.totient := by
      refine sum_le_sum fun d hd => Nat.le_of_dvd ?_ (Nat.totient_dvd_of_dvd
        (Nat.dvd_of_mem_divisors hd))
      exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    _ = _ := by simp

theorem totient_majorant {n : ℕ} (hn : 0 < n) :
    1 / (n.totient:ℝ) ≤
    ∑ x ∈ n.divisorsAntidiagonal, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  calc
    _ ≤ (n.divisors.card:ℝ) / n := by
      rw [div_le_div_iff₀ ht (by positivity), one_mul]
      exact_mod_cast totient_card_lower n
    _ = ∑ _ ∈ n.divisors, (n:ℝ)⁻¹ := by simp [div_eq_mul_inv]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (a:ℝ)⁻¹ * (b:ℝ)⁻¹)]
      apply sum_congr rfl
      intro d hd
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

theorem totient_harmonic (H : ℕ) :
    (∑ n ∈ Icc 1 H, 1 / (n.totient:ℝ)) ≤ (1 + Real.log H)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hmem : ∀ {n d : ℕ}, n ∈ Icc 1 H → d ∈ n.divisors → d ∈ Icc 1 H := by
    intro n d hn hd'
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd')).trans
      (mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ :=
      sum_le_sum fun _ hn => totient_majorant (mem_Icc.mp hn).1
    _ ≤ ∑ x ∈ (Icc 1 H) ×ˢ (Icc 1 H), (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
      rw [← sum_biUnion hd]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨n,hn,hd'⟩ := mem_biUnion.mp hx
      exact mem_product.mpr ⟨hmem hn (Nat.fst_mem_divisors_of_mem_antidiagonal hd'),
        hmem hn (Nat.snd_mem_divisors_of_mem_antidiagonal hd')⟩
    _ = (∑ n ∈ Icc 1 H, (n:ℝ)⁻¹)^2 := by rw [sum_product, sq, sum_mul_sum]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log H

theorem rectangle_explicit (Q T : Finset ℕ+) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ) {Y R X : ℝ}
    (hY : 0 < Y) (hR : 1 ≤ R) (hX : (2:ℝ)^k ≤ 2*X)
    (hQ : ∀ q ∈ Q, Y ≤ (q:ℕ) ∧ ((q:ℕ):ℝ) ≤ 2*Y)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ 2*R)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k) :
    (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
        ‖blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2) ≤
    64*Real.pi*((k:ℝ)+1)^2 * (1+Real.log ↑⌊2*Y/R⌋₊)^2 *
      ((1+D/Y)/R) * (X+R^2) * X := by
  have hr : 0 < R := by linarith
  have hx : 0 < X := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hp : 0 < ⌊2*R⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hq : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ 1+(D:ℝ)/Y := by
    intro q h
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hY (hQ q h).1) _
  have hh : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) →
      (q:ℕ)/(r:ℕ) ∈ Icc 1 ⌊2*Y/R⌋₊ := by
    intro q hq' r hr' hd
    have he := Nat.div_mul_cancel hd
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.pos hd) r.pos,
      Nat.le_floor ((le_div_iff₀ hr).mpr ?_)⟩
    calc
      _ ≤ (((q:ℕ)/(r:ℕ):ℕ):ℝ) * (r:ℕ) :=
        mul_le_mul_of_nonneg_left (hT _ hr').1 (by positivity)
      _ ≤ _ := by rw [← Nat.cast_mul, he]; exact (hQ _ hq').2
  have hg : (↑⌊2*R⌋₊:ℝ)^2 + 4*Real.pi*2^k ≤ 8*Real.pi*(X+R^2) := by
    have hb := pow_le_pow_left₀ (by positivity) (Nat.floor_le (show 0 ≤ 2*R by positivity)) 2
    have hc := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4*Real.pi by positivity)
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg R)]
  refine (rectangle_moment Q T _ N D k m n (by positivity) hr hp hq
    (fun r h => (hT r h).1) (fun r h => Nat.le_floor (hT r h).2) hh hm).trans ?_
  calc
    _ ≤ 4*((k:ℝ)+1)^2 * (((1+(D:ℝ)/Y)/R) * (1+Real.log ↑⌊2*Y/R⌋₊)^2 *
        (8*Real.pi*(X+R^2))) * (2*X) := by
      gcongr
      exact totient_harmonic _
    _ = _ := by ring

theorem norm_bilinear_sq {α : Type*} (s : Finset α) (a b : α → ℂ) :
    ‖∑ x ∈ s, a x * b x‖^2 ≤ (∑ x ∈ s, ‖a x‖^2) * (∑ x ∈ s, ‖b x‖^2) := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem last_block_scaling {D X Y R : ℝ} (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y)
    (hR : 0 < R) (W Z : ℝ) :
    W*Y*D * (Z*((1+D/Y)/R)*(X+R^2)*X) =
      W*Z*(D*X)^2*((1+Y/D)*(1/R+R/X)) := by
  field_simp
  ring

theorem last_block (Q T : Finset ℕ+) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ) (c : ℕ+ → ℕ → ℂ) {Y R X W : ℝ}
    (hD : 0 < D) (hY : 0 < Y) (hR : 1 ≤ R) (hX : (2:ℝ)^k ≤ 2*X)
    (hQ : ∀ q ∈ Q, Y ≤ (q:ℕ) ∧ ((q:ℕ):ℝ) ≤ 2*Y)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ 2*R)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k)
    (hc : (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
      ‖c q d‖^2) ≤ W*Y*D) :
    ‖∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
      c q d * blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2 ≤
    W * (64*Real.pi*((k:ℝ)+1)^2 * (1+Real.log ↑⌊2*Y/R⌋₊)^2) *
      (D*X)^2 * ((1+Y/D)*(1/R+R/X)) := by
  let S := Q.sigma (fun q => (Ico D (2*D)).filter fun d : ℕ => d.Coprime (q:ℕ))
  let K (q : ℕ+) (d : ℕ) :=
    blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)
  have h := norm_bilinear_sq S (fun x => c x.1 x.2) (fun x => K x.1 x.2)
  simp only [S, sum_sigma] at h
  have hx : 0 < X := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hr : 0 < R := by linarith
  refine h.trans ?_
  rw [← last_block_scaling hd hx hY hr]
  exact mul_le_mul hc (rectangle_explicit Q T N D k m n hY hR hX hQ hT hm)
    (by positivity) ((by positivity : 0 ≤ ∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with
      d.Coprime (q:ℕ), ‖c q d‖^2).trans hc)

open Real

theorem interior_four_terms {D X Y R B C : ℝ}
    (hD : 0 < D) (hX : D ≤ X) (_hY : 0 ≤ Y) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 < C) (hlo : √X / B ≤ R)
    (hy : Y ≤ √(D*X) / C) (hr : R ≤ √(D*X) / C) :
    1/R ≤ B/√(√(D*X)) ∧ Y/(D*R) ≤ B/(C*√D) ∧
    R/X ≤ 1/C ∧ Y*R/(D*X) ≤ 1/C^2 := by
  have hx := hD.trans_le hX
  have hu : √(D*X) ≤ X := (sqrt_le_iff.mpr
    ⟨hx.le, by rw [sq]; exact mul_le_mul_of_nonneg_right hX hx.le⟩)
  have ht : √X ≤ R*B := (div_le_iff₀ hB).mp hlo
  have hy' : Y*C ≤ √(D*X) := (le_div_iff₀ hC).mp hy
  have hr' : R*C ≤ √(D*X) := (le_div_iff₀ hC).mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hR (by positivity), one_mul, mul_comm B]
    exact (sqrt_le_sqrt hu).trans ht
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    calc
      _ ≤ √(D*X) * √D := mul_le_mul_of_nonneg_right hy' (by positivity)
      _ = √X * D := by rw [sqrt_mul hD.le, mul_comm (√D), mul_assoc, mul_self_sqrt hD.le]
      _ ≤ R*B*D := mul_le_mul_of_nonneg_right ht hD.le
      _ = _ := by ring
  · rw [div_le_div_iff₀ hx hC, one_mul]
    exact hr'.trans hu
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq C,
      mul_mul_mul_comm Y R C C]
    exact (mul_le_mul hy' hr' (by positivity) (by positivity)).trans_eq
      (mul_self_sqrt (by positivity))

theorem interior_bound {D X Y R B C : ℝ}
    (hD : 0 < D) (hX : D ≤ X) (hY : 0 ≤ Y) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 < C) (hlo : √X / B ≤ R)
    (hy : Y ≤ √(D*X) / C) (hr : R ≤ √(D*X) / C) :
    (1+Y/D)*(1/R+R/X) ≤ B/√(√(D*X)) + B/(C*√D) + 1/C + 1/C^2 := by
  obtain ⟨a,b,c,d⟩ := interior_four_terms hD hX hY hR hB hC hlo hy hr
  calc
    _ = 1/R + Y/(D*R) + R/X + Y*R/(D*X) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add a b) c) d

end SpectralChen.LargeSieve
end
end
