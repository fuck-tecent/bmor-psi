import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part008
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part009

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

def triangleInterval (p M : ℕ) : Finset (ZMod p) :=
  (Finset.range (M + 1)).image fun n : ℕ => (n : ZMod p)

private theorem natCast_mem_triangleInterval {p M n : ℕ} (hn : n ≤ M) :
    (n : ZMod p) ∈ triangleInterval p M :=
  Finset.mem_image_of_mem (fun k : ℕ => (k : ZMod p))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem triangleInterval_nonempty (p M : ℕ) : (triangleInterval p M).Nonempty :=
  ⟨(0 : ℕ), natCast_mem_triangleInterval (Nat.zero_le M)⟩

theorem triangleInterval_card {p M : ℕ} (hp : M < p) : (triangleInterval p M).card = M + 1 := by
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod p)) (Finset.range (M + 1) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < M + 1 := Finset.mem_range.mp hx
    have hy' : y < M + 1 := Finset.mem_range.mp hy
    have h := congrArg ZMod.val hxy
    simpa only [ZMod.val_natCast_of_lt (by omega : x < p),
      ZMod.val_natCast_of_lt (by omega : y < p)] using h
  rw [triangleInterval, Finset.card_image_of_injOn hinj, Finset.card_range]

open Classical in
private theorem overlap_ratio_le_cutoff {α K : Type*} [Add K] (E : Finset K) (u : K)
    (S : Finset α) (f : α → K) (hf : ∀ i ∈ S, f i ∈ E ∧ f i + u ∈ E)
    (hinj : Set.InjOn f (S : Set α)) :
    (S.card : ℝ) / (E.card : ℝ) ≤ (triangleCutoff E u).re := by
  rw [triangleCutoff_re_eq]
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hc : S.card ≤ (E.filter fun x => x + u ∈ E).card :=
    Finset.card_le_card_of_injOn f (fun i hi => Finset.mem_filter.mpr (hf i hi)) hinj
  exact_mod_cast hc

open Classical in
private theorem exists_overlap_of_cutoff_ne_zero {K : Type*} [Add K] (E : Finset K) (u : K)
    (h : triangleCutoff E u ≠ 0) : ∃ x ∈ E, x + u ∈ E := by
  let F := E.filter fun x => x + u ∈ E
  have hF : F.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    apply h
    unfold triangleCutoff
    change (F.card : ℂ) / (E.card : ℂ) = 0
    rw [he]
    simp
  obtain ⟨x, hx⟩ := hF
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

theorem triangleInterval_re_ge_half {p M : ℕ} (hp : M < p) (t : ℤ)
    (ht : 2 * |t| ≤ (M : ℤ)) :
    (1 : ℝ) / 2 ≤ (triangleCutoff (triangleInterval p M) (t : ZMod p)).re := by
  let l := (-t).toNat
  let r := t.toNat
  have hs : (l : ℤ) + t = (r : ℤ) ∧ (l : ℤ) + (r : ℤ) = |t| := by
    dsimp only [l, r]
    by_cases ht0 : 0 ≤ t
    · rw [Int.toNat_of_nonpos (by omega : -t ≤ 0), Int.toNat_of_nonneg ht0, abs_of_nonneg ht0]
      simp
    · have ht1 : t ≤ 0 := by omega
      rw [Int.toNat_of_nonpos ht1, Int.toNat_of_nonneg (by omega : 0 ≤ -t), abs_of_nonpos ht1]
      simp
  have hcast : (l : ZMod p) + (t : ZMod p) = (r : ZMod p) := by
    simpa only [Int.cast_add, Int.cast_natCast] using congrArg (fun v : ℤ => (v : ZMod p)) hs.1
  have hd : 2 * (l + r) ≤ M := by omega
  let S := Finset.range (M + 1 - (l + r))
  let f : ℕ → ZMod p := fun i => ((i + l : ℕ) : ZMod p)
  have hf : ∀ i ∈ S, f i ∈ triangleInterval p M ∧ f i + (t : ZMod p) ∈ triangleInterval p M := by
    intro i hi
    have hi' : i < M + 1 - (l + r) := Finset.mem_range.mp hi
    refine ⟨natCast_mem_triangleInterval (by omega : i + l ≤ M), ?_⟩
    have hfi : f i + (t : ZMod p) = ((i + r : ℕ) : ZMod p) := by
      simp only [f, Nat.cast_add, add_assoc, hcast]
    rw [hfi]
    exact natCast_mem_triangleInterval (by omega : i + r ≤ M)
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < M + 1 - (l + r) := Finset.mem_range.mp hi
    have hj' : j < M + 1 - (l + r) := Finset.mem_range.mp hj
    have hval := congrArg ZMod.val hij
    change ((i + l : ℕ) : ZMod p).val = ((j + l : ℕ) : ZMod p).val at hval
    rw [ZMod.val_natCast_of_lt (by omega : i + l < p),
      ZMod.val_natCast_of_lt (by omega : j + l < p)] at hval
    omega
  have hhalf : M + 1 ≤ 2 * S.card := by
    simp only [S, Finset.card_range]
    omega
  have hhalf' : (M : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast hhalf
  refine le_trans ?_ (overlap_ratio_le_cutoff (triangleInterval p M) (t : ZMod p) S f hf hinj)
  rw [triangleInterval_card hp]
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  linarith only [hhalf']

theorem triangleInterval_translate_re_ge_half {p M : ℕ} (hp : M < p) (c : ZMod p) (t : ℤ)
    (ht : 2 * |t| ≤ (M : ℤ)) :
    (1 : ℝ) / 2 ≤ (triangleCutoff (triangleInterval p M) (c + (t : ZMod p) - c)).re := by
  rw [show c + (t : ZMod p) - c = (t : ZMod p) by ring]
  exact triangleInterval_re_ge_half hp t ht

theorem triangleInterval_translate_support {p M : ℕ} {c z : ZMod p}
    (h : triangleCutoff (triangleInterval p M) (z - c) ≠ 0) :
    ∃ t : ℤ, |t| ≤ (M : ℤ) ∧ z = c + (t : ZMod p) := by
  obtain ⟨u, hu, hu'⟩ := exists_overlap_of_cutoff_ne_zero _ _ h
  obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hu'
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  refine ⟨(y : ℤ) - (x : ℤ), ?_, ?_⟩
  · exact abs_le.mpr ⟨by omega, by omega⟩
  · simp only [Int.cast_sub, Int.cast_natCast, hxu, hyu]
    ring

theorem triangleInterval_translate_int_support {p M : ℕ} {c x : ℤ}
    (hp : |x - c| + (M : ℤ) < (p : ℤ))
    (h : triangleCutoff (triangleInterval p M) ((x : ZMod p) - (c : ZMod p)) ≠ 0) :
    |x - c| ≤ (M : ℤ) := by
  obtain ⟨t, ht, heq⟩ := triangleInterval_translate_support h
  have hdvd : (p : ℤ) ∣ x - c - t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, Int.cast_sub, heq]
    ring
  have hbound : |x - c - t| < (p : ℤ) :=
    ((abs_sub _ _).trans (Int.add_le_add_left ht _)).trans_lt hp
  have hzero : x - c - t = 0 := by
    by_contra hn
    exact (not_lt_of_ge (Int.le_abs_of_dvd hn hdvd)) hbound
  rw [sub_eq_zero.mp hzero]
  exact ht

end Jsp000881

end

section
namespace PrimeUniformity

open scoped BigOperators ComplexConjugate

def cubeVertex {A : Type*} [AddCommMonoid A] {d : ℕ}
    (x : A) (h : Fin d → A) (v : Fin d → Bool) : A :=
  x + ∑ i, if v i then h i else 0

def cubeProduct {A : Type*} [Add A] : (d : ℕ) → (A → ℂ) → A → (Fin d → A) → ℂ
  | 0, f, x, _ => f x
  | d + 1, f, x, h =>
    cubeProduct d f x (fun i => h i.succ) *
      conj (cubeProduct d f (x + h 0) (fun i => h i.succ))

private theorem cubeVertex_cons_false {A : Type*} [AddCommMonoid A] {d : ℕ}
    (x : A) (h : Fin (d + 1) → A) (v : Fin d → Bool) :
    cubeVertex x h (Fin.cons false v) = cubeVertex x (fun i => h i.succ) v := by
  simp [cubeVertex, Fin.sum_univ_succ]

private theorem cubeVertex_cons_true {A : Type*} [AddCommMonoid A] {d : ℕ}
    (x : A) (h : Fin (d + 1) → A) (v : Fin d → Bool) :
    cubeVertex x h (Fin.cons true v) = cubeVertex (x + h 0) (fun i => h i.succ) v := by
  simp [cubeVertex, Fin.sum_univ_succ, add_assoc]

theorem cubeProduct_ofReal_eq_prod {A : Type*} [AddCommMonoid A] (d : ℕ)
    (f : A → ℝ) (x : A) (h : Fin d → A) :
    cubeProduct d (fun z => (f z : ℂ)) x h =
      ((∏ v : Fin d → Bool, f (cubeVertex x h v)) : ℝ) := by
  induction d generalizing x with
  | zero => simp [cubeProduct, cubeVertex]
  | succ d ih =>
    have he : (∏ v : Fin d.succ → Bool, f (cubeVertex x h v)) =
        (∏ v : Fin d → Bool, f (cubeVertex x (fun i => h i.succ) v)) *
        (∏ v : Fin d → Bool, f (cubeVertex (x + h 0) (fun i => h i.succ) v)) := by
      let e := Fin.consEquiv (fun _ : Fin d.succ => Bool)
      rw [← Equiv.prod_comp e (fun v => f (cubeVertex x h v))]
      rw [Fintype.prod_prod_type]
      change (∏ b : Bool, ∏ v : Fin d → Bool, f (cubeVertex x h (Fin.cons b v))) = _
      rw [Fintype.prod_bool]
      simp only [cubeVertex_cons_false, cubeVertex_cons_true]
      exact mul_comm _ _
    rw [cubeProduct, ih, ih, Complex.conj_ofReal, ← Complex.ofReal_mul, he]

theorem cubeProduct_congr {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (d : ℕ)
    (f : A → ℂ) (g : B → ℂ) (x : A) (y : B) (h : Fin d → A) (k : Fin d → B)
    (hv : ∀ v, f (cubeVertex x h v) = g (cubeVertex y k v)) :
    cubeProduct d f x h = cubeProduct d g y k := by
  induction d generalizing x y with
  | zero =>
    simpa [cubeProduct, cubeVertex] using hv (fun i => i.elim0)
  | succ d ih =>
    rw [cubeProduct, cubeProduct]
    congr 1
    · exact ih x y _ _ fun v => by
        simpa only [cubeVertex_cons_false] using hv (Fin.cons false v)
    · apply congrArg conj
      exact ih (x + h 0) (y + k 0) _ _ fun v => by
        simpa only [cubeVertex_cons_true] using hv (Fin.cons true v)

theorem cubeProduct_eq_zero_of_vertex {A : Type*} [AddCommMonoid A] (d : ℕ)
    (f : A → ℂ) (x : A) (h : Fin d → A) (v : Fin d → Bool)
    (hv : f (cubeVertex x h v) = 0) : cubeProduct d f x h = 0 := by
  induction d generalizing x with
  | zero => simpa [cubeProduct, cubeVertex] using hv
  | succ d ih =>
    have he : Fin.cons (v 0) (fun i : Fin d => v i.succ) = v := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    cases hz : v 0 with
    | false =>
      rw [← he, hz, cubeVertex_cons_false] at hv
      simp only [cubeProduct, ih x _ _ hv, zero_mul]
    | true =>
      rw [← he, hz, cubeVertex_cons_true] at hv
      simp only [cubeProduct, ih (x + h 0) _ _ hv, map_zero, mul_zero]

theorem cubeProduct_mul {A : Type*} [Add A] (d : ℕ)
    (f g : A → ℂ) (x : A) (h : Fin d → A) :
    cubeProduct d (fun z => f z * g z) x h = cubeProduct d f x h * cubeProduct d g x h := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [cubeProduct, ih, map_mul]
    ac_rfl

theorem cubeProduct_conj {A : Type*} [Add A] (d : ℕ)
    (f : A → ℂ) (x : A) (h : Fin d → A) :
    cubeProduct d (fun z => conj (f z)) x h = conj (cubeProduct d f x h) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [cubeProduct, ih, map_mul]

theorem cubeProduct_translate {A : Type*} [AddCommSemigroup A] (d : ℕ)
    (f : A → ℂ) (x a : A) (h : Fin d → A) :
    cubeProduct d (fun z => f (z + a)) x h = cubeProduct d f (x + a) h := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [cubeProduct, ih, add_right_comm x]

private theorem cubeProduct_difference {A : Type*} [AddCommSemigroup A] (d : ℕ)
    (f : A → ℂ) (x a : A) (h : Fin d → A) :
    cubeProduct d (difference a f) x h = cubeProduct d.succ f x (Fin.cons a h) := by
  change cubeProduct d (fun z => f z * conj (f (z + a))) x h = _
  simp [cubeProduct, cubeProduct_mul, cubeProduct_conj, cubeProduct_translate]

theorem gowersCubeMoment_eq_sum {K : Type*} [AddCommMonoid K] [Fintype K] (d : ℕ) (f : K → ℂ) :
    gowersCubeMoment d f =
      (∑ x : K, ∑ h : Fin d → K, (cubeProduct d f x h).re) / (Fintype.card K : ℝ) ^ (d + 1) := by
  classical
  induction d generalizing f with
  | zero => simp [gowersCubeMoment, meanC, cubeProduct, Complex.re_sum]
  | succ d ih =>
    simp only [gowersCubeMoment, meanR, ih, cubeProduct_difference]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_assoc, ← mul_inv, ← pow_succ]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Fintype.sum_prod_type' (fun a h => (cubeProduct d.succ f x (Fin.cons a h)).re)]
    exact (Equiv.sum_comp (Fin.consEquiv fun _ : Fin d.succ => K)
      (fun h => (cubeProduct d.succ f x h).re))

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped BigOperators ComplexConjugate

def crossDifference {A : Type*} [Add A] (h : A) (f g : A → ℂ) (x : A) : ℂ :=
  f x * conj (g (x + h))

private theorem cubeProduct_crossDifference {A : Type*} [AddCommSemigroup A]
    (d : ℕ) (f g : A → ℂ) (x a : A) (h : Fin d → A) :
    cubeProduct d (crossDifference a f g) x h =
      cubeProduct d f x h * conj (cubeProduct d g (x + a) h) := by
  change cubeProduct d (fun z => f z * conj (g (z + a))) x h = _
  rw [cubeProduct_mul, cubeProduct_conj, cubeProduct_translate]

private theorem meanR_add' {A : Type*} [Fintype A] (f g : A → ℝ) :
    meanR (fun x => f x + g x) = meanR f + meanR g := by
  simp only [meanR, Finset.sum_add_distrib, add_div]

private theorem meanR_scale {A : Type*} [Fintype A] (r : ℝ) (f : A → ℝ) :
    meanR (fun x => r * f x) = r * meanR f := by
  simp only [meanR, ← Finset.mul_sum, mul_div_assoc]

private theorem meanR_mono' {A : Type*} [Fintype A] (f g : A → ℝ) (h : ∀ a, f a ≤ g a) :
    meanR f ≤ meanR g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem meanC_add' {A : Type*} [Fintype A] (f g : A → ℂ) :
    meanC (fun x => f x + g x) = meanC f + meanC g := by
  simp only [meanC, Finset.sum_add_distrib, add_div]

theorem mean_gowersCubeMoment_crossDifference {K : Type*} [AddCommGroup K] [Fintype K]
    (d : ℕ) (f g : K → ℂ) :
    meanR (fun a => gowersCubeMoment d (crossDifference a f g)) =
      meanR (fun h : Fin d → K =>
        (meanC (fun x => cubeProduct d f x h) *
          conj (meanC (fun y => cubeProduct d g y h))).re) := by
  classical
  let F (h : Fin d → K) (x : K) := cubeProduct d f x h
  let G (h : Fin d → K) (y : K) := cubeProduct d g y h
  let N : ℝ := Fintype.card K
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard : (Fintype.card (Fin d → K) : ℝ) = N ^ d := by
    simp [N]
  have hterm (h : Fin d → K) :
      (meanC (F h) * conj (meanC (G h))).re =
        (∑ x : K, ∑ y : K, (F h x * conj (G h y)).re) / N ^ 2 := by
    unfold meanC
    rw [map_div₀, ← Complex.ofReal_natCast]
    simp only [Complex.conj_ofReal, div_mul_div_comm, ← pow_two, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    congr 1
    exact Finset.sum_comm
  simp only [gowersCubeMoment_eq_sum, cubeProduct_crossDifference, meanR]
  change ((∑ a : K, (∑ x : K, ∑ h : Fin d → K, (F h x * conj (G h (x + a))).re) /
      N ^ (d + 1)) / N) = (∑ h, (meanC (F h) * conj (meanC (G h))).re) / _
  rw [hcard]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
  let T (h : Fin d → K) (x a : K) := (F h x * conj (G h (x + a))).re
  have hsum : (∑ a : K, ∑ x : K, ∑ h : Fin d → K, T h x a) =
      ∑ h : Fin d → K, ∑ x : K, ∑ y : K, (F h x * conj (G h y)).re := by
    calc
      _ = ∑ a : K, ∑ h : Fin d → K, ∑ x : K, T h x a := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ h : Fin d → K, ∑ a : K, ∑ x : K, T h x a := Finset.sum_comm
      _ = ∑ h : Fin d → K, ∑ x : K, ∑ a : K, T h x a := by
        apply Finset.sum_congr rfl
        intro h _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro x _
        exact Equiv.sum_comp (Equiv.addLeft x) (fun y => (F h x * conj (G h y)).re)
  change ((∑ a : K, ∑ x : K, ∑ h : Fin d → K, T h x a) * (N ^ (d + 1))⁻¹) * N⁻¹ = _
  rw [hsum, pow_succ, pow_two]
  field_simp [hN.ne'] <;> ring

theorem gowersCubeMoment_succ_eq_mean_norm_sq {K : Type*} [AddCommGroup K] [Fintype K]
    (d : ℕ) (f : K → ℂ) :
    gowersCubeMoment d.succ f =
      meanR (fun h : Fin d → K => ‖meanC (fun x => cubeProduct d f x h)‖ ^ 2) := by
  change meanR (fun a => gowersCubeMoment d (crossDifference a f f)) = _
  rw [mean_gowersCubeMoment_crossDifference]
  congr 1
  funext h
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem gowersCubeMoment_succ_nonneg {K : Type*} [AddCommGroup K] [Fintype K]
    (d : ℕ) (f : K → ℂ) : 0 ≤ gowersCubeMoment d.succ f := by
  rw [gowersCubeMoment_succ_eq_mean_norm_sq, meanR]
  exact div_nonneg (Finset.sum_nonneg (fun h _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem mean_gowersCubeMoment_crossDifference_le {K : Type*} [AddCommGroup K] [Fintype K]
    (d : ℕ) (f g : K → ℂ) :
    meanR (fun a => gowersCubeMoment d (crossDifference a f g)) ≤
      (gowersCubeMoment d.succ f + gowersCubeMoment d.succ g) / 2 := by
  rw [mean_gowersCubeMoment_crossDifference, gowersCubeMoment_succ_eq_mean_norm_sq,
    gowersCubeMoment_succ_eq_mean_norm_sq]
  simp only [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), ← meanR_add', ← meanR_scale]
  apply meanR_mono'
  intro h
  let a := meanC (fun x => cubeProduct d f x h)
  let b := meanC (fun x => cubeProduct d g x h)
  change (a * conj b).re ≤ 2⁻¹ * (‖a‖ ^ 2 + ‖b‖ ^ 2)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem exists_gowersCubeMoment_succ_add_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Type} [AddCommGroup K] [Fintype K] (f g : K → ℂ),
      gowersCubeMoment d.succ (fun x => f x + g x) ≤
        C * (gowersCubeMoment d.succ f + gowersCubeMoment d.succ g) := by
  induction d with
  | zero =>
    refine ⟨2, by norm_num, ?_⟩
    intro K _ _ f g
    simp only [gowersCubeMoment_succ_eq_mean_norm_sq, cubeProduct, meanC_add']
    simp [meanR]
    calc
      _ ≤ (‖meanC f‖ + ‖meanC g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ _ := by nlinarith [sq_nonneg (‖meanC f‖ - ‖meanC g‖)]
  | succ d ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨2 * C ^ 2, by positivity, ?_⟩
    intro K _ _ f g
    let M := fun k : K → ℂ => gowersCubeMoment d.succ k
    let H := fun a (s t : K → ℂ) => crossDifference a s t
    have hsplit (a : K) :
        difference a (fun x => f x + g x) =
          fun x => (H a f f x + H a f g x) + (H a g f x + H a g g x) := by
      funext x
      simp only [difference, H, crossDifference, map_add, add_mul, mul_add]
      ac_rfl
    have hbound (a : K) :
        M (difference a (fun x => f x + g x)) ≤
          C ^ 2 * ((M (H a f f) + M (H a f g)) + (M (H a g f) + M (H a g g))) := by
      rw [hsplit]
      refine (ih _ _).trans ?_
      calc
        _ ≤ C * (C * (M (H a f f) + M (H a f g)) + C * (M (H a g f) + M (H a g g))) :=
          mul_le_mul_of_nonneg_left (add_le_add (ih _ _) (ih _ _)) hC.le
        _ = _ := by ring
    change meanR (fun a => M (difference a (fun x => f x + g x))) ≤ _
    refine (meanR_mono' _ _ hbound).trans ?_
    rw [meanR_scale]
    simp only [meanR_add']
    change C ^ 2 * ((gowersCubeMoment d.succ.succ f + meanR (fun a => M (H a f g))) +
        (meanR (fun a => M (H a g f)) + gowersCubeMoment d.succ.succ g)) ≤ _
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right
      (mean_gowersCubeMoment_crossDifference_le d.succ f g) _)
      (add_le_add_left (mean_gowersCubeMoment_crossDifference_le d.succ g f) _))
      (sq_nonneg C) |>.trans_eq ?_
    ring

end PrimeUniformity

end
