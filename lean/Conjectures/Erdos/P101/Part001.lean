import Mathlib
import Conjectures.Erdos.P101.Part000

/-
Part of the port of ThVerg/open-math-agents pull request 275917 (commit 0d405e1df0902c7aacd088d16ad724480742e6c1,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P101.
-/




section SourceFamily

open EuclideanGeometry
namespace FourLines

structure Family where
  points : Finset (EuclideanSpace ℝ (Fin 2))
  centers : Finset (EuclideanSpace ℝ (Fin 2))
  mark : (EuclideanSpace ℝ (Fin 2)) → Fin 4 → (EuclideanSpace ℝ (Fin 2))

end FourLines
end SourceFamily

section SourceFiniteAverage

open Finset EuclideanGeometry
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Average

variable {α : Type*}

def shift (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  𝔼 k ∈ range m, f ((π ^ k) x)

theorem shift_def (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) :
    shift π m f x = (∑ k ∈ range m, f ((π ^ k) x)) / m := by
  rw [shift, expect_eq_sum_div_card, card_range]

@[simp] theorem shift_zero (π : Equiv.Perm α) (f : α → ℝ) (x : α) : shift π 0 f x = 0 := by
  simp [shift_def]

theorem shift_abs_le (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) :
    |shift π m f x| ≤ shift π m (fun y => |f y|) x := abs_expect_le _ _

theorem shift_add (π : Equiv.Perm α) (m : ℕ) (f g : α → ℝ) (x : α) :
    shift π m (fun y => f y + g y) x = shift π m f x + shift π m g x :=
  expect_add_distrib _ _ _

theorem shift_sub (π : Equiv.Perm α) (m : ℕ) (f g : α → ℝ) (x : α) :
    shift π m (fun y => f y - g y) x = shift π m f x - shift π m g x :=
  expect_sub_distrib _ _ _

theorem shift_const (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (c : ℝ) (x : α) :
    shift π m (fun _ => c) x = c := expect_const (nonempty_range_iff.mpr hm.ne') _

theorem shift_le (π : Equiv.Perm α) (m : ℕ) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) (x : α) :
    shift π m f x ≤ shift π m g x := expect_le_expect fun _ _ => h _

theorem shift_nonneg (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (x : α) :
    0 ≤ shift π m f x := expect_nonneg fun _ _ => h _

theorem shift_upper (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, f x ≤ M) (x : α) : shift π m f x ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hM
  · exact expect_le (nonempty_range_iff.mpr hm.ne') (fun k _ => h _)

theorem shift_bound (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, |f x| ≤ M) (x : α) : |shift π m f x| ≤ M :=
  (shift_abs_le _ _ _ _).trans (shift_upper π m hM h x)

theorem perm_mean [Fintype α] (π : Equiv.Perm α) (f : α → ℝ) :
    𝔼 x, f (π x) = 𝔼 x, f x := Fintype.expect_equiv π _ _ (fun _ => rfl)

theorem shift_mean [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (f : α → ℝ) :
    𝔼 x, shift π m f x = 𝔼 x, f x := by
  unfold shift
  rw [expect_comm]
  simp only [perm_mean]
  exact expect_const (nonempty_range_iff.mpr hm.ne') _

theorem shift_L1 [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (f : α → ℝ) :
    𝔼 x, |shift π m f x| ≤ 𝔼 x, |f x| :=
  (expect_le_expect (fun _ _ => shift_abs_le _ _ _ _)).trans_eq (shift_mean _ hm _)

theorem sq_expect {S : Finset α} (hs : S.Nonempty) (f : α → ℝ) :
    (𝔼 x ∈ S, f x)^2 ≤ 𝔼 x ∈ S, (f x)^2 := by
  let a := 𝔼 x ∈ S, f x
  have ht : 𝔼 x ∈ S, (2*a * f x - a^2) ≤ 𝔼 x ∈ S, (f x)^2 := by
    exact expect_le_expect fun x _ => by nlinarith only [sq_nonneg (f x - a)]
  rw [expect_sub_distrib, ← mul_expect, expect_const hs] at ht
  unfold a at ht
  linarith only [ht]

theorem shift_L2 [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (f : α → ℝ) :
    𝔼 x, (shift π m f x)^2 ≤ 𝔼 x, (f x)^2 := by
  rw [← shift_mean π hm (fun x => (f x)^2)]
  exact expect_le_expect fun x _ => sq_expect (nonempty_range_iff.mpr hm.ne') _

def peak (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  (range (K + 1)).sup' (nonempty_range_iff.mpr (by omega))
    (fun m => ∑ j ∈ range m, f ((π ^ j) x))

theorem le_peak (π : Equiv.Perm α) {m K : ℕ} (hm : m ≤ K) (f : α → ℝ) (x : α) :
    ∑ j ∈ range m, f ((π ^ j) x) ≤ peak π K f x :=
  le_sup' (s := range (K+1)) (fun l => ∑ j ∈ range l, f ((π ^ j) x)) (mem_range.mpr (by omega))

theorem peak_nonneg (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) :
    0 ≤ peak π K f x := by simpa using le_peak π (Nat.zero_le K) f x

theorem peak_step {π : Equiv.Perm α} {K : ℕ} {f : α → ℝ} {x : α}
    (h : 0 < peak π K f x) : peak π K f x ≤ f x + peak π K f (π x) := by
  unfold peak at h ⊢
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup' (s := range (K+1))
    (nonempty_range_iff.mpr (by omega)) (fun m => ∑ j ∈ range m, f ((π ^ j) x))
  rw [he] at h ⊢
  rcases m with _ | m
  · simp at h
  · rw [sum_range_succ']
    simp only [pow_succ, Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply, add_comm _ (f x)]
    have hk := mem_range.mp hm
    exact add_le_add_right (le_peak π (by omega : m ≤ K) f (π x)) _

def maximal (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  (range (K+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun m => shift π m f x)

theorem le_maximal (π : Equiv.Perm α) {m K : ℕ} (hm : m ≤ K) (f : α → ℝ) (x : α) :
    shift π m f x ≤ maximal π K f x :=
  le_sup' (s := range (K+1)) (fun l => shift π l f x) (mem_range.mpr (by omega))

theorem maximal_nonneg (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) :
    0 ≤ maximal π K f x := by simpa using le_maximal π (Nat.zero_le K) f x

theorem maximal_upper (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, f x ≤ M) (x : α) : maximal π K f x ≤ M :=
  sup'_le _ _ (fun m _ => shift_upper π m hM hf x)

theorem peak_positive {π : Equiv.Perm α} {K : ℕ} {f : α → ℝ} {x : α} {t : ℝ} (ht : 0 < t)
    (h : t < maximal π K f x) : 0 < peak π K (fun y => f y - t) x := by
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup' (s := range (K+1))
    (nonempty_range_iff.mpr (by omega)) (fun m => shift π m f x)
  change t < (range (K+1)).sup' _ _ at h
  rw [he] at h
  have hpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp only [shift_zero] at h; linarith)
  apply lt_of_lt_of_le _ (le_peak π (Nat.le_of_lt_succ (mem_range.mp hm)) _ x)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [shift_def, lt_div_iff₀ (by positivity : 0 < (m : ℝ))] at h
  linarith

theorem maximal_weak [Fintype α] (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    (𝔼 x, if t < maximal π K f x then t else 0) ≤ 𝔼 x, f x := by
  let F := peak π K (fun y => f y - t)
  have h (x : α) : (if t < maximal π K f x then t else 0) ≤ f x + F (π x) - F x := by
    by_cases h : 0 < F x
    · have hstep : F x ≤ f x - t + F (π x) := peak_step h
      split <;> linarith
    · rw [if_neg (mt (peak_positive ht) h)]
      exact sub_nonneg.mpr ((le_of_not_gt h).trans (add_nonneg (hf x) (peak_nonneg _ _ _ _)))
  have ht' := expect_le_expect (s := (univ : Finset α)) fun x _ => h x
  rwa [expect_sub_distrib, expect_add_distrib, perm_mean, add_sub_cancel_right] at ht'

theorem maximal_L1 [Fintype α] [Nonempty α] (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ}
    {M t : ℝ} (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M) (ht : 0 < t) :
    𝔼 x, maximal π K f x ≤ t + M / t * 𝔼 x, f x := by
  have h (x : α) : maximal π K f x ≤ t + M / t * (if t < maximal π K f x then t else 0) := by
    split
    · rw [div_mul_cancel₀ _ ht.ne']
      exact (maximal_upper π K hM hb x).trans (le_add_of_nonneg_left ht.le)
    · rw [mul_zero, add_zero]
      exact le_of_not_gt ‹¬ _›
  have ht' := expect_le_expect (s := (univ : Finset α)) fun x _ => h x
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at ht'
  exact ht'.trans (by gcongr t + M / t * ?_; exact maximal_weak π K hf ht)

theorem shift_comm {π σ : Equiv.Perm α} (hc : Commute π σ) (m k : ℕ)
    (f : α → ℝ) : shift π m (shift σ k f) = shift σ k (shift π m f) := by
  funext x
  unfold shift
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_congr rfl fun i _ =>
    congrArg f (congrArg (fun τ : Equiv.Perm α => τ x) ((hc.pow_pow i j).eq.symm))

theorem shift_step (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (x : α) : |shift π m f (π x) - shift π m f x| ≤ 2*M/m := by
  have he : (∑ j ∈ range m, f ((π ^ j) (π x))) - (∑ j ∈ range m, f ((π ^ j) x)) =
      f ((π ^ m) x) - f x := by
    have e := (sum_range_succ' (fun j => f ((π ^ j) x)) m).symm.trans
      (sum_range_succ (fun j => f ((π ^ j) x)) m)
    simp only [pow_succ, Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at e
    linarith
  rw [shift_def, shift_def, ← sub_div, he, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [hb ((π ^ m) x), hb x])

theorem shift_pow (π : Equiv.Perm α) (m j : ℕ) {f : α → ℝ} {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (x : α) :
    |shift π m f ((π ^ j) x) - shift π m f x| ≤ 2*M*j/m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    apply (abs_sub_le _ (shift π m f ((π ^ j) x)) _).trans
    apply (add_le_add (shift_step π m hb _) ih).trans
    push_cast
    exact le_of_eq (by ring)

theorem shift_twice (π : Equiv.Perm α) (m : ℕ) {k : ℕ} (hk : 0 < k)
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) (x : α) :
    |shift π m (shift π k f) x - shift π m f x| ≤ 2*M*k/m := by
  rw [shift_comm (Commute.refl π)]
  conv_lhs =>
    rhs
    rw [← expect_const (nonempty_range_iff.mpr hk.ne') (shift π m f x)]
  unfold shift
  rw [← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply expect_le (nonempty_range_iff.mpr hk.ne')
  intro j hj
  apply (shift_pow π m j hb x).trans
  gcongr
  exact le_of_lt (mem_range.mp hj)

theorem sq_le_sq_add {x y d M : ℝ} (hb : |y| ≤ M) (he : |x - y| ≤ d) :
    y^2 ≤ x^2 + 2*M*d := by
  have h : y*(y-x) ≤ M*d := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm y]
    exact mul_le_mul hb he (abs_nonneg _) ((abs_nonneg _).trans hb)
  nlinarith only [h, sq_nonneg (x-y)]

theorem shift_energy [Fintype α] [Nonempty α] (π : Equiv.Perm α)
    {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    (𝔼 x, (shift π m f x - shift π k f x)^2) + 4*(𝔼 x, (shift π n f x)^2) ≤
      2*(𝔼 x, (shift π m f x)^2) + 2*(𝔼 x, (shift π k f x)^2) +
      (8*M^2*(m+k))/n := by
  let a := shift π m f
  let b := shift π k f
  let c := shift π n f
  let u := fun x => a x + b x
  have e (x : α) : 4*(c x)^2 ≤ (shift π n u x)^2 + (8*M^2*(m+k))/n := by
    have hc : |2 * c x| ≤ 2*M := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (shift_bound π n hM hb _) (by norm_num)
    have h : |shift π n u x - 2 * c x| ≤ 2*M*m/n + 2*M*k/n := by
      unfold u
      rw [shift_add, show shift π n a x + shift π n b x - 2*c x =
          (shift π n a x - c x) + (shift π n b x - c x) by ring]
      exact (abs_add_le _ _).trans
        (add_le_add (shift_twice π n hm hM hb x) (shift_twice π n hk hM hb x))
    have he := sq_le_sq_add hc h
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have h := expect_le_expect (s := (univ : Finset α)) fun x _ => e x
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at h
  have huh := shift_L2 π hn u
  have hp : (𝔼 x, (a x-b x)^2) + (𝔼 x, (u x)^2) = 2*(𝔼 x, (a x)^2)+2*(𝔼 x, (b x)^2) := by
    rw [← expect_add_distrib, mul_expect, mul_expect, ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    unfold u
    ring
  change (𝔼 x, (a x-b x)^2) + 4*(𝔼 x, (c x)^2) ≤ _
  dsimp only [a, b, c, u] at h huh hp ⊢
  linarith only [h, huh, hp]

theorem shift_inverse_reindex (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) :
    shift π⁻¹ m f x = shift π m f ((π⁻¹ ^ (m-1)) x) := by
  rw [shift_def, shift_def, ← sum_range_reflect (fun j => f ((π⁻¹ ^ j) x)) m]
  apply congrArg (· / (m : ℝ))
  apply sum_congr rfl
  intro i hi
  have h : m-1 = i+(m-1-i) := by have := mem_range.mp hi; omega
  calc f ((π⁻¹ ^ (m-1-i)) x)
    _ = f ((π ^ i) ((π⁻¹ ^ (i + (m-1-i))) x)) := by
      rw [pow_add, Equiv.Perm.mul_apply, inv_pow π i, ← Equiv.Perm.mul_apply, mul_inv_cancel]
      rfl
    _ = _ := by rw [← h]

theorem shift_dual [Fintype α] (π : Equiv.Perm α) (m : ℕ) (f g : α → ℝ) :
    (𝔼 x, shift π m f x * g x) = 𝔼 x, f x * shift π⁻¹ m g x := by
  simp only [shift, expect_mul, mul_expect]
  rw [expect_comm, expect_comm (f := fun x j => f x * g ((π⁻¹ ^ j) x))]
  apply expect_congr rfl
  intro j _
  apply Fintype.expect_equiv (π ^ j)
  intro x
  rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel]
  rfl

theorem jump_pow [Fintype α] (π : Equiv.Perm α) (j : ℕ) (g : α → ℝ) :
    (𝔼 x, |g ((π ^ j) x) - g x|) ≤ j * 𝔼 x, |g (π x) - g x| := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    have h := expect_le_expect (s := (univ : Finset α))
      fun x _ => abs_sub_le (g (π ((π ^ j) x))) (g ((π ^ j) x)) (g x)
    rw [expect_add_distrib, perm_mean (π ^ j) (fun x => |g (π x) - g x|)] at h
    rw [Nat.cast_succ]
    linarith only [h, ih]

theorem jump_inv [Fintype α] (π : Equiv.Perm α) (g : α → ℝ) :
    (𝔼 x, |g (π⁻¹ x) - g x|) = 𝔼 x, |g (π x) - g x| := by
  apply Fintype.expect_equiv π⁻¹
  intro x
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, abs_sub_comm]

theorem shift_jump [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (g : α → ℝ) :
    (𝔼 x, |shift π m g x - g x|) ≤ m * 𝔼 x, |g (π x) - g x| := by
  have h (x : α) : |shift π m g x - g x| ≤ 𝔼 j ∈ range m, |g ((π ^ j) x) - g x| := by
    calc |shift π m g x - g x|
      _ = |𝔼 j ∈ range m, (g ((π ^ j) x) - g x)| := by
        rw [expect_sub_distrib, expect_const (nonempty_range_iff.mpr hm.ne'), shift]
      _ ≤ _ := abs_expect_le _ _
  apply (expect_le_expect fun x _ => h x).trans
  rw [expect_comm]
  apply expect_le (nonempty_range_iff.mpr hm.ne')
  intro j hj
  apply (jump_pow π j g).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt (mem_range.mp hj))
    (expect_nonneg fun _ _ => abs_nonneg _)

theorem expect_product_sub [Fintype α] {f : α → ℝ} (g h : α → ℝ) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    |(𝔼 x, f x * g x) - 𝔼 x, f x * h x| ≤ M * 𝔼 x, |g x - h x| := by
  rw [← expect_sub_distrib, mul_expect]
  apply (abs_expect_le _ _).trans
  apply expect_le_expect
  intro x _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

theorem shift_tester [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m)
    {f : α → ℝ} (g : α → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    |(𝔼 x, shift π m f x * g x) - 𝔼 x, f x * g x| ≤ M * (m * 𝔼 x, |g (π x) - g x|) := by
  rw [shift_dual, ← jump_inv π g]
  exact (expect_product_sub _ _ hb).trans (mul_le_mul_of_nonneg_left (shift_jump π⁻¹ hm g) hM)

end Average

end FourLines.FiniteRank

end
end SourceFiniteAverage

section SourceFiniteArrays

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

abbrev U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem U_le : U ≤ atTop := Ultrafilter.of_le _

def limit {X : Type*} [TopologicalSpace X] [Nonempty X] (f : ℕ → X) : X := U.limUnder f

theorem limit_compact {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {f : ℕ → X} {s : Set X} (hs : IsCompact s) (h : ∀ᶠ n in U, f n ∈ s) :
    Tendsto f U (𝓝 (limit f)) := by
  obtain ⟨x, _, hx⟩ := hs.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map f) h
  rw [Ultrafilter.coe_map] at hx
  have ht : Tendsto f U (𝓝 x) := hx
  rwa [limit, ht.limUnder_eq]

theorem limit_bounded {f : ℕ → ℝ} {M : ℝ} (h : ∀ᶠ n in U, |f n| ≤ M) :
    Tendsto f U (𝓝 (limit f)) :=
  limit_compact (isCompact_Icc (a := -M) (b := M)) (h.mono fun _ hn => abs_le.mp hn)

theorem limit_nonneg {f : ℕ → ℝ} {M : ℝ} (h : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ M) :
    Tendsto f U (𝓝 (limit f)) :=
  limit_compact (isCompact_Icc (a := 0) (b := M)) (.of_forall fun n => ⟨h n, hb n⟩)

theorem slow (p : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ n in U, p j n) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ ∀ᶠ n in U, ∀ j ≤ ν n, p j n := by
  let q := fun n k => ∀ j ≤ k, p j n
  let ν := fun n => Nat.findGreatest (q n) n
  have hq (k : ℕ) : ∀ᶠ n in U, q n k := by
    exact (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => h j
  refine ⟨ν, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [hq k, (eventually_ge_atTop k).filter_mono U_le] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  · filter_upwards [hq 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

abbrev Values (Ω : ℕ → Type*) := ∀ n, Ω n → ℝ
abbrev Perms (Ω : ℕ → Type*) := ∀ n, Equiv.Perm (Ω n)

def Bounded (f : Values Ω) (M : ℝ) : Prop := ∀ n x, |f n x| ≤ M

def mean (f : Values Ω) (n : ℕ) : ℝ := 𝔼 x, f n x

def mass (f : Values Ω) (n : ℕ) : ℝ := 𝔼 x, |f n x|

def diff (f g : Values Ω) (n : ℕ) : ℝ := 𝔼 x, |f n x - g n x|

def Near (f g : Values Ω) : Prop := Tendsto (diff f g) U (𝓝 0)

def Approaches (F : ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in U, diff (F j) g n ≤ ε

def Coherent (F : ℕ → Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ j ≥ K, ∀ k ≥ K, ∀ᶠ n in U, diff (F j) (F k) n ≤ ε

theorem toward_zero {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, f n ≤ ε) : Tendsto f U (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le (h n), ?_⟩
  intro ε hε
  exact (ht (ε/2) (by linarith)).mono fun _ hn => hn.trans_lt (by linarith)

theorem mass_nonneg (f : Values Ω) (n : ℕ) : 0 ≤ mass f n :=
  expect_nonneg fun _ _ => abs_nonneg _

theorem diff_nonneg (f g : Values Ω) (n : ℕ) : 0 ≤ diff f g n :=
  expect_nonneg fun _ _ => abs_nonneg _

theorem diff_comm (f g : Values Ω) (n : ℕ) : diff f g n = diff g f n := by
  exact expect_congr rfl fun _ _ => abs_sub_comm _ _

theorem diff_triangle (f g h : Values Ω) (n : ℕ) :
    diff f h n ≤ diff f g n + diff g h n := by
  unfold diff
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => abs_sub_le _ _ _

theorem diff_le (f g : Values Ω) (n : ℕ) : diff f g n ≤ mass f n + mass g n := by
  unfold diff mass
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => abs_sub _ _

theorem diff_means (f g : Values Ω) (n : ℕ) :
    |mean f n - mean g n| ≤ diff f g n := by
  unfold mean
  rw [← expect_sub_distrib]
  exact abs_expect_le _ _

theorem diff_masses (f g : Values Ω) (n : ℕ) :
    |mass f n - mass g n| ≤ diff f g n := by
  unfold mass
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_abs_sub_abs_le_abs_sub _ _)

section
variable [∀ n, Nonempty (Ω n)]

theorem Bounded.mass_le {f : Values Ω} {M : ℝ} (hf : Bounded f M) (n : ℕ) :
    mass f n ≤ M := expect_le univ_nonempty fun x _ => hf n x

theorem Bounded.limit_mean {f : Values Ω} {M : ℝ} (hf : Bounded f M) :
    Tendsto (mean f) U (𝓝 (limit (mean f))) :=
  limit_bounded (.of_forall fun n => (abs_expect_le _ _).trans (hf.mass_le n))

theorem Bounded.limit_mass {f : Values Ω} {M : ℝ} (hf : Bounded f M) :
    Tendsto (mass f) U (𝓝 (limit (mass f))) :=
  limit_nonneg (mass_nonneg _) hf.mass_le

theorem Bounded.limit_diff {f g : Values Ω} {M K : ℝ} (hf : Bounded f M) (hg : Bounded g K) :
    Tendsto (diff f g) U (𝓝 (limit (diff f g))) :=
  limit_nonneg (diff_nonneg _ _) fun n => (diff_le f g n).trans (add_le_add (hf.mass_le n) (hg.mass_le n))

end

theorem Near.refl (f : Values Ω) : Near f f := by
  have e : diff f f = fun _ => 0 := by funext n; simp [diff]
  rw [Near, e]
  exact tendsto_const_nhds

theorem Near.symm {f g : Values Ω} (h : Near f g) : Near g f := by
  rwa [Near, show diff g f = diff f g by funext n; exact diff_comm _ _ _]

theorem Near.trans {f g h : Values Ω} (hfg : Near f g) (hgh : Near g h) : Near f h := by
  have hh := Filter.Tendsto.add hfg hgh
  rw [add_zero] at hh
  exact squeeze_zero (diff_nonneg f h) (diff_triangle f g h) hh

theorem Near.eventually {f g : Values Ω} (h : Near f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, diff f g n ≤ ε := (tendsto_order.mp h).2 ε hε |>.mono fun _ hn => hn.le

theorem Near.of_eventually {f g : Values Ω}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, diff f g n ≤ ε) : Near f g :=
  toward_zero (diff_nonneg _ _) h

theorem Approaches.unique {F : ℕ → Values Ω} {g h : Values Ω}
    (hg : Approaches F g) (hh : Approaches F h) : Near g h := by
  apply Near.of_eventually
  intro ε hε
  have he : 0 < ε/2 := by linarith
  obtain ⟨j, hj, hj'⟩ := ((hg _ he).and (hh _ he)).exists
  filter_upwards [hj, hj'] with n hn hn'
  rw [diff_comm] at hn
  linarith only [diff_triangle g (F j) h n, hn, hn']

theorem Coherent.exists {F : ℕ → Values Ω} (h : Coherent F) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ Approaches F (fun n => F (ν n) n) := by
  choose K hK using fun i : ℕ => h (1/(i+1)) (by positivity)
  let p := fun l n => ∀ i ≤ l, ∀ j ≤ l, ∀ k ≤ l, K i ≤ j → K i ≤ k →
    diff (F j) (F k) n ≤ 1/(i+1)
  have hp (l : ℕ) : ∀ᶠ n in U, p l n := by
    refine (eventually_all_finite (Set.finite_Iic l)).mpr fun i _ =>
      (eventually_all_finite (Set.finite_Iic l)).mpr fun j _ =>
      (eventually_all_finite (Set.finite_Iic l)).mpr fun k _ => ?_
    by_cases hj : K i ≤ j
    · by_cases hk : K i ≤ k
      · exact (hK i j hj k hk).mono fun _ hn _ _ => hn
      · exact .of_forall fun _ _ hn => (hk hn).elim
    · exact .of_forall fun _ hn => (hj hn).elim
  obtain ⟨ν, hν, hv⟩ := slow p hp
  refine ⟨ν, hν, ?_⟩
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (K i)] with j hj
  filter_upwards [hv, hν.eventually (eventually_ge_atTop i), hν.eventually (eventually_ge_atTop j)]
    with n hn hin hjn
  exact (hn (ν n) le_rfl i hin j hjn (ν n) le_rfl hj (hj.trans hjn)).trans hi.le

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteArrays

section SourceFiniteProjection

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

open Average

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

def act (π : Perms Ω) (f : Values Ω) : Values Ω := fun n x => f n (π n x)
def inv (π : Perms Ω) : Perms Ω := fun n => (π n)⁻¹
def power (π : Perms Ω) (k : ℕ) : Perms Ω := fun n => π n ^ k

def shifts (π : Perms Ω) (f : Values Ω) (m : ℕ) : Values Ω := fun n => shift (π n) m (f n)

def Invariant (π : Perms Ω) (f : Values Ω) : Prop := Near (act π f) f

def Projects (π : Perms Ω) (f g : Values Ω) : Prop := Approaches (shifts π f) g

def energy (π : Perms Ω) (f : Values Ω) (m n : ℕ) : ℝ :=
  𝔼 x, (shifts π f m n x)^2

def asymptotic (π : Perms Ω) (f : Values Ω) (m : ℕ) : ℝ := limit (energy π f m)

omit [∀ n, Fintype (Ω n)] in
theorem Bounded.average {f : Values Ω} {M : ℝ} (hf : Bounded f M) (hM : 0 ≤ M)
    (π : Perms Ω) (m : ℕ) : Bounded (shifts π f m) M :=
  fun n => shift_bound (π n) m hM (hf n)

theorem energy_nonneg (π : Perms Ω) (f : Values Ω) (m n : ℕ) :
    0 ≤ energy π f m n := expect_nonneg fun _ _ => sq_nonneg _

section
variable [∀ n, Nonempty (Ω n)] {π : Perms Ω} {f : Values Ω} {M : ℝ}

omit [∀ n, Fintype (Ω n)] in
theorem Bounded.nonneg (hf : Bounded f M) : 0 ≤ M :=
  (abs_nonneg _).trans (hf 0 (Classical.arbitrary (Ω 0)))

theorem Bounded.limit_energy (hf : Bounded f M) (π : Perms Ω) (m : ℕ) :
    Tendsto (energy π f m) U (𝓝 (asymptotic π f m)) := by
  apply limit_nonneg (M := M^2) (energy_nonneg _ _ _)
  intro n
  exact expect_le univ_nonempty fun x _ => sq_le_sq' (abs_le.mp (hf.average hf.nonneg π m n x)).1
    (abs_le.mp (hf.average hf.nonneg π m n x)).2

theorem Bounded.asymptotic_le (hf : Bounded f M) (π : Perms Ω) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    asymptotic π f k ≤ asymptotic π f m + 4*M^2*m/k := by
  apply le_of_tendsto_of_tendsto' (hf.limit_energy π k)
    ((hf.limit_energy π m).add_const _)
  intro n
  have h := shift_energy (π n) hm hm hk hf.nonneg (hf n)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Fintype.expect_const, zero_add] at h
  simp only [energy, Arrays.shifts, div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem Bounded.energy_converges (hf : Bounded f M) (π : Perms Ω) :
    ∃ β : ℝ, (∀ m : ℕ, 0 < m → β ≤ asymptotic π f m) ∧
      Tendsto (asymptotic π f) atTop (𝓝 β) := by
  let S := (asymptotic π f) '' Set.Ioi 0
  have hS : S.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, _, rfl⟩
    exact ge_of_tendsto (hf.limit_energy π m) (.of_forall (energy_nonneg π f m))
  have hl (m : ℕ) (hm : 0 < m) : sInf S ≤ asymptotic π f m := csInf_le hb ⟨m, hm, rfl⟩
  refine ⟨sInf S, hl, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact ha.trans_le (hl m hm)
  · intro a ha
    obtain ⟨_, ⟨m, hm, rfl⟩, hma⟩ := exists_lt_of_csInf_lt hS ha
    have ht : Tendsto (fun k : ℕ => 4*M^2*m/k) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    filter_upwards [(tendsto_order.mp ht).2 _ (sub_pos.mpr hma), eventually_gt_atTop 0]
      with k hk hk'
    apply (hf.asymptotic_le π hm hk').trans_lt
    linarith only [hk]

theorem Bounded.coherent (hf : Bounded f M) (π : Perms Ω) : Coherent (shifts π f) := by
  obtain ⟨β, hl, he⟩ := hf.energy_converges π
  intro ε hε
  have he' : β < β + ε^2/8 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((tendsto_order.mp he).2 _ he').and (eventually_gt_atTop 0))
  refine ⟨K, ?_⟩
  intro j hj k hk
  obtain ⟨hj', hj0⟩ := hK j hj
  obtain ⟨hk', hk0⟩ := hK k hk
  have ht : Tendsto (fun r : ℕ => 8*M^2*(j+k)/r) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨r, hr, hr0⟩ := (((tendsto_order.mp ht).2 (ε^2/4) (by positivity)).and
    (eventually_gt_atTop 0)).exists
  have hr' : β - ε^2/16 < asymptotic π f r := by
    exact (sub_lt_self _ (by positivity : 0 < ε^2/16)).trans_le (hl _ hr0)
  filter_upwards [(tendsto_order.mp (hf.limit_energy π j)).2 _ hj',
    (tendsto_order.mp (hf.limit_energy π k)).2 _ hk',
    (tendsto_order.mp (hf.limit_energy π r)).1 _ hr'] with n h1 h2 h3
  have h4 := shift_energy (π n) hj0 hk0 hr0 hf.nonneg (hf n)
  have h5 := sq_expect univ_nonempty
    (fun x => |shift (π n) j (f n) x - shift (π n) k (f n) x|)
  simp only [sq_abs] at h5
  apply le_of_sq_le_sq _ hε.le
  simp only [energy, diff, Arrays.shifts] at h1 h2 h3 ⊢
  linarith only [h1, h2, h3, h4, h5, hr]

theorem Bounded.project (hf : Bounded f M) (π : Perms Ω) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ Projects π f (fun n => shifts π f (ν n) n) :=
  (hf.coherent π).exists

theorem Bounded.projects (hf : Bounded f M) (π : Perms Ω) :
    ∃ g : Values Ω, Bounded g M ∧ Projects π f g := by
  obtain ⟨ν, _, hp⟩ := hf.project π
  exact ⟨_, fun n => hf.average hf.nonneg π (ν n) n, hp⟩

end

variable {f g h : Values Ω} {π σ : Perms Ω}

theorem diff_act (π : Perms Ω) (f g : Values Ω) (n : ℕ) :
    diff (act π f) (act π g) n = diff f g n :=
  perm_mean (π n) (fun x => |f n x - g n x|)

theorem Near.map (h : Near f g) (π : Perms Ω) : Near (act π f) (act π g) := by
  rwa [Near, show diff (act π f) (act π g) = diff f g by funext n; exact diff_act _ _ _ _]

theorem Invariant.congr (hi : Invariant π f) (h : Near f g) : Invariant π g :=
  ((h.symm.map π).trans hi).trans h

theorem Near.scale_zero {r : ℝ} (h : Near f g) :
    Tendsto (fun n => r * diff f g n) U (𝓝 0) := by
  simpa only [mul_zero] using Filter.Tendsto.const_mul r h

theorem Invariant.inverse (h : Invariant π f) : Invariant (inv π) f := by
  have he : diff (act (inv π) f) f = diff (act π f) f := by
    funext n
    exact jump_inv (π n) (f n)
  rwa [Invariant, Near, he]

theorem Invariant.iterate (h : Invariant π f) (j : ℕ) : Invariant (power π j) f :=
  squeeze_zero (diff_nonneg _ _) (fun n => jump_pow (π n) j (f n)) (Near.scale_zero h)

theorem Invariant.average (h : Invariant π f) {m : ℕ} (hm : 0 < m) :
    Near (shifts π f m) f :=
  squeeze_zero (diff_nonneg _ _) (fun n => shift_jump (π n) hm (f n)) (Near.scale_zero h)

theorem Approaches.invariant {F : ℕ → Values Ω} (h : Approaches F g)
    (hi : ∀ j, Invariant π (F j)) : Invariant π g := by
  apply Near.of_eventually
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨j, hj⟩ := (h _ he).exists
  filter_upwards [hj, Near.eventually (hi j) he] with n hn hn'
  have ha := diff_triangle (act π g) (act π (F j)) g n
  rw [diff_act, diff_comm g] at ha
  linarith only [ha, hn, hn', diff_triangle (act π (F j)) (F j) g n]

theorem Approaches.congr {F : ℕ → Values Ω} (h : Approaches F g) (h' : Near g f) :
    Approaches F f := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  filter_upwards [h _ he] with j hj
  filter_upwards [hj, h'.eventually he] with n hn hn'
  linarith only [hn, hn', diff_triangle (F j) g f n]

theorem diff_shifts (π : Perms Ω) (f g : Values Ω) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    diff (shifts π f m) (shifts π g m) n ≤ diff f g n := by
  simpa only [diff, shifts, shift_sub] using shift_L1 (π n) hm (fun x => f n x - g n x)

theorem Projects.left (hp : Projects π f g) (h' : Near f h) : Projects π h g := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  filter_upwards [hp _ he, eventually_gt_atTop 0] with j hj hj0
  filter_upwards [hj, h'.symm.eventually he] with n hn hn'
  linarith only [hn, hn', diff_shifts π h f hj0 n,
    diff_triangle (shifts π h j) (shifts π f j) g n]

theorem Projects.inverse (hp : Projects π f g) (hi : Invariant π g) : Projects (inv π) f g := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  filter_upwards [hp _ he] with j hj
  let ρ := power (inv π) (j-1)
  have heq : shifts (inv π) f j = act ρ (shifts π f j) := by
    funext n x
    exact shift_inverse_reindex (π n) j (f n) x
  filter_upwards [hj, Near.eventually (hi.inverse.iterate (j-1)) he] with n hn hn'
  rw [heq]
  apply (diff_triangle _ (act ρ g) _ _).trans
  rw [diff_act]
  exact (add_le_add hn hn').trans (by linarith)

theorem small_mul {ε : ℝ} (hε : 0 < ε) (M : ℝ) : ∃ t : ℝ, 0 < t ∧ M*t < ε := by
  refine ⟨ε/(|M|+1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (le_abs_self M) hε.le
  linarith

section
variable [∀ n, Nonempty (Ω n)] {M : ℝ}

theorem Projects.invariant (hp : Projects π f g) (hf : Bounded f M) : Invariant π g := by
  obtain ⟨ν, hν, hv⟩ := hf.project π
  let a := fun n => shifts π f (ν n) n
  have ha : Invariant π a := by
    have ht : Tendsto (fun n => 2*M/(ν n)) U (𝓝 (0 : ℝ)) :=
      (tendsto_natCast_atTop_atTop.comp hν).const_div_atTop _
    apply squeeze_zero (diff_nonneg _ _) _ ht
    intro n
    exact expect_le univ_nonempty fun x _ => shift_step (π n) (ν n) (hf n) x
  exact ha.congr (Approaches.unique hv hp)

theorem Projects.tester {z : Values Ω} {K : ℝ} (hp : Projects π f g)
    (hf : Bounded f M) (hz : Bounded z K) (hi : Invariant π z) :
    Tendsto (fun n => (𝔼 x, z n x * g n x) - 𝔼 x, z n x * f n x) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t, ht, hK⟩ := small_mul (half_pos hε) K
  obtain ⟨m, hm, hm'⟩ := ((hp t ht).and (eventually_gt_atTop 0)).exists
  have htend : Tendsto (fun n => M * (m * diff (act π z) z n)) U (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (Near.scale_zero (r := (m : ℝ)) hi).const_mul M
  filter_upwards [hm, (tendsto_order.mp htend).2 _ (half_pos hε)] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  apply lt_of_le_of_lt (abs_sub_le _ (𝔼 x, z n x * shifts π f m n x) _)
  have he := (expect_product_sub (shifts π f m n) (g n) (hz n)).trans
    (mul_le_mul_of_nonneg_left hn hz.nonneg)
  have he' := shift_tester (π n) hm' (z n) hf.nonneg (hf n)
  rw [abs_sub_comm] at he'
  simp only [mul_comm _ (z n _)] at he'
  change |(𝔼 x, z n x * f n x) - 𝔼 x, z n x * shifts π f m n x| ≤
    M * (m * diff (act π z) z n) at he'
  linarith only [he, he', hK, hn']

end

theorem Projects.means (hp : Projects π f g) :
    Tendsto (fun n => mean g n - mean f n) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm, hm'⟩ := ((hp _ (half_pos hε)).and (eventually_gt_atTop 0)).exists
  filter_upwards [hm] with n hn
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  have h := (diff_means (shifts π f m) g n).trans hn
  simpa only [mean, shifts, shift_mean (π n) hm'] using h.trans_lt (half_lt_self hε)

theorem Projects.contraction {u v : Values Ω} (hp : Projects π f g)
    (hp' : Projects π u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, diff g v n ≤ diff f u n + ε := by
  obtain ⟨m, hm, hm', hm0⟩ := ((hp _ (half_pos hε)).and
    ((hp' _ (half_pos hε)).and (eventually_gt_atTop 0))).exists
  filter_upwards [hm, hm'] with n hn hn'
  rw [diff_comm] at hn
  linarith only [hn, hn', diff_shifts π f u hm0 n, diff_triangle g (shifts π f m) v n,
    diff_triangle (shifts π f m) (shifts π u m) v n]

theorem Projects.transverse (hp : Projects π f g) (hi : Invariant σ f)
    (hc : ∀ n, Commute (π n) (σ n)) : Invariant σ g := by
  apply Approaches.invariant hp
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h : act σ (shifts π f 0) = shifts π f 0 := by
      funext n x
      simp only [act, shifts, shift_zero]
    rw [Invariant, h]
    exact Near.refl _
  have h : act σ (shifts π f j) = shifts π (act σ f) j := by
    funext n x
    unfold act shifts shift
    apply expect_congr rfl
    intro k _
    exact congrArg (f n) (congrArg (fun τ : Equiv.Perm (Ω n) => τ x) ((hc n).pow_left k).eq)
  rw [Invariant, h]
  exact squeeze_zero (diff_nonneg _ _) (diff_shifts π _ _ hj) hi

theorem Projects.square {z : Values Ω} (hp : Projects π f g) (hq : Projects σ g z) :
    Approaches (fun j => shifts σ (shifts π f j) j) z := by
  intro ε hε
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε), eventually_gt_atTop 0] with j hj hj' hj0
  filter_upwards [hj, hj'] with n hn hn'
  apply (diff_triangle _ (shifts σ g j) _ n).trans
  exact (add_le_add ((diff_shifts _ _ _ hj0 _).trans hn) hn').trans (by linarith)

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteProjection

section SourceFiniteMaximal

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

open Average

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

def Controlled (F : ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ k : ℕ, ∀ᶠ n in U,
    ∃ E : Ω n → ℝ, (∀ x, 0 ≤ E x) ∧ (𝔼 x, E x) ≤ ε ∧
      ∀ j : ℕ, m ≤ j → j ≤ k → ∀ x, |F j n x - g n x| ≤ E x

variable {π σ : Perms Ω} {f g h : Values Ω} {M : ℝ}

theorem envelope {F : ℕ → Values Ω} (h : ∀ j : ℕ, 0 < j → Near (F j) g)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n in U, ∃ E : Ω n → ℝ, (∀ x, 0 ≤ E x) ∧ (𝔼 x, E x) ≤ ε ∧
      ∀ j : ℕ, 0 < j → j ≤ k → ∀ x, |F j n x - g n x| ≤ E x := by
  induction k generalizing ε with
  | zero =>
    filter_upwards with n
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · simpa only [Finset.expect, sum_const_zero, smul_zero] using hε.le
    · intro j hj hj'
      omega
  | succ k ih =>
    filter_upwards [ih (half_pos hε), (h (k+1) (by omega)).eventually (half_pos hε)]
      with n hn hn'
    obtain ⟨E, hE, hmean, hbound⟩ := hn
    refine ⟨fun x => E x + |F (k+1) n x - g n x|, fun x => add_nonneg (hE x) (abs_nonneg _), ?_, ?_⟩
    · rw [expect_add_distrib]
      exact (add_le_add hmean hn').trans (by linarith)
    · intro j hj hj' x
      by_cases h : j = k+1
      · rw [h]
        exact le_add_of_nonneg_left (hE x)
      · exact (hbound j hj (by omega) x).trans (le_add_of_nonneg_right (abs_nonneg _))

section
variable [∀ n, Nonempty (Ω n)]

theorem Projects.controlled (hp : Projects π f g) (hf : Bounded f M) (hg : Bounded g M) :
    Controlled (shifts π f) g := by
  intro ε hε
  have he : 0 < ε/4 := by linarith
  have hM := hf.nonneg
  obtain ⟨t, ht, ht'⟩ := small_mul he (2*M/(ε/4))
  obtain ⟨s, hs, hs0⟩ := ((hp t ht).and (eventually_gt_atTop 0)).exists
  have htend : Tendsto (fun j : ℕ => 2*M*s/j) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (((tendsto_order.mp htend).2 _ he).and (eventually_gt_atTop 0))
  refine ⟨m, ?_⟩
  intro k
  filter_upwards [hs, envelope (F := shifts π g) (fun _ hj =>
      (hp.invariant hf).average hj) he k] with n hn hn'
  obtain ⟨E, hE, hmean, hbound⟩ := hn'
  let d := fun x => |shifts π f s n x - g n x|
  have hd (x) : 0 ≤ d x := abs_nonneg _
  have hb (x) : d x ≤ 2*M := by
    exact (abs_sub _ _).trans ((add_le_add (hf.average hM π s n x) (hg n x)).trans (by linarith))
  refine ⟨fun x => ε/4 + maximal (π n) k d x + E x, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (add_nonneg he.le (maximal_nonneg _ _ _ _)) (hE x)
  · rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
    have h' := (maximal_L1 (π n) k (by positivity) hd hb he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity)))
    linarith only [h', hmean, ht']
  · intro j hj hj' x
    obtain ⟨hjs, hj0⟩ := hm j hj
    have h₁ : |shifts π f j n x - shift (π n) j (shifts π f s n) x| ≤ ε/4 := by
      rw [abs_sub_comm]
      exact (shift_twice _ j hs0 hM (hf n) _).trans hjs.le
    have h₂ : |shift (π n) j (shifts π f s n) x - shifts π g j n x| ≤ maximal (π n) k d x := by
      change |shift (π n) j _ _ - shift (π n) j _ _| ≤ _
      rw [← shift_sub]
      exact (shift_abs_le _ _ _ _).trans (le_maximal (π n) hj' d x)
    exact (abs_sub_le _ (shifts π g j n x) _).trans
      (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) (hbound _ hj0 hj' x))

theorem Controlled.compose {F : ℕ → Values Ω} (hF : Controlled F g)
    (hb : ∀ j, Bounded (F j) M) (hg : Bounded g M) (hh : Controlled (shifts σ g) h) :
    Controlled (fun j => shifts σ (F j) j) h := by
  intro ε hε
  have he : 0 < ε/3 := by linarith
  have hM := hg.nonneg
  obtain ⟨t, ht, ht'⟩ := small_mul he (2*M/(ε/3))
  obtain ⟨m, hm⟩ := hF t ht
  obtain ⟨l, hl⟩ := hh _ he
  refine ⟨max m l, ?_⟩
  intro k
  filter_upwards [hm k, hl k] with n hn hn'
  obtain ⟨E, hE, hmean, hbound⟩ := hn
  obtain ⟨D, hD, hmean', hbound'⟩ := hn'
  let d := fun x => min (E x) (2*M)
  have hd (x) : 0 ≤ d x := le_min (hE x) (by positivity)
  have hc : (𝔼 x, d x) ≤ t := (expect_le_expect (fun _ _ => min_le_left _ _)).trans hmean
  refine ⟨fun x => maximal (σ n) k d x + D x, ?_, ?_, ?_⟩
  · exact fun x => add_nonneg (maximal_nonneg _ _ _ _) (hD x)
  · rw [expect_add_distrib]
    have h' := (maximal_L1 (σ n) k (M := 2*M) (by positivity) hd
      (fun _ => min_le_right _ _) he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))
    linarith only [h', hmean', ht']
  · intro j hj hj' x
    obtain ⟨hmj, hlj⟩ := max_le_iff.mp hj
    apply (abs_sub_le _ (shifts σ g j n x) _).trans
    apply add_le_add _ (hbound' j hlj hj' x)
    unfold shifts
    rw [← shift_sub]
    apply (shift_abs_le _ _ _ _).trans
    apply le_trans _ (le_maximal (σ n) hj' d x)
    apply shift_le
    intro y
    exact le_min (hbound j hmj hj' y) ((abs_sub _ _).trans
      ((add_le_add (hb j n y) (hg n y)).trans (by linarith)))

theorem Projects.controlled_square (hp : Projects π f g) (hq : Projects σ g h)
    (hf : Bounded f M) (hg : Bounded g M) (hh : Bounded h M) :
    Controlled (fun j => shifts σ (shifts π f j) j) h :=
  (hp.controlled hf hg).compose (hf.average hf.nonneg π) hg (hq.controlled hg hh)

end

def gate (p : Prop) : ℝ := if p then 1 else 0

def freq {α : Type*} [Fintype α] (p : α → Prop) : ℝ := 𝔼 x, gate (p x)

theorem gate_nonneg (p : Prop) : 0 ≤ gate p := by unfold gate; split <;> norm_num

theorem gate_le (p : Prop) : gate p ≤ 1 := by unfold gate; split <;> norm_num

theorem gate_of {p : Prop} (hp : p) : gate p = 1 := if_pos hp

theorem gate_of_not {p : Prop} (hp : ¬ p) : gate p = 0 := if_neg hp

theorem gate_mono {p q : Prop} (h : p → q) : gate p ≤ gate q := by
  by_cases hp : p
  · rw [gate_of hp, gate_of (h hp)]
  · rw [gate_of_not hp]
    exact gate_nonneg _

section
variable {α ι : Type*} [Fintype α] {p q : α → Prop}

theorem freq_nonneg (p : α → Prop) : 0 ≤ freq p :=
  expect_nonneg fun _ _ => gate_nonneg _

theorem freq_le [Nonempty α] (p : α → Prop) : freq p ≤ 1 :=
  expect_le univ_nonempty fun _ _ => gate_le _

theorem freq_mono (h : ∀ x, p x → q x) : freq p ≤ freq q :=
  expect_le_expect fun x _ => gate_mono (h x)

theorem freq_or (p q : α → Prop) :
    freq (fun x => p x ∨ q x) ≤ freq p + freq q := by
  unfold freq
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases h : p x ∨ q x
  · rw [gate_of h]
    rcases h with hp | hq
    · rw [gate_of hp]
      exact le_add_of_nonneg_right (gate_nonneg _)
    · rw [gate_of hq]
      exact le_add_of_nonneg_left (gate_nonneg _)
  · rw [gate_of_not h]
    exact add_nonneg (gate_nonneg _) (gate_nonneg _)

theorem freq_union (S : Finset ι) (p : ι → α → Prop) :
    freq (fun x => ∃ j ∈ S, p j x) ≤ ∑ j ∈ S, freq (p j) := by
  induction S using Finset.induction_on with
  | empty => simp [freq, gate, Finset.expect]
  | insert j S hj ih =>
    rw [sum_insert hj]
    apply le_trans _ (add_le_add le_rfl ih)
    apply le_trans _ (freq_or _ _)
    apply freq_mono
    rintro x ⟨i, hi, hp⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact .inl hp
    · exact .inr ⟨_, hi, hp⟩

theorem freq_markov {f : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, p x → t ≤ f x) :
    freq p ≤ (𝔼 x, f x) / t := by
  rw [le_div_iff₀ ht, freq, expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hp : p x
  · rw [gate_of hp, one_mul]
    exact h x hp
  · rw [gate_of_not hp, zero_mul]
    exact hf x

theorem freq_maximal (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) :
    freq (fun x => t < maximal π K f x) ≤ (𝔼 x, f x) / t := by
  rw [le_div_iff₀ ht, freq, expect_mul]
  simpa only [gate, ite_mul, one_mul, zero_mul] using maximal_weak π K hf ht

theorem freq_iterates (π : Equiv.Perm α) (K : ℕ) (p : α → Prop) :
    freq (fun x => ∃ j ∈ range K, p ((π ^ j) x)) ≤ K * freq p := by
  apply (freq_union (range K) (fun j x => p ((π ^ j) x))).trans
  have he (j : ℕ) : freq (fun x => p ((π ^ j) x)) = freq p :=
    perm_mean (π ^ j) (fun x => gate (p x))
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]

end

def Profile (F : ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ k : ℕ, ∀ᶠ n in U,
    freq (fun x => ∃ j : ℕ, m ≤ j ∧ j ≤ k ∧ ε < |F j n x - g n x|) ≤ δ

theorem Controlled.profile {F : ℕ → Values Ω} (h : Controlled F g) : Profile F g := by
  intro ε hε δ hδ
  obtain ⟨m, hm⟩ := h (δ*ε) (by positivity)
  refine ⟨m, ?_⟩
  intro k
  filter_upwards [hm k] with n hn
  obtain ⟨E, hE, hmean, hbound⟩ := hn
  apply le_trans _ ((div_le_iff₀ hε).mpr hmean)
  apply freq_markov hε hE
  rintro x ⟨j, hj, hj', hx⟩
  exact hx.le.trans (hbound j hj hj' x)

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteMaximal

section SourceFiniteGraph

open Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank

def port (F : Family) (r : Fin 4) (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) := F.mark z r

structure GraphPatch (F : Family) (L a : ℝ) where
  one_le : 1 ≤ L
  pos : 0 < a
  small : a ≤ 1
  labels : Finset (EuclideanSpace ℝ (Fin 2))
  subset : labels ⊆ F.points
  loc : (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ
  inj : Set.InjOn loc ↑F.centers
  horiz : ∀ z ∈ F.centers, |(loc z).1| ≤ 1
  graph : (EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ
  slope : (EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ
  height_bound : ∀ i ∈ labels, ∀ x : ℝ, |x| ≤ 1 → |graph i x| ≤ L
  slope_bound : ∀ i ∈ labels, ∀ x : ℝ, |x| ≤ 1 → |slope i x| ≤ L
  slope_lip : ∀ i ∈ labels, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    |slope i y - slope i x| ≤ L * |y - x|
  taylor : ∀ i ∈ labels, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    |graph i y - graph i x - slope i x * (y - x)| ≤ L * (y - x)^2
  through : ∀ z ∈ F.centers, ∀ r : Fin 4,
    port F r z ∈ labels ∧ graph (port F r z) (loc z).1 = (loc z).2
  transverse : ∀ z ∈ F.centers, ∀ w ∈ F.centers, ∀ r s : Fin 4, r ≠ s →
    a ≤ |slope (port F r z) (loc z).1 - slope (port F s w) (loc w).1|
  pair : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j →
    ∀ T : Finset ℝ, (∀ x ∈ T, |x| ≤ 1 ∧ graph i x = graph j x) → T.card ≤ 2

end FourLines.FiniteRank

end
end SourceFiniteGraph

section SourceFiniteRank

open Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank

def step (x : ℝ) : ℝ := if x < 0 then 0 else if x = 0 then 1 / 2 else 1

@[simp] theorem step_zero : step 0 = 1 / 2 := by simp [step]

theorem step_bounds (x : ℝ) : 0 ≤ step x ∧ step x ≤ 1 := by
  unfold step
  split_ifs <;> norm_num

theorem step_mono : Monotone step := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [step, if_pos hx]
    exact (step_bounds y).1
  · subst x
    rcases h.eq_or_lt with he | hy
    · rw [he]
    · rw [step_zero, step, if_neg hy.not_gt, if_neg hy.ne']
      norm_num
  · have hy := hx.trans_le h
    rw [step, if_neg hx.not_gt, if_neg hx.ne', step, if_neg hy.not_gt, if_neg hy.ne']

theorem step_prod (x y : ℝ) : 0 ≤ (step y - step x) * (y - x) := by
  rcases le_total x y with h | h
  · exact mul_nonneg (sub_nonneg.mpr (step_mono h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (step_mono h)) (sub_nonpos.mpr h)

theorem step_at_zero (y : ℝ) : (step y - step 0) * (y - 0) = |y| / 2 := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [abs_of_neg h, step_zero, step, if_pos h]
    ring
  · subst y
    simp
  · rw [abs_of_pos h, step_zero, step, if_neg h.not_gt, if_neg h.ne']
    ring

def chord (u v p q : ℝ × ℝ) : ℝ :=
  (v.1 - u.1) * (q.1 - p.1) + (v.2 - u.2) * (q.2 - p.2)

def gap (p q : ℝ × ℝ) : ℝ := |q.1 - p.1| + |q.2 - p.2|

theorem gap_nonneg (p q : ℝ × ℝ) : 0 ≤ gap p q := by
  unfold gap
  positivity

theorem gap_pos {p q : ℝ × ℝ} (h : p ≠ q) : 0 < gap p q := by
  unfold gap
  by_cases h₁ : q.1 = p.1
  · have h₂ : q.2 ≠ p.2 := fun h₂ => h (Prod.ext h₁.symm h₂.symm)
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr h₂))
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h₁)) (abs_nonneg _)

theorem chord_le_gap (u v p q : ℝ × ℝ) : chord u v p q ≤ gap u v * gap p q := by
  unfold chord gap
  have one := le_abs_self ((v.1 - u.1) * (q.1 - p.1))
  have two := le_abs_self ((v.2 - u.2) * (q.2 - p.2))
  rw [abs_mul] at one two
  linarith only [one, two, mul_nonneg (abs_nonneg (v.1 - u.1)) (abs_nonneg (q.2 - p.2)),
    mul_nonneg (abs_nonneg (v.2 - u.2)) (abs_nonneg (q.1 - p.1))]

def drift (L : ℝ) : ℝ := 5 * (L + 1)^2

def sep (L a : ℝ) : ℝ := a / (4 * (L + 2))

namespace GraphPatch

variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)

def n : ℝ := P.labels.card

theorem n_nonneg : 0 ≤ P.n := Nat.cast_nonneg _

include P in
theorem L_pos : 0 < L := lt_of_lt_of_le zero_lt_one P.one_le

include P in
theorem sep_pos : 0 < sep L a := by
  have := P.pos
  have := P.L_pos
  unfold sep
  positivity

def residual (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) := p.2 - P.graph i p.1

def alpha (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) := step (P.residual i p)

def rank (p : ℝ × ℝ) : ℝ × ℝ :=
  (drift L * P.n * p.1 - ∑ i ∈ P.labels, P.alpha i p * P.slope i p.1,
   P.n * p.2 + ∑ i ∈ P.labels, P.alpha i p)

def gain (i : (EuclideanSpace ℝ (Fin 2))) (p q : ℝ × ℝ) : ℝ :=
  (P.alpha i q - P.alpha i p) * (P.residual i q - P.residual i p)

theorem gain_nonneg (i : (EuclideanSpace ℝ (Fin 2))) (p q : ℝ × ℝ) : 0 ≤ P.gain i p q := step_prod _ _

theorem gain_hit {i : (EuclideanSpace ℝ (Fin 2))} {p : ℝ × ℝ} (hp : P.graph i p.1 = p.2) (q : ℝ × ℝ) :
    P.gain i p q = |P.residual i q| / 2 := by
  have he : P.residual i p = 0 := sub_eq_zero.mpr hp.symm
  unfold gain alpha
  rw [he, step_at_zero]

def term (i : (EuclideanSpace ℝ (Fin 2))) (p q : ℝ × ℝ) : ℝ :=
  (P.alpha i q - P.alpha i p) * (q.2 - p.2) -
  (P.alpha i q * P.slope i q.1 - P.alpha i p * P.slope i p.1) * (q.1 - p.1)

theorem term_lower (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    P.gain i p q - 2 * L * (q.1 - p.1)^2 ≤ P.term i p q := by
  have ha : |P.alpha i q - P.alpha i p| ≤ 1 := by
    unfold alpha
    obtain ⟨hb, hc⟩ := step_bounds (P.residual i q)
    obtain ⟨hd, he⟩ := step_bounds (P.residual i p)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |P.alpha i q| ≤ 1 := by
    unfold alpha
    rcases step_bounds (P.residual i q) with ⟨hb, hc⟩
    rwa [abs_of_nonneg hb]
  have h₁ : |(P.alpha i q - P.alpha i p) *
      (P.graph i q.1 - P.graph i p.1 - P.slope i p.1 * (q.1 - p.1))| ≤
      L * (q.1 - p.1)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (P.taylor i hi _ _ hp hq)
  have h₂ : |P.alpha i q * ((P.slope i q.1 - P.slope i p.1) * (q.1 - p.1))| ≤
      L * (q.1 - p.1)^2 := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
    rw [abs_mul, ← sq_abs (q.1 - p.1), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.slope_lip i hi _ _ hp hq) (abs_nonneg _)
  unfold term gain residual
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

theorem chord_rank (p q : ℝ × ℝ) :
    chord (P.rank p) (P.rank q) p q =
      drift L * P.n * (q.1 - p.1)^2 + P.n * (q.2 - p.2)^2 +
      ∑ i ∈ P.labels, P.term i p q := by
  simp only [chord, rank, term, sum_sub_distrib, ← sum_mul]
  ring

theorem chord_lower (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    (drift L - 2 * L) * P.n * (q.1 - p.1)^2 + P.n * (q.2 - p.2)^2 +
      ∑ i ∈ P.labels, P.gain i p q ≤ chord (P.rank p) (P.rank q) p q := by
  rw [P.chord_rank]
  have hs := sum_le_sum (s := P.labels) (fun i hi => P.term_lower i hi p q hp hq)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  unfold n
  linarith only [hs]

theorem strong (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    P.n * ((q.1 - p.1)^2 + (q.2 - p.2)^2) ≤ chord (P.rank p) (P.rank q) p q := by
  apply le_trans _ (P.chord_lower p q hp hq)
  have hl := P.one_le
  have h : 0 ≤ drift L - 2 * L - 1 := by unfold drift; nlinarith [sq_nonneg L]
  have hg := sum_nonneg (s := P.labels) fun i _ => P.gain_nonneg i p q
  linarith only [mul_nonneg (mul_nonneg h P.n_nonneg) (sq_nonneg (q.1 - p.1)), hg]

theorem inverse_lip (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    P.n * gap p q ≤ 2 * gap (P.rank p) (P.rank q) := by
  by_cases he : p = q
  · subst q
    simp [gap]
  apply le_of_mul_le_mul_right _ (gap_pos he)
  have hd : gap p q * gap p q ≤ 2 * ((q.1 - p.1)^2 + (q.2 - p.2)^2) := by
    unfold gap
    nlinarith only [sq_abs (q.1 - p.1), sq_abs (q.2 - p.2),
      sq_nonneg (|q.1 - p.1| - |q.2 - p.2|)]
  have hs := (P.strong p q hp hq).trans (chord_le_gap _ _ _ _)
  linarith only [hs, mul_le_mul_of_nonneg_left hd P.n_nonneg]

theorem n_one {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) : 1 ≤ P.n := by
  have hn := card_pos.mpr (show P.labels.Nonempty from ⟨_, (P.through z hz 0).1⟩)
  unfold n
  exact_mod_cast hn

theorem abs_chord_slope (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1)
    (h : P.graph i p.1 = p.2) :
    |q.2 - p.2 - P.slope i p.1 * (q.1 - p.1)| ≤
      2 * P.gain i p q + L * (q.1 - p.1)^2 := by
  rw [P.gain_hit h, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have he : q.2 - p.2 - P.slope i p.1 * (q.1 - p.1) =
      P.residual i q + (P.graph i q.1 - P.graph i p.1 - P.slope i p.1 * (q.1 - p.1)) := by
    unfold residual
    rw [h]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right (P.taylor i hi _ _ hp hq) _)

theorem gain_port {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (r : Fin 4)
    (q : ℝ × ℝ) (hq : |q.1| ≤ 1) :
    |q.2 - (P.loc z).2 - P.slope (port F r z) (P.loc z).1 * (q.1 - (P.loc z).1)| ≤
      2 * (∑ i ∈ P.labels, P.gain i (P.loc z) q) + L * (q.1 - (P.loc z).1)^2 := by
  obtain ⟨hi, h⟩ := P.through z hz r
  apply (P.abs_chord_slope _ hi _ _ (P.horiz z hz) hq h).trans
  gcongr
  exact single_le_sum (f := fun i => P.gain i (P.loc z) q)
    (fun i _ => P.gain_nonneg i _ _) hi

include P in
theorem slope_separates {s t x y b : ℝ} (hst : a ≤ |s-t|) (hs : |s| ≤ L)
    (hb : |y - s*x| ≤ b) (hc : |y - t*x| ≤ b) :
    sep L a * (|x| + |y|) ≤ b / 2 := by
  have hl := P.L_pos
  have ha := P.pos
  have hd : a * |x| ≤ 2 * b := by
    calc
      _ ≤ |s - t| * |x| := mul_le_mul_of_nonneg_right hst (abs_nonneg _)
      _ = |(y - t*x) - (y - s*x)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |y - t*x| + |y - s*x| := abs_sub _ _
      _ ≤ _ := by linarith
  have hy : |y| ≤ b + L * |x| := by
    calc
      _ = |(y - s*x) + s*x| := by rw [sub_add_cancel]
      _ ≤ |y - s*x| + |s*x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add hb (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have hby := mul_le_mul_of_nonneg_left hy ha.le
  have hdx := mul_le_mul_of_nonneg_left hd hl.le
  have hba := mul_le_of_le_one_left ((abs_nonneg _).trans hb) P.small
  unfold sep
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hby, hdx, hba, hd, (abs_nonneg _).trans hb]

theorem chord_gain {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (q : ℝ × ℝ) (hq : |q.1| ≤ 1) :
    sep L a * gap (P.loc z) q ≤
      (∑ i ∈ P.labels, P.gain i (P.loc z) q) + L * (q.1 - (P.loc z).1)^2 := by
  have hl := P.L_pos
  have hs := P.slope_separates
    (P.transverse z hz z hz 0 1 (by decide))
    (P.slope_bound _ (P.through z hz 0).1 _ (P.horiz z hz))
    (P.gain_port hz 0 q hq) (P.gain_port hz 1 q hq)
  unfold gap
  linarith only [hs, mul_nonneg hl.le (sq_nonneg (q.1 - (P.loc z).1))]

theorem marked_strong {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (q : ℝ × ℝ) (hq : |q.1| ≤ 1) :
    sep L a * gap (P.loc z) q + (drift L - 3*L) * P.n * (q.1 - (P.loc z).1)^2 ≤
      chord (P.rank (P.loc z)) (P.rank q) (P.loc z) q := by
  apply le_trans _ (P.chord_lower (P.loc z) q (P.horiz z hz) hq)
  linarith only [P.chord_gain hz q hq,
    mul_nonneg (mul_nonneg P.L_pos.le (sub_nonneg.mpr (P.n_one hz)))
      (sq_nonneg (q.1 - (P.loc z).1)),
    mul_nonneg P.n_nonneg (sq_nonneg (q.2 - (P.loc z).2))]

theorem separated {z w : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (hw : w ∈ F.centers)
    (hne : z ≠ w) : sep L a ≤ gap (P.rank (P.loc z)) (P.rank (P.loc w)) := by
  have h : 0 ≤ drift L - 3*L := by unfold drift; nlinarith [P.one_le, sq_nonneg L]
  have hg := gap_pos (show P.loc z ≠ P.loc w from fun he => hne (P.inj hz hw he))
  apply le_of_mul_le_mul_right _ hg
  exact (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg h P.n_nonneg) (sq_nonneg ((P.loc w).1 - (P.loc z).1)))).trans
      ((P.marked_strong hz _ (P.horiz w hw)).trans (chord_le_gap _ _ _ _))

theorem loc_height {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) : |(P.loc z).2| ≤ L := by
  obtain ⟨hi, h⟩ := P.through z hz 0
  rw [← h]
  exact P.height_bound _ hi _ (P.horiz z hz)

theorem alpha_bound (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) : |P.alpha i p| ≤ 1 := by
  obtain ⟨h, h'⟩ := step_bounds (P.residual i p)
  rwa [alpha, abs_of_nonneg h]

theorem rank_y_bound {p : ℝ × ℝ} (hp : |p.2| ≤ L) :
    |(P.rank p).2| ≤ (L+1)*P.n := by
  change |P.n * p.2 + ∑ i ∈ P.labels, P.alpha i p| ≤ _
  calc
    _ ≤ |P.n * p.2| + |∑ i ∈ P.labels, P.alpha i p| := abs_add_le _ _
    _ ≤ P.n * L + ∑ _i ∈ P.labels, (1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg P.n_nonneg]
      exact add_le_add (mul_le_mul_of_nonneg_left hp P.n_nonneg)
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => P.alpha_bound i p))
    _ = _ := by simp only [n, sum_const, nsmul_eq_mul]; ring

theorem rank_x_bound {p : ℝ × ℝ} (hp : |p.1| ≤ 1) :
    |(P.rank p).1| ≤ (drift L+L)*P.n := by
  have hd : 0 ≤ drift L := by unfold drift; positivity
  change |drift L * P.n * p.1 - ∑ i ∈ P.labels, P.alpha i p * P.slope i p.1| ≤ _
  calc
    _ ≤ |drift L * P.n * p.1| + |∑ i ∈ P.labels, P.alpha i p * P.slope i p.1| := abs_sub _ _
    _ ≤ drift L * P.n + ∑ _i ∈ P.labels, L := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hd P.n_nonneg)]
      refine add_le_add (mul_le_of_le_one_right (mul_nonneg hd P.n_nonneg) hp)
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
      intro i hi
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (P.alpha_bound i p)).trans
        (P.slope_bound i hi _ hp)
    _ = _ := by simp only [n, sum_const, nsmul_eq_mul]; ring

theorem rank_bound {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) :
    gap (0,0) (P.rank (P.loc z)) ≤ (drift L + 2*L + 1) * P.n := by
  simp only [gap, sub_zero]
  linarith only [P.rank_x_bound (p := P.loc z) (P.horiz z hz),
    P.rank_y_bound (p := P.loc z) (P.loc_height hz)]

def along (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) : ℝ := (P.rank p).1 + P.slope i p.1 * (P.rank p).2

theorem along_error (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1)
    (h : P.graph i p.1 = p.2) (h' : P.graph i q.1 = q.2) :
    |chord (P.rank p) (P.rank q) p q - (P.along i q - P.along i p) * (q.1-p.1)| ≤
      3 * L * (L+1) * P.n * (q.1-p.1)^2 := by
  have hl := P.L_pos
  have ht := P.taylor i hi _ _ hp hq
  rw [h, h'] at ht
  have h₁ := P.rank_y_bound (p := p) (h ▸ P.height_bound i hi _ hp)
  have h₂ := P.rank_y_bound (p := q) (h' ▸ P.height_bound i hi _ hq)
  have h₃ : |(P.rank q).2 - (P.rank p).2| ≤ 2 * ((L+1)*P.n) :=
    (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have he : chord (P.rank p) (P.rank q) p q -
      (P.along i q - P.along i p) * (q.1-p.1) =
      ((P.rank q).2 - (P.rank p).2) * (q.2-p.2-P.slope i p.1*(q.1-p.1)) -
      (P.rank q).2 * ((P.slope i q.1 - P.slope i p.1) * (q.1-p.1)) := by
    unfold chord along
    ring
  have he' : |(P.slope i q.1 - P.slope i p.1) * (q.1-p.1)| ≤ L * (q.1-p.1)^2 := by
    rw [abs_mul, ← sq_abs (q.1 - p.1), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.slope_lip i hi _ _ hp hq) (abs_nonneg _)
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul (P.rank q).2]
  apply (add_le_add (mul_le_mul h₃ ht (abs_nonneg _) (by have := P.n_nonneg; positivity))
     (mul_le_mul h₂ he' (abs_nonneg _) (by have := P.n_nonneg; positivity))).trans
  exact le_of_eq (by ring)

theorem along_step (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) {z w : (EuclideanSpace ℝ (Fin 2))}
    (hz : z ∈ F.centers) (hw : w ∈ F.centers)
    (h : P.graph i (P.loc z).1 = (P.loc z).2)
    (h' : P.graph i (P.loc w).1 = (P.loc w).2)
    (hx : (P.loc z).1 < (P.loc w).1) :
    sep L a ≤ P.along i (P.loc w) - P.along i (P.loc z) := by
  have hd : 0 ≤ drift L - 3*L - 3*L*(L+1) := by
    unfold drift
    nlinarith [P.one_le, sq_nonneg L]
  have hgap : (P.loc w).1 - (P.loc z).1 ≤ gap (P.loc z) (P.loc w) :=
    (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  linarith only [P.marked_strong hz _ (P.horiz w hw),
    (abs_le.mp (P.along_error i hi _ _ (P.horiz z hz) (P.horiz w hw) h h')).2,
    mul_le_mul_of_nonneg_left hgap P.sep_pos.le,
    mul_nonneg (mul_nonneg hd P.n_nonneg) (sq_nonneg ((P.loc w).1 - (P.loc z).1))]

theorem along_lip (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) (hy : |q.2| ≤ L) :
    |P.along i q - P.along i p| ≤ (L + 2 * L * (L+1)) * gap (P.rank p) (P.rank q) := by
  have hl := P.L_pos
  have hn := P.n_nonneg
  have he : P.along i q - P.along i p =
      ((P.rank q).1 - (P.rank p).1 + P.slope i p.1 * ((P.rank q).2 - (P.rank p).2)) +
      (P.slope i q.1 - P.slope i p.1) * (P.rank q).2 := by
    unfold along
    ring
  have hi₀ : P.n * |q.1-p.1| ≤ 2 * gap (P.rank p) (P.rank q) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (q.2-p.2))) hn).trans
      (P.inverse_lip p q hp hq)
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right (P.slope_bound i hi _ hp)
    (abs_nonneg ((P.rank q).2 - (P.rank p).2))
  have h₂ := mul_le_mul (P.slope_lip i hi _ _ hp hq) (P.rank_y_bound hy)
    (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hi₀ (show 0 ≤ L * (L+1) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right P.one_le (abs_nonneg ((P.rank q).1 - (P.rank p).1))
  unfold gap at h₃ ⊢
  linarith only [h₁, h₂, h₃, h₄]

end GraphPatch

end FourLines.FiniteRank

end
end SourceFiniteRank

section SourceFiniteBudget

open Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank

theorem step_change {a b : ℝ} (h : step a ≠ step b) :
    (a ≤ 0 ∧ 0 ≤ b) ∨ (b ≤ 0 ∧ 0 ≤ a) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases le_or_gt 0 b with hb | hb
    · exact Or.inl ⟨ha.le, hb⟩
    · exact (h (by rw [step, if_pos ha, step, if_pos hb])).elim
  · subst a
    rcases le_total b 0 with hb | hb
    · exact Or.inr ⟨hb, le_rfl⟩
    · exact Or.inl ⟨le_rfl, hb⟩
  · rcases le_or_gt b 0 with hb | hb
    · exact Or.inr ⟨hb, ha.le⟩
    · exact (h (by rw [step, if_neg ha.not_gt, if_neg ha.ne',
        step, if_neg hb.not_gt, if_neg hb.ne'])).elim

theorem step_jump {x y r : ℝ} (hxy : x < y) (hx : x ≤ r) (hy : r ≤ y) :
    1 ≤ 2 * (step (y-r) - step (x-r)) := by
  rcases hx.eq_or_lt with he | h
  · subst r
    rw [sub_self, step_zero, step, if_neg (sub_pos.mpr hxy).not_gt, if_neg (sub_pos.mpr hxy).ne']
    norm_num
  · have hb := step_mono (sub_nonneg.mpr hy)
    rw [step_zero] at hb
    rw [show step (x-r) = 0 by rw [step, if_pos (sub_neg.mpr h)]]
    linarith

namespace GraphPatch

variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)

def site (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ × ℝ := (x, P.graph i x)

def track (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) := P.rank (P.site i x)

theorem site_port {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (r : Fin 4) :
    P.site (port F r z) (P.loc z).1 = P.loc z := by
  exact Prod.ext rfl (P.through z hz r).2

theorem graph_lip (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |P.graph i y - P.graph i x| ≤ 3 * L * |y-x| := by
  have ht := P.taylor i hi _ _ hx hy
  have hb : |y-x| ≤ 2 := (abs_sub y x).trans (by linarith)
  have he : (y-x)^2 ≤ 2 * |y-x| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hs : |P.slope i x * (y-x)| ≤ L * |y-x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (P.slope_bound i hi x hx) (abs_nonneg _)
  have hh := abs_sub_le (P.graph i y - P.graph i x) (P.slope i x * (y-x)) 0
  rw [sub_zero, sub_zero] at hh
  linarith only [ht, hh, hs, mul_le_mul_of_nonneg_left he P.L_pos.le]

theorem graph_continuous (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) :
    ContinuousOn (P.graph i) (Set.Icc (-1) 1) := by
  have hl := P.L_pos
  suffices LipschitzOnWith ⟨3 * L, by positivity⟩ (P.graph i) (Set.Icc (-1) 1) from
    this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact P.graph_lip i hi (abs_le.mpr hy) (abs_le.mpr hx)

def crossingSet (i j : (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {x : ℝ | |x| ≤ 1 ∧ P.graph i x = P.graph j x}

theorem crossingSet_finite {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    (hne : i ≠ j) : (P.crossingSet i j).Finite := by
  by_contra hf
  obtain ⟨T, ht, he⟩ := (Set.not_finite.mp hf).exists_subset_card_eq 3
  have hb := P.pair i hi j hj hne T (fun _ hx => ht hx)
  omega

def crossings (i j : (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  if h : i ∈ P.labels ∧ j ∈ P.labels ∧ i ≠ j then
    (P.crossingSet_finite h.1 h.2.1 h.2.2).toFinset else ∅

theorem crossings_card (i j : (EuclideanSpace ℝ (Fin 2))) : (P.crossings i j).card ≤ 2 := by
  unfold crossings
  split
  next h =>
    apply P.pair i h.1 j h.2.1 h.2.2
    exact fun _ hx => (P.crossingSet_finite h.1 h.2.1 h.2.2).mem_toFinset.mp hx
  next => simp

theorem alpha_change {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y)
    (hc : P.alpha j (P.site i x) ≠ P.alpha j (P.site i y)) :
    ∃ r ∈ P.crossings i j, x ≤ r ∧ r ≤ y := by
  have hne : i ≠ j := by
    rintro rfl
    simp [alpha, residual, site] at hc
  have hs := Set.Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
  have ht := ((P.graph_continuous i hi).sub (P.graph_continuous j hj)).mono hs
  have h₀ : 0 ∈ (P.graph i - P.graph j) '' Set.Icc x y := by
    rcases step_change hc with h | h
    · exact intermediate_value_Icc hxy ht h
    · exact intermediate_value_Icc' hxy ht h
  obtain ⟨r, hr, h₁⟩ := h₀
  refine ⟨r, ?_, hr⟩
  rw [crossings, dif_pos ⟨hi,hj,hne⟩, Set.Finite.mem_toFinset]
  exact ⟨abs_le.mpr (hs hr), sub_eq_zero.mp h₁⟩

def toll (i j : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ := ∑ r ∈ P.crossings i j, 2 * step (x-r)

theorem toll_bounds (i j : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    0 ≤ P.toll i j x ∧ P.toll i j x ≤ 4 := by
  constructor
  · exact sum_nonneg fun r _ => mul_nonneg (by norm_num) (step_bounds _).1
  · calc
      _ ≤ ∑ _r ∈ P.crossings i j, (2 : ℝ) := sum_le_sum fun r _ =>
        mul_le_of_le_one_right (by norm_num) (step_bounds _).2
      _ = ((P.crossings i j).card : ℝ) * 2 := by simp
      _ ≤ _ := by
        have h : ((P.crossings i j).card : ℝ) ≤ 2 := by exact_mod_cast P.crossings_card i j
        linarith

theorem alpha_variation {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |P.alpha j (P.site i y) - P.alpha j (P.site i x)| ≤ P.toll i j y - P.toll i j x := by
  have hstep (r : ℝ) : 0 ≤ 2 * step (y-r) - 2 * step (x-r) := by
    have := step_mono (show x-r ≤ y-r by linarith)
    linarith
  rw [toll, toll, ← sum_sub_distrib]
  by_cases he : P.alpha j (P.site i x) = P.alpha j (P.site i y)
  · rw [he, sub_self, abs_zero]
    exact sum_nonneg (fun r _ => hstep r)
  obtain ⟨r, hr, h₁, h₂⟩ := P.alpha_change hi hj hx hy hxy he
  apply le_trans _ (single_le_sum (f := fun t => 2 * step (y-t) - 2 * step (x-t))
    (fun t _ => hstep t) hr)
  have hlt : x < y := hxy.lt_of_ne (by rintro rfl; exact he rfl)
  have h := step_jump hlt h₁ h₂
  rw [mul_sub] at h
  apply le_trans _ h
  unfold alpha
  obtain ⟨h₃, h₄⟩ := step_bounds (P.residual j (P.site i x))
  obtain ⟨h₅, h₆⟩ := step_bounds (P.residual j (P.site i y))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem alphaSlope_variation {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |P.alpha j (P.site i y) * P.slope j y - P.alpha j (P.site i x) * P.slope j x| ≤
      L * (P.toll i j y - P.toll i j x) + L * (y-x) := by
  have he : P.alpha j (P.site i y) * P.slope j y - P.alpha j (P.site i x) * P.slope j x =
      P.slope j y * (P.alpha j (P.site i y) - P.alpha j (P.site i x)) +
      P.alpha j (P.site i x) * (P.slope j y - P.slope j x) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply add_le_add
  · exact mul_le_mul (P.slope_bound _ hj _ hy) (P.alpha_variation hi hj hx hy hxy)
      (abs_nonneg _) P.L_pos.le
  · have hs := P.slope_lip j hj _ _ hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hs
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.alpha_bound _ _)).trans hs

def charges (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ := ∑ j ∈ P.labels, P.toll i j x

theorem charges_bounds (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    0 ≤ P.charges i x ∧ P.charges i x ≤ 4 * P.n := by
  refine ⟨sum_nonneg (fun j _ => (P.toll_bounds i j x).1), ?_⟩
  apply (sum_le_sum (s := P.labels) (fun j _ => (P.toll_bounds i j x).2)).trans
  simp [n, mul_comm]

theorem track_y_variation {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |(P.track i y).2 - (P.track i x).2| ≤
      P.n * (3 * L * (y-x)) + (P.charges i y - P.charges i x) := by
  have hg := P.graph_lip i hi hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hg
  change |(P.n * P.graph i y + ∑ j ∈ P.labels, P.alpha j (P.site i y)) -
      (P.n * P.graph i x + ∑ j ∈ P.labels, P.alpha j (P.site i x))| ≤ _
  rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, charges, charges, ← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg P.n_nonneg]
  exact add_le_add (mul_le_mul_of_nonneg_left hg P.n_nonneg)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hj => P.alpha_variation hi hj hx hy hxy))

theorem track_x_variation {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |(P.track i y).1 - (P.track i x).1| ≤
      drift L * P.n * (y-x) + (L * (P.charges i y - P.charges i x) + P.n * (L * (y-x))) := by
  have hd : 0 ≤ drift L := by unfold drift; positivity
  change |(drift L * P.n * y - ∑ j ∈ P.labels, P.alpha j (P.site i y) * P.slope j y) -
      (drift L * P.n * x - ∑ j ∈ P.labels, P.alpha j (P.site i x) * P.slope j x)| ≤ _
  rw [sub_sub_sub_comm, ← mul_sub, ← sum_sub_distrib]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hd P.n_nonneg) (sub_nonneg.mpr hxy))]
  apply add_le_add_right
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := P.labels) (fun _ hj => P.alphaSlope_variation hi hj hx hy hxy)).trans
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact le_rfl

def budget (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ :=
  (drift L + 4*L) * P.n * x + (L+1) * P.charges i x

theorem track_variation {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    gap (P.track i x) (P.track i y) ≤ P.budget i y - P.budget i x := by
  unfold gap budget
  linarith only [P.track_x_variation hi hx hy hxy, P.track_y_variation hi hx hy hxy]

theorem budget_bound (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) (hx : |x| ≤ 1) :
    |P.budget i x| ≤ (drift L + 8*L + 4)*P.n := by
  have hl := P.L_pos
  have h₀ : 0 ≤ drift L := by unfold drift; positivity
  have hn := P.n_nonneg
  unfold budget
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (drift L + 4 * L)*P.n by positivity),
    abs_of_nonneg (mul_nonneg (show 0 ≤ L+1 by positivity) (P.charges_bounds i x).1)]
  have he := mul_le_of_le_one_right (show 0 ≤ (drift L + 4 * L)*P.n by positivity) hx
  linarith only [he, mul_le_mul_of_nonneg_left (P.charges_bounds i x).2
    (show 0 ≤ L + 1 by positivity)]

theorem budget_mono (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) :
    MonotoneOn (P.budget i) (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  exact sub_nonneg.mp ((gap_nonneg _ _).trans
    (P.track_variation hi (abs_le.mpr hx) (abs_le.mpr hy) hxy))

end GraphPatch

end FourLines.FiniteRank

end
end SourceFiniteBudget

section SourceFiniteGrid

open Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank

abbrev Index := ℤ × ℤ

def box (p : Index) (k : ℕ) : Finset Index :=
  Icc (p.1 - k) (p.1 + k) ×ˢ Icc (p.2 - k) (p.2 + k)

theorem mem_box {p q : Index} {k : ℕ} :
    q ∈ box p k ↔
      (p.1 - ↑k ≤ q.1 ∧ q.1 ≤ p.1 + ↑k) ∧ (p.2 - ↑k ≤ q.2 ∧ q.2 ≤ p.2 + ↑k) := by
  simp only [box, mem_product, mem_Icc]

theorem center_mem_box (p : Index) (k : ℕ) : p ∈ box p k := by
  rw [mem_box]
  omega

theorem mem_box_comm {p q : Index} {k : ℕ} : p ∈ box q k ↔ q ∈ box p k := by
  rw [mem_box, mem_box]
  omega

theorem mem_box_add {p q r : Index} {j k : ℕ} (h : p ∈ box q j) (h' : q ∈ box r k) :
    p ∈ box r (j+k) := by
  rw [mem_box] at h h' ⊢
  omega

theorem box_mono {p : Index} {j k : ℕ} (h : j ≤ k) : box p j ⊆ box p k := by
  intro q hq
  rw [mem_box] at hq ⊢
  omega

theorem card_box (p : Index) (k : ℕ) : (box p k).card = (2*k+1)^2 := by
  rw [box, card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

theorem gap_comm (p q : ℝ × ℝ) : gap p q = gap q p := by
  rw [gap, gap, abs_sub_comm q.1, abs_sub_comm q.2]

theorem gap_triangle (p q r : ℝ × ℝ) : gap p r ≤ gap p q + gap q r := by
  unfold gap
  linarith only [abs_sub_le r.1 q.1 p.1, abs_sub_le r.2 q.2 p.2]

theorem gap_fst (p q : ℝ × ℝ) : |q.1 - p.1| ≤ gap p q :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem gap_snd (p q : ℝ × ℝ) : |q.2 - p.2| ≤ gap p q :=
  le_add_of_nonneg_left (abs_nonneg _)

def lattice (h : ℝ) (p : Index) : ℝ × ℝ := (h * p.1, h * p.2)

def cell (h : ℝ) (p : ℝ × ℝ) : Index := (⌊p.1 / h⌋, ⌊p.2 / h⌋)

theorem floor_close {x y : ℝ} (he : ⌊x⌋ = ⌊y⌋) : |y-x| < 1 := by
  have ha := Int.floor_le x
  have hb := Int.lt_floor_add_one x
  rw [he] at ha hb
  exact abs_lt.mpr ⟨by linarith only [hb, Int.floor_le y],
    by linarith only [ha, Int.lt_floor_add_one y]⟩

theorem floor_cell {h : ℝ} (hh : 0 < h) {x y : ℝ} (he : ⌊x/h⌋ = ⌊y/h⌋) :
    |y-x| < h := by
  have ht := floor_close he
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_iff₀ hh, one_mul] at ht
  exact ht

theorem cell_gap {h : ℝ} (hh : 0 < h) {p q : ℝ × ℝ} (he : cell h p = cell h q) :
    gap p q < 2 * h := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  unfold gap
  linarith only [floor_cell hh h₁, floor_cell hh h₂]

theorem cell_error {h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) :
    gap (lattice h (cell h p)) p < 2 * h := by
  apply cell_gap hh
  simp only [lattice, cell, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast]

theorem mem_box_of_gap {h : ℝ} (hh : 0 < h) {p q : Index} {r : ℝ}
    (hn : gap (lattice h p) (lattice h q) ≤ r) :
    q ∈ box p ⌈r/h⌉₊ := by
  have aux (i j : ℤ) (he : |h * j - h * i| ≤ r) :
      i - (⌈r/h⌉₊ : ℤ) ≤ j ∧ j ≤ i + (⌈r/h⌉₊ : ℤ) := by
    rw [← mul_sub, abs_mul, abs_of_pos hh] at he
    have hc := (le_div_iff₀' hh).mpr he
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hc.trans (Nat.le_ceil _))
    exact ⟨by exact_mod_cast (show (i : ℝ) - ↑⌈r/h⌉₊ ≤ ↑j by linarith),
      by exact_mod_cast (show (j : ℝ) ≤ ↑i + ↑⌈r/h⌉₊ by linarith)⟩
  exact mem_box.mpr ⟨aux _ _ ((gap_fst _ _).trans hn), aux _ _ ((gap_snd _ _).trans hn)⟩

theorem card_of_diameter {h : ℝ} (hh : 0 < h) {S : Finset Index} {r : ℝ}
    (hn : ∀ p ∈ S, ∀ q ∈ S, gap (lattice h p) (lattice h q) ≤ r) :
    S.card ≤ (2 * ⌈r/h⌉₊ + 1)^2 := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  · rw [← card_box p]
    exact card_le_card (fun q hq => mem_box_of_gap hh (hn p hp q hq))

namespace GraphPatch

variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)

def siteIndex (z : (EuclideanSpace ℝ (Fin 2))) : Index := cell (sep L a / 2) (P.rank (P.loc z))

theorem siteIndex_inj : Set.InjOn P.siteIndex ↑F.centers := by
  intro x hx y hy he
  by_contra hne
  have hlt := cell_gap (half_pos P.sep_pos) he
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hlt
  exact (P.separated hx hy hne).not_gt hlt

def outer (L a : ℝ) : ℕ := ⌈(drift L + 2*L + 1)/(sep L a / 2)⌉₊ + 2

theorem siteIndex_mem {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) :
    P.siteIndex z ∈ box (0,0) (outer L a * P.labels.card) := by
  let h := sep L a / 2
  have hh : 0 < h := half_pos P.sep_pos
  let u := P.rank (P.loc z)
  have he := cell_error hh u
  rw [gap_comm] at he
  have h₀ : lattice h (0,0) = (0,0) := by simp [lattice]
  have hb : gap (lattice h (0,0)) (lattice h (P.siteIndex z)) ≤
      (drift L + 2*L + 1) * P.n + 2*h := by
    rw [h₀]
    exact (gap_triangle _ u _).trans (add_le_add (P.rank_bound hz) he.le)
  apply box_mono _ (mem_box_of_gap hh hb)
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ hh]
  have h₁ := (div_le_iff₀ hh).mp (Nat.le_ceil ((drift L + 2*L + 1)/h))
  have h₂ := mul_le_mul_of_nonneg_right h₁ P.n_nonneg
  have h₃ := mul_le_mul_of_nonneg_right (P.n_one hz) hh.le
  unfold outer
  push_cast
  change _ ≤ (↑⌈(drift L + 2*L + 1)/h⌉₊ + 2) * P.n * h
  linarith only [h₂, h₃]

end GraphPatch

end FourLines.FiniteRank

end
end SourceFiniteGrid

section SourceFiniteTrack

open Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank

namespace GraphPatch

variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)

def near (h r : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) (q : Index) : Prop :=
  ∃ x : ℝ, |x| ≤ 1 ∧ gap (lattice h q) (P.track i x) ≤ r

def nearBin (h r : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) (b : ℤ) (q : Index) : Prop :=
  ∃ x : ℝ, |x| ≤ 1 ∧ gap (lattice h q) (P.track i x) ≤ r ∧ ⌊P.budget i x⌋ = b

theorem same_bin {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : ⌊P.budget i x⌋ = ⌊P.budget i y⌋) : gap (P.track i x) (P.track i y) ≤ 1 := by
  rcases le_total x y with hxy | hyx
  · exact (P.track_variation hi hx hy hxy).trans ((le_abs_self _).trans (floor_close he).le)
  · rw [gap_comm]
    exact (P.track_variation hi hy hx hyx).trans ((le_abs_self _).trans (floor_close he.symm).le)

theorem bin_diameter {h r : ℝ} {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) {b : ℤ} {p q : Index}
    (hp : P.nearBin h r i b p) (hq : P.nearBin h r i b q) :
    gap (lattice h p) (lattice h q) ≤ 2*r + 1 := by
  obtain ⟨x,hx,h₁,he⟩ := hp
  obtain ⟨y,hy,h₂,he'⟩ := hq
  rw [gap_comm] at h₂
  have hb := P.same_bin hi hx hy (he.trans he'.symm)
  linarith only [h₁, h₂, hb, gap_triangle (lattice h p) (P.track i x) (P.track i y),
    gap_triangle (lattice h p) (P.track i y) (lattice h q)]

def cap (L : ℝ) : ℕ := ⌈drift L + 8*L + 4⌉₊

def bins : Finset ℤ :=
  Icc (-((cap L * P.labels.card : ℕ) : ℤ)) (cap L * P.labels.card : ℕ)

theorem budget_mem (i : (EuclideanSpace ℝ (Fin 2))) {x : ℝ} (hx : |x| ≤ 1) : ⌊P.budget i x⌋ ∈ P.bins := by
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (drift L + 8*L + 4)) P.n_nonneg
  have hb : |P.budget i x| ≤ ((cap L * P.labels.card : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact (P.budget_bound i _ hx).trans hc
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rw [bins, mem_Icc, Int.le_floor]
  refine ⟨by push_cast at *; exact hl, ?_⟩
  have he := (Int.floor_le _).trans hu
  exact_mod_cast he

theorem card_bins (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) :
    P.bins.card ≤ (2 * cap L + 1) * P.labels.card := by
  have hpos := card_pos.mpr (show P.labels.Nonempty from ⟨i,hi⟩)
  rw [bins, Int.card_Icc, add_mul, one_mul, mul_assoc]
  omega

def countBound (L h r : ℝ) : ℕ :=
  (2 * cap L + 1) * (2 * ⌈(2*r+1)/h⌉₊ + 1)^2

theorem near_count {h : ℝ} (hh : 0 < h) (r : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (T : Finset Index) :
    (T.filter (P.near h r i)).card ≤ countBound L h r * P.labels.card := by
  have hs : T.filter (P.near h r i) ⊆ P.bins.biUnion fun b => T.filter (P.nearBin h r i b) := by
    intro q hq
    obtain ⟨hq,x,hx,hg⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨_, P.budget_mem i hx, mem_filter.mpr ⟨hq,x,hx,hg,rfl⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _b ∈ P.bins, (2 * ⌈(2*r+1)/h⌉₊ + 1)^2 := by
      apply sum_le_sum
      intro b _
      apply card_of_diameter hh
      intro p hp q hq
      exact P.bin_diameter hi (mem_filter.mp hp).2 (mem_filter.mp hq).2
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, countBound]
      have ht := Nat.mul_le_mul_right ((2 * ⌈(2*r+1)/h⌉₊ + 1)^2) (P.card_bins i hi)
      exact ht.trans (le_of_eq (by ring))

def visible (h r : ℝ) (q : Index) : ℕ := (P.labels.filter fun i => P.near h r i q).card

theorem sum_visible {h : ℝ} (hh : 0 < h) (r : ℝ) (T : Finset Index) :
    ∑ q ∈ T, P.visible h r q ≤ countBound L h r * P.labels.card ^ 2 := by
  simp only [visible, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ P.labels, countBound L h r * P.labels.card := by
      apply sum_le_sum
      intro i hi
      simpa only [card_filter] using P.near_count hh r i hi T
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

end GraphPatch

end FourLines.FiniteRank

end
end SourceFiniteTrack

section SourceFiniteChains

open Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank

abbrev Flag (F : Family) := ↥F.centers × Fin 4

def label {F : Family} (f : Flag F) : (EuclideanSpace ℝ (Fin 2)) := port F f.2 f.1

theorem card_flags (F : Family) : Fintype.card (Flag F) = F.centers.card * 4 := by
  simp [Flag]

namespace GraphPatch

variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)

def abscissa (f : Flag F) : ℝ := (P.loc f.1).1

def flagRank (f : Flag F) : ℝ × ℝ := P.rank (P.loc f.1)

theorem flag_label (f : Flag F) : label f ∈ P.labels := (P.through _ f.1.2 f.2).1

theorem flag_hit (f : Flag F) : P.graph (label f) (P.abscissa f) = (P.loc f.1).2 :=
  (P.through _ f.1.2 f.2).2

theorem flag_bound (f : Flag F) : |P.abscissa f| ≤ 1 := P.horiz _ f.1.2

theorem flag_track (f : Flag F) : P.track (label f) (P.abscissa f) = P.flagRank f := by
  change P.rank (P.site (port F f.2 f.1) (P.loc f.1).1) = _
  rw [P.site_port f.1.2]
  rfl

theorem flags_eq {f g : Flag F} (he : label f = label g) (hx : P.abscissa f = P.abscissa g) :
    f = g := by
  have ht := P.flag_hit f
  rw [he, hx] at ht
  have hy : (P.loc f.1).2 = (P.loc g.1).2 := ht.symm.trans (P.flag_hit g)
  have hz : f.1 = g.1 := Subtype.ext (P.inj f.1.2 g.1.2 (Prod.ext hx hy))
  apply Prod.ext hz
  by_contra hn
  have h := P.transverse _ f.1.2 _ g.1.2 f.2 g.2 hn
  change a ≤ |P.slope (label f) (P.abscissa f) - P.slope (label g) (P.abscissa g)| at h
  rw [he, hx, sub_self, abs_zero] at h
  exact P.pos.not_ge h

def xs (i : (EuclideanSpace ℝ (Fin 2))) : Finset ℝ := (univ.filter fun f : Flag F => label f = i).image P.abscissa

theorem mem_xs {i : (EuclideanSpace ℝ (Fin 2))} {x : ℝ} :
    x ∈ P.xs i ↔ ∃ f : Flag F, label f = i ∧ P.abscissa f = x := by
  simp [xs]

theorem abscissa_mem (f : Flag F) : P.abscissa f ∈ P.xs (label f) :=
  P.mem_xs.mpr ⟨f,rfl,rfl⟩

abbrev Slot := Σ i : ↥P.labels, Fin (P.xs i).card

def slotX (s : P.Slot) : ℝ := ((P.xs s.1).orderEmbOfFin rfl) s.2

def slotOf (f : Flag F) : P.Slot :=
  ⟨⟨label f, P.flag_label f⟩,
    ((P.xs (label f)).orderIsoOfFin rfl).symm ⟨P.abscissa f, P.abscissa_mem f⟩⟩

theorem slot_label (f : Flag F) : (P.slotOf f).1.val = label f := rfl

theorem slot_abscissa (f : Flag F) : P.slotX (P.slotOf f) = P.abscissa f := by
  exact congrArg Subtype.val (((P.xs (label f)).orderIsoOfFin rfl).apply_symm_apply
    ⟨P.abscissa f, P.abscissa_mem f⟩)

theorem slot_ext {s t : P.Slot} (hi : s.1.val = t.1.val) (hx : P.slotX s = P.slotX t) :
    s = t := by
  rcases s with ⟨i,s⟩
  rcases t with ⟨j,t⟩
  have he : i = j := Subtype.ext hi
  subst j
  have := ((P.xs i).orderEmbOfFin rfl).injective hx
  exact congrArg (Sigma.mk i) this

theorem slot_bijective : Function.Bijective P.slotOf := by
  constructor
  · intro f g h
    apply P.flags_eq
    · exact congrArg (fun s : P.Slot => s.1.val) h
    · rw [← P.slot_abscissa f, ← P.slot_abscissa g, h]
  · intro s
    have hm : P.slotX s ∈ P.xs s.1 := (P.xs s.1).orderEmbOfFin_mem rfl s.2
    obtain ⟨f,hi,hx⟩ := P.mem_xs.mp hm
    exact ⟨f, P.slot_ext hi ((P.slot_abscissa f).trans hx)⟩

def rowOrder : Flag F ≃ P.Slot := Equiv.ofBijective P.slotOf P.slot_bijective

def shiftSlots : Equiv.Perm P.Slot := Equiv.sigmaCongrRight
  (fun i : ↥P.labels => finRotate (P.xs i).card)

def succFlag : Equiv.Perm (Flag F) :=
  P.rowOrder.trans (P.shiftSlots.trans P.rowOrder.symm)

theorem succ_slot (f : Flag F) :
    P.slotOf (P.succFlag f) = P.shiftSlots (P.slotOf f) :=
  P.rowOrder.apply_symm_apply (P.shiftSlots (P.rowOrder f))

theorem succ_label (f : Flag F) : label (P.succFlag f) = label f := by
  rw [← P.slot_label, P.succ_slot]
  rfl

def ordinal (f : Flag F) : ℕ := (P.slotOf f).2.val

theorem ordinal_lt (f : Flag F) : P.ordinal f < (P.xs (label f)).card :=
  (P.slotOf f).2.isLt

theorem ordinal_lt_iff {f g : Flag F} (he : label f = label g) :
    P.ordinal f < P.ordinal g ↔ P.abscissa f < P.abscissa g := by
  rw [← P.slot_abscissa f, ← P.slot_abscissa g]
  have h : (P.slotOf f).1 = (P.slotOf g).1 := Subtype.ext he
  unfold ordinal
  generalize P.slotOf f = a₁ at h ⊢
  generalize P.slotOf g = a₂ at h ⊢
  rcases a₁ with ⟨i,k⟩
  rcases a₂ with ⟨j,l⟩
  change i = j at h
  subst j
  exact ((P.xs i).orderEmbOfFin rfl).lt_iff_lt.symm

theorem ordinal_inj {f g : Flag F} (he : label f = label g)
    (hx : P.ordinal f = P.ordinal g) : f = g := by
  apply P.flags_eq he
  have h₁ := (P.ordinal_lt_iff he).not
  have h₂ := (P.ordinal_lt_iff he.symm).not
  exact le_antisymm (not_lt.mp (h₂.mp (by omega))) (not_lt.mp (h₁.mp (by omega)))

def closing : Finset (Flag F) := univ.filter fun f => P.ordinal f + 1 = (P.xs (label f)).card

theorem mem_closing {f : Flag F} :
    f ∈ P.closing ↔ P.ordinal f + 1 = (P.xs (label f)).card := by simp [closing]

theorem closing_bound : P.closing.card ≤ P.labels.card := by
  apply card_le_card_of_injOn label (fun f _ => P.flag_label f)
  intro f hf g hg he
  have h₁ := P.mem_closing.mp hf
  have h₂ := P.mem_closing.mp hg
  rw [he] at h₁
  exact P.ordinal_inj he (by omega)

private theorem next_index {n : ℕ} (i : Fin n) (h : i.val + 1 ≠ n) :
    (finRotate n i).val = i.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hn : i ≠ Fin.last n := by
      intro hi
      apply h
      rw [hi]
      rfl
    rw [finRotate_apply, Fin.val_add_one, if_neg hn]

theorem next_ordinal {f : Flag F} (h : f ∉ P.closing) :
    P.ordinal (P.succFlag f) = P.ordinal f + 1 := by
  rw [P.mem_closing] at h
  unfold ordinal
  rw [P.succ_slot]
  exact next_index (P.slotOf f).2 h

theorem next_lt {f : Flag F} (h : f ∉ P.closing) :
    P.abscissa f < P.abscissa (P.succFlag f) := by
  rw [← P.ordinal_lt_iff (P.succ_label f).symm, P.next_ordinal h]
  omega

def credit (f : Flag F) : ℝ := P.budget (label f) (P.abscissa f)

theorem credit_bound (f : Flag F) :
    |P.credit f| ≤ (drift L + 8*L + 4) * P.n :=
  P.budget_bound _ _ (P.flag_bound f)

theorem flag_gap {f g : Flag F} (he : label f = label g) (hx : P.abscissa f ≤ P.abscissa g) :
    gap (P.flagRank f) (P.flagRank g) ≤ P.credit g - P.credit f := by
  rw [← P.flag_track f, ← P.flag_track g, credit, credit, he]
  exact P.track_variation (P.flag_label g) (P.flag_bound _) (P.flag_bound _) hx

theorem flag_distance {f g : Flag F} (he : label f = label g) :
    gap (P.flagRank f) (P.flagRank g) ≤ 2 * (drift L + 8*L + 4) * P.n := by
  rcases le_total (P.abscissa f) (P.abscissa g) with h | h
  · have hb := (P.flag_gap he h).trans (le_abs_self _)
    linarith only [hb, abs_sub (P.credit g) (P.credit f), P.credit_bound g, P.credit_bound f]
  · rw [gap_comm]
    have hb := (P.flag_gap he.symm h).trans (le_abs_self _)
    linarith only [hb, abs_sub (P.credit f) (P.credit g), P.credit_bound f, P.credit_bound g]

def linkCost (f : Flag F) : ℝ := gap (P.flagRank f) (P.flagRank (P.succFlag f))

theorem link_charge (f : Flag F) : P.linkCost f ≤
    P.credit (P.succFlag f) - P.credit f +
      if f ∈ P.closing then 4 * (drift L + 8*L + 4) * P.n else 0 := by
  unfold linkCost
  split
  next =>
    linarith only [P.flag_distance (P.succ_label f).symm, (abs_le.mp (P.credit_bound f)).2,
      (abs_le.mp (P.credit_bound (P.succFlag f))).1]
  next h =>
    rw [add_zero]
    exact P.flag_gap (P.succ_label f).symm (P.next_lt h).le

theorem sum_linkCost :
    ∑ f : Flag F, P.linkCost f ≤ 4 * (drift L + 8*L + 4) * P.n^2 := by
  apply (sum_le_sum (s := univ) (fun f _ => P.link_charge f)).trans
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp P.succFlag P.credit, sub_self, zero_add,
    ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hl := P.L_pos
  have hd : 0 ≤ drift L := by unfold drift; positivity
  have hn := P.n_nonneg
  have hc : (P.closing.card : ℝ) ≤ P.n := Nat.cast_le.mpr P.closing_bound
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  exact le_of_eq (by ring)

def projected (f : Flag F) : ℝ := P.along (label f) (P.loc f.1)

theorem projected_step {f : Flag F} (h : f ∉ P.closing) :
    sep L a ≤ P.projected (P.succFlag f) - P.projected f := by
  have he := P.flag_hit (P.succFlag f)
  rw [P.succ_label] at he
  rw [projected, projected, P.succ_label]
  exact P.along_step _ (P.flag_label f) f.1.2 (P.succFlag f).1.2 (P.flag_hit f) he (P.next_lt h)

theorem walk (f : Flag F) (k : ℕ) (hk : P.ordinal f + k < (P.xs (label f)).card) :
    let g := (P.succFlag ^ k) f
    label g = label f ∧ P.ordinal g = P.ordinal f + k ∧
      k * sep L a ≤ P.projected g - P.projected f := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g := (P.succFlag ^ k) f
    obtain ⟨hl, ho, hp⟩ := ih (by omega)
    have h : g ∉ P.closing := by
      rw [P.mem_closing, hl, ho]
      omega
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨(P.succ_label _).trans hl, ?_, ?_⟩
    · rw [P.next_ordinal h, ho]
      omega
    · rw [Nat.cast_succ]
      have hs := P.projected_step h
      unfold g at hs
      linarith only [hs, hp]

theorem walk_to {f g : Flag F} (he : label f = label g) (ho : P.ordinal f ≤ P.ordinal g) :
    (P.succFlag ^ (P.ordinal g - P.ordinal f)) f = g ∧
    ((P.ordinal g - P.ordinal f : ℕ) : ℝ) * sep L a ≤ P.projected g - P.projected f := by
  have hk := P.ordinal_lt g
  rw [← he] at hk
  obtain ⟨hl, hi, hstep⟩ := P.walk f (P.ordinal g - P.ordinal f) (by omega)
  have he' := P.ordinal_inj (hl.trans he) (show
      P.ordinal ((P.succFlag ^ (P.ordinal g - P.ordinal f)) f) = P.ordinal g by omega)
  rw [he'] at hstep
  exact ⟨he', hstep⟩

theorem ordinal_bound {f g : Flag F} (he : label f = label g) :
    ((P.ordinal g - P.ordinal f : ℕ) : ℝ) * sep L a ≤
    (L + 2 * L * (L+1)) * gap (P.flagRank f) (P.flagRank g) := by
  rcases le_total (P.ordinal f) (P.ordinal g) with ho | ho
  · apply (P.walk_to he ho).2.trans
    apply (le_abs_self _).trans
    rw [projected, projected, he]
    exact P.along_lip _ (P.flag_label g) _ _ (P.horiz _ f.1.2)
      (P.horiz _ g.1.2) (P.loc_height g.1.2)
  · rw [Nat.sub_eq_zero_of_le ho, Nat.cast_zero, zero_mul]
    have := P.L_pos
    exact mul_nonneg (by positivity) (gap_nonneg _ _)

theorem abscissa_inverse (f g : Flag F) :
    P.n * |P.abscissa g - P.abscissa f| ≤ 2 * gap (P.flagRank f) (P.flagRank g) :=
  (mul_le_mul_of_nonneg_left (gap_fst _ _) P.n_nonneg).trans
    (P.inverse_lip _ _ (P.horiz _ f.1.2) (P.horiz _ g.1.2))

theorem flag_taylor {f g : Flag F} (he : label f = label g) :
    |(P.loc g.1).2 - (P.loc f.1).2 - P.slope (label f) (P.abscissa f) *
      (P.abscissa g - P.abscissa f)| ≤ L * (P.abscissa g - P.abscissa f)^2 := by
  have hh := P.flag_hit g
  rw [← he] at hh
  have hb := P.taylor _ (P.flag_label f) _ _ (P.flag_bound f) (P.flag_bound g)
  rwa [P.flag_hit f, hh] at hb

theorem directed_step {f g : Flag F} (he : label f = label g)
    (hx : P.abscissa f < P.abscissa g) :
    sep L a ≤ (P.flagRank g).1 - (P.flagRank f).1 +
      P.slope (label f) (P.abscissa f) * ((P.flagRank g).2 - (P.flagRank f).2) := by
  have hl := P.L_pos
  have hm := P.marked_strong f.1.2 _ (P.horiz _ g.1.2)
  have h₀ : |(P.flagRank g).2 - (P.flagRank f).2| ≤ 2 * ((L+1)*P.n) :=
    (abs_sub _ _).trans (by
      have h₁ := P.rank_y_bound (p := P.loc f.1) (P.loc_height f.1.2)
      have h₂ := P.rank_y_bound (p := P.loc g.1) (P.loc_height g.1.2)
      unfold flagRank
      linarith only [h₁, h₂])
  have ht := P.flag_taylor he
  have hp := mul_le_mul h₀ ht (abs_nonneg _) (by have := P.n_nonneg; positivity)
  rw [← abs_mul] at hp
  have hd : 0 ≤ drift L - 3 * L - 2 * (L+1)*L := by
    unfold drift
    nlinarith [sq_nonneg L]
  have hg := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (gap_fst (P.loc f.1) (P.loc g.1))) P.sep_pos.le
  have he' := mul_nonneg (mul_nonneg hd P.n_nonneg) (sq_nonneg (P.abscissa g - P.abscissa f))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  unfold chord at hm
  unfold flagRank abscissa at hp he' ⊢
  linarith only [hm, (abs_le.mp hp).2, hg, he']

end GraphPatch

end FourLines.FiniteRank

end
end SourceFiniteChains

section SourceFiniteSpeed

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

open Average

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {π : Perms Ω}
    {f g : Values Ω} {M : ℝ}

def cut (f : Values Ω) (j : ℕ) : Values Ω :=
  fun n x => if |f n x| ≤ j then f n x else 0

omit [∀ n, Fintype (Ω n)] in
theorem cut_bounded (f : Values Ω) (j : ℕ) : Bounded (cut f j) j := by
  intro n x
  unfold cut
  split
  · assumption
  · simp

theorem mass_cut_le (f : Values Ω) (j n : ℕ) : mass (cut f j) n ≤ mass f n := by
  apply expect_le_expect
  intro x _
  unfold cut
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem diff_cut (f : Values Ω) {j k : ℕ} (hj : j ≤ k) (n : ℕ) :
    diff (cut f j) (cut f k) n = mass (cut f k) n - mass (cut f j) n := by
  unfold mass
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  have h : (j : ℝ) ≤ k := by exact_mod_cast hj
  by_cases hx : |f n x| ≤ j
  · simp only [cut, if_pos hx, if_pos (hx.trans h), sub_self, abs_zero]
  · simp only [cut, if_neg hx, zero_sub, abs_neg, abs_zero, sub_zero]

theorem cut_coherent (hf : ∀ n, mass f n ≤ M) : Coherent (cut f) := by
  let c := fun j => limit (mass (cut f j))
  have hc (j) : Tendsto (mass (cut f j)) U (𝓝 (c j)) :=
    limit_nonneg (mass_nonneg _) fun n => (mass_cut_le f j n).trans (hf n)
  have hc' (j) : c j ≤ M := le_of_tendsto (hc j)
    (.of_forall fun n => (mass_cut_le f j n).trans (hf n))
  have hcM : BddAbove (Set.range c) := ⟨M, by rintro _ ⟨j, rfl⟩; exact hc' _⟩
  intro ε hε
  obtain ⟨_, ⟨K, rfl⟩, hK⟩ := exists_lt_of_lt_csSup (Set.range_nonempty c)
    (sub_lt_self _ (half_pos hε) : sSup (Set.range c) - ε/2 < _)
  have hnear (j : ℕ) (hj : K ≤ j) : ∀ᶠ n in U, diff (cut f K) (cut f j) n ≤ ε/2 := by
    have hcj := le_csSup hcM (Set.mem_range_self j (f := c))
    have hj' : c j - c K < ε/2 := by linarith
    filter_upwards [(tendsto_order.mp ((hc j).sub (hc K))).2 _ hj'] with n hn
    rw [diff_cut f hj]
    exact hn.le
  refine ⟨K, ?_⟩
  intro j hj k hk
  filter_upwards [hnear j hj, hnear k hk] with n hn hn'
  rw [diff_comm] at hn
  linarith only [hn, hn', diff_triangle (cut f j) (cut f K) (cut f k) n]

theorem Coherent.projected {F G : ℕ → Values Ω} (h : Coherent F)
    (hp : ∀ j, Projects π (F j) (G j)) : Coherent G := by
  intro ε hε
  obtain ⟨K, hK⟩ := h _ (half_pos hε)
  refine ⟨K, ?_⟩
  intro j hj k hk
  filter_upwards [hK j hj k hk, (hp j).contraction (hp k) (half_pos hε)] with n hn hn'
  linarith only [hn, hn']

theorem mass_shifts (π : Perms Ω) (f : Values Ω) (m n : ℕ) :
    mass (shifts π f m) n ≤ mass f n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mass, shifts, shift_zero, abs_zero]
    exact expect_le_expect fun _ _ => abs_nonneg _
  · exact shift_L1 (π n) hm (f n)

theorem freq_four {α : Type*} [Fintype α] {p a b c d : α → Prop}
    (h : ∀ x, p x → a x ∨ b x ∨ c x ∨ d x) :
    freq p ≤ freq a + (freq b + (freq c + freq d)) := by
  apply (freq_mono h).trans
  apply (freq_or a _).trans
  apply add_le_add le_rfl
  apply (freq_or b _).trans
  exact add_le_add le_rfl (freq_or _ _)

theorem freq_diff_le (f g : Values Ω) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    freq (fun x => ε < |f n x - g n x|) ≤ diff f g n / ε :=
  freq_markov hε (fun _ => abs_nonneg _) (fun _ hx => hx.le)

theorem freq_perm {α : Type*} [Fintype α] (π : Equiv.Perm α) (p : α → Prop) :
    freq (fun x => p (π x)) = freq p := perm_mean π (fun x => gate (p x))

theorem Profile.pullback {F : ℕ → Values Ω} (h : Profile F g) (hi : Invariant π g) :
    Profile (fun j => act π (F j)) g := by
  intro ε hε δ hδ
  obtain ⟨m, hm⟩ := h _ (half_pos hε) _ (half_pos hδ)
  refine ⟨m, ?_⟩
  intro k
  filter_upwards [hm k, Near.eventually hi (show 0 < δ/2*(ε/2) by positivity)] with n hn hn'
  let a := fun x => ∃ j, m ≤ j ∧ j ≤ k ∧ ε/2 < |F j n x - g n x|
  let b := fun x => ε/2 < |act π g n x - g n x|
  have h₁ : freq (fun x => a (π n x)) ≤ δ/2 := by rw [freq_perm]; exact hn
  have h₂ : freq b ≤ δ/2 := (freq_diff_le _ _ _ (half_pos hε)).trans
    ((div_le_iff₀ (half_pos hε)).mpr hn')
  apply le_trans _ (show freq (fun x => a (π n x) ∨ b x) ≤ δ from
    (freq_or _ _).trans ((add_le_add h₁ h₂).trans (by linarith)))
  apply freq_mono
  rintro x ⟨j, hj, hj', hx⟩
  by_cases hb : b x
  · exact .inr hb
  · refine .inl ⟨j, hj, hj', ?_⟩
    have hh := abs_sub_le (act π (F j) n x) (act π g n x) (g n x)
    unfold b at hb
    unfold act at hx hh hb
    linarith only [hx, hh, hb]

theorem Profile.cut_limit {G : ℕ → Values Ω} (hf : ∀ n, mass f n ≤ M)
    (hp : ∀ j, Profile (shifts π (cut f j)) (G j)) (hg : Approaches G g) :
    Profile (shifts π f) g := by
  intro ε hε δ hδ
  let e := ε/4
  let d := δ/4
  have he : 0 < e := by unfold e; positivity
  have hd : 0 < d := by unfold d; positivity
  have hde : 0 < d*e := by positivity
  obtain ⟨K, hK⟩ := cut_coherent hf _ hde
  obtain ⟨H, hH, hHK⟩ := ((hg _ hde).and (eventually_ge_atTop K)).exists
  obtain ⟨m, hm⟩ := hp H e he d hd
  refine ⟨m, ?_⟩
  intro k
  have htend : Tendsto (fun J : ℕ => M/J) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have htend' := htend.const_mul (k : ℝ)
  rw [mul_zero] at htend'
  obtain ⟨J, hJ, hJK, hJ0⟩ := (((tendsto_order.mp htend').2 _ hd).and
    ((eventually_ge_atTop K).and (eventually_gt_atTop 0))).exists
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  filter_upwards [hm k, hH, hK H hHK J hJK] with n hn hn' hn''
  let a := fun x => ∃ j, m ≤ j ∧ j ≤ k ∧ e < |shifts π (cut f H) j n x - G H n x|
  let b := fun x => e < |G H n x - g n x|
  let D := fun x => |cut f H n x - cut f J n x|
  let c := fun x => e < maximal (π n) k D x
  let w := fun x => (J : ℝ) < |f n x|
  let z := fun x => ∃ j ∈ range k, w (((π n) ^ j) x)
  have ha : freq a ≤ d := hn
  have hb : freq b ≤ d := (freq_diff_le _ _ _ he).trans ((div_le_iff₀ he).mpr hn')
  have hc : freq c ≤ d :=
    (freq_maximal (π n) k he (fun x => abs_nonneg _)).trans ((div_le_iff₀ he).mpr hn'')
  have hw : freq w ≤ M/J := (freq_markov hJ' (fun x => abs_nonneg (f n x))
    (fun _ hx => hx.le)).trans (div_le_div_of_nonneg_right (hf n) hJ'.le)
  have hz : freq z ≤ d := (freq_iterates (π n) k w).trans
    ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans hJ.le)
  apply le_trans _ (show freq a + (freq b + (freq c + freq z)) ≤ δ from
    (add_le_add ha (add_le_add hb (add_le_add hc hz))).trans (by unfold d; linarith))
  apply freq_four
  rintro x ⟨j, hj, hj', hx⟩
  by_cases h : z x
  · exact .inr (.inr (.inr h))
  have heq : shifts π f j n x = shifts π (cut f J) j n x := by
    apply expect_congr rfl
    intro i hi
    have hw' : ¬ w (((π n) ^ i) x) :=
      fun h' => h ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le hj'), h'⟩
    exact (if_pos (le_of_not_gt hw')).symm
  by_cases h' : c x
  · exact .inr (.inr (.inl h'))
  by_cases h'' : b x
  · exact .inr (.inl h'')
  refine .inl ⟨j, hj, hj', ?_⟩
  have h₁ : |shifts π (cut f H) j n x - shifts π (cut f J) j n x| ≤ e := by
    unfold shifts
    rw [← shift_sub]
    exact (shift_abs_le _ _ _ _).trans ((le_maximal (π n) hj' D x).trans (le_of_not_gt h'))
  have h₂ : |G H n x - g n x| ≤ e := le_of_not_gt h''
  rw [heq] at hx
  rw [abs_sub_comm] at h₁
  have hu := abs_sub_le (shifts π (cut f J) j n x) (shifts π (cut f H) j n x) (g n x)
  have hv := abs_sub_le (shifts π (cut f H) j n x) (G H n x) (g n x)
  unfold e at h₁ h₂ ⊢
  linarith only [hx, h₁, h₂, hu, hv, hε]

structure Speed (π : Perms Ω) (f w : Values Ω) : Prop where
  constant : Invariant π w
  forward : Profile (shifts π f) w
  backward : Profile (fun j => act (inv π) (shifts (inv π) f j)) w

theorem speed_exists [∀ n, Nonempty (Ω n)] (π : Perms Ω) (hf : ∀ n, mass f n ≤ M) :
    ∃ w : Values Ω, Speed π f w ∧ ∀ n, mass w n ≤ M := by
  choose ν _ hν using fun j => (cut_bounded f j).project π
  let G := fun j n => shifts π (cut f j) (ν j n) n
  have hp (j) : Projects π (cut f j) (G j) := hν j
  have hb (j) : Bounded (G j) j :=
    fun n => (cut_bounded f j).average (by positivity) π (ν j n) n
  have hi (j) : Invariant π (G j) := (hp j).invariant (cut_bounded f j)
  obtain ⟨μ, _, hμ⟩ := ((cut_coherent hf).projected hp).exists
  have hw := hμ.invariant hi
  refine ⟨_, ⟨hw, Profile.cut_limit hf ?_ hμ, Profile.pullback (Profile.cut_limit hf ?_ hμ)
    hw.inverse⟩, ?_⟩
  · intro j
    exact ((hp j).controlled (cut_bounded f j) (hb j)).profile
  · intro j
    exact (((hp j).inverse (hi j)).controlled (cut_bounded f j) (hb j)).profile
  · intro n
    exact (mass_shifts π (cut f (μ n)) (ν (μ n) n) n).trans
      ((mass_cut_le f (μ n) n).trans (hf n))

def increment (π : Perms Ω) (u : Values Ω) : Values Ω :=
  fun n x => u n (π n x) - u n x

def forwardSlope (π : Perms Ω) (u : Values Ω) (j : ℕ) : Values Ω :=
  fun n x => (u n (((π n)^j) x) - u n x) / j

def backwardSlope (π : Perms Ω) (u : Values Ω) (j : ℕ) : Values Ω :=
  fun n x => (u n x - u n ((((π n)⁻¹)^j) x)) / j

omit [∀ n, Fintype (Ω n)] in
theorem forward_telescope (π : Perms Ω) (u : Values Ω) :
    shifts π (increment π u) = forwardSlope π u := by
  funext j n x
  rw [shifts, shift_def, forwardSlope]
  apply congrArg (· / (j : ℝ))
  have h := Finset.sum_range_sub (fun i => u n (((π n)^i) x)) j
  simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply, increment] using h

omit [∀ n, Fintype (Ω n)] in
theorem backward_telescope (π : Perms Ω) (u : Values Ω) :
    (fun j => act (inv π) (shifts (inv π) (increment π u) j)) = backwardSlope π u := by
  funext j n x
  rw [act, shifts, shift_def, backwardSlope]
  apply congrArg (· / (j : ℝ))
  have h := Finset.sum_range_sub' (fun i => u n ((((π n)⁻¹)^i) x)) j
  simp only [pow_zero, Equiv.Perm.one_apply] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  unfold increment inv
  rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply ((π n)⁻¹ ^ i) ((π n)⁻¹),
    ← pow_succ, pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (π n) (π n)⁻¹,
    mul_inv_cancel, Equiv.Perm.one_apply]

theorem Speed.plus {u w : Values Ω} (h : Speed π (increment π u) w) :
    Profile (forwardSlope π u) w := by rw [← forward_telescope]; exact h.forward

theorem Speed.minus {u w : Values Ω} (h : Speed π (increment π u) w) :
    Profile (backwardSlope π u) w := by rw [← backward_telescope]; exact h.backward

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteSpeed
