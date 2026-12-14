import Conjectures.Goldbach.Ogp12ErdosDistinct.ConicLifts
import Conjectures.Goldbach.Ogp12ErdosDistinct.Spacing
import Conjectures.Goldbach.Ogp12ErdosDistinct.Incidence

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def NearInteger (D x : ℝ) : Prop := ∃ a : ℤ, |x - a| ≤ D

lemma dense_fiber {ι κ : Type*} [DecidableEq κ] {S : Finset ι} (f : ι → κ)
    {N P V : ℝ} (hn : 0 < N) (hp : 0 < P) (hv : 0 < V)
    (hsize : ((S.image f).card : ℝ) ≤ V) (hc : V * N ≤ P * S.card) :
    ∃ z : κ, N ≤ P * ((S.filter fun i => f i = z).card : ℝ) := by
  have hs : S.Nonempty := by
    by_contra! h
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hc
    exact (mul_pos hv hn).not_ge hc
  obtain ⟨z, _, hmax⟩ := exists_max_image (S.image f)
    (fun z => (S.filter fun i => f i = z).card) (hs.image f)
  have hcard := card_le_mul_card_image (f := f) S _ hmax
  refine ⟨z, (mul_le_mul_iff_right₀ hv).mp (hc.trans ?_)⟩
  rw [mul_left_comm V P, mul_comm V]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (Nat.cast_le.mpr hcard).trans (by rw [Nat.cast_mul]; gcongr)

def remPair (q : ℕ) (x y : ℤ) := ((x % (q : ℤ)).toNat, (y % (q : ℤ)).toNat)

lemma rem_cast {q : ℕ} (hq : 0 < q) (x : ℤ) : ((x % (q : ℤ)).toNat : ℤ) = x % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma rem_conic {q s : ℕ} (hq : 0 < q) {x y : ℤ} (hs : Int.ModEq q (x ^ 2 + y ^ 2) s) :
    remPair q x y ∈ conicLift q 1 s (0, 0) := by
  have hx := Int.emod_lt_of_pos x (by omega : 0 < (q : ℤ))
  have hy := Int.emod_lt_of_pos y (by omega : 0 < (q : ℤ))
  refine mem_conicLift.mpr ⟨⟨by dsimp [remPair]; omega, by dsimp [remPair]; omega⟩, ?_,
    by simp [Nat.ModEq, Nat.mod_one], by simp [Nat.ModEq, Nat.mod_one]⟩
  rw [← Int.natCast_modEq_iff]
  simp only [remPair, form, one_mul, Nat.cast_add, Nat.cast_pow, rem_cast hq]
  have h (a : ℤ) : Int.ModEq q (a % (q : ℤ)) a := Int.emod_emod _ _
  exact ((h x).pow 2).add ((h y).pow 2) |>.trans hs

lemma rem_quotient {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (he : (x % (q : ℤ)).toNat = (y % (q : ℤ)).toNat) :
    (x : ℝ) - y = q * (((x / (q : ℤ) : ℤ) : ℝ) - ((y / (q : ℤ) : ℤ) : ℝ)) := by
  have h : x % (q : ℤ) = y % (q : ℤ) := by rw [← rem_cast hq x, he, rem_cast hq]
  have hx := Int.emod_add_mul_ediv x (q : ℤ)
  rw [h] at hx
  have hy := Int.emod_add_mul_ediv y (q : ℤ)
  have h' : x - y = (q : ℤ) * (x / (q : ℤ) - y / (q : ℤ)) := by rw [mul_sub]; omega
  exact_mod_cast h'

lemma long_rows {ι : Type*} (S : Finset ι) (x y : ι → ℤ) {q s : ℕ} {N : ℝ}
    (hq : 0 < q) (hs : s.Coprime q) (hn : 0 ≤ N)
    (hy : ∀ i ∈ S, ∀ j ∈ S, |(y i : ℝ) - y j| ≤ q * N)
    (hm : ∀ i ∈ S, Int.ModEq q (x i ^ 2 + y i ^ 2) s) :
    ((S.image fun i => (remPair q (x i) (y i), y i)).card : ℝ) ≤ tau q ^ 3 * q * (N + 1) := by
  let T := S.image fun i => (remPair q (x i) (y i), y i)
  let A := conicLift q 1 s (0, 0)
  have hA : (A.card : ℝ) ≤ tau q ^ 3 * q := by
    have ht := conic_lifts hq (one_dvd q) hs (0, 0)
    rw [mul_one] at ht
    unfold tau; exact_mod_cast ht
  have hf : Set.MapsTo (fun z : (ℕ × ℕ) × ℤ => z.1) T A := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact rem_conic hq (hm i hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ N + 1))
  change (T.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun δ _ => ?_
  let F := T.filter fun z => z.1 = δ
  let g := fun z : (ℕ × ℕ) × ℤ => z.2 / (q : ℤ)
  have hg {z z' : (ℕ × ℕ) × ℤ} (hz : z ∈ F) (hz' : z' ∈ F) :
      (z.2 : ℝ) - z'.2 = q * ((g z : ℝ) - g z') ∧ |(z.2 : ℝ) - z'.2| ≤ q * N := by
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz', he'⟩ := mem_filter.mp hz'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz'
    exact ⟨rem_quotient hq (congrArg Prod.snd (he.trans he'.symm)), hy i hi j hj⟩
  have hinj : Set.InjOn g F := by
    intro z hz z' hz' he
    apply Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)
    have h := (hg hz hz').1
    rw [he, sub_self, mul_zero] at h; exact_mod_cast sub_eq_zero.mp h
  rw [← card_image_of_injOn hinj]
  apply image_span _ _ hn
  intro z hz z' hz'
  obtain ⟨he, hle⟩ := hg hz hz'
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at hle
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq)).mp hle

theorem long_row_inverse {ι : Type*} (S : Finset ι) (x y : ι → ℤ) {q s : ℕ} {N P D t v : ℝ}
    (hq : 0 < q) (hs : s.Coprime q) (hp : 1 ≤ P) (hn : 4 * P < N)
    (hd : 0 ≤ D) (hpe : 64 * P ^ 2 * D ≤ 1)
    (hinj : Set.InjOn (fun i => (x i, y i)) S)
    (hx : ∀ i ∈ S, ∀ j ∈ S, |(x i : ℝ) - x j| ≤ q * N)
    (hy : ∀ i ∈ S, ∀ j ∈ S, |(y i : ℝ) - y j| ≤ q * N)
    (hm : ∀ i ∈ S, Int.ModEq q (x i ^ 2 + y i ^ 2) s)
    (hc : tau q ^ 3 * q * (N + 1) * N ≤ P * S.card)
    (he : ∀ i ∈ S, NearInteger D (q * (t * x i + v * y i))) :
    ∃ d a : ℤ, 0 < d ∧ (d : ℝ) ≤ 2 * P ∧ N * |d * ((q : ℝ) ^ 2 * t) - a| ≤ 24 * P ^ 2 * D := by
  classical
  have hn' : 0 < N := by linarith
  have ht : 0 < tau q := lt_of_lt_of_le zero_lt_one (one_le_tau hq)
  obtain ⟨z, hz⟩ := dense_fiber _ hn' (by linarith : 0 < P) (by positivity)
    (long_rows S x y hq hs hn'.le hy hm) hc
  let F := S.filter fun i => (remPair q (x i) (y i), y i) = z
  let g := fun i => x i / (q : ℤ)
  have hf : F ⊆ S := filter_subset _ _
  have hr (i : ι) (hi : i ∈ F) : (x i : ℝ) = z.1.1 + (q : ℝ) * g i ∧ y i = z.2 := by
    have h := (mem_filter.mp hi).2
    refine ⟨?_, congrArg Prod.snd h⟩
    have h' : (x i % (q : ℤ)).toNat = z.1.1 := congrArg (fun z => z.1.1) h
    have h₁ := Int.emod_add_mul_ediv (x i) (q : ℤ)
    rw [← rem_cast hq, h'] at h₁
    exact_mod_cast h₁.symm
  have hg : Set.InjOn g F := by
    intro i hi j hj h
    apply hinj (hf hi) (hf hj)
    refine Prod.ext ?_ ((hr i hi).2.trans (hr j hj).2.symm)
    have h' : (x i : ℝ) = x j := by rw [(hr i hi).1, (hr j hj).1, h]
    exact_mod_cast h'
  let b := q * (t * z.1.1 + v * z.2)
  have he' : ∀ j ∈ F.image g, ∃ a : ℤ, |(q : ℝ) ^ 2 * t * j + b - a| ≤ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨a, ha⟩ := he i (hf hi)
    rw [(hr i hi).1, (hr i hi).2] at ha
    exact ⟨a, by convert ha using 3; unfold b; ring⟩
  choose! r hr' using he'
  apply linear_inverse hp hn hd hpe _ _ r hr'
  · intro u hu l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
    have h := hx i (hf hi) j (hf hj)
    rw [(hr i hi).1, (hr j hj).1, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at h
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq)).mp h
  · rw [card_image_of_injOn hg]; exact hz

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
