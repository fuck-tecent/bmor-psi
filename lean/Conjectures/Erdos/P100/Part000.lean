import Mathlib

/-
Erdős100, official accepted proof credited to JenW1N.
https://conjectures.io/results/17d91a27-7493-4ca3-841b-c1763651f34a
Original SHA256: d03907ddc9c1aa1ded23ac2a793d9679f1917734aa247220c79844b40c796f73
Reused Guth–Katz and additive combinatorics: Apache-2.0, credited in original source.
Original author and license notices retained in the accepted-source archive.
-/


namespace Erdos100Aux

abbrev rootMaximal := @Maximal
abbrev rootIcc := @Set.Icc
abbrev rootInjOn := @Set.InjOn
abbrev rootPowerSuccessor := @pow_succ
abbrev rootPowerZero := @pow_zero
abbrev rootRealPart := @RCLike.re
abbrev rootImaginaryPart := @RCLike.im
abbrev rootAddApply := @add_apply
abbrev rootSmulApply := @smul_apply
abbrev rootZeroApply := @zero_apply

end Erdos100Aux

namespace Erdos100

def DistancesSeparated (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ → 1 ≤ |dist p₁ q₁ - dist p₂ q₂|

end Erdos100

abbrev Erdos100PublicTarget : Prop := True ↔ ∃ C > (0 : ℝ),
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    Erdos100.DistancesSeparated A → Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * n

section
namespace Diameter100
open Filter Metric
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Plane := EuclideanSpace ℝ (Fin 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Separated := Erdos100.DistancesSeparated
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Target : Prop := Erdos100PublicTarget
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def D (A : Finset Plane) : ℝ := diam (A : Set Plane)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def density (A : Finset Plane) : ℝ :=
  A.card / max 1 (D A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Maximal (A : Finset Plane) : Prop :=
  ∀ B : Finset Plane, B ⊆ A → density B ≤ density A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_subset {A B : Finset Plane} (h : Separated A) (hBA : B ⊆ A) :
    Separated B := by
  intro x y z w hx hy hz hw
  exact h x y z w (hBA hx) (hBA hy) (hBA hz) (hBA hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem denom_pos (A : Finset Plane) : 0 < max 1 (D A) :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_nonneg (A : Finset Plane) : 0 ≤ density A :=
  div_nonneg (Nat.cast_nonneg _) (denom_pos A).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_le_card (A : Finset Plane) : density A ≤ A.card :=
  div_le_self (Nat.cast_nonneg _) (le_max_left _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_maximal_subset (A : Finset Plane) :
    ∃ B : Finset Plane, B ⊆ A ∧ Maximal B ∧ density A ≤ density B := by
  classical
  have hA : A ∈ A.powerset := Finset.mem_powerset.mpr (by rfl)
  obtain ⟨B, hB, h⟩ := Finset.exists_max_image A.powerset density ⟨A, hA⟩
  refine ⟨B, Finset.mem_powerset.mp hB, ?_, h A hA⟩
  intro C hC
  exact h C (Finset.mem_powerset.mpr (hC.trans (Finset.mem_powerset.mp hB)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disk_bound {A B : Finset Plane} (hm : Maximal A) (hBA : B ⊆ A)
    {c : Plane} {r : ℝ} (hr : 1 ≤ r) (hB : (B : Set Plane) ⊆ closedBall c r) :
    (B.card : ℝ) ≤ 2 * density A * r := by
  have hD : D B ≤ 2 * r := diam_le_of_subset_closedBall (by linarith) hB
  have hmax : max 1 (D B) ≤ 2 * r := max_le (by linarith) hD
  have h := (div_le_iff₀ (denom_pos B)).mp (hm B hBA)
  calc
    (B.card : ℝ) ≤ density A * max 1 (D B) := h
    _ ≤ density A * (2 * r) := mul_le_mul_of_nonneg_left hmax (density_nonneg A)
    _ = 2 * density A * r := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BoundedMaxima : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ A : Finset Plane, Separated A → Maximal A → density A ≤ K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_boundedMaxima (h : BoundedMaxima) : Target := by
  rcases h with ⟨K, hK, hb⟩
  refine ⟨fun _ => ?_, fun _ => True.intro⟩
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt K
  filter_upwards [eventually_ge_atTop N] with n hn
  intro A hcard hsep
  obtain ⟨B, hBA, hm, hd⟩ := exists_maximal_subset A
  have h := (div_le_iff₀ (denom_pos A)).mp (hd.trans (hb B (separated_subset hsep hBA) hm))
  rw [hcard] at h
  have hKn : K < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hD : 1 ≤ D A := by
    by_contra! hsmall
    rw [max_eq_left hsmall.le, mul_one] at h
    exact (not_le_of_gt hKn) h
  rw [max_eq_right hD] at h
  change 1 / (2 * K) * (n : ℝ) < D A
  rw [one_div_mul_eq_div]
  apply (div_lt_iff₀ (by positivity : 0 < 2 * K)).mpr
  nlinarith
end Diameter100
end
section
namespace Diameter100
open Metric
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_dist {A : Finset Plane} (hs : Separated A)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    1 ≤ dist x y := by
  have hd : dist x y ≠ dist x x := by simpa using hne
  simpa only [dist_self, sub_zero, abs_of_nonneg dist_nonneg] using hs x y x x hx hy hx hx hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  (A ×ˢ A).image (fun p => dist p.1 p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_lengths {A : Finset Plane} {r : ℝ} :
    r ∈ lengths A ↔ ∃ x ∈ A, ∃ y ∈ A, dist x y = r := by
  simp only [lengths, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hr⟩
    exact ⟨x, hx, y, hy, hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨(x, y), ⟨hx, hy⟩, hr⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengths_in_interval {A : Finset Plane} (hs : Separated A)
    (S : Finset ℝ) (hS : S ⊆ lengths A) (a w : ℝ)
    (hr : ∀ z ∈ S, a ≤ z ∧ z ≤ a + w) :
    S.card ≤ ⌊w⌋₊ + 1 := by
  classical
  let f : ℝ → ℕ := fun z => ⌊z - a⌋₊
  have hf : Set.InjOn f (S : Set ℝ) := by
    intro r hrS t htS he
    have hlr := Nat.floor_le (sub_nonneg.mpr (hr r hrS).1)
    have hlt := Nat.floor_le (sub_nonneg.mpr (hr t htS).1)
    have hur := Nat.lt_floor_add_one (r - a)
    have hut := Nat.lt_floor_add_one (t - a)
    change ⌊r - a⌋₊ = ⌊t - a⌋₊ at he
    rw [he] at hlr hur
    have hclose : |r - t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_lengths.mp (hS hrS)
    obtain ⟨z, hz, v, hv, rfl⟩ := mem_lengths.mp (hS htS)
    by_contra hne
    exact (not_le_of_gt hclose) (hs x y z v hx hy hz hv hne)
  have hb : S.image f ⊆ Finset.range (⌊w⌋₊ + 1) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hr z hz).2] : z - a ≤ w))
  simpa only [Finset.card_image_of_injOn hf, Finset.card_range] using Finset.card_le_card hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lengths_card {A : Finset Plane} (hs : Separated A) :
    ((lengths A).card : ℝ) ≤ D A + 1 := by
  have hr : ∀ z ∈ lengths A, 0 ≤ z ∧ z ≤ 0 + D A := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_lengths.mp hz
    rw [zero_add]
    exact ⟨dist_nonneg, dist_le_diam_of_mem A.finite_toSet.isBounded hx hy⟩
  have hn := lengths_in_interval hs (lengths A) (by rfl) 0 (D A) hr
  have hcast : ((lengths A).card : ℝ) ≤ (⌊D A⌋₊ : ℝ) + 1 := by exact_mod_cast hn
  exact hcast.trans (add_le_add_left (Nat.floor_le (show 0 ≤ D A from diam_nonneg)) 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mark (R : Plane → Plane) (a : Plane × Plane) : Plane := a.2 - R a.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_error {R : Plane → Plane} (hR : Isometry R) (a b : Plane × Plane) :
    |dist a.2 b.2 - dist a.1 b.1| ≤ dist (mark R a) (mark R b) := by
  rw [← hR.dist_eq a.1 b.1, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have he : mark R a - mark R b = (a.2 - b.2) - (R a.1 - R b.1) := by
    unfold mark
    abel
  rw [he]
  exact abs_norm_sub_norm_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem close_marks {A : Finset Plane} (hs : Separated A)
    {R : Plane → Plane} (hR : Isometry R) {a b : Plane × Plane}
    (ha : a ∈ A ×ˢ A) (hb : b ∈ A ×ˢ A) (hne : a ≠ b)
    (hc : dist (mark R a) (mark R b) < 1) :
    dist a.1 b.1 = dist a.2 b.2 ∧ 1 ≤ dist a.1 b.1 := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
  have he : dist a.2 b.2 = dist a.1 b.1 := by
    by_contra h
    exact (not_le_of_gt ((mark_error hR a b).trans_lt hc))
      (hs a.2 b.2 a.1 b.1 ha₂ hb₂ ha₁ hb₁ h)
  refine ⟨he.symm, one_le_dist hs ha₁ hb₁ ?_⟩
  intro h
  rw [h, dist_self] at he
  exact hne (Prod.ext h (dist_eq_zero.mp he))
end Diameter100
end
section
open scoped Pointwise
open Metric
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_of_fibers {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (K : ℝ)
    (hf : ∀ a ∈ S, f a ∈ T)
    (hb : ∀ b ∈ T, ((S.filter fun a => f a = b).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ T.card * K := by
  rw [Finset.card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  calc
    _ ≤ ∑ _b ∈ T, K := Finset.sum_le_sum hb
    _ = T.card * K := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DiskCap (F : Finset Plane) (r cap : ℝ) : Prop :=
  ∀ (c : Plane) (B : Finset Plane), B ⊆ F → (B : Set Plane) ⊆ closedBall c r →
    (B.card : ℝ) ≤ cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maximal_diskCap {A F : Finset Plane} (hm : Maximal A) (hf : F ⊆ A)
    {r : ℝ} (hr : 1 ≤ r) : DiskCap F r (2 * density A * r) :=
  fun _ _ hB hc => disk_bound hm (hB.trans hf) hr hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sumset_diskCap {F U : Finset Plane} (hne : F.Nonempty)
    {r J K : ℝ} (hJ : 0 ≤ J) (hc : DiskCap F r J)
    (hadd : ((F + U).card : ℝ) ≤ K * F.card) :
    DiskCap U r (K * J) := by
  classical
  intro c B hB hball
  let f : Plane × Plane → Plane := fun p => p.1 + p.2
  have hf : ∀ p ∈ F ×ˢ B, f p ∈ F + U := by
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Finset.add_mem_add hx (hB hy)
  have hb : ∀ z ∈ F + U, (((F ×ˢ B).filter fun p => f p = z).card : ℝ) ≤ J := by
    intro z _
    let S := (F ×ˢ B).filter fun p => f p = z
    have hi : Set.InjOn Prod.fst (S : Set (Plane × Plane)) := by
      intro p hp q hq he
      have hh : p.1 + p.2 = q.1 + q.2 :=
        (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      rw [he] at hh
      exact Prod.ext he (add_left_cancel hh)
    have hsub : S.image Prod.fst ⊆ F := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hloc : (↑(S.image Prod.fst) : Set Plane) ⊆ closedBall (z - c) r := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      have hd := mem_closedBall.mp (hball (Finset.mem_product.mp hp).2)
      have he' : p.1 - (z - c) = c - p.2 := by
        rw [← he]
        unfold f
        abel
      apply mem_closedBall.mpr
      rw [dist_eq_norm, he', ← dist_eq_norm, dist_comm]
      exact hd
    have hh := hc (z - c) (S.image Prod.fst) hsub hloc
    rw [Finset.card_image_of_injOn hi] at hh
    exact hh
  have h := card_le_of_fibers (F ×ˢ B) (F + U) f J hf hb
  rw [Finset.card_product, Nat.cast_mul] at h
  have hpos : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  apply le_of_mul_le_mul_left _ hpos
  calc
    (F.card : ℝ) * B.card ≤ (F + U).card * J := h
    _ ≤ (K * F.card) * J := mul_le_mul_of_nonneg_right hadd hJ
    _ = F.card * (K * J) := by ring
end Diameter100
end
section
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def collisions {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    Finset (α × α) :=
  (S ×ˢ S).filter fun p => f p.1 = f p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) :
    (S.card : ℝ) ^ 2 ≤ (S.image f).card * ((collisions S f).card : ℝ) := by
  classical
  let T := S.image f
  let B (b : β) := S.filter fun a => f a = b
  have hm : ∀ x ∈ S, f x ∈ T := fun x hx => Finset.mem_image_of_mem f hx
  have hc : ∀ p ∈ collisions S f, f p.1 ∈ T := by
    intro p hp
    exact hm _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hs : (S.card : ℝ) = ∑ b ∈ T, ((B b).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  have he (b : β) :
      (collisions S f).filter (fun p => f p.1 = b) = B b ×ˢ B b := by
    ext p
    simp only [collisions, B, Finset.mem_filter, Finset.mem_product]
    grind
  have hcol : ((collisions S f).card : ℝ) = ∑ b ∈ T, ((B b).card : ℝ) ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) hc, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [he, Finset.card_product, Nat.cast_mul, pow_two]
  rw [hs, hcol]
  exact sq_sum_le_card_mul_sum_sq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crossLength (p : Plane × Plane) : ℝ := dist p.1 p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem annulus_length_bound {A X U : Finset Plane} (hs : Separated A)
    (hx : X ⊆ A) (hu : U ⊆ A) {c : Plane} {r b : ℝ} (hr : 1 ≤ r)
    (hin : ∀ x ∈ X, dist x c ≤ 2 * r)
    (hout : ∀ y ∈ U, b ≤ dist c y ∧ dist c y ≤ b + r) :
    (((X ×ˢ U).image crossLength).card : ℝ) ≤ 6 * r := by
  let T := (X ×ˢ U).image crossLength
  have hT : T ⊆ lengths A := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    exact mem_lengths.mpr ⟨p.1, hx hp₁, p.2, hu hp₂, rfl⟩
  have hw : ∀ z ∈ T, b - 2 * r ≤ z ∧ z ≤ b - 2 * r + 5 * r := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ := hin _ hp₁
    obtain ⟨h₂, h₃⟩ := hout _ hp₂
    have h₄ := dist_triangle c p.1 p.2
    rw [dist_comm c p.1] at h₄
    have h₅ := dist_triangle p.1 c p.2
    unfold crossLength
    constructor <;> linarith
  have hcnt := lengths_in_interval hs T hT (b - 2 * r) (5 * r) hw
  have hreal : (T.card : ℝ) ≤ (⌊5 * r⌋₊ : ℝ) + 1 := by exact_mod_cast hcnt
  change (T.card : ℝ) ≤ 6 * r
  linarith [Nat.floor_le (by linarith : 0 ≤ 5 * r)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem annulus_contacts {A X U : Finset Plane} (hs : Separated A)
    (hx : X ⊆ A) (hu : U ⊆ A) {c : Plane} {r b : ℝ} (hr : 1 ≤ r)
    (hin : ∀ x ∈ X, dist x c ≤ 2 * r)
    (hout : ∀ y ∈ U, b ≤ dist c y ∧ dist c y ≤ b + r) :
    ((X.card : ℝ) * U.card) ^ 2 ≤ 6 * r * (collisions (X ×ˢ U) crossLength).card := by
  have he := collision_bound (X ×ˢ U) crossLength
  rw [Finset.card_product, Nat.cast_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (annulus_length_bound hs hx hu hr hin hout) (Nat.cast_nonneg _))
end Diameter100
end
section
namespace Diameter100
end Diameter100
end
section
namespace Diameter100
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_power_eventually (k : ℕ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, Real.log x ^ k ≤ x := by
  have hl := (Real.isLittleO_pow_log_id_atTop (n := k)).def (by norm_num : (0 : ℝ) < 1)
  apply eventually_atTop.1
  filter_upwards [hl, eventually_ge_atTop (0 : ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, id_eq, one_mul, abs_of_nonneg hx] using
    (le_trans (le_abs_self (Real.log x ^ k)) (show |Real.log x ^ k| ≤ 1 * |x| from h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cancel_threshold {C M t ρ z : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (hl : M ^ 2 ≤ C * t * ρ ^ 20) (hu : t * ρ ^ 5 ≤ C * M * z) :
    M ^ 2 ≤ C * t ∧ t ^ 2 ≤ C ^ 6 * z ^ 4 := by
  have hm : M ^ 2 ≤ C * t := by
    calc
      M ^ 2 ≤ C * t * ρ ^ 20 := hl
      _ ≤ C * t * 1 ^ 20 := by gcongr
      _ = C * t := by ring
  have hh : (t * ρ ^ 5) ^ 4 ≤ (C * M * z) ^ 4 := by gcongr
  have h : M ^ 2 * t ^ 3 ≤ M ^ 2 * (C ^ 5 * M ^ 2 * z ^ 4) := by
    calc
      M ^ 2 * t ^ 3 ≤ (C * t * ρ ^ 20) * t ^ 3 := by gcongr
      _ = C * (t * ρ ^ 5) ^ 4 := by ring
      _ ≤ C * (C * M * z) ^ 4 := mul_le_mul_of_nonneg_left hh (by linarith)
      _ = M ^ 2 * (C ^ 5 * M ^ 2 * z ^ 4) := by ring
  have h' : t ^ 3 ≤ C ^ 5 * M ^ 2 * z ^ 4 := le_of_mul_le_mul_left h (by positivity)
  refine ⟨hm, ?_⟩
  have h'' : t * t ^ 2 ≤ t * (C ^ 6 * z ^ 4) := by
    calc
      t * t ^ 2 = t ^ 3 := by ring
      _ ≤ C ^ 5 * M ^ 2 * z ^ 4 := h'
      _ ≤ C ^ 5 * (C * t) * z ^ 4 := by gcongr
      _ = t * (C ^ 6 * z ^ 4) := by ring
  exact le_of_mul_le_mul_left h'' (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem threshold_uniform_bound (C : ℝ) (hC : 1 ≤ C) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M t ρ : ℝ, 1 ≤ M → 1 ≤ t → 0 ≤ ρ → ρ ≤ 1 →
      M ^ 2 ≤ C * t * ρ ^ 20 →
      t * ρ ^ 5 ≤ C * M * Real.log (100 + M + t) ^ k → M ≤ K := by
  obtain ⟨x₀, hx₀⟩ := log_power_eventually (k * 4)
  refine ⟨max x₀ (C * (C ^ 6 * (101 + C))), lt_of_lt_of_le
    (by positivity : 0 < C * (C ^ 6 * (101 + C))) (le_max_right _ _), ?_⟩
  intro M t ρ hM ht hp hp' hl hu
  obtain ⟨hm, h⟩ := cancel_threshold hC hM ht hp hp' hl hu
  have hm' : M ≤ C * t := by nlinarith
  by_cases hx : x₀ ≤ 100 + M + t
  · have hf : (Real.log (100 + M + t) ^ k) ^ 4 ≤ (101 + C) * t := by
      rw [← pow_mul]
      exact (hx₀ _ hx).trans (by nlinarith)
    have hh : t * t ≤ t * (C ^ 6 * (101 + C)) := by
      calc
        t * t = t ^ 2 := by ring
        _ ≤ C ^ 6 * (Real.log (100 + M + t) ^ k) ^ 4 := h
        _ ≤ C ^ 6 * ((101 + C) * t) := mul_le_mul_of_nonneg_left hf (by positivity)
        _ = t * (C ^ 6 * (101 + C)) := by ring
    have ht' := le_of_mul_le_mul_left hh (by linarith : 0 < t)
    exact (hm'.trans (mul_le_mul_of_nonneg_left ht' (by linarith))).trans (le_max_right _ _)
  · exact le_trans (by linarith : M ≤ x₀) (le_max_left _ _)
end Diameter100
end
section
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ThresholdEstimates : Prop :=
  ∃ (C : ℝ) (k : ℕ) (M₀ : ℝ), 1 ≤ C ∧
    ∀ A : Finset Plane, Separated A → Maximal A → M₀ ≤ density A →
      ∃ t ρ : ℝ, 1 ≤ t ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧
        density A ^ 2 ≤ C * t * ρ ^ 20 ∧
        t * ρ ^ 5 ≤ C * density A * Real.log (100 + density A + t) ^ k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedMaxima_of_estimates (h : ThresholdEstimates) : BoundedMaxima := by
  obtain ⟨C, k, M₀, hC, hest⟩ := h
  obtain ⟨K, hK, hb⟩ := threshold_uniform_bound C hC k
  refine ⟨max (max 1 M₀) K, hK.trans_le (le_max_right _ _), ?_⟩
  intro A hs hm
  by_cases hlarge : max 1 M₀ ≤ density A
  · obtain ⟨t, ρ, ht, hp, hp', hl, hu⟩ :=
      hest A hs hm ((le_max_right _ _).trans hlarge)
    exact (hb _ t ρ ((le_max_left _ _).trans hlarge) ht hp hp' hl hu).trans (le_max_right _ _)
  · exact (le_of_not_ge hlarge).trans (le_max_left _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_estimates (h : ThresholdEstimates) :
    Erdos100PublicTarget :=
  target_of_boundedMaxima (boundedMaxima_of_estimates h)
end Diameter100
end
namespace Diameter100
open Metric
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridCoord (c : Plane) (r : ℝ) (x : Plane) (i : Fin 2) : ℕ :=
  ⌊2 * (x.ofLp i - c.ofLp i + r)⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridCell (c : Plane) (r : ℝ) (x : Plane) : ℕ × ℕ :=
  (gridCoord c r x 0, gridCoord c r x 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridCoord_bounds {x c : Plane} {r : ℝ} (h : dist x c ≤ r) (i : Fin 2) :
    0 ≤ 2 * (x.ofLp i - c.ofLp i + r) ∧ 2 * (x.ofLp i - c.ofLp i + r) ≤ 4 * r := by
  have ht := (PiLp.dist_apply_le x c i).trans h
  rw [Real.dist_eq, abs_le] at ht
  constructor <;> linarith [ht.1, ht.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridCell_mem {x c : Plane} {r : ℝ} (h : dist x c ≤ r) :
    gridCell c r x ∈ Finset.range (⌊4 * r⌋₊ + 1) ×ˢ Finset.range (⌊4 * r⌋₊ + 1) := by
  have hi (i : Fin 2) : gridCoord c r x i ∈ Finset.range (⌊4 * r⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (gridCoord_bounds h i).2))
  exact Finset.mem_product.mpr ⟨hi 0, hi 1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridCell_close {x y c : Plane} {r : ℝ} (hx : dist x c ≤ r) (hy : dist y c ≤ r)
    (he : gridCell c r x = gridCell c r y) : dist x y < 1 := by
  have hi (i : Fin 2) (hh : gridCoord c r x i = gridCoord c r y i) :
      dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ 1 / 4 := by
    have h₁ := Nat.floor_le (gridCoord_bounds hx i).1
    have h₂ := Nat.floor_le (gridCoord_bounds hy i).1
    have h₃ := Nat.lt_floor_add_one (2 * (x.ofLp i - c.ofLp i + r))
    have h₄ := Nat.lt_floor_add_one (2 * (y.ofLp i - c.ofLp i + r))
    unfold gridCoord at hh
    rw [hh] at h₁ h₃
    have hd : dist (x.ofLp i) (y.ofLp i) ≤ 1 / 2 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    nlinarith [dist_nonneg (x := x.ofLp i) (y := y.ofLp i)]
  have h₀ := hi 0 (congrArg Prod.fst he)
  have h₁ := hi 1 (congrArg Prod.snd he)
  have h := EuclideanSpace.dist_sq_eq x y
  rw [Fin.sum_univ_two] at h
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def diskLabels {α : Type*} (S : Finset α) (v : α → Plane)
    (c : Plane) (r : ℝ) : Finset α :=
  S.filter fun a => dist (v a) c ≤ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uncrowded_bound {α : Type*} (S V : Finset α) (v : α → Plane)
    (c : Plane) (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hV : V ⊆ S) (hloc : ∀ a ∈ V, dist (v a) c ≤ r)
    (hsmall : ∀ a ∈ V, ((diskLabels S v (v a) 1).card : ℝ) ≤ q) :
    (V.card : ℝ) ≤ (4 * r + 1) ^ 2 * q := by
  classical
  let T := Finset.range (⌊4 * r⌋₊ + 1)
  let f := fun a => gridCell c r (v a)
  have hf : ∀ a ∈ V, f a ∈ T ×ˢ T := fun a ha => gridCell_mem (hloc a ha)
  have hb : ∀ b ∈ T ×ˢ T, ((V.filter fun a => f a = b).card : ℝ) ≤ q := by
    intro b _
    let W := V.filter fun a => f a = b
    change (W.card : ℝ) ≤ q
    rcases W.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · simpa [he] using hq
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    have hsub : W ⊆ diskLabels S v (v a) 1 := by
      intro u hu
      obtain ⟨hu, he'⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hV hu, (gridCell_close (hloc u hu) (hloc a ha)
        (he'.trans he.symm)).le⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hsmall a ha)
  have hT : (T.card : ℝ) ≤ 4 * r + 1 := by
    simp only [T, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 4 * r)]
  calc
    (V.card : ℝ) ≤ (T ×ˢ T).card * q := card_le_of_fibers V (T ×ˢ T) f q hf hb
    _ = (T.card : ℝ) ^ 2 * q := by rw [Finset.card_product, Nat.cast_mul, pow_two]
    _ ≤ (4 * r + 1) ^ 2 * q := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crowded {α : Type*} (S : Finset α) (v : α → Plane) (t : ℕ) : Finset α :=
  S.filter fun a => t ≤ (diskLabels S v (v a) 1).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowded_lb {α : Type*} (S : Finset α) (v : α → Plane) (c : Plane) (r q : ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hloc : ∀ a ∈ S, dist (v a) c ≤ r) :
    (S.card : ℝ) - (4 * r + 1) ^ 2 * q ≤ (crowded S v ⌈q⌉₊).card := by
  classical
  let V := S.filter fun a => ¬⌈q⌉₊ ≤ (diskLabels S v (v a) 1).card
  have hV : V ⊆ S := Finset.filter_subset _ _
  have hh := uncrowded_bound S V v c r q hr hq hV (fun a ha => hloc a (hV ha))
    (fun a ha => (Nat.lt_ceil.mp (lt_of_not_ge (Finset.mem_filter.mp ha).2)).le)
  have hc : (crowded S v ⌈q⌉₊).card + V.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have he : ((crowded S v ⌈q⌉₊).card : ℝ) + V.card = S.card := by exact_mod_cast hc
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dist_marks_le {A : Finset Plane} {R : Plane → Plane} (hR : Isometry R)
    {a b : Plane × Plane} (ha : a ∈ A ×ˢ A) (hb : b ∈ A ×ˢ A) :
    dist (mark R a) (mark R b) ≤ 2 * D A := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
  calc
    _ ≤ dist a.2 b.2 + dist (R a.1) (R b.1) := dist_sub_sub_le _ _ _ _
    _ ≤ D A + D A := by
      rw [hR.dist_eq]
      exact add_le_add (dist_le_diam_of_mem A.finite_toSet.isBounded ha₂ hb₂)
        (dist_le_diam_of_mem A.finite_toSet.isBounded ha₁ hb₁)
    _ = 2 * D A := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_crowded {A : Finset Plane} (hA : A.Nonempty)
    {R : Plane → Plane} (hR : Isometry R) :
    (A.card : ℝ) ^ 2 / 2 ≤ (crowded (A ×ˢ A) (mark R) ⌈density A ^ 2 / 162⌉₊).card := by
  obtain ⟨x, hx⟩ := hA
  let d := max 1 (D A)
  have hd : 1 ≤ d := le_max_left _ _
  let q := density A ^ 2 / 162
  have hq : 0 ≤ q := by unfold q; positivity
  have hl : ∀ a ∈ A ×ˢ A, dist (mark R a) (mark R (x, x)) ≤ 2 * d := by
    intro a ha
    exact (dist_marks_le hR ha (Finset.mem_product.mpr ⟨hx, hx⟩)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hb := crowded_lb (A ×ˢ A) (mark R) (mark R (x, x)) (2 * d) q (by linarith) hq hl
  rw [Finset.card_product, Nat.cast_mul, ← pow_two] at hb
  have hb' : (4 * (2 * d) + 1) ^ 2 * q ≤ (A.card : ℝ) ^ 2 / 2 := by
    calc
      _ ≤ (9 * d) ^ 2 * q := by gcongr; linarith
      _ = (A.card : ℝ) ^ 2 / 2 := by
        change (9 * d) ^ 2 * (((A.card : ℝ) / d) ^ 2 / 162) = _
        field_simp
        ring
  change (A.card : ℝ) ^ 2 / 2 ≤ (crowded (A ×ˢ A) (mark R) ⌈q⌉₊).card
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optimizing_threshold {p : ℕ → ℝ} {N : ℕ} {M : ℝ} (hm : 0 < M)
    (hbase : 1 / 2 ≤ p ⌈M ^ 2 / 162⌉₊) (hsupp : ∀ u > N, p u = 0) :
    ∃ t ∈ Finset.Icc 1 N, M ^ 2 ≤ (162 * 2 ^ 20) * t * p t ^ 20 ∧
      ∀ u : ℕ, (u : ℝ) * p u ^ 20 ≤ (t : ℝ) * p t ^ 20 := by
  let j := ⌈M ^ 2 / 162⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have hjN : j ≤ N := by
    by_contra! hh
    change 1 / 2 ≤ p j at hbase
    rw [hsupp j hh] at hbase
    norm_num at hbase
  have hjI : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj, hjN⟩
  let f (t : ℕ) := (t : ℝ) * p t ^ 20
  obtain ⟨t, ht, ht'⟩ := Finset.exists_max_image (Finset.Icc 1 N) f ⟨j, hjI⟩
  refine ⟨t, ht, ?_, ?_⟩
  · calc
      M ^ 2 = (162 * 2 ^ 20) * ((M ^ 2 / 162) * (1 / 2) ^ 20) := by ring
      _ ≤ (162 * 2 ^ 20) * ((j : ℝ) * p j ^ 20) := by
        gcongr
        exact Nat.le_ceil _
      _ ≤ (162 * 2 ^ 20) * ((t : ℝ) * p t ^ 20) :=
        mul_le_mul_of_nonneg_left (ht' j hjI) (by positivity)
      _ = _ := by ring
  · intro u
    by_cases hu : u = 0
    · subst u
      simp only [Nat.cast_zero, zero_mul]
      positivity
    by_cases hn : u ≤ N
    · exact ht' u (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu, hn⟩)
    rw [hsupp u (lt_of_not_ge hn)]
    simp only [zero_pow (by norm_num : 20 ≠ 0), mul_zero]
    positivity
open Filter Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bnd {X : Type*} (f : X → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C
namespace Bnd
variable {X Y : Type*} {f g : X → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const (c : ℝ) : Bnd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp (h : Bnd f) (u : Y → X) : Bnd (fun y => f (u y)) := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun y => h (u y)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add (hf : Bnd f) (hg : Bnd g) : Bnd (fun x => f x + g x) := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨D, h'⟩ := hg
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (h x) (h' x))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale (hf : Bnd f) (a : ℝ) : Bnd (fun x => a * f x) := by
  obtain ⟨C, h⟩ := hf
  refine ⟨|a| * C, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem limit (hf : Bnd f) (u : Ultrafilter X) :
    Tendsto f (u : Filter X) (𝓝 ((u : Filter X).limUnder f)) := by
  obtain ⟨C, h⟩ := hf
  have hm : Set.Icc (-C) C ∈ Ultrafilter.map f u :=
    (show ∀ᶠ x in (u : Filter X), f x ∈ Set.Icc (-C) C from
      Eventually.of_forall (fun x => abs_le.mp (h x)))
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have ht : Tendsto f (u : Filter X) (𝓝 v) := hv
  rwa [ht.limUnder_eq]
end Bnd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Avg (X : Type*) where
  val : (X → ℝ) → ℝ
  const : ∀ a : ℝ, val (fun _ => a) = a
  mono : ∀ {f g}, Bnd f → Bnd g → (∀ x, f x ≤ g x) → val f ≤ val g
  add : ∀ {f g}, Bnd f → Bnd g → val (fun x => f x + g x) = val f + val g
  scale : ∀ {f} (a : ℝ), Bnd f → val (fun x => a * f x) = a * val f
namespace Avg
variable {X Y I : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper (μ : Avg X) {f : X → ℝ} (hf : Bnd f) {a : ℝ} (h : ∀ x, f x ≤ a) :
    μ.val f ≤ a := (μ.mono hf (Bnd.const a) h).trans_eq (μ.const a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lower (μ : Avg X) {f : X → ℝ} (hf : Bnd f) {a : ℝ} (h : ∀ x, a ≤ f x) :
    a ≤ μ.val f := (μ.const a).symm.trans_le (μ.mono (Bnd.const a) hf h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_bound (μ : Avg X) {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |μ.val f| ≤ C :=
  abs_le.mpr ⟨μ.lower ⟨C, h⟩ (fun x => (abs_le.mp (h x)).1),
    μ.upper ⟨C, h⟩ (fun x => (abs_le.mp (h x)).2)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded (m : I → Avg X) {f : X → ℝ} (hf : Bnd f) :
    Bnd (fun i => (m i).val f) := by
  obtain ⟨C, h⟩ := hf
  exact ⟨C, fun i => (m i).abs_bound h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def point (x : X) : Avg X where
  val f := f x
  const _ := rfl
  mono _ _ h := h x
  add _ _ := rfl
  scale _ _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (μ : Avg X) (u : X → Y) : Avg Y where
  val f := μ.val (fun x => f (u x))
  const := μ.const
  mono hf hg h := μ.mono (hf.comp u) (hg.comp u) (fun x => h (u x))
  add hf hg := μ.add (hf.comp u) (hg.comp u)
  scale a hf := μ.scale a (hf.comp u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def limit (u : Ultrafilter I) (m : I → Avg X) : Avg X where
  val f := (u : Filter I).limUnder (fun i => (m i).val f)
  const a := by
    simp only [const]
    exact tendsto_const_nhds.limUnder_eq
  mono hf hg h := le_of_tendsto_of_tendsto ((bounded m hf).limit u) ((bounded m hg).limit u)
    (Eventually.of_forall (fun i => (m i).mono hf hg h))
  add hf hg := by
    simp only [add _ hf hg]
    exact (((bounded m hf).limit u).add ((bounded m hg).limit u)).limUnder_eq
  scale a hf := by
    simp only [scale _ a hf]
    exact (tendsto_const_nhds.mul ((bounded m hf).limit u)).limUnder_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem limit_tendsto (u : Ultrafilter I) (m : I → Avg X) {f : X → ℝ} (hf : Bnd f) :
    Tendsto (fun i => (m i).val f) (u : Filter I) (𝓝 ((limit u m).val f)) :=
  (bounded m hf).limit u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mix (s : Finset I) (hs : s.Nonempty) (m : I → Avg X) : Avg X where
  val f := (∑ i ∈ s, (m i).val f) / s.card
  const a := by
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    simp [const, hc]
  mono hf hg h := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => (m i).mono hf hg h))
    (Nat.cast_nonneg _)
  add hf hg := by simp only [add _ hf hg, Finset.sum_add_distrib, add_div]
  scale a hf := by simp only [scale _ a hf, ← Finset.mul_sum, mul_div_assoc]
variable {G : Type*} [CommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def invariant (μ : Avg G) (a : G) : Prop :=
  ∀ f : G → ℝ, Bnd f → μ.val (fun x => f (a * x)) = μ.val f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_limit (u : Ultrafilter I) (m : I → Avg G) {a : G}
    (he : ∀ᶠ i in (u : Filter I), (m i).invariant a) : (limit u m).invariant a := by
  intro f hf
  apply tendsto_nhds_unique (limit_tendsto u m (hf.comp (a * ·)))
  apply (limit_tendsto u m hf).congr'
  filter_upwards [he] with i hi
  exact (hi f hf).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def orbit (μ : Avg G) (a : G) (n : ℕ) : Avg G :=
  mix (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun j => μ.map (a ^ j * ·))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orbit_val (μ : Avg G) (a : G) (n : ℕ) (f : G → ℝ) :
    (μ.orbit a n).val f = (∑ j ∈ Finset.range (n + 1), μ.val (fun x => f (a ^ j * x))) /
      ((n : ℝ) + 1) := by
  simp only [orbit, mix, map, Finset.card_range, Nat.cast_add, Nat.cast_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_orbit (μ : Avg G) (a b : G) (n : ℕ) (h : μ.invariant b) :
    (μ.orbit a n).invariant b := by
  intro f hf
  rw [orbit_val, orbit_val]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_left_comm b (a ^ j)]
  exact h _ (hf.comp (a ^ j * ·))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orbit_difference (μ : Avg G) (a : G) (n : ℕ) (f : G → ℝ) :
    (μ.orbit a n).val (fun x => f (a * x)) - (μ.orbit a n).val f =
      (μ.val (fun x => f (a ^ (n + 1) * x)) - μ.val f) * (1 / ((n : ℝ) + 1)) := by
  let g (i : ℕ) := μ.val (fun x => f (a ^ i * x))
  have hh := Finset.sum_range_succ' g (n + 1)
  rw [Finset.sum_range_succ] at hh
  have ht : (∑ j ∈ Finset.range (n + 1), g (j + 1)) -
      (∑ j ∈ Finset.range (n + 1), g j) = g (n + 1) - g 0 := by linarith
  rw [orbit_val, orbit_val, ← sub_div, ← div_eq_mul_one_div]
  congr 1
  simpa only [g, pow_succ', mul_assoc, pow_zero, one_mul] using ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_generator (μ : Avg G) (a : G) :
    ∃ ν : Avg G, ν.invariant a ∧ ∀ b, μ.invariant b → ν.invariant b := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let m := μ.orbit a
  refine ⟨limit u m, ?_, fun b hb => invariant_limit u m
    (Eventually.of_forall (fun n => invariant_orbit μ a b n hb))⟩
  intro f hf
  have h₁ := (limit_tendsto u m (hf.comp (a * ·))).sub (limit_tendsto u m hf)
  let g (n : ℕ) := μ.val (fun x => f (a ^ (n + 1) * x)) - μ.val f
  have hg : Bnd g := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C + C, fun n => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
    · exact μ.abs_bound (fun x => hC _)
    · exact μ.abs_bound hC
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (u : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have h₂ := (hg.limit u).mul hlim
  rw [mul_zero] at h₂
  have h₃ : Tendsto (fun n : ℕ => (m n).val (fun x => f (a * x)) - (m n).val f)
      (u : Filter ℕ) (𝓝 0) := by
    exact h₂.congr' (Eventually.of_forall (fun n => (orbit_difference μ a n f).symm))
  exact sub_eq_zero.mp (tendsto_nhds_unique h₁ h₃)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_finite (s : Finset G) : ∃ μ : Avg G, ∀ a ∈ s, μ.invariant a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨point 1, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨μ, hm⟩ := ih
    obtain ⟨ν, ha, hb⟩ := add_generator μ a
    refine ⟨ν, fun b h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ha
    · exact hb _ (hm b h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_invariant : ∃ μ : Avg G, ∀ a, μ.invariant a := by
  classical
  choose m hm using (invariant_finite (G := G))
  let u := Ultrafilter.of (atTop : Filter (Finset G))
  refine ⟨limit u m, fun a => invariant_limit u m ?_⟩
  apply Ultrafilter.of_le (atTop : Filter (Finset G))
  filter_upwards [eventually_ge_atTop ({a} : Finset G)] with s hs
  exact hm s a (hs (Finset.mem_singleton_self _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairMean (μ ν : Avg X) : Avg X where
  val f := (μ.val f + ν.val f) / 2
  const a := by rw [μ.const, ν.const]; ring
  mono hf hg h := div_le_div_of_nonneg_right
    (add_le_add (μ.mono hf hg h) (ν.mono hf hg h)) (by norm_num)
  add hf hg := by rw [μ.add hf hg, ν.add hf hg]; ring
  scale a hf := by rw [μ.scale a hf, ν.scale a hf]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_symmetric_invariant :
    ∃ μ : Avg G, (∀ a, μ.invariant a) ∧ (∀ f : G → ℝ, μ.val (fun x => f x⁻¹) = μ.val f) := by
  obtain ⟨μ, h⟩ := exists_invariant (G := G)
  refine ⟨μ.pairMean (μ.map Inv.inv), ?_, ?_⟩
  · intro a f hf
    have he := h a⁻¹ (fun x => f x⁻¹) (hf.comp Inv.inv)
    simp only [mul_inv_rev, inv_inv, mul_comm _ a] at he
    simp only [pairMean, map, h a f hf, he]
  · intro f
    simp only [pairMean, map, inv_inv]
    rw [add_comm]
end Avg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def angleMean : Avg Circle :=
  (Avg.exists_symmetric_invariant (G := Circle)).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angleMean_rotate (a : Circle) : angleMean.invariant a :=
  (Avg.exists_symmetric_invariant (G := Circle)).choose_spec.1 a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angleMean_invert (f : Circle → ℝ) :
    angleMean.val (fun x => f x⁻¹) = angleMean.val f :=
  (Avg.exists_symmetric_invariant (G := Circle)).choose_spec.2 f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def planeIso : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rot (z : Circle) (x : Plane) : Plane := planeIso ((z : ℂ) * planeIso.symm x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rot_isometry (z : Circle) : Isometry (rot z) := by
  apply Isometry.of_dist_eq
  intro x y
  unfold rot
  rw [planeIso.isometry.dist_eq, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul,
    ← dist_eq_norm, planeIso.symm.isometry.dist_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crowdFraction (A : Finset Plane) (t : ℕ) (z : Circle) : ℝ :=
  (crowded (A ×ˢ A) (mark (rot z)) t).card / (A.card : ℝ) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowdFraction_bounds (A : Finset Plane) (t : ℕ) (z : Circle) :
    0 ≤ crowdFraction A t z ∧ crowdFraction A t z ≤ 1 := by
  unfold crowdFraction
  constructor
  · positivity
  · by_cases h : A.card = 0
    · simp [h]
    have hn : 0 < (A.card : ℝ) ^ 2 := by positivity
    apply (div_le_iff₀ hn).mpr
    have hb : (crowded (A ×ˢ A) (mark (rot z)) t).card ≤ (A ×ˢ A).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, ← pow_two] at hb
    rw [one_mul]
    exact_mod_cast hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowdFraction_bnd (A : Finset Plane) (t : ℕ) : Bnd (crowdFraction A t) := by
  refine ⟨1, fun z => ?_⟩
  obtain ⟨hl, hu⟩ := crowdFraction_bounds A t z
  rwa [abs_of_nonneg hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crowdProb (A : Finset Plane) (t : ℕ) : ℝ :=
  angleMean.val (crowdFraction A t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowdProb_bounds (A : Finset Plane) (t : ℕ) :
    0 ≤ crowdProb A t ∧ crowdProb A t ≤ 1 :=
  ⟨angleMean.lower (crowdFraction_bnd A t) (fun z => (crowdFraction_bounds A t z).1),
    angleMean.upper (crowdFraction_bnd A t) (fun z => (crowdFraction_bounds A t z).2)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowdProb_support (A : Finset Plane) (t : ℕ) (ht : A.card ^ 2 < t) :
    crowdProb A t = 0 := by
  have he : crowdFraction A t = fun _ => 0 := by
    funext z
    have hh : crowded (A ×ˢ A) (mark (rot z)) t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hl := (Finset.mem_filter.mp ha).2
      have hu : (diskLabels (A ×ˢ A) (mark (rot z)) (mark (rot z) a) 1).card ≤
          (A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, ← pow_two] at hu
      exact (not_le_of_gt ht) (hl.trans hu)
    simp [crowdFraction, hh]
  rw [crowdProb, he, angleMean.const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Optimal (A : Finset Plane) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ A.card ^ 2 ∧
  density A ^ 2 ≤ (162 * 2 ^ 20) * t * crowdProb A t ^ 20 ∧
  ∀ u : ℕ, (u : ℝ) * crowdProb A u ^ 20 ≤ (t : ℝ) * crowdProb A t ^ 20
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_optimal (A : Finset Plane) (hA : A.Nonempty) : ∃ t, Optimal A t := by
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hd : 0 < density A := div_pos hc (denom_pos A)
  have hb : 1 / 2 ≤ crowdProb A ⌈density A ^ 2 / 162⌉₊ := by
    apply angleMean.lower (crowdFraction_bnd _ _)
    intro z
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    simpa only [one_div_mul_eq_div] using half_crowded hA (rot_isometry z)
  obtain ⟨t, ht, hb, ho⟩ := optimizing_threshold hd hb (crowdProb_support A)
  exact ⟨t, (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2, hb, ho⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Optimal.tail {A : Finset Plane} {t : ℕ} (ht : Optimal A t) (b : ℕ) :
    (b : ℝ) * crowdProb A (b ^ 20 * t) ≤ crowdProb A t := by
  have h := ht.2.2.2 (b ^ 20 * t)
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht.1)
  have hpow : ((b : ℝ) * crowdProb A (b ^ 20 * t)) ^ 20 ≤ crowdProb A t ^ 20 := by
    apply le_of_mul_le_mul_left _ hp
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h
  by_contra! hn
  exact (not_le_of_gt (pow_lt_pow_left₀ hn (crowdProb_bounds A t).1 (by norm_num))) hpow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CrowdingUpper : Prop :=
  ∃ (C : ℝ) (k : ℕ) (M₀ : ℝ), ∀ A : Finset Plane, Separated A → Maximal A →
    M₀ ≤ density A → ∀ t, Optimal A t →
    (t : ℝ) * crowdProb A t ^ 5 ≤ C * density A * Real.log (100 + density A + t) ^ k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estimates_of_upper (h : CrowdingUpper) : ThresholdEstimates := by
  obtain ⟨C, k, M₀, hb⟩ := h
  let K := max C (162 * 2 ^ 20)
  have hk : 162 * 2 ^ 20 ≤ K := le_max_right _ _
  have hC : C ≤ K := le_max_left _ _
  refine ⟨K, k, max 1 M₀, by linarith, ?_⟩
  intro A hs hm hd
  have ha : 1 ≤ density A := (le_max_left _ _).trans hd
  have hc : 0 < (A.card : ℝ) := zero_lt_one.trans_le (ha.trans (density_le_card A))
  obtain ⟨t, ht⟩ := exists_optimal A (Finset.card_pos.mp (by exact_mod_cast hc))
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht.1
  obtain ⟨hl, hu⟩ := crowdProb_bounds A t
  refine ⟨t, crowdProb A t, ht', hl, hu, ht.2.2.1.trans ?_,
    (hb A hs hm ((le_max_right _ _).trans hd) t ht).trans ?_⟩
  · gcongr
  · have hl' : 0 ≤ Real.log (100 + density A + t) := Real.log_nonneg (by linarith)
    gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_crowding_upper (h : CrowdingUpper) : Erdos100PublicTarget :=
  target_of_estimates (estimates_of_upper h)
end Diameter100
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_charge {α : Type*} (v : α → Plane) (r : α → ℝ) (B H : Finset α)
    (hr : ∀ a ∈ B, 0 ≤ r a)
    (hc : ∀ a ∈ B, (diskLabels B v (v a) (2 * r a)).card ≤
      (diskLabels H v (v a) (r a)).card) : B.card ≤ H.card := by
  classical
  induction B using Finset.strongInduction generalizing H with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image B r hB
    let P := diskLabels B v (v a) (2 * r a)
    let Q := diskLabels H v (v a) (r a)
    have hp : P ⊆ B := Finset.filter_subset _ _
    have hq : Q ⊆ H := Finset.filter_subset _ _
    have hap : a ∈ P := Finset.mem_filter.mpr ⟨ha, by rw [dist_self]; linarith [hr a ha]⟩
    have hh : (B \ P).card ≤ (H \ Q).card := by
      apply ih _ (Finset.sdiff_ssubset hp ⟨a, hap⟩) _ (fun x hx => hr x (Finset.sdiff_subset hx))
      intro x hx
      obtain ⟨hx, hxn⟩ := Finset.mem_sdiff.mp hx
      have h₁ : diskLabels (B \ P) v (v x) (2 * r x) ⊆ diskLabels B v (v x) (2 * r x) := by
        intro y hy
        obtain ⟨hy, hd⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hy, hd⟩
      have h₂ : diskLabels H v (v x) (r x) ⊆ diskLabels (H \ Q) v (v x) (r x) := by
        intro y hy
        obtain ⟨hy, hd⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, ?_⟩, hd⟩
        intro hyq
        have he := (Finset.mem_filter.mp hyq).2
        apply hxn
        refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        rw [dist_comm] at hd
        linarith [dist_triangle (v x) (v y) (v a), hmax x hx]
      exact (Finset.card_le_card h₁).trans ((hc x hx).trans (Finset.card_le_card h₂))
    have he : P.card ≤ Q.card := hc a ha
    have h₁ := Finset.card_sdiff_add_card_eq_card hp
    have h₂ := Finset.card_sdiff_add_card_eq_card hq
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Regular {α : Type*} (S : Finset α) (v : α → Plane) (H : ℝ) (a : α) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ((diskLabels S v (v a) r).card : ℝ) ≤ H * r ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Regular.nearby {α : Type*} {S : Finset α} {v : α → Plane} {H : ℝ}
    {a b : α} (h : Regular S v H a) (hd : dist (v b) (v a) ≤ 2) :
    Regular S v (9 * H) b := by
  intro r hr
  have hs : diskLabels S v (v b) r ⊆ diskLabels S v (v a) (3 * r) := by
    intro x hx
    obtain ⟨hx, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, by linarith [dist_triangle (v x) (v b) (v a)]⟩
  calc
    _ ≤ ((diskLabels S v (v a) (3 * r)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hs)
    _ ≤ H * (3 * r) ^ 2 := h _ (by linarith)
    _ = 9 * H * r ^ 2 := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonheavy_disk {α : Type*} (S V : Finset α) (v : α → Plane) (t : ℕ)
    (hV : V ⊆ S) (hlo : ∀ a ∈ V, a ∉ crowded S v t)
    (c : Plane) (r : ℝ) (hr : 1 ≤ r) :
    ((diskLabels V v c r).card : ℝ) ≤ 25 * (t : ℝ) * r ^ 2 := by
  let W := diskLabels V v c r
  have hW : W ⊆ V := Finset.filter_subset _ _
  have hb : ∀ a ∈ W, ((diskLabels S v (v a) 1).card : ℝ) ≤ t := by
    intro a ha
    have hn : ¬t ≤ (diskLabels S v (v a) 1).card := fun h =>
      hlo a (hW ha) (Finset.mem_filter.mpr ⟨hV (hW ha), h⟩)
    exact Nat.cast_le.mpr (le_of_not_ge hn)
  calc
    (W.card : ℝ) ≤ (4 * r + 1) ^ 2 * t :=
      uncrowded_bound S W v c r t (by linarith) (Nat.cast_nonneg _) (hW.trans hV)
        (fun _ ha => (Finset.mem_filter.mp ha).2) hb
    _ ≤ (5 * r) ^ 2 * t := by gcongr; linarith
    _ = 25 * (t : ℝ) * r ^ 2 := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irregular_bound {α : Type*} (S V : Finset α) (v : α → Plane) (t : ℕ)
    (hV : V ⊆ S) (hbad : ∀ a ∈ V, ¬Regular S v (125 * t) a) :
    V.card ≤ 2 * (crowded S v t).card := by
  classical
  let H := crowded S v t
  let B := V \ H
  have hex : ∀ a : α, ∃ r : ℝ, 1 ≤ r ∧ (a ∈ B →
      125 * (t : ℝ) * r ^ 2 < (diskLabels S v (v a) r).card) := by
    intro a
    by_cases ha : a ∈ B
    · have hb := hbad a (Finset.sdiff_subset ha)
      unfold Regular at hb
      push Not at hb
      obtain ⟨r, hr, hh⟩ := hb
      exact ⟨r, hr, fun _ => hh⟩
    · exact ⟨1, le_rfl, fun h => (ha h).elim⟩
  choose r hr hfull using hex
  have hle : B.card ≤ H.card := by
    apply cover_charge v r B H (fun a _ => zero_le_one.trans (hr a))
    intro a ha
    let T := diskLabels H v (v a) (r a)
    let W := diskLabels (S \ H) v (v a) (r a)
    have hsub : diskLabels S v (v a) (r a) ⊆ T ∪ W := by
      intro x hx
      obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
      by_cases hh : x ∈ H
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, hd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hh⟩, hd⟩)
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le T W)
    have hs : ((diskLabels S v (v a) (r a)).card : ℝ) ≤ (T.card : ℝ) + W.card := by
      exact_mod_cast hnat
    have hw : (W.card : ℝ) ≤ 25 * (t : ℝ) * r a ^ 2 :=
      nonheavy_disk S (S \ H) v t Finset.sdiff_subset
        (fun _ hx => (Finset.mem_sdiff.mp hx).2) _ _ (hr a)
    have hb := nonheavy_disk S B v t (Finset.sdiff_subset.trans hV)
      (fun _ hx => (Finset.mem_sdiff.mp hx).2) (v a) (2 * r a) (by linarith [hr a])
    have hh : ((diskLabels B v (v a) (2 * r a)).card : ℝ) ≤ T.card := by
      linarith only [hb, hw, hs, hfull a ha]
    exact Nat.cast_le.mp hh
  have hh : V ⊆ B ∪ H := by
    intro x hx
    by_cases hy : x ∈ H
    · exact Finset.mem_union_right _ hy
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hy⟩)
  have hcard := (Finset.card_le_card hh).trans (Finset.card_union_le B H)
  change V.card ≤ 2 * H.card
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Dispersed {α : Type*} (v : α → Plane) (d : ℝ) (P : Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → d < dist (v a) (v b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dispersed_cover {α : Type*} (v : α → Plane) (d : ℝ) (hd : 0 ≤ d)
    (V : Finset α) :
    ∃ P ⊆ V, Dispersed v d P ∧ ∀ a ∈ V, ∃ b ∈ P, dist (v a) (v b) ≤ d := by
  classical
  let T := V.powerset.filter (Dispersed v d)
  have he : ∅ ∈ T := by simp [T, Dispersed]
  obtain ⟨P, hp, hmax⟩ := Finset.exists_max_image T Finset.card ⟨∅, he⟩
  obtain ⟨hp, hdis⟩ := Finset.mem_filter.mp hp
  have hs := Finset.mem_powerset.mp hp
  refine ⟨P, hs, hdis, fun a ha => ?_⟩
  by_contra! hn
  have ha' : a ∉ P := fun h => (not_lt_of_ge hd) (by simpa only [dist_self] using hn a h)
  have ht : insert a P ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hs), ?_⟩
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact hn y ((Finset.mem_insert.mp hy).resolve_left hne.symm)
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [dist_comm]
      exact hn x hxP
    exact hdis x hxP y hy hne
  have hh := hmax (insert a P) ht
  rw [Finset.card_insert_of_notMem ha'] at hh
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Dispersed.disjoint {α : Type*} {v : α → Plane} {S P : Finset α} {d r : ℝ}
    (h : Dispersed v d P) (hr : 2 * r ≤ d) {a b : α} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    Disjoint (diskLabels S v (v a) r) (diskLabels S v (v b) r) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h₁ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2
  rw [dist_comm] at h₁
  linarith [h a ha b hb hne, dist_triangle (v a) (v x) (v b)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Centers {α : Type*} (S : Finset α) (v : α → Plane) (t u : ℕ) (P : Finset α) : Prop :=
  P ⊆ crowded S v t ∧ Dispersed v 10 P ∧
    (∀ a ∈ P, Regular S v (125 * u) a) ∧
    ((crowded S v t).card : ℝ) ≤ 2 * (crowded S v u).card + 12500 * u * P.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_centers {α : Type*} (S : Finset α) (v : α → Plane) (t u : ℕ) :
    ∃ P, Centers S v t u P := by
  classical
  let C := crowded S v t
  let V := C.filter (Regular S v (125 * u))
  let W := C.filter fun a => ¬Regular S v (125 * u) a
  have hcs : C ⊆ S := Finset.filter_subset _ _
  have hv : V ⊆ C := Finset.filter_subset _ _
  have hw : W ⊆ S := (Finset.filter_subset _ _).trans hcs
  obtain ⟨P, hp, hdis, hcov⟩ := exists_dispersed_cover v 10 (by norm_num) V
  have hreg : ∀ a ∈ P, Regular S v (125 * u) a := fun a ha => (Finset.mem_filter.mp (hp ha)).2
  refine ⟨P, hp.trans hv, hdis, hreg, ?_⟩
  have hb := irregular_bound S W v u hw (fun a ha => (Finset.mem_filter.mp ha).2)
  let f := fun a => diskLabels S v (v a) 10
  have hsub : V ⊆ P.biUnion f := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hcov a ha
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hcs (hv ha), hd⟩⟩
  have hl : (V.card : ℝ) ≤ 12500 * (u : ℝ) * P.card := by
    calc
      _ ≤ ∑ a ∈ P, ((f a).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P, 125 * (u : ℝ) * 10 ^ 2 :=
        Finset.sum_le_sum fun a ha => hreg a ha 10 (by norm_num)
      _ = _ := by simp; ring
  have he : V.card + W.card = C.card := Finset.card_filter_add_card_filter_not _
  have he' : (V.card : ℝ) + W.card = C.card := by exact_mod_cast he
  have hb' : (W.card : ℝ) ≤ 2 * (crowded S v u).card := by exact_mod_cast hb
  change (C.card : ℝ) ≤ _
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bnd.count {X α : Type*} {P : X → Finset α} {S : Finset α} (h : ∀ x, P x ⊆ S) :
    Bnd (fun x => ((P x).card : ℝ)) :=
  ⟨S.card, fun x => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (Finset.card_le_card (h x))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crowdCount (A : Finset Plane) (t : ℕ) (z : Circle) : ℝ :=
  (crowded (A ×ˢ A) (mark (rot z)) t).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowdCount_bnd (A : Finset Plane) (t : ℕ) : Bnd (crowdCount A t) :=
  Bnd.count (S := A ×ˢ A) (fun _ => Finset.filter_subset _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_crowdCount (A : Finset Plane) (hA : A.Nonempty) (t : ℕ) :
    angleMean.val (crowdCount A t) = (A.card : ℝ) ^ 2 * crowdProb A t := by
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have he : crowdCount A t = fun z => (A.card : ℝ) ^ 2 * crowdFraction A t z := by
    funext z
    unfold crowdCount crowdFraction
    field_simp
  rw [he, angleMean.scale _ (crowdFraction_bnd A t)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Optimal.centers {A : Finset Plane} {t : ℕ} (ht : Optimal A t) :
    ∃ P : Circle → Finset (Plane × Plane),
      (∀ z, Centers (A ×ˢ A) (mark (rot z)) t (4 ^ 20 * t) (P z)) ∧
      (A.card : ℝ) ^ 2 * crowdProb A t ≤
        25000 * 4 ^ 20 * t * angleMean.val (fun z => ((P z).card : ℝ)) := by
  classical
  let u := 4 ^ 20 * t
  have ha : A.Nonempty := by
    apply Finset.card_pos.mp
    have h := ht.1.trans ht.2.1
    by_contra! hn
    have he : A.card = 0 := by omega
    simp [he] at h
  choose P hP using fun z => exists_centers (A ×ˢ A) (mark (rot z)) t u
  refine ⟨P, hP, ?_⟩
  let g := fun z => ((P z).card : ℝ)
  have hg : Bnd g := Bnd.count (S := A ×ˢ A)
    (fun z => (hP z).1.trans (Finset.filter_subset _ _))
  have hf := crowdCount_bnd A u
  have h := angleMean.mono (crowdCount_bnd A t) ((hf.scale 2).add (hg.scale (12500 * u)))
    (fun z => (hP z).2.2.2)
  rw [angleMean.add (hf.scale 2) (hg.scale (12500 * u)), angleMean.scale _ hf,
    angleMean.scale _ hg, avg_crowdCount A ha, avg_crowdCount A ha] at h
  have hh : 4 * crowdProb A u ≤ crowdProb A t := ht.tail 4
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg (A.card : ℝ))
  have hu : (u : ℝ) = 4 ^ 20 * t := by simp only [u, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hu] at h
  change _ ≤ 25000 * 4 ^ 20 * t * angleMean.val g
  linarith only [h, he]
end Diameter100
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bnd.sum {X I : Type*} (s : Finset I) (f : I → X → ℝ)
    (hf : ∀ i ∈ s, Bnd (f i)) : Bnd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bnd.const (X := X) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Avg.sum {X I : Type*} (μ : Avg X) (s : Finset I) (f : I → X → ℝ)
    (hf : ∀ i ∈ s, Bnd (f i)) : μ.val (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, μ.const]
  | @insert a s ha ih =>
    have hh : ∀ i ∈ s, Bnd (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha, μ.add (hf a (Finset.mem_insert_self ..)) (Bnd.sum s f hh),
      ih hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ind {X : Type*} (p : X → Prop) (x : X) : ℝ := by
  classical exact if p x then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ind_bounds {X : Type*} (p : X → Prop) (x : X) :
    0 ≤ ind p x ∧ ind p x ≤ 1 := by
  unfold ind
  split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ind_bnd {X : Type*} (p : X → Prop) : Bnd (ind p) :=
  ⟨1, fun x => by rw [abs_of_nonneg (ind_bounds p x).1]; exact (ind_bounds p x).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def arc (w : Circle) (r : ℝ) : Circle → ℝ :=
  ind (fun z => dist z w ≤ r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_dist (x y : Circle) : dist x y = ‖(x : ℂ) - (y : ℂ)‖ :=
  dist_eq_norm (x : ℂ) (y : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_mul_dist (z x y : Circle) : dist (z * x) (z * y) = dist x y := by
  rw [circle_dist, circle_dist, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul,
    Circle.norm_coe, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_exp_dist (x y : ℝ) :
    dist (Circle.exp x) (Circle.exp y) = 2 * |Real.sin ((x - y) / 2)| := by
  have he : Circle.exp x = Circle.exp y * Circle.exp (x - y) := by
    rw [← Circle.exp_add, add_sub_cancel]
  have hh := circle_mul_dist (Circle.exp y) (Circle.exp (x - y)) 1
  rw [mul_one, ← he] at hh
  rw [hh, circle_dist, Circle.coe_exp, Circle.coe_one, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_exp_upper (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x - y| := by
  rw [circle_exp_dist]
  have h := Real.abs_sin_le_abs (x := (x - y) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_exp_lower {x y : ℝ} (hle : y ≤ x) (hh : x - y ≤ Real.pi) :
    (x - y) / 2 ≤ dist (Circle.exp x) (Circle.exp y) := by
  rw [circle_exp_dist]
  have h := Real.mul_le_sin (by linarith : 0 ≤ (x - y) / 2) (by linarith)
  have hp : (1 : ℝ) / 2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hm := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ (x - y) / 2)
  linarith [le_abs_self (Real.sin ((x - y) / 2))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_same (w : Circle) (r : ℝ) :
    angleMean.val (arc w r) = angleMean.val (arc 1 r) := by
  have he : (fun x => arc w r (w * x)) = arc 1 r := by
    funext x
    have h := circle_mul_dist w x 1
    rw [mul_one] at h
    simp only [arc, ind, h]
  rw [← angleMean_rotate w (arc w r) (ind_bnd _), he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_ind_disjoint {ι X : Type*} (s : Finset ι) (p : ι → X → Prop) (x : X)
    (hp : ∀ i ∈ s, ∀ j ∈ s, p i x → p j x → i = j) :
    ∑ i ∈ s, ind (p i) x ≤ 1 := by
  classical
  by_cases h : ∃ i ∈ s, p i x
  · obtain ⟨i, hi, hx⟩ := h
    rw [Finset.sum_eq_single i]
    · exact (ind_bounds _ _).2
    · intro j hj hn
      have hz : ¬ p j x := fun h => hn (hp j hj i hi h hx)
      simp only [ind, ite_eq_right hz]
    · exact fun h => (h hi).elim
  · push Not at h
    have hz : ∀ i ∈ s, ind (p i) x = 0 := fun i hi => ite_eq_right (h i hi)
    rw [Finset.sum_eq_zero hz]
    norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_sum {ι : Type*} (s : Finset ι) (f : ι → Circle) (w : Circle) (r : ℝ) :
    angleMean.val (fun x => ∑ i ∈ s, arc (f i) r x) = s.card * angleMean.val (arc w r) := by
  rw [angleMean.sum s (fun i => arc (f i) r) (fun _ _ => ind_bnd _)]
  simp only [arc_same, Finset.sum_const, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_upper (w : Circle) (r : ℝ) (hr : 0 < r) :
    angleMean.val (arc w r) ≤ 5 * r := by
  let n := ⌈1 / (5 * r)⌉₊
  let s := Finset.range n
  let θ := fun i : ℕ => (i : ℝ) * (5 * r)
  let f := fun i => Circle.exp (θ i)
  have hp : 0 < 5 * r := by positivity
  have hθ : ∀ i ∈ s, 0 ≤ θ i ∧ θ i < 1 := by
    intro i hi
    refine ⟨by unfold θ; positivity, ?_⟩
    exact (lt_div_iff₀ hp).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hi))
  have hfar : ∀ i ∈ s, ∀ j ∈ s, i < j → 2 * r < dist (f j) (f i) := by
    intro i hi j hj hij
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h'' := mul_le_mul_of_nonneg_right h' hp.le
    have he : θ i + 5 * r ≤ θ j := by unfold θ; linarith
    have hl := circle_exp_lower (x := θ j) (y := θ i) (by linarith)
      (by linarith [(hθ j hj).2, (hθ i hi).1, Real.pi_gt_three])
    exact lt_of_lt_of_le (by linarith) hl
  have hs : ∀ x, (∑ i ∈ s, arc (f i) r x) ≤ 1 := by
    intro x
    apply sum_ind_disjoint
    intro i hi j hj hix hjx
    have hh := dist_triangle (f i) x (f j)
    rw [dist_comm (f i) x] at hh
    rcases lt_trichotomy i j with h | h | h
    · rw [dist_comm (f i) (f j)] at hh
      linarith [hfar i hi j hj h]
    · exact h
    · linarith [hfar j hj i hi h]
  have hb := angleMean.upper (Bnd.sum s (fun i => arc (f i) r) (fun _ _ => ind_bnd _)) hs
  rw [arc_sum s f w r, show s.card = n from Finset.card_range n] at hb
  have hc : 1 ≤ (n : ℝ) * (5 * r) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hn : 0 < (n : ℝ) := by
    have h : 0 < n := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast h
  exact le_of_mul_le_mul_left (hb.trans hc) hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_lower (w : Circle) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    r ≤ 9 * angleMean.val (arc w r) := by
  let n := ⌊8 / r⌋₊ + 1
  let s := Finset.range n
  let θ := fun i : ℕ => (i : ℝ) * r - 4
  let f := fun i => Circle.exp (θ i)
  have hs : ∀ x, 1 ≤ ∑ i ∈ s, arc (f i) r x := by
    intro x
    let a := (x : ℂ).arg
    have ha : -4 ≤ a ∧ a ≤ 4 := abs_le.mp ((Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le)
    let i := ⌊(a + 4) / r⌋₊
    have hi : i ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [ha.2]) hr.le)))
    have hl : (i : ℝ) * r ≤ a + 4 := (le_div_iff₀ hr).mp
      (Nat.floor_le (div_nonneg (by linarith [ha.1]) hr.le))
    have hu : a + 4 < ((i : ℝ) + 1) * r :=
      (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((a + 4) / r))
    have h : dist x (f i) ≤ r := by
      rw [← Circle.exp_arg x]
      refine (circle_exp_upper a (θ i)).trans ?_
      unfold θ
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have he : arc (f i) r x = 1 := ite_eq_left h
    rw [← he]
    exact Finset.single_le_sum (f := fun j => arc (f j) r x) (fun _ _ => (ind_bounds _ _).1) hi
  have hb := angleMean.lower (Bnd.sum s (fun i => arc (f i) r) (fun _ _ => ind_bnd _)) hs
  rw [arc_sum s f w r, show s.card = n from Finset.card_range n] at hb
  have hn : (n : ℝ) * r ≤ 9 := by
    have hh := (le_div_iff₀ hr).mp (Nat.floor_le (show 0 ≤ 8 / r by positivity))
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith
  have hnn : 0 ≤ angleMean.val (arc w r) := angleMean.lower (ind_bnd _) (fun _ => (ind_bounds _ _).1)
  nlinarith only [mul_le_mul_of_nonneg_right hb hr.le, mul_le_mul_of_nonneg_right hn hnn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Exclusive (s : Finset Circle) (r : Circle → ℝ) (η : ℝ) (w z : Circle) : Prop :=
  dist z w ≤ η * r w ∧ ∀ u ∈ s, u ≠ w → r u < dist z u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusive_far {s : Finset Circle} {r : Circle → ℝ} {η : ℝ}
    (hη : η ≤ 1 / 3) {u w z : Circle} (hu : u ∈ s) (hne : u ≠ w)
    (hr : 0 ≤ r w) (hle : r w ≤ r u) (h : Exclusive s r η w z) :
    r u / 3 + r w / 3 < dist w u := by
  have hh := mul_le_mul_of_nonneg_right hη hr
  linarith [h.1, h.2 u hu hne, dist_triangle z w u]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusive_bound (s : Finset Circle) (r : Circle → ℝ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 3) (hr : ∀ w ∈ s, 0 < r w ∧ r w ≤ 1) :
    angleMean.val (ind (fun z => ∃ w ∈ s, Exclusive s r η w z)) ≤ 135 * η := by
  classical
  let t := s.filter (fun w => ∃ z, Exclusive s r η w z)
  have hts : t ⊆ s := Finset.filter_subset _ _
  let f := fun w => arc w (r w / 3)
  let g := fun w => arc w (η * r w)
  have hf : ∀ w ∈ t, Bnd (f w) := fun _ _ => ind_bnd _
  have hg : ∀ w ∈ t, Bnd (g w) := fun _ _ => ind_bnd _
  have h₁ : ∀ x, ∑ w ∈ t, f w x ≤ 1 := by
    intro x
    apply sum_ind_disjoint
    intro i hi j hj hix hjx
    by_contra hn
    have hu := dist_triangle i x j
    rw [dist_comm i x] at hu
    rcases le_total (r i) (r j) with h | h
    · obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hi).2
      linarith [exclusive_far hη' (hts hj) (Ne.symm hn) (hr i (hts hi)).1.le h hz]
    · obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2
      rw [dist_comm i j] at hu
      linarith [exclusive_far hη' (hts hi) hn (hr j (hts hj)).1.le h hz]
  have h₂ := angleMean.upper (Bnd.sum t f hf) h₁
  rw [angleMean.sum t f hf] at h₂
  have hs : ∑ w ∈ t, r w ≤ 27 := by
    calc
      _ ≤ ∑ w ∈ t, 27 * angleMean.val (f w) := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hl, hu⟩ := hr w (hts hw)
        have h := arc_lower w (r w / 3) (by linarith) (by linarith)
        unfold f
        linarith
      _ ≤ 27 := by rw [← Finset.mul_sum]; linarith
  let p := fun z => ∃ w ∈ s, Exclusive s r η w z
  have h₃ : ∀ z, ind p z ≤ ∑ w ∈ t, g w z := by
    intro z
    have hn : ∀ w ∈ t, 0 ≤ g w z := fun _ _ => (ind_bounds _ _).1
    by_cases hz : p z
    · obtain ⟨w, hw, hh⟩ := hz
      have hwt : w ∈ t := Finset.mem_filter.mpr ⟨hw, z, hh⟩
      have he : g w z = 1 := ite_eq_left hh.1
      exact (ind_bounds p z).2.trans (he.symm.trans_le (Finset.single_le_sum hn hwt))
    · rw [ind, ite_eq_right hz]
      exact Finset.sum_nonneg hn
  calc
    _ ≤ angleMean.val (fun z => ∑ w ∈ t, g w z) :=
      angleMean.mono (ind_bnd p) (Bnd.sum t g hg) h₃
    _ = ∑ w ∈ t, angleMean.val (g w) := angleMean.sum t g hg
    _ ≤ ∑ w ∈ t, 5 * η * r w := by
      apply Finset.sum_le_sum
      intro w hw
      rw [mul_assoc]
      exact arc_upper _ _ (mul_pos hη (hr w (hts hw)).1)
    _ ≤ 135 * η := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 5 * η by positivity)]
end Diameter100
namespace Diameter100
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Label := Plane × Plane
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def vec (x y : Plane) : ℂ := planeIso.symm x - planeIso.symm y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_vec (x y : Plane) : ‖vec x y‖ = dist x y := by
  rw [vec, ← dist_eq_norm, planeIso.symm.isometry.dist_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vec_ne_zero {x y : Plane} (h : x ≠ y) : vec x y ≠ 0 :=
  sub_ne_zero.mpr (planeIso.symm.injective.ne h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vec_swap (x y : Plane) : vec y x = -vec x y := by unfold vec; abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vec_sub (x y z : Plane) : vec x z - vec y z = vec x y := by unfold vec; abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def asUnit (x : ℂ) (h : ‖x‖ = 1) : Circle := ⟨x, mem_sphere_zero_iff_norm.mpr h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def phase (x y : ℂ) : Circle :=
  if h : ‖y / x‖ = 1 then asUnit (y / x) h else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_mul {x y : ℂ} (hx : x ≠ 0) (h : ‖x‖ = ‖y‖) :
    (phase x y : ℂ) * x = y := by
  have he : ‖y / x‖ = 1 := by rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr hx)]
  rw [phase, dite_eq_left he]
  exact div_mul_cancel₀ y hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_eq {x y : ℂ} {w : Circle} (hx : x ≠ 0) (h : (w : ℂ) * x = y) :
    phase x y = w := by
  apply Circle.ext
  apply mul_right_cancel₀ hx
  rw [phase_mul hx, h]
  rw [← h, norm_mul, Circle.norm_coe, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Match (a b : Label) : Prop :=
  a.1 ≠ b.1 ∧ dist a.1 b.1 = dist a.2 b.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.symm {a b : Label} (h : Match a b) : Match b a :=
  ⟨h.1.symm, by rw [dist_comm b.1, dist_comm b.2, h.2]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem match_of_close {A : Finset Plane} (hs : Separated A) {z : Circle}
    {a b : Label} (ha : a ∈ A ×ˢ A) (hb : b ∈ A ×ˢ A) (hne : a ≠ b)
    (hc : dist (mark (rot z) a) (mark (rot z) b) < 1) : Match a b := by
  obtain ⟨he, hd⟩ := close_marks hs (rot_isometry z) ha hb hne hc
  exact ⟨dist_pos.mp (zero_lt_one.trans_le hd), he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def proper (a b : Label) : Circle := phase (vec a.1 b.1) (vec a.2 b.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def improper (a b : Label) : Circle := phase (conj (vec a.1 b.1)) (vec a.2 b.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def doubled (x : ℂ) : Circle := phase (conj x) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem doubled_mul {x : ℂ} (hx : x ≠ 0) : (doubled x : ℂ) * conj x = x :=
  phase_mul (by simpa using hx) (Complex.norm_conj x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.prop_mul {a b : Label} (h : Match a b) :
    (proper a b : ℂ) * vec a.1 b.1 = vec a.2 b.2 :=
  phase_mul (vec_ne_zero h.1) (by rw [norm_vec, norm_vec, h.2])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.improp_mul {a b : Label} (h : Match a b) :
    (improper a b : ℂ) * conj (vec a.1 b.1) = vec a.2 b.2 :=
  phase_mul (by simpa using vec_ne_zero h.1) (by rw [Complex.norm_conj, norm_vec, norm_vec, h.2])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.phase_src {a b : Label} (h : Match a b) :
    improper a b = proper a b * doubled (vec a.1 b.1) := by
  apply phase_eq (by simpa using vec_ne_zero h.1)
  rw [Circle.coe_mul, mul_assoc, doubled_mul (vec_ne_zero h.1), h.prop_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_vec (z : Circle) (a b : Label) :
    vec (mark (rot z) a) (mark (rot z) b) = vec a.2 b.2 - (z : ℂ) * vec a.1 b.1 := by
  simp only [vec, mark, rot, map_sub, LinearIsometryEquiv.symm_apply_apply, mul_sub]
  abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.displacement {a b : Label} (h : Match a b) (z : Circle) :
    dist (mark (rot z) a) (mark (rot z) b) = dist z (proper a b) * dist a.1 b.1 := by
  rw [← norm_vec, mark_vec, ← h.prop_mul, ← sub_mul, norm_mul, norm_vec,
    ← circle_dist, dist_comm (proper a b)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.target_ne {a b : Label} (h : Match a b) : a.2 ≠ b.2 := by
  apply dist_pos.mp
  rw [← h.2]
  exact dist_pos.mpr h.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.phase_tgt {a b : Label} (h : Match a b) :
    doubled (vec a.2 b.2) = improper a b * proper a b := by
  apply phase_eq (by simpa using vec_ne_zero h.target_ne)
  rw [Circle.coe_mul, mul_assoc]
  have he := congrArg conj h.prop_mul
  rw [map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv] at he
  rw [← he, ← mul_assoc (proper a b : ℂ), mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  exact h.improp_mul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.proper_swap {a b : Label} (h : Match a b) : proper b a = proper a b := by
  apply phase_eq (vec_ne_zero h.symm.1)
  rw [vec_swap a.1 b.1, vec_swap a.2 b.2, mul_neg, h.prop_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_anchors {x y : ℂ} (h : ‖y‖ = ‖x‖) (h' : ‖y - 1‖ = ‖x - 1‖) :
    y = x ∨ y = conj x := by
  have h₁ := congrArg (fun r : ℝ => r ^ 2) h
  have h₂ := congrArg (fun r : ℝ => r ^ 2) h'
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] at h₁ h₂
  have hr : y.re = x.re := by linarith
  rw [hr] at h₁
  have hi : y.im ^ 2 = x.im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with he | he
  · exact Or.inl (Complex.ext hr he)
  · exact Or.inr (Complex.ext hr he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_mixed_reflections {x y : ℂ} (h : ‖conj x - y‖ = ‖x - y‖) :
    conj x = x ∨ conj y = y := by
  have h₁ := congrArg (fun r : ℝ => r ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im] at h₁
  have he : x.im * y.im = 0 := by linarith
  simpa only [Complex.conj_eq_iff_im, mul_eq_zero] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchored_family {α : Type*} (S : Finset α) (x y : α → ℂ)
    (h : ∀ a ∈ S, ‖y a‖ = ‖x a‖) (h' : ∀ a ∈ S, ‖y a - 1‖ = ‖x a - 1‖)
    (he : ∀ a ∈ S, ∀ b ∈ S, ‖y a - y b‖ = ‖x a - x b‖) :
    (∀ a ∈ S, y a = x a) ∨ (∀ a ∈ S, y a = conj (x a)) := by
  by_cases ha : ∀ a ∈ S, y a = x a
  · exact Or.inl ha
  push Not at ha
  obtain ⟨a, ha, hn⟩ := ha
  have hh := (two_anchors (h a ha) (h' a ha)).resolve_left hn
  right
  intro b hb
  rcases two_anchors (h b hb) (h' b hb) with hy | hy
  · have hab := he a ha b hb
    rw [hh, hy] at hab
    rcases no_mixed_reflections hab with hx | hx
    · exact (hn (hh.trans hx)).elim
    · exact hy.trans hx.symm
  · exact hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_rigidity {α : Type*} (S : Finset α) (x y : α → ℂ)
    {b : α} (hb : b ∈ S) (hne : x b ≠ 0)
    (h : ∀ a ∈ S, ‖y a‖ = ‖x a‖)
    (he : ∀ a ∈ S, ∀ b ∈ S, ‖y a - y b‖ = ‖x a - x b‖) :
    (∀ a ∈ S, (phase (x b) (y b) : ℂ) * x a = y a) ∨
    (∀ a ∈ S, (phase (conj (x b)) (y b) : ℂ) * conj (x a) = y a) := by
  have hyb : y b ≠ 0 := norm_ne_zero_iff.mp ((h b hb).trans_ne (norm_ne_zero_iff.mpr hne))
  let X := fun i => x i / x b
  let Y := fun i => y i / y b
  have h₁ : ∀ a ∈ S, ‖Y a‖ = ‖X a‖ := by
    intro a ha
    simp only [X, Y, norm_div, h a ha, h b hb]
  have h₂ : ∀ a ∈ S, ∀ i ∈ S, ‖Y a - Y i‖ = ‖X a - X i‖ := by
    intro a ha i hi
    simp only [X, Y, ← sub_div, norm_div, he a ha i hi, h b hb]
  have h₃ : ∀ a ∈ S, ‖Y a - 1‖ = ‖X a - 1‖ := by
    intro a ha
    simpa only [X, Y, div_self hne, div_self hyb] using h₂ a ha b hb
  have aux : ∀ (v u w : ℂ), u ≠ 0 → ‖u‖ = ‖y b‖ → w / y b = v / u →
      (phase u (y b) : ℂ) * v = w := by
    intro v u w hu hn hd
    have hm := phase_mul hu hn
    have hh := (div_eq_div_iff hyb hu).mp hd
    apply mul_right_cancel₀ hu
    rw [mul_right_comm, hm, hh, mul_comm]
  rcases anchored_family S X Y h₁ h₃ h₂ with hh | hh
  · exact Or.inl (fun a ha => aux _ _ _ hne (h b hb).symm (hh a ha))
  · right
    intro a ha
    apply aux _ _ _ (by simpa using hne) (by rw [Complex.norm_conj, h b hb])
    simpa only [X, Y, map_div₀] using hh a ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Congruent (S : Finset Label) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Match a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ConstantPhase (S : Finset Label) (p : Label → Label → Circle) (w : Circle) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p a b = w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Congruent.dist_eq {S : Finset Label} (h : Congruent S)
    {a b : Label} (ha : a ∈ S) (hb : b ∈ S) : dist a.1 b.1 = dist a.2 b.2 := by
  rcases eq_or_ne a b with rfl | hn
  · simp
  · exact (h a ha b hb hn).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Congruent.rigidity {S : Finset Label} (h : Congruent S) :
    (∃ w, ConstantPhase S proper w) ∨ (∃ w, ConstantPhase S improper w) := by
  by_cases hc : 1 < S.card
  swap
  · left
    refine ⟨1, fun a ha b hb hn => ?_⟩
    exact (hc (Finset.one_lt_card.mpr ⟨a, ha, b, hb, hn⟩)).elim
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hc
  let x (a : Label) := vec a.1 c.1
  let y (a : Label) := vec a.2 c.2
  have hm : ∀ a ∈ S, ‖y a‖ = ‖x a‖ := by
    intro a ha
    simp only [x, y, norm_vec, h.dist_eq ha hc]
  have he : ∀ a ∈ S, ∀ d ∈ S, ‖y a - y d‖ = ‖x a - x d‖ := by
    intro a ha d hd
    simp only [x, y, vec_sub, norm_vec, h.dist_eq ha hd]
  rcases complex_rigidity S x y hb (vec_ne_zero (h b hb c hc hbc).1) hm he with hp | hi
  · left
    refine ⟨phase (x b) (y b), fun a ha d hd hn => ?_⟩
    apply phase_eq (vec_ne_zero (h a ha d hd hn).1)
    rw [← vec_sub a.1 d.1 c.1, mul_sub, hp a ha, hp d hd]
    exact vec_sub _ _ _
  · right
    refine ⟨phase (conj (x b)) (y b), fun a ha d hd hn => ?_⟩
    apply phase_eq (by simpa using vec_ne_zero (h a ha d hd hn).1)
    rw [← vec_sub a.1 d.1 c.1, map_sub, mul_sub, hi a ha, hi d hd]
    exact vec_sub _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congruent_of_marks {A : Finset Plane} (hs : Separated A)
    {S : Finset Label} (hS : S ⊆ A ×ˢ A) {z : Circle}
    (hnear : ∀ a ∈ S, ∀ b ∈ S, dist (mark (rot z) a) (mark (rot z) b) < 1) :
    Congruent S :=
  fun a ha b hb hn => match_of_close hs (hS ha) (hS hb) hn (hnear a ha b hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proper_triangle {a b c : Label} (hab : Match a b) (hac : Match a c)
    (hbc : Match b c) (h : proper a b = proper a c) : proper b c = proper a b := by
  apply phase_eq (vec_ne_zero hbc.1)
  have h₁ := hab.symm.prop_mul
  have h₂ := hac.symm.prop_mul
  rw [hab.proper_swap] at h₁
  rw [hac.proper_swap, ← h] at h₂
  rw [← vec_sub b.1 c.1 a.1, mul_sub, h₁, h₂, vec_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cross_distinct {S : Finset Label} (h : Congruent S) {a b c d : Label}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (h₁ : proper a c = proper a d) (h₂ : proper a b ≠ proper a c) :
    proper b c ≠ proper b d := by
  have hbc : b ≠ c := fun he => h₂ (congrArg (proper a) he)
  have hbd : b ≠ d := fun he => h₂ ((congrArg (proper a) he).trans h₁.symm)
  have m₁ := h a ha c hc hac
  have m₂ := h b hb c hc hbc
  have m₃ := h c hc d hd hcd
  intro he
  have hu := proper_triangle m₁ (h a ha d hd had) m₃ h₁
  have hv := proper_triangle m₂ (h b hb d hd hbd) m₃ he
  have hw : proper c a = proper c b := by rw [m₁.proper_swap, m₂.proper_swap, ← hu, ← hv]
  exact h₂ ((proper_triangle m₁.symm m₂.symm (h a ha b hb hab) hw).trans m₁.proper_swap)
end Diameter100
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def companions (S : Finset Label) (a : Label) (w : Circle)
    (z : Circle) (e : ℝ) : Finset Label := by
  classical
  exact S.filter fun b => Match a b ∧ proper a b = w ∧
    dist (mark (rot z) a) (mark (rot z) b) ≤ e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_companions {S : Finset Label} {a b : Label} {w z : Circle} {e : ℝ} :
    b ∈ companions S a w z e ↔ b ∈ S ∧ Match a b ∧ proper a b = w ∧
      dist (mark (rot z) a) (mark (rot z) b) ≤ e := by
  classical
  exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def radialGroup (S : Finset Label) (a : Label) (w : Circle) (r : ℝ) :
    Finset Label := by
  classical
  exact S.filter fun b => Match a b ∧ proper a b = w ∧ dist a.1 b.1 ≤ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_radialGroup {S : Finset Label} {a b : Label} {w : Circle} {r : ℝ} :
    b ∈ radialGroup S a w r ↔ b ∈ S ∧ Match a b ∧ proper a b = w ∧ dist a.1 b.1 ≤ r := by
  classical
  exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidates (S : Finset Label) (a : Label) (w : Circle) (h : ℕ) : Finset ℝ :=
  (S.image (fun b => dist a.1 b.1)).filter (fun r => h ≤ (radialGroup S a w r).card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem companions_candidate {S : Finset Label} {a : Label} {w z : Circle}
    {e : ℝ} {h : ℕ} (hh : 0 < h) (hc : h ≤ (companions S a w z e).card) :
    ∃ r ∈ candidates S a w h, dist z w * r ≤ e := by
  let T := companions S a w z e
  have hT : T.Nonempty := Finset.card_pos.mp (hh.trans_le hc)
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image T (fun x => dist a.1 x.1) hT
  have hsub : T ⊆ radialGroup S a w (dist a.1 b.1) := by
    intro c hc
    obtain ⟨h₁, h₂, h₃, _⟩ := mem_companions.mp hc
    exact mem_radialGroup.mpr ⟨h₁, h₂, h₃, hmax c hc⟩
  obtain ⟨hb, hm, hw, he⟩ := mem_companions.mp hb
  refine ⟨dist a.1 b.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hb, rfl⟩,
    hc.trans (Finset.card_le_card hsub)⟩, ?_⟩
  rwa [hm.displacement, hw] at he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_companions {S : Finset Label} {a : Label} {w z : Circle}
    {e r : ℝ} {h : ℕ} (hr : r ∈ candidates S a w h) (hc : dist z w * r ≤ e) :
    h ≤ (companions S a w z e).card := by
  refine (Finset.mem_filter.mp hr).2.trans (Finset.card_le_card ?_)
  intro b hb
  obtain ⟨hb, hm, hw, hd⟩ := mem_radialGroup.mp hb
  refine mem_companions.mpr ⟨hb, hm, hw, ?_⟩
  rw [hm.displacement, hw]
  exact (mul_le_mul_of_nonneg_left hd dist_nonneg).trans hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_lower {A : Finset Plane} (hs : Separated A)
    {a : Label} (ha : a ∈ A ×ˢ A) {w : Circle} {r : ℝ} {h : ℕ} (hh : 0 < h)
    (hr : r ∈ candidates (A ×ˢ A) a w h) : 1 ≤ r := by
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (hh.trans_le (Finset.mem_filter.mp hr).2)
  obtain ⟨hb, hm, _, hd⟩ := mem_radialGroup.mp hb
  exact (one_le_dist hs (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 hm.1).trans hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Exceptional (S : Finset Label) (a : Label) (h : ℕ) (η : ℝ) (z : Circle) : Prop :=
  ∃ w, h ≤ (companions S a w z (η / 16)).card ∧
    ∀ u ≠ w, (companions S a u z (1 / 16)).card < h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_bound {A : Finset Plane} (hs : Separated A) {a : Label} (ha : a ∈ A ×ˢ A)
    {h : ℕ} (hh : 0 < h) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 3) :
    angleMean.val (ind (Exceptional (A ×ˢ A) a h η)) ≤ 135 * η := by
  classical
  let S := A ×ˢ A
  let C := fun w => candidates S a w h
  let W := (S.image (proper a)).filter (fun w => (C w).Nonempty)
  let d := fun w => if h' : (C w).Nonempty then (C w).min' h' else 1
  have hd : ∀ w ∈ W, d w ∈ C w ∧ ∀ r ∈ C w, d w ≤ r := by
    intro w hw
    have hn := (Finset.mem_filter.mp hw).2
    unfold d
    rw [dite_eq_left hn]
    exact ⟨Finset.min'_mem _ _, fun r hr => Finset.min'_le _ _ hr⟩
  have hl : ∀ w ∈ W, 1 ≤ d w := fun w hw => candidate_lower hs ha hh (hd w hw).1
  let r := fun w => (1 / 16 : ℝ) / d w
  have hr : ∀ w ∈ W, 0 < r w ∧ r w ≤ 1 := by
    intro w hw
    have h₁ := hl w hw
    exact ⟨div_pos (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have he : ∀ z, Exceptional S a h η z → ∃ w ∈ W, Exclusive W r η w z := by
    rintro z ⟨w, hw, hfull⟩
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (hh.trans_le hw)
    obtain ⟨hb, _, he, _⟩ := mem_companions.mp hb
    obtain ⟨t, ht, ht'⟩ := companions_candidate hh hw
    have hw' : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hb, he⟩, t, ht⟩
    refine ⟨w, hw', ?_, ?_⟩
    · have h₁ := (mul_le_mul_of_nonneg_left ((hd w hw').2 t ht) (dist_nonneg (x := z) (y := w))).trans ht'
      unfold r
      rw [← mul_div_assoc, mul_one_div]
      exact (le_div_iff₀ (zero_lt_one.trans_le (hl w hw'))).mpr h₁
    · intro u hu hu'
      apply lt_of_not_ge
      intro hnear
      have h₁ := (le_div_iff₀ (zero_lt_one.trans_le (hl u hu))).mp hnear
      exact (not_le_of_gt (hfull u hu')) (candidate_companions (hd u hu).1 h₁)
  refine le_trans (angleMean.mono (ind_bnd _) (ind_bnd _) ?_) (exclusive_bound W r hη hη' hr)
  intro z
  by_cases hz : Exceptional S a h η z
  · rw [show ind (fun z => ∃ w ∈ W, Exclusive W r η w z) z = 1 from ite_eq_left (he z hz)]
    exact (ind_bounds _ _).2
  · rw [show ind (Exceptional S a h η) z = 0 from ite_eq_right hz]
    exact (ind_bounds _ _).1
end Diameter100

