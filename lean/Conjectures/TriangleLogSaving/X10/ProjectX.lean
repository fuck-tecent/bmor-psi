import Conjectures.TriangleLogSaving.X10.BaseX

open Finset
namespace X10
namespace RepairAux

abbrev Plane := ℕ → ℕ → ℝ

noncomputable def l1 (L : ℕ) (f : Plane) : ℝ := quad L (fun x y => |f x y|)

lemma l1_nonneg (L : ℕ) (f : Plane) : 0 ≤ l1 L f := by
  unfold l1 quad
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma l1_coord {L x y : ℕ} (f : Plane) (hx : x < L) (hy : y < L) :
    |f x y| ≤ l1 L f := by
  unfold l1 quad
  refine le_trans (b := ∑ j ∈ range L, |f x j|) ?_ ?_
  · exact single_le_sum (f := fun j => |f x j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hy)
  · exact single_le_sum (f := fun i => ∑ j ∈ range L, |f i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.mpr hx)

noncomputable def budget (L : ℕ) (δ : ℝ) (hd : 0 ≤ δ) : Seminorm ℝ Plane :=
  Seminorm.of (fun f : Plane => δ * l1 L f)
    (by
      intro f g
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hd
      simp only [l1,quad,Pi.add_apply,← Finset.sum_add_distrib]
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_add_le _ _)
    (by
      intro c f
      simp only [l1,quad,Pi.smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum,Real.norm_eq_abs]
      ring)

noncomputable def act (L : ℕ) (E : Plane) : Module.Dual ℝ Plane where
  toFun f := quad L (fun x y => E x y * f x y)
  map_add' f g := by simp only [quad, Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [quad,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring

noncomputable def spot (i j : ℕ) : Plane :=
  fun x y => if x=i then (if y=j then 1 else 0) else 0

lemma spot_l1 {L i j : ℕ} (hi : i < L) (hj : j < L) : l1 L (spot i j) = 1 := by
  simp only [l1,quad,spot,apply_ite abs,abs_one,abs_zero,← Finset.ite_sum_zero,
    sum_ite_eq',mem_range,hi,hj,↓reduceIte]

noncomputable def piece (L : ℕ) (f : Plane) : Plane :=
  ∑ i ∈ range L, ∑ j ∈ range L, f i j • spot i j

lemma piece_eq {L x y : ℕ} (f : Plane) (hx : x < L) (hy : y < L) :
    piece L f x y = f x y := by
  simp only [piece,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spot,
    mul_ite,mul_one,mul_zero,← Finset.ite_sum_zero,sum_ite_eq,mem_range,hx,hy,↓reduceIte]

lemma diff_zero (L : ℕ) (f : Plane) : l1 L (piece L f - f) = 0 := by
  unfold l1 quad
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  simp only [Pi.sub_apply,piece_eq f (mem_range.mp hi) (mem_range.mp hj),sub_self,abs_zero]


lemma restricted_ext (L : ℕ) (δ : ℝ) (hd : 0 ≤ δ) (g : Module.Dual ℝ Plane)
    (hg : ∀ f : Plane, |g f| ≤ budget L δ hd f) (f : Plane) :
    quad L (fun i j => g (spot i j) * f i j) = g f := by
  have h := hg (piece L f - f)
  change |g (piece L f - f)| ≤ δ * l1 L (piece L f - f) at h
  rw [diff_zero, mul_zero, map_sub, abs_nonpos_iff, sub_eq_zero] at h
  rw [← h]
  simp only [piece,quad,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end RepairAux
open RepairAux

theorem repair (T : Submodule ℝ (ℕ → ℕ → ℝ)) (L : ℕ) (E : ℕ → ℕ → ℝ) (δ : ℝ)
    (hd : 0 ≤ δ)
    (hb : ∀ f ∈ T, ∀ ε : ℝ, 0 ≤ ε → (∀ x < L, ∀ y < L, |f x y| ≤ ε) →
      |quad L (fun x y => E x y * f x y)| ≤ δ*ε) :
    ∃ R : ℕ → ℕ → ℝ, (∀ x < L, ∀ y < L, |R x y| ≤ δ) ∧
    ∀ f ∈ T, quad L (fun x y => R x y * f x y) = quad L (fun x y => E x y * f x y) := by
  let a := (act L E).comp T.subtype
  have hle : ∀ f : T, a f ≤ budget L δ hd (f : Plane) := by
    intro f
    exact (le_abs_self _).trans (hb f.val f.property (l1 L f.val) (l1_nonneg L f.val)
      (fun _ hx _ hy => l1_coord f.val hx hy))
  obtain ⟨g,hg,hg'⟩ := Module.Dual.exists_extension_of_le_seminorm_real T a hle
  refine ⟨fun i j => g (spot i j), ?_, ?_⟩
  · intro i hi j hj
    have h := hg' (spot i j)
    change |g (spot i j)| ≤ δ * l1 L (spot i j) at h
    rwa [spot_l1 hi hj, mul_one] at h
  · intro f hf
    exact (restricted_ext L δ hd g hg' f).trans (hg ⟨f,hf⟩)

end X10
