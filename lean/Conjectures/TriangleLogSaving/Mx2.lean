import Mathlib

namespace MxCert
open Finset
noncomputable section

lemma dualMin {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup U] [Module ℝ U] (T : U →ₗ[ℝ] E) (z : E) :
    ∃ (p : U) (f : E →ₗ[ℝ] ℝ), (∀ x, |f x| ≤ ‖x‖) ∧
      (∀ y, f (T y) = 0) ∧ f z = ‖z - T p‖ := by
  let V := LinearMap.range T
  have hclosed : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  obtain ⟨e, he, hd⟩ := hclosed.exists_infDist_eq_dist ⟨0, V.zero_mem⟩ z
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp (show e ∈ LinearMap.range T from he)
  obtain ⟨g, hg, hgz⟩ := exists_dual_vector'' ℝ (V.mkQ z)
  refine ⟨p, g.toLinearMap.comp V.mkQ, ?_, ?_, ?_⟩
  · intro x
    change |g (V.mkQ x)| ≤ ‖x‖
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
      (Submodule.Quotient.norm_mk_le V x))
  · intro y
    have hy : V.mkQ (T y) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range.mpr ⟨y, rfl⟩
    change g (V.mkQ (T y)) = 0
    rw [hy, map_zero]
  · change g (V.mkQ z) = ‖z - T p‖
    calc
      _ = ‖V.mkQ z‖ := hgz
      _ = Metric.infDist z (V : Set E) := QuotientAddGroup.norm_mk (S := V.toAddSubgroup) z
      _ = dist z e := hd
      _ = ‖z - T p‖ := by rw [hp, dist_eq_norm]


lemma weakBound {m n : ℕ} (b w x : Fin m → Fin n → ℝ)
    (r : Fin m → ℝ) (s : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hx : (∀ i j, |x i j| ≤ b i j) ∧ (∀ i, |∑ j, x i j| ≤ r i) ∧
      (∀ j, |∑ i, x i j| ≤ s j)) :
    |∑ i, ∑ j, w i j*x i j| ≤
      (∑ i, ∑ j, b i j * |w i j - u i - v j|) + (∑ i, r i * |u i|) +
        ∑ j, s j * |v j| := by
  have col : (∑ j, (∑ i, x i j) * v j) = ∑ i, ∑ j, x i j * v j := by
    simp only [sum_mul]
    exact sum_comm
  have decomp : (∑ i, ∑ j, w i j*x i j) =
      (∑ i, ∑ j, x i j * (w i j - u i - v j)) +
      (∑ i, (∑ j, x i j) * u i) + ∑ j, (∑ i, x i j) * v j := by
    rw [col, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [decomp]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hx.1 i j) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hx.2.1 i) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hx.2.2 j) (abs_nonneg _)



lemma coord {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : PiLp 1 (fun _ : ι => ℝ) →ₗ[ℝ] ℝ) (hf : ∀ x, |f x| ≤ ‖x‖) :
    ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧
      ∀ x : PiLp 1 (fun _ : ι => ℝ), f x = ∑ i, x i * c i := by
  let e : ι → PiLp 1 (fun _ : ι => ℝ) := fun i => PiLp.single 1 i (1 : ℝ)
  refine ⟨fun i => f (e i), ?_, ?_⟩
  · intro i
    simpa only [e, PiLp.norm_single, norm_one] using hf (e i)
  · intro x
    have hd : (∑ i, x i • e i) = x := by
      apply PiLp.ext
      intro j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hij
        simp [e, hij, Ne.symm hij]
      · simp
    calc
      f x = f (∑ i, x i • e i) := congrArg f hd.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]



abbrev Idx (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin m ⊕ Fin n)
abbrev Space (m n : ℕ) := PiLp 1 (fun _ : Idx m n => ℝ)
variable {m n : ℕ}

def vec (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (s : Fin n → ℝ) : Space m n :=
  WithLp.toLp 1 (Sum.elim (fun x => A x.1 x.2) (Sum.elim r s))

def design (b : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (s : Fin n → ℝ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Space m n where
  toFun p := vec (fun i j => b i j * (p.1 i + p.2 j))
      (fun i => r i * p.1 i) (fun j => s j * p.2 j)
  map_add' p q := by
    ext x
    rcases x with ⟨i,j⟩ | (i | j) <;> simp [vec] <;> ring
  map_smul' a p := by
    ext x
    rcases x with ⟨i,j⟩ | (i | j) <;> simp [vec] <;> ring

lemma cost_eq (b w : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (s : Fin n → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    ‖vec (fun i j => b i j * w i j) 0 0 - design b r s (u,v)‖ =
    (∑ i, ∑ j, b i j * |w i j - u i - v j|) + (∑ i, r i * |u i|) + ∑ j, s j * |v j| := by
  rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Real.norm_eq_abs, add_assoc]
  change (∑ i, ∑ j, |b i j * w i j - b i j * (u i + v j)|) +
    ((∑ i, |0 - r i * u i|) + ∑ j, |0 - s j * v j|) = _
  have hb' : ∀ i j, |b i j| = b i j := fun i j => abs_of_nonneg (hb i j)
  have hr' : ∀ i, |r i| = r i := fun i => abs_of_nonneg (hr i)
  have hs' : ∀ j, |s j| = s j := fun j => abs_of_nonneg (hs j)
  simp only [← mul_sub, zero_sub, abs_neg, abs_mul, hb', hr', hs', sub_add_eq_sub_sub]

end
end MxCert

open MxCert Finset



theorem Conjectures.TriangleLogSaving.Mx2 : (open scoped Classical in
∀ (m n : ℕ) (b w : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (s : Fin n → ℝ),
(∀ i j, 0 ≤ b i j) → (∀ i, 0 ≤ r i) → (∀ j, 0 ≤ s j) →
let ok := fun d : Fin m → Fin n → ℝ =>
  (∀ i j, |d i j| ≤ b i j) ∧ (∀ i, |∑ j, d i j| ≤ r i) ∧ (∀ j, |∑ i, d i j| ≤ s j)
let cost := fun (u : Fin m → ℝ) (v : Fin n → ℝ) =>
  (∑ i, ∑ j, b i j * |w i j - u i - v j|) + (∑ i, r i * |u i|) + ∑ j, s j * |v j|
∃ (d : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
  ok d ∧ |∑ i, ∑ j, w i j*d i j| = cost u v ∧
  (∀ x, ok x → |∑ i, ∑ j, w i j*x i j| ≤ cost u v) ∧
  ∀ y z, cost u v ≤ cost y z) := by
  classical
  intro m n b w r s hb hr hs
  let T := design b r s
  let Z := vec (fun i j => b i j * w i j) 0 0
  obtain ⟨⟨u,v⟩, f, hf, hT, hZ⟩ := dualMin T Z
  obtain ⟨c,hc,hf'⟩ := coord f hf
  let d := fun i j => b i j * c (.inl (i,j))
  have hrep (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (z : Fin n → ℝ) :
      f (vec A y z) = (∑ i, ∑ j, A i j * c (.inl (i,j))) +
        ((∑ i, y i * c (.inr (.inl i))) + ∑ j, z j * c (.inr (.inr j))) := by
    rw [hf']
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hz (y : Fin m → ℝ) (z : Fin n → ℝ) :
      (∑ i, ∑ j, (y i + z j) * d i j) +
        ((∑ i, (y i * (r i * c (.inr (.inl i))))) +
         ∑ j, z j * (s j * c (.inr (.inr j)))) = 0 := by
    have H := hT (y,z)
    change f (vec (fun i j => b i j * (y i + z j)) (fun i => r i * y i) (fun j => s j * z j)) = 0 at H
    rw [hrep] at H
    convert H using 1
    simp only [d]
    congr 1
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  have bound (x y a : ℝ) (h : x + y * a = 0) (hy : 0 ≤ y) (ha : |a| ≤ 1) : |x| ≤ y := by
    rw [show x = -(y*a) by linarith, abs_neg, abs_mul, abs_of_nonneg hy]
    exact mul_le_of_le_one_right hy ha
  have hd : (∀ i j, |d i j| ≤ b i j) ∧ (∀ i, |∑ j, d i j| ≤ r i) ∧
      (∀ j, |∑ i, d i j| ≤ s j) := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      dsimp [d]
      rw [abs_mul,abs_of_nonneg (hb i j)]
      exact mul_le_of_le_one_right (hb i j) (hc _)
    · intro i
      apply bound _ _ _ _ (hr i) (hc (.inr (.inl i)))
      simpa [ite_mul, ← Finset.mul_sum] using hz (fun k => if k = i then 1 else 0) 0
    · intro j
      apply bound _ _ _ _ (hs j) (hc (.inr (.inr j)))
      simpa [ite_mul] using hz 0 (fun k => if k = j then 1 else 0)
  have hw : (∑ i, ∑ j, w i j * d i j) = f Z := by
    unfold Z
    rw [hrep]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [d]
    ring
  have heq := cost_eq b w r s hb hr hs u v
  refine ⟨d,u,v,hd,?_,fun x hx => weakBound b w x r s u v hx,?_⟩
  · rw [hw, hZ, abs_of_nonneg (norm_nonneg _)]
    exact heq
  · intro y z
    have H := weakBound b w d r s y z hd
    rw [hw, hZ, abs_of_nonneg (norm_nonneg _)] at H
    exact heq.symm.le.trans H
