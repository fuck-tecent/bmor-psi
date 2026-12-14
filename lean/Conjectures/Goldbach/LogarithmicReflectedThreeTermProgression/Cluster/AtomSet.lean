import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly

/- Derived from FixedDiameterClusterPowerExceptions.AtomSet in the same project. -/

/-! Finite expansions with a prescribed set of prime factors. -/

namespace FixedCluster
open Finset

def AtomSet (s : Finset ℕ) (A : Finset ℤ) (B : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ (ι : Type) (t : Finset ι) (c : ι → ℝ) (h : ι → ℕ → ℤ),
    (∀ i ∈ t, ∀ p ∈ s, h i p ∈ A) ∧ (∑ i ∈ t, |c i|) ≤ B ∧
    ∀ n : ℤ, F n = ∑ i ∈ t, c i * ∏ p ∈ s, rp p (n - h i p)

variable {s t : Finset ℕ} {A A' : Finset ℤ} {B B' : ℝ} {F G : ℤ → ℝ} {p d : ℕ}

theorem rp_sq (hp : p.Prime) (u : ℤ) :
    rp p u ^ 2 = 1 / ((p : ℝ)-1) - ((p : ℝ)-2) / ((p : ℝ)-1) * rp p u := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hn : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp'.ne'
  unfold rp
  split_ifs <;> field_simp <;> ring

theorem rp_mul (hp : p.Prime) {u v : ℤ} (h : ¬ (p : ℤ) ∣ u-v) :
    rp p u * rp p v = -1 / ((p : ℝ)-1)^2 + (rp p u + rp p v) / ((p : ℝ)-1) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hn : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp'.ne'
  unfold rp
  split_ifs with hu hv
  · exact (h (dvd_sub hu hv)).elim
  all_goals field_simp
  all_goals ring

theorem AtomSet.zero (s : Finset ℕ) (A : Finset ℤ) {B : ℝ} (hb : 0 ≤ B) :
    AtomSet s A B (fun _ => 0) := by
  exact ⟨ℕ, ∅, (fun _ => 0), (fun _ _ => 0), by simp, by simpa using hb, by simp⟩

theorem AtomSet.nonneg (hf : AtomSet s A B F) : 0 ≤ B := by
  obtain ⟨_, _, _, _, _, h, _⟩ := hf
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans h

theorem AtomSet.mono (hf : AtomSet s A B F) (hb : B ≤ B') : AtomSet s A B' F := by
  obtain ⟨ι, u, c, h, hu, hc, he⟩ := hf
  exact ⟨ι, u, c, h, hu, hc.trans hb, he⟩

theorem AtomSet.enlarge (hf : AtomSet s A B F) (ha : A ⊆ A') : AtomSet s A' B F := by
  obtain ⟨ι, u, c, h, hu, hc, he⟩ := hf
  exact ⟨ι, u, c, h, fun i hi p hp => ha (hu i hi p hp), hc, he⟩

theorem AtomSet.congr (hf : AtomSet s A B F) (h : ∀ n, F n = G n) : AtomSet s A B G :=
  funext h ▸ hf

theorem AtomSet.single {h : ℕ → ℤ} (ha : ∀ p ∈ s, h p ∈ A) {c : ℝ} (hb : |c| ≤ B) :
    AtomSet s A B (fun n => c * ∏ p ∈ s, rp p (n-h p)) := by
  exact ⟨ℕ, {0}, (fun _ => c), (fun _ => h), fun _ _ => ha,
    by simpa using hb, by simp⟩

theorem AtomSet.empty_iff : AtomSet ∅ A B F ↔ ∃ c, |c| ≤ B ∧ ∀ t, F t = c := by
  constructor
  · rintro ⟨ι, u, c, h, _, hc, he⟩
    refine ⟨∑ i ∈ u, c i, (abs_sum_le_sum_abs _ _).trans hc, ?_⟩
    exact fun n => by simpa using he n
  · rintro ⟨c, hc, he⟩
    apply (AtomSet.single (s := ∅) (h := fun _ => 0) (A := A) (by simp) hc).congr
    intro n
    simp [he]

theorem AtomSet.scale (hf : AtomSet s A B F) (c : ℝ) :
    AtomSet s A (|c| * B) (fun n => c * F n) := by
  obtain ⟨ι, u, a, h, hu, ha, he⟩ := hf
  refine ⟨ι, u, fun i => c * a i, h, hu, ?_, ?_⟩
  · simp only [abs_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)
  · intro n
    simp only [he n, mul_sum, mul_assoc]

theorem AtomSet.add (hf : AtomSet s A B F) (hg : AtomSet s A B' G) :
    AtomSet s A (B+B') (fun n => F n + G n) := by
  obtain ⟨ι, u, a, h, hu, ha, he⟩ := hf
  obtain ⟨κ, v, b, k, hv, hb, hk⟩ := hg
  refine ⟨ι ⊕ κ, u.disjSum v, Sum.elim a b, Sum.elim h k, ?_, ?_, ?_⟩
  · rintro (i|j) hij
    · exact hu i (inl_mem_disjSum.mp hij)
    · exact hv j (inr_mem_disjSum.mp hij)
  · rw [sum_disjSum]
    exact add_le_add ha hb
  · intro n
    rw [sum_disjSum]
    exact congrArg₂ (· + ·) (he n) (hk n)

theorem AtomSet.sum {ι : Type} (u : Finset ι) {b : ι → ℝ} {f : ι → ℤ → ℝ}
    (hf : ∀ i ∈ u, AtomSet s A (b i) (f i)) :
    AtomSet s A (∑ i ∈ u, b i) (fun n => ∑ i ∈ u, f i n) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using AtomSet.zero s A (le_refl 0)
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i u)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem AtomSet.mul_of_disjoint (hf : AtomSet s A B F) (hg : AtomSet t A B' G)
    (hst : Disjoint s t) : AtomSet (s ∪ t) A (B*B') (fun n => F n * G n) := by
  have hB := hf.nonneg
  obtain ⟨ι, u, a, h, hu, ha, he⟩ := hf
  obtain ⟨κ, v, b, k, hv, hb, hk⟩ := hg
  let root := fun ij : ι × κ => fun p => if p ∈ s then h ij.1 p else k ij.2 p
  refine ⟨ι × κ, u ×ˢ v, fun ij => a ij.1*b ij.2, root, ?_, ?_, ?_⟩
  · intro ij hij p hp
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    dsimp only [root]
    split_ifs with hs
    · exact hu _ hi _ hs
    · exact hv _ hj _ ((mem_union.mp hp).resolve_left hs)
  · rw [sum_product]
    simp only [abs_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul ha hb (sum_nonneg fun _ _ => abs_nonneg _) hB
  · intro n
    dsimp only
    rw [he, hk, sum_mul, sum_product]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have el : (∏ p ∈ s, rp p (n - root (i,j) p)) = ∏ p ∈ s, rp p (n-h i p) := by
      exact prod_congr rfl fun p hp => by simp [root,hp]
    have er : (∏ p ∈ t, rp p (n - root (i,j) p)) = ∏ p ∈ t, rp p (n-k j p) := by
      exact prod_congr rfl fun p hp => by simp [root,disjoint_left.mp hst.symm hp]
    rw [prod_union hst, el, er]
    ring

theorem AtomSet.atomic (hf : AtomSet d.primeFactors A B F) : Atomic d A B F := hf

theorem Atomic.atomSet (hf : Atomic d A B F) : AtomSet d.primeFactors A B F := hf

end FixedCluster
