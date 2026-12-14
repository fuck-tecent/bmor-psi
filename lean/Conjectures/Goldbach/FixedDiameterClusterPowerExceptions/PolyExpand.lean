import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.AtomSet
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.PolyKernel

/-! Multiplication with distinct local roots on a fixed finite set of primes. -/

namespace FixedCluster.ModelMul
open Finset
noncomputable section

variable {U s t v : Finset ℕ} {A : Finset ℤ} {b : ℤ} {p : ℕ}

def live (p : ℕ) (h k : ℤ) : Bool → Bool → ℤ → ℝ
  | false, false => fun _ => 0
  | true, false => fun n => rp p (n-h)
  | false, true => fun n => rp p (n-k)
  | true, true => fun n => (rp p (n-h) + rp p (n-k)) / ((p : ℝ)-1)

private theorem atom_rp {h : ℤ} (p : ℕ) (hh : h ∈ A) :
    AtomSet {p} A 1 (fun n => rp p (n-h)) := by
  refine (AtomSet.single (s := {p}) (h := fun _ => h) (A := A) (fun _ _ => hh)
    (c := 1) (by simp : |(1:ℝ)| ≤ 1)).congr ?_
  intro n
  simp

theorem atom_live (hp : p.Prime) (a c : Bool) {h k : ℤ}
    (hh : a = true → h ∈ A) (hk : c = true → k ∈ A) :
    AtomSet {p} A (mass a c) (live p h k a c) := by
  cases a <;> cases c
  · exact AtomSet.zero _ _ (le_refl 0)
  · exact atom_rp p (hk rfl)
  · exact atom_rp p (hh rfl)
  · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hd : 0 < (p:ℝ)-1 := by linarith
    have h1 : |1 / ((p:ℝ)-1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / ((p:ℝ)-1)), div_le_iff₀ hd]
      linarith
    have e := ((atom_rp p (hh rfl)).add (atom_rp p (hk rfl))).scale (1 / ((p:ℝ)-1))
    refine (e.mono (B' := mass true true) ?_).congr ?_
    · rw [mass]
      linarith
    · intro n
      rw [live]
      ring

private theorem atom_product (v : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℤ → ℝ)
    (ha : ∀ p ∈ v, AtomSet {p} A (a p) (f p)) :
    AtomSet v A (∏ p ∈ v, a p) (fun n => ∏ p ∈ v, f p n) := by
  induction v using Finset.induction_on with
  | empty =>
    rw [AtomSet.empty_iff]
    exact ⟨1, by simp, by simp⟩
  | @insert p v hp ih =>
    have he := (ha p (mem_insert_self _ _)).mul_of_disjoint
      (ih fun i hi => ha i (mem_insert_of_mem hi)) (by simpa)
    simpa only [singleton_union, prod_insert hp] using he

def term (U s t : Finset ℕ) (h k : ℕ → ℤ) (v : Finset ℕ) (n : ℤ) : ℝ :=
  (∏ p ∈ U \ v, gap p (decide (p ∈ s)) (decide (p ∈ t))) *
  ∏ p ∈ v, live p (h p) (k p) (decide (p ∈ s)) (decide (p ∈ t)) n

variable {h k : ℕ → ℤ}

theorem atom_term (hu : ∀ p ∈ U, Nat.Prime p) (hv : v ⊆ U)
    (hs : ∀ p ∈ s, h p ∈ A) (ht : ∀ p ∈ t, k p ∈ A) :
    AtomSet v A (cost U s t v) (term U s t h k v) := by
  rw [cost_split hv]
  exact (atom_product v _ (fun p => live p (h p) (k p) (decide (p ∈ s)) (decide (p ∈ t)))
    fun p hp => atom_live (hu p (hv hp)) _ _
      (fun e => hs p (of_decide_eq_true e)) (fun e => ht p (of_decide_eq_true e))).scale _

private theorem local_rule (hp : p.Prime) (a c : Bool) (h k n : ℤ)
    (hsep : a = true → c = true → ¬ (p : ℤ) ∣ h-k) :
    (if a then rp p (n-h) else 1) * (if c then rp p (n-k) else 1) =
      live p h k a c n + gap p a c := by
  cases a <;> cases c
  · simp [live, gap]
  · simp [live, gap]
  · simp [live, gap]
  · have hne : ¬ (p:ℤ) ∣ (n-k) - (n-h) := by
      rw [show n-k-(n-h) = h-k by ring]
      exact hsep rfl rfl
    simp only [ite_true, live, gap]
    rw [mul_comm, rp_mul hp hne, add_comm (rp p (n-k)), add_comm]

theorem term_sum (hu : ∀ p ∈ U, Nat.Prime p) (hs : s ⊆ U) (ht : t ⊆ U)
    (hsep : ∀ p ∈ U, p ∈ s → p ∈ t → ¬ (p : ℤ) ∣ h p - k p) (n : ℤ) :
    (∏ p ∈ s, rp p (n - h p)) * (∏ p ∈ t, rp p (n - k p)) =
      ∑ v ∈ U.powerset, term U s t h k v n := by
  rw [← indicator_prod hs, ← indicator_prod ht, ← prod_mul_distrib]
  calc
    _ = ∏ p ∈ U, (live p (h p) (k p) (decide (p ∈ s)) (decide (p ∈ t)) n +
          gap p (decide (p ∈ s)) (decide (p ∈ t))) := by
      apply prod_congr rfl
      intro p hp
      simpa only [decide_eq_true_eq] using
        local_rule (hu p hp) (decide (p ∈ s)) (decide (p ∈ t)) (h p) (k p) n
          (fun e e' => hsep p hp (of_decide_eq_true e) (of_decide_eq_true e'))
    _ = _ := by
      rw [prod_add]
      exact sum_congr rfl fun _ _ => mul_comm _ _

variable {B B' : ℝ} {F G : ℤ → ℝ}

/-- A pair of arbitrary coefficient packets, with one root absent from the first. -/
theorem expand (hu : ∀ p ∈ U, Nat.Prime p) (hs : s ⊆ U) (ht : t ⊆ U)
    (hsep : ∀ p ∈ U, ∀ a ∈ A, ¬ (p : ℤ) ∣ a-b)
    (hf : AtomSet s A B F) (hg : AtomSet t {b} B' G) :
    ∃ H : Finset ℕ → ℤ → ℝ,
      (∀ v ⊆ U, AtomSet v (insert b A) (B*B'*cost U s t v) (H v)) ∧
      ∀ n, F n * G n = ∑ v ∈ U.powerset, H v n := by
  have hB := hf.nonneg
  obtain ⟨ι, u, x, r, hr, hx, hF⟩ := hf
  obtain ⟨κ, w, y, z, hz, hy, hG⟩ := hg
  let val := fun i : ι × κ => x i.1 * y i.2
  let piece := fun (v : Finset ℕ) (i : ι × κ) (n : ℤ) =>
    val i * term U s t (r i.1) (z i.2) v n
  let H := fun (v : Finset ℕ) (n : ℤ) => ∑ i ∈ u ×ˢ w, piece v i n
  refine ⟨H, ?_, ?_⟩
  · intro v hv
    have a : ∀ i ∈ u ×ˢ w, AtomSet v (insert b A) (|val i| * cost U s t v) (piece v i) := by
      intro i hi
      obtain ⟨hi,hj⟩ := mem_product.mp hi
      have hl : ∀ p ∈ s, r i.1 p ∈ insert b A :=
        fun p hp => mem_insert_of_mem (hr _ hi p hp)
      have hk : ∀ p ∈ t, z i.2 p ∈ insert b A :=
        fun p hp => mem_insert.mpr (Or.inl (mem_singleton.mp (hz _ hj p hp)))
      exact (atom_term hu hv hl hk).scale (val i)
    refine (AtomSet.sum (u ×ˢ w) (f := piece v)
      (b := fun i => |val i| * cost U s t v) a).mono ?_
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ _ _ _)
    rw [sum_product]
    simp only [val, abs_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul hx hy (sum_nonneg fun _ _ => abs_nonneg _) hB
  · intro n
    dsimp only [H]
    rw [hF, hG, sum_comm (s := U.powerset), sum_product, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hsep' : ∀ p ∈ U, p ∈ s → p ∈ t → ¬ (p : ℤ) ∣ r i p - z j p := by
      intro p hp hps hpt
      rw [mem_singleton.mp (hz j hj p hpt)]
      exact hsep p hp _ (hr i hi p hps)
    dsimp only [piece, val]
    rw [← mul_sum, ← term_sum hu hs ht hsep' n]
    ring

end
end FixedCluster.ModelMul
