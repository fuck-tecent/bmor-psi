import Conjectures.Erdos.P838.TreeAverage

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Tree

def IsClique (R : Pt → Pt → Prop) (C : Finset Pt) : Prop :=
  (C : Set Pt).Pairwise R

def cliqueHeight (R : Pt → Pt → Prop) (S : Finset Pt) : ℕ :=
  (S.powerset.filter (IsClique R)).sup card

def heightAt (R : Pt → Pt → Prop) (S : Finset Pt) (i : Pt) : ℝ :=
  ((S.powerset.filter (fun C => i ∈ C ∧ IsClique R C)).sup card : ℕ)

theorem cliqueHeight_witness (R : Pt → Pt → Prop) (S : Finset Pt) :
    ∃ C ⊆ S, IsClique R C ∧ C.card = cliqueHeight R S := by
  let F := S.powerset.filter (IsClique R)
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [IsClique]⟩⟩
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image card hne
  exact ⟨C, mem_powerset.mp (mem_filter.mp hC).1, (mem_filter.mp hC).2,
    le_antisymm (le_sup (f := card) hC) (Finset.sup_le hmax)⟩

theorem cliqueHeight_ge {R : Pt → Pt → Prop} {S C : Finset Pt} (hC : C ⊆ S) (hc : IsClique R C) :
    C.card ≤ cliqueHeight R S :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hC, hc⟩)

theorem heightAt_nonneg (R : Pt → Pt → Prop) (S : Finset Pt) (i : Pt) : 0 ≤ heightAt R S i := by
  unfold heightAt
  positivity

theorem heightAt_witness {R : Pt → Pt → Prop} {S : Finset Pt} {i : Pt} (hi : i ∈ S) :
    ∃ C ⊆ S, i ∈ C ∧ IsClique R C ∧ (C.card : ℝ) = heightAt R S i := by
  let F := S.powerset.filter (fun C => i ∈ C ∧ IsClique R C)
  have hne : F.Nonempty := ⟨{i}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
    mem_singleton_self _, by simp [IsClique]⟩⟩
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image card hne
  obtain ⟨hsub, hc, hpred⟩ := mem_filter.mp hC
  exact ⟨C, mem_powerset.mp hsub, hc, hpred, Nat.cast_inj.mpr
    (le_antisymm (le_sup (f := card) hC) (Finset.sup_le hmax))⟩

theorem heightAt_ge {R : Pt → Pt → Prop} {S C : Finset Pt} {i : Pt}
    (hC : C ⊆ S) (hi : i ∈ C) (hc : IsClique R C) : (C.card : ℝ) ≤ heightAt R S i :=
  Nat.cast_le.mpr (le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hC, hi, hc⟩))

theorem one_le_heightAt {R : Pt → Pt → Prop} {S : Finset Pt} {i : Pt} (hi : i ∈ S) :
    1 ≤ heightAt R S i := by
  simpa using heightAt_ge (R := R) (singleton_subset_iff.mpr hi) (mem_singleton_self i) (by simp [IsClique])

theorem heightAt_mono {R : Pt → Pt → Prop} {S T : Finset Pt} (h : S ⊆ T) (i : Pt) :
    heightAt R S i ≤ heightAt R T i := by
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, hi, hc⟩ := mem_filter.mp hC
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hsub).trans h), hi, hc⟩)

theorem heightAt_le_cliqueHeight {R : Pt → Pt → Prop} {S : Finset Pt} {i : Pt} :
    heightAt R S i ≤ (cliqueHeight R S : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, _, hc⟩ := mem_filter.mp hC
  exact cliqueHeight_ge (mem_powerset.mp hsub) hc

theorem heightAt_le_of_cliques {R : Pt → Pt → Prop} {S : Finset Pt} {i : Pt} {H : ℝ}
    (h : ∀ C ⊆ S, IsClique R C → (C.card : ℝ) ≤ H) : heightAt R S i ≤ H := by
  obtain ⟨C, hC, hc, he⟩ := cliqueHeight_witness R S
  exact heightAt_le_cliqueHeight.trans ((congrArg (fun n : ℕ => (n : ℝ)) he).ge.trans (h C hC hc))

theorem heightAt_le_cell {X : State} {Z : Sensor X} {P : Plan X} {R : Pt → Pt → Prop}
    (hcell : ∀ o ∈ Z.obs, ∀ i ∈ (Z.step o).s, ∀ j ∈ (Z.step o).s, R i j → P.f i = P.f j)
    {o : Event} (ho : o ∈ Z.obs) {i : Pt} (hi : i ∈ (Z.step o).s) :
    heightAt R (Z.step o).s i ≤ heightAt R (fiber X.s P.f (P.f i)) i := by
  obtain ⟨C, hC, hiC, hR, he⟩ := heightAt_witness (R := R) hi
  have hsub : C ⊆ fiber X.s P.f (P.f i) := by
    intro j hj
    refine mem_fiber.mpr ⟨Z.smaller o ho (hC hj), ?_⟩
    by_cases h : j = i
    · rw [h]
    · exact hcell o ho j (hC hj) i hi (hR hj hiC h)
  rw [← he]
  exact heightAt_ge hsub hiC hR

theorem Sensor.heightAt_inactive {X : State} (Z : Sensor X) (R : Pt → Pt → Prop) (w : Pt → ℝ)
    (hw : ∀ i ∈ X.s, 0 ≤ w i) :
    (∑ o ∈ Z.obs, Z.pr o * (Z.step o).avg (fun i => w i * heightAt R (Z.step o).s i)) ≤
      X.avg (fun i => w i * heightAt R X.s i) := by
  unfold State.avg
  rw [← Z.mean (fun i => w i * heightAt R X.s i)]
  apply sum_le_sum
  intro o ho
  apply mul_le_mul_of_nonneg_left _ (Z.law.pos o ho).le
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (heightAt_mono (Z.smaller o ho) i) (hw i (Z.smaller o ho hi)))
    ((Z.step o).law.pos i hi).le

end Erdos838.Tree
