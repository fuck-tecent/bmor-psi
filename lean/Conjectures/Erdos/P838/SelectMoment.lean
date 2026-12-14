import Conjectures.Erdos.P838.SelectHeight

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Tree
open Poset

theorem Plan.clique_biUnion {X : State} (P : Plan X) {R : Pt → Pt → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hcross : ∀ i ∈ X.s, ∀ j ∈ X.s, cellOrder (P.f i) (P.f j) → R i j)
    {C : Finset Cell} (hC : C ∈ P.paths) (K : Cell → Finset Pt)
    (hK : ∀ c ∈ C, K c ⊆ fiber X.s P.f c ∧ IsClique R (K c)) :
    (C.biUnion K ⊆ X.s) ∧ IsClique R (C.biUnion K) ∧
      (C.biUnion K).card = ∑ c ∈ C, (K c).card := by
  have hdata {c : Cell} (hc : c ∈ C) {i : Pt} (hi : i ∈ K c) :
      i ∈ X.s ∧ P.f i = c := mem_fiber.mp ((hK c hc).1 hi)
  refine ⟨fun i hi => ?_, ?_, card_biUnion ?_⟩
  · obtain ⟨c, hc, hic⟩ := mem_biUnion.mp hi
    exact (hdata hc hic).1
  · intro i hi j hj hij
    obtain ⟨c, hc, hic⟩ := mem_biUnion.mp hi
    obtain ⟨d, hd, hjd⟩ := mem_biUnion.mp hj
    by_cases he : c = d
    · subst d
      exact (hK c hc).2 hic hjd hij
    · obtain ⟨hiX, hiC⟩ := hdata hc hic
      obtain ⟨hjX, hjD⟩ := hdata hd hjd
      rcases (mem_chains.mp hC).2 hc hd he with h | h
      · exact hcross i hiX j hjX (by rwa [hiC, hjD])
      · exact hsymm (hcross j hjX i hiX (by rwa [hiC, hjD]))
  · intro c hc d hd hcd
    refine disjoint_left.mpr (fun i hi hj => ?_)
    exact hcd ((hdata hc hi).2.symm.trans (hdata hd hj).2)

theorem Plan.weighted_height_cell {X : State} (P : Plan X) {R : Pt → Pt → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hcross : ∀ i ∈ X.s, ∀ j ∈ X.s, cellOrder (P.f i) (P.f j) → R i j)
    (w : Pt → ℝ) (hw : ∀ i ∈ X.s, 0 ≤ w i)
    (hwrel : ∀ i ∈ X.s, ∀ j ∈ X.s, R i j → w i = w j)
    {C : Finset Cell} (hC : C ∈ P.paths) {c : Cell} (hc : c ∈ C)
    {i : Pt} (hi : i ∈ X.s) (hic : P.f i = c) :
    w i * heightAt R (fiber X.s P.f c) i +
      ∑ d ∈ C.erase c, P.av d (fun j => w j * heightAt R (fiber X.s P.f d) j) ≤
      w i * heightAt R X.s i := by
  let K : Cell → ℕ := fun d => cliqueHeight R (fiber X.s P.f d)
  have hCsub := (mem_chains.mp hC).1
  have hw_same (d : Cell) (hd : d ∈ C.erase c) (j : Pt) (hj : j ∈ X.s) (hjd : P.f j = d) :
      w i = w j := by
    obtain ⟨hdc, hdC⟩ := mem_erase.mp hd
    rcases (mem_chains.mp hC).2 hc hdC hdc.symm with h | h
    · exact hwrel i hi j hj (hcross i hi j hj (by rwa [hic, hjd]))
    · exact (hwrel j hj i hi (hcross j hj i hi (by rwa [hic, hjd]))).symm
  have hav_le (d : Cell) (hd : d ∈ C.erase c) :
      P.av d (fun j => w j * heightAt R (fiber X.s P.f d) j) ≤ w i * (K d : ℝ) := by
    rw [← P.av_const (hCsub (mem_erase.mp hd).2) (w i * (K d : ℝ))]
    apply P.av_mono (hCsub (mem_erase.mp hd).2)
    intro j hj hjd
    rw [← hw_same d hd j hj hjd]
    exact mul_le_mul_of_nonneg_left heightAt_le_cliqueHeight (hw i hi)
  have hex (d : Cell) : ∃ D ⊆ fiber X.s P.f d, IsClique R D ∧ D.card = K d :=
    cliqueHeight_witness R (fiber X.s P.f d)
  choose D hDsub hDcl hDcard using hex
  obtain ⟨A, hA₁, hA₂, hA₃, hA₄⟩ := heightAt_witness (R := R) (mem_fiber.mpr ⟨hi, hic⟩)
  let M : Cell → Finset Pt := fun d => if d = c then A else D d
  have hM (d : Cell) (_ : d ∈ C) : M d ⊆ fiber X.s P.f d ∧ IsClique R (M d) := by
    by_cases he : d = c
    · subst d
      exact ⟨by simpa [M] using hA₁, by simpa [M] using hA₃⟩
    · exact ⟨by simpa [M, he] using hDsub d, by simpa [M, he] using hDcl d⟩
  obtain ⟨hsub, hcl, hcard⟩ := P.clique_biUnion hsymm hcross hC M hM
  have hiU : i ∈ C.biUnion M := mem_biUnion.mpr ⟨c, hc, by simpa [M] using hA₂⟩
  have hHeight := heightAt_ge hsub hiU hcl
  rw [hcard, Nat.cast_sum] at hHeight
  have hTotals : (∑ d ∈ C, ((M d).card : ℝ)) =
      heightAt R (fiber X.s P.f c) i + ∑ d ∈ C.erase c, (K d : ℝ) := by
    rw [← sum_erase_add C (fun d => ((M d).card : ℝ)) hc, add_comm]
    have ha : ((M c).card : ℝ) = heightAt R (fiber X.s P.f c) i := by simpa [M] using hA₄
    rw [ha]
    congr 1
    exact sum_congr rfl (fun d hd => by simpa [M, (mem_erase.mp hd).1] using hDcard d)
  rw [hTotals] at hHeight
  calc
    _ ≤ w i * heightAt R (fiber X.s P.f c) i + ∑ d ∈ C.erase c, w i * (K d : ℝ) := by
      linarith only [sum_le_sum hav_le]
    _ = w i * (heightAt R (fiber X.s P.f c) i + ∑ d ∈ C.erase c, (K d : ℝ)) := by
      rw [mul_add, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHeight (hw i hi)

theorem Plan.weighted_clique_height {X : State} (P : Plan X) {R : Pt → Pt → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hcross : ∀ i ∈ X.s, ∀ j ∈ X.s, cellOrder (P.f i) (P.f j) → R i j)
    (w : Pt → ℝ) (hw : ∀ i ∈ X.s, 0 ≤ w i)
    (hwrel : ∀ i ∈ X.s, ∀ j ∈ X.s, R i j → w i = w j) :
    X.avg (fun i => w i / P.a (P.f i) * heightAt R (fiber X.s P.f (P.f i)) i) ≤
      X.avg (fun i => w i * heightAt R X.s i) := by
  let F := fun i => w i * heightAt R (fiber X.s P.f (P.f i)) i
  let G := fun i => w i * heightAt R X.s i
  have hF (c : Cell) :
      P.av c (fun i => w i / P.a (P.f i) * heightAt R (fiber X.s P.f (P.f i)) i) =
        P.av c F / P.a c := by
    rw [div_eq_mul_inv, ← P.av_mul]
    apply P.av_eq
    intro i hi hic
    dsimp [F]
    rw [hic]
    ring
  change _ ≤ X.avg G
  rw [← P.via_avg (fun i => w i / P.a (P.f i) * heightAt R (fiber X.s P.f (P.f i)) i),
    ← P.via_avg G]
  simp only [hF]
  rw [P.via_paths, P.via_paths]
  apply sum_le_sum
  intro C hC
  rcases (P.opt.nonneg C hC).eq_or_lt with hq | hq
  · simp [← hq]
  apply mul_le_mul_of_nonneg_left _ hq.le
  have hCs := (mem_chains.mp hC).1
  have htight := P.opt.tight C hC hq
  have hcell (c : Cell) (hc : c ∈ C) : (∑ d ∈ C, P.av d F) ≤ P.av c G := by
    have hpoint (i : Pt) (hi : i ∈ X.s) (hic : P.f i = c) :
        F i + ∑ d ∈ C.erase c, P.av d F ≤ G i := by
      have he (d : Cell) : P.av d F = P.av d (fun j =>
          w j * heightAt R (fiber X.s P.f d) j) := P.av_eq (fun j _ he => by simp [F, he])
      simp_rw [he]
      dsimp [F, G]
      rw [hic]
      exact P.weighted_height_cell hsymm hcross w hw hwrel hC hc hi hic
    have h := P.av_mono (hCs hc) hpoint
    rw [P.av_add, P.av_const (hCs hc), add_comm,
      sum_erase_add C (fun d => P.av d F) hc] at h
    exact h
  calc
    _ = ∑ c ∈ C, P.av c F := by
      refine sum_congr rfl (fun c hc => ?_)
      rw [mul_comm, div_mul_cancel₀ _ (P.positive (hCs hc)).ne']
    _ = ∑ c ∈ C, P.a c * ∑ d ∈ C, P.av d F := by
      rw [← sum_mul, htight, one_mul]
    _ ≤ _ := sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hcell c hc) (P.positive (hCs hc)).le)

theorem Sensor.heightAt_active {X : State} (Z : Sensor X) (P : Plan X) {R : Pt → Pt → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hcross : ∀ i ∈ X.s, ∀ j ∈ X.s, cellOrder (P.f i) (P.f j) → R i j)
    (hcell : ∀ o ∈ Z.obs, ∀ i ∈ (Z.step o).s, ∀ j ∈ (Z.step o).s, R i j → P.f i = P.f j)
    (w : Pt → ℝ) (hw : ∀ i ∈ X.s, 0 ≤ w i)
    (hwrel : ∀ i ∈ X.s, ∀ j ∈ X.s, R i j → w i = w j) :
    (∑ o ∈ Z.obs, Z.pr o *
      (Z.step o).avg (fun i => w i / P.a (P.f i) * heightAt R (Z.step o).s i)) ≤
      X.avg (fun i => w i * heightAt R X.s i) := by
  let F := fun i => w i / P.a (P.f i) * heightAt R (fiber X.s P.f (P.f i)) i
  calc
    _ ≤ ∑ o ∈ Z.obs, Z.pr o * (Z.step o).avg F := by
      apply sum_le_sum
      intro o ho
      apply mul_le_mul_of_nonneg_left _ (Z.law.pos o ho).le
      apply sum_le_sum
      intro i hi
      have hin := Z.smaller o ho hi
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (heightAt_le_cell (P := P) hcell ho hi)
          (div_nonneg (hw i hin) (P.positive (P.mem hin)).le)) ((Z.step o).law.pos i hi).le
    _ = X.avg F := Z.mean F
    _ ≤ _ := P.weighted_clique_height hsymm hcross w hw hwrel

end Erdos838.Tree
