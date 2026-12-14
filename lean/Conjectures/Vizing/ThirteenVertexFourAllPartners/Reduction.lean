import Conjectures.Vizing.ThirteenVertexFourAllPartners.Transfer
import Conjectures.Vizing.ThirteenVertexFourAllPartners.StrongNormal

namespace Vizing13

def Checked (m a : ℕ) : Prop :=
  Region m (rawDeck m a) Transfer 0 (rawDeck m a).width

theorem reduce_to_checks (check : ∀ m, 4 ≤ m → m ≤ 8 → ∀ a ∈ aCodes m, Checked m a) :
    ∀ G : SimpleGraph V, Robust G → Transfer G := by
  intro G hg
  obtain ⟨F, hGF, hf, hs⟩ := robust_maximal hg
  apply transfer_mono hGF
  by_cases hp : SmallPack F
  · refine reduction_normal ?_ F ⟨hf, hs, hp⟩
    intro J m lo hi good normal
    obtain ⟨L, hl, known⟩ := generated_rows (by omega) normal good.1
    have ok := check m lo hi (aCode L) (List.mem_map_of_mem hl)
    exact Region.complete ok le_rfl J good normal (rawDeck_present hi good normal (known.knownA hi))
  · exact transfer_of_not_smallPack hf hp

theorem reduce_to_strong_checks
    (check : ∀ (G : SimpleGraph V) (m : ℕ), 4 ≤ m → m ≤ 8 → Good G → StrongNormal G m → Transfer G) :
    ∀ G : SimpleGraph V, Robust G → Transfer G := by
  intro G hg
  obtain ⟨F, hGF, hf, hs⟩ := robust_maximal hg
  apply transfer_mono hGF
  by_cases hp : SmallPack F
  · exact reduction_strongNormal check F ⟨hf, hs, hp⟩
  · exact transfer_of_not_smallPack hf hp

theorem from_batch (G : SimpleGraph V) (N W : Matrix) (width idx : ℕ)
    (good : allPass (ones width) N W = ones width) (bound : idx < width)
    (matchesGraph : Encodes G N idx) : Transfer G := by
  have fullBit := ones_bit.mpr bound
  exact allPass_transfer (good.symm ▸ fullBit : (allPass (ones width) N W).testBit idx = true)
    fullBit matchesGraph

theorem conditional_result
    (check : ∀ m, 4 ≤ m → m ≤ 8 → ∀ a ∈ aCodes m, Checked m a) : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let dom := fun {A : Type} [Fintype A] (F : SimpleGraph A) (S : Finset A) =>
      ∀ x : A, ∃ y ∈ S, y = x ∨ F.Adj y x
    let mn := fun {A : Type} [Fintype A] (F : SimpleGraph A) (k : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧ dom F S} k
    mn G 4 →
    Fintype.card V = 13 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ), mn H h →
    ∀ D : Finset (V × W), dom (G.boxProd H) D → 4 * h ≤ D.card) := by
  classical
  intro A instA G dom mn minimum order W instW H h partner D dominates
  exact finite_rank_four_transfer (reduce_to_checks check) A G order minimum W H D dominates h partner

theorem conditional_result_strong
    (check : ∀ (G : SimpleGraph V) (m : ℕ), 4 ≤ m → m ≤ 8 → Good G → StrongNormal G m → Transfer G) : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let dom := fun {A : Type} [Fintype A] (F : SimpleGraph A) (S : Finset A) =>
      ∀ x : A, ∃ y ∈ S, y = x ∨ F.Adj y x
    let mn := fun {A : Type} [Fintype A] (F : SimpleGraph A) (k : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧ dom F S} k
    mn G 4 →
    Fintype.card V = 13 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ), mn H h →
    ∀ D : Finset (V × W), dom (G.boxProd H) D → 4 * h ≤ D.card) := by
  classical
  intro A instA G dom mn minimum order W instW H h partner D dominates
  exact finite_rank_four_transfer (reduce_to_strong_checks check) A G order minimum W H D dominates h partner

end Vizing13
