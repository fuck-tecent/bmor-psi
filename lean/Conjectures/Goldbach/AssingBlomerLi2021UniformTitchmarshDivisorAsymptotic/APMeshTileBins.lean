import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshPartition
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTileEdge

/-! Cartesian products of grid cells. Empty cells cause no ambiguity. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh.Tile

variable {ι : Type} [Fintype ι]

def labels (x : ℕ) (ι : Type) [Fintype ι] : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => bins x

def lo (x : ℕ) (u k : ι → ℕ) : ι → ℕ := fun i => floor x (u i) (k i)
def hi (x : ℕ) (u k : ι → ℕ) : ι → ℕ := fun i => ceiling x (u i) (k i)

def tile (x D : ℕ) (u k : ι → ℕ) : Finset (ι → ℕ) :=
  rect D (lo x u k) (hi x u k)

variable {x D : ℕ} {u k p : ι → ℕ}

theorem mem_tile : p ∈ tile x D u k ↔
    ∀ i, p i ∈ cell x (u i) (k i) ∧ (p i).Coprime D := by
  unfold tile rect
  rw [Fintype.mem_piFinset]
  simp only [piece,mem_filter]
  rfl

theorem disjoint_tiles (hl : 1 ≤ L x) (D : ℕ) (u : ι → ℕ) (S : Finset (ι → ℕ)) :
    (S : Set (ι → ℕ)).PairwiseDisjoint (tile x D u) := by
  intro k _ j _ hkj
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  exact hkj (funext fun i => cell_unique hl ((mem_tile.mp hp i).1) ((mem_tile.mp hp' i).1))

theorem cover_tiles
    (hc : ∀ {B n : ℕ}, B ≤ x → n ∈ Ioc 0 B → ∃ k ∈ bins x, n ∈ cell x B k)
    (hu : ∀ i, u i ≤ x) :
    rect D (fun _ => 0) u = (labels x ι).biUnion (tile x D u) := by
  ext p
  constructor
  · intro hp
    have hm : ∀ i, p i ∈ Ioc 0 (u i) ∧ (p i).Coprime D :=
      fun i => mem_filter.mp (Fintype.mem_piFinset.mp hp i)
    choose k hk hcell using fun i => hc (hu i) (hm i).1
    exact mem_biUnion.mpr ⟨k,Fintype.mem_piFinset.mpr hk,
      mem_tile.mpr fun i => ⟨hcell i,(hm i).2⟩⟩
  · intro hp
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := mem_tile.mp hk i
    exact mem_filter.mpr ⟨cell_subset x _ _ h₁,h₂⟩

theorem card_labels (hl : 1 ≤ L x) (hb : ((bins x).card : ℝ) ≤ L x ^ 355)
    (hι : Fintype.card ι ≤ 8) : ((labels x ι).card : ℝ) ≤ L x ^ 2840 := by
  rw [labels,Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hb _).trans
    ((pow_le_pow_right₀ (one_le_pow₀ hl) hι).trans_eq (pow_mul (L x) 355 8).symm)

theorem tile_products (hl : 1 ≤ L x) (hι : Fintype.card ι ≤ 8) (hp : p ∈ tile x D u k) :
    (∏ i, p i) ≤ (∏ i, hi x u k i) ∧
    ((∏ i, hi x u k i : ℕ):ℝ) ≤ ratio x ^ 8 * ((∏ i, p i : ℕ):ℝ) := by
  have hm := mem_tile.mp hp
  refine ⟨prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun i _ => (mem_Ioc.mp (hm i).1).2),?_⟩
  rw [Nat.cast_prod,Nat.cast_prod]
  calc
    _ ≤ ∏ i, ratio x * (p i : ℝ) :=
      prod_le_prod₀ (fun _ _ => by positivity) fun i _ => cell_slim hl (hm i).1
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const,card_univ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (ratio_ge_one hl) hι)
        (prod_nonneg fun _ _ => Nat.cast_nonneg _)

set_option maxRecDepth 16000 in
theorem good_tile (hl : 1 ≤ L x) (hι : Fintype.card ι ≤ 8)
    (hu : ∀ i, 1 ≤ u i) {w : ι → Option Bool}
    (hw : ∀ i, w i = none → (u i : ℝ) ≤ (x:ℝ) ^ (0.251:ℝ))
    {y : ℕ} (hk : keep x y (∏ i, hi x u k i)) :
    Good x (lo x u k) (hi x u k) w where
  size := hι
  lower := hk.1
  upper := hk.2.1
  pos i := ceiling_pos hl (hu i) (k i)
  slim i n hn := cell_slim hl (n := n) (B := u i) (k := k i) hn
  mob i he := (Nat.cast_le.mpr (ceiling_le x (u i) (k i))).trans (hw i he)

end TDAP.Mesh.Tile
end
