import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDyadicAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeCellEnergy

open Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowRawPrimeAssembly

open StepWindowDyadicCells StepWindowDyadicAssembly StepWindowExactEndpoints StepWindowPrimeCellEnergy

set_option maxHeartbeats 2000000 in
def rawNat {k : ℕ} (Z X : ℕ) (l u : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => (Finset.Icc Z X).filter Nat.Prime)).filter
    (fun p => ∀ i, (p i : ℝ) ∈ Ico (l i) (u i))

set_option maxHeartbeats 2000000 in
def atProduct {k : ℕ} (S : Finset (Fin k → ℕ)) (n : ℕ) : Finset (Fin k → ℕ) :=
  S.filter (fun p => (∏ i, p i) = n)

set_option maxHeartbeats 2000000 in
theorem rawNat_mem {k : ℕ} {Z X : ℕ} {l u : Fin k → ℝ} {p : Fin k → ℕ} :
    p ∈ rawNat Z X l u ↔
      ∀ i, (p i).Prime ∧ Z ≤ p i ∧ p i ≤ X ∧ (p i : ℝ) ∈ Ico (l i) (u i) := by
  simp only [rawNat,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_Icc]
  constructor
  · rintro ⟨h1,h2⟩ i
    exact ⟨(h1 i).2,(h1 i).1.1,(h1 i).1.2,h2 i⟩
  · intro h
    exact ⟨fun i => ⟨⟨(h i).2.1,(h i).2.2.1⟩,(h i).1⟩,fun i => (h i).2.2.2⟩

set_option maxHeartbeats 2000000 in
theorem prod_cast_fin {k : ℕ} (p : Fin k → ℕ) :
    ((∏ i, p i : ℕ) : ℝ) = ∏ i, (p i : ℝ) := by push_cast; rfl

set_option maxHeartbeats 2000000 in
theorem factor_le_prod {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) (i : Fin k) :
    p i ≤ ∏ j, p j := Finset.single_le_prod (fun j _ => hp j) (Finset.mem_univ i)

set_option maxHeartbeats 2000000 in
theorem cell_atoms_mem {k : ℕ} {a b : Fin k → ℝ} {p : Fin k → ℕ}
    (hb : ∀ i, 0 ≤ b i) :
    p ∈ atoms a b ↔ ∀ i, (p i).Prime ∧ (p i : ℝ) ∈ Ico (a i) (b i) := by
  rw [atoms,Fintype.mem_piFinset]
  exact forall_congr' fun i => left_mem (hb i)

set_option maxHeartbeats 2000000 in
theorem atProduct_partition {k : ℕ} (Z X n : ℕ) (l u : Fin k → ℝ)
    (hZ : 1 ≤ Z) (hn : n ≤ X) :
    atProduct (rawNat Z X l u) n =
      (cells (Z : ℝ) (X : ℝ) l u).biUnion fun c =>
        atProduct (atoms (cellLower Z l c) (cellUpper Z u c)) n := by
  classical
  have hZ' : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  ext p
  constructor
  · intro hp
    obtain ⟨hraw,hpN⟩ := Finset.mem_filter.mp hp
    have hm := rawNat_mem.mp hraw
    have hp_le (i : Fin k) : (Z : ℝ) ≤ p i := by exact_mod_cast (hm i).2.1
    have hprod : (∏ i, (p i : ℝ)) ≤ X := by rw [← prod_cast_fin,hpN]; exact_mod_cast hn
    obtain ⟨c,hc,_⟩ := prefixCells_exact (Z : ℝ) (X : ℝ) (fun i => (p i : ℝ)) hZ' hp_le hprod
    have hc_i (i : Fin k) : (p i : ℝ) ∈ Ico (cellLower Z l c i) (cellUpper Z u c i) :=
      (mem_cell_iff ..).mpr ⟨hc.2 i,(hm i).2.2.2⟩
    have hcell : c ∈ cells (Z : ℝ) (X : ℝ) l u :=
      mem_cells.mpr ⟨hc.1, fun i => (hc_i i).1.trans (hc_i i).2.le⟩
    have hh (i : Fin k) : 0 ≤ cellUpper Z u c i :=
      (Nat.cast_nonneg (p i)).trans (hc_i i).2.le
    exact Finset.mem_biUnion.mpr ⟨c,hcell,Finset.mem_filter.mpr ⟨
      (cell_atoms_mem hh).mpr (fun i => ⟨(hm i).1,hc_i i⟩),hpN⟩⟩
  · intro hp
    obtain ⟨c,hc,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hAtoms,hpN⟩ := Finset.mem_filter.mp hp
    have hb (i : Fin k) : 0 ≤ cellUpper Z u c i := by
      obtain ⟨h1,_,h2,h3,_⟩ := (cell_params (Z : ℝ) (X : ℝ) l u c hZ' hc).1 i
      exact (zero_le_one.trans hZ').trans (h1.trans (h2.trans h3))
    have hi := (cell_atoms_mem hb).mp hAtoms
    refine Finset.mem_filter.mpr ⟨rawNat_mem.mpr (fun i => ?_),hpN⟩
    have hci := (mem_cell_iff (Z : ℝ) l u c i (p i)).mp (hi i).2
    have hZp : Z ≤ p i := by
      have h := (cell_params (Z : ℝ) (X : ℝ) l u c hZ' hc).1 i
      exact_mod_cast h.1.trans hci.1.1
    have hpX : p i ≤ X := by
      apply (factor_le_prod p (fun j => (hi j).1.pos) i).trans
      simpa only [hpN] using hn
    exact ⟨(hi i).1,hZp,hpX,hci.2⟩

set_option maxHeartbeats 2000000 in
theorem atProduct_card {k : ℕ} (Z X n : ℕ) (l u : Fin k → ℝ)
    (hZ : 1 ≤ Z) (hn : n ≤ X) :
    (atProduct (rawNat Z X l u) n).card =
      ∑ c ∈ cells (Z : ℝ) (X : ℝ) l u,
        (atProduct (atoms (cellLower Z l c) (cellUpper Z u c)) n).card := by
  classical
  rw [atProduct_partition Z X n l u hZ hn]
  apply Finset.card_biUnion
  intro c hc c' hc' hne
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  apply hne
  have hZ' : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hb (c : Fin k → ℕ) (hc : c ∈ cells (Z : ℝ) (X : ℝ) l u) (i : Fin k) :
      0 ≤ cellUpper (Z : ℝ) u c i := by
    obtain ⟨h1,_,h2,h3,_⟩ := (cell_params (Z : ℝ) (X : ℝ) l u c hZ' hc).1 i
    exact (zero_le_one.trans hZ').trans (h1.trans (h2.trans h3))
  have he := (cell_atoms_mem (hb c hc)).mp (Finset.mem_filter.mp hp).1
  have he' := (cell_atoms_mem (hb c' hc')).mp (Finset.mem_filter.mp hp').1
  funext i
  exact shell_unique (Z : ℝ) (zero_lt_one.trans_le hZ')
    ((mem_cell_iff ..).mp (he i).2).1 ((mem_cell_iff ..).mp (he' i).2).1

end StepWindowRawPrimeAssembly
end
