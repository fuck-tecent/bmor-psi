import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchCells
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchBox
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsScale

/-!
SPDX-License-Identifier: Apache-2.0

Modified from Goldbach-Proofs, WeakChenUnrestrictedComplementMass/ChenBins,
ChenBinsScale, ChenBinsCut and RefinedChenCount17693/DuetBinsCut.
The finer dyadic partition has fourth-power resolution. Its ordered
coordinates are labelled, so there is no factorial in the grid count.
Original dyadic bin lemmas are from Dyadic2kLitP3starUpperSieveGrh.
-/
noncomputable section
namespace WuChen.Cells
open Finset Dyadic2k.P3star
open ChenMass.Bins (dyadicBins binStart binStep binEnd bin_bounds bin_exists eq_bin_of_mem
  binEnd_le_mul denom height R)
open scoped Classical

variable {j k N : ℕ}

abbrev Index (j : ℕ) := Fin (j+3) → ℕ × ℕ

def mesh (k : ℕ) := 4*(Nat.log 2 (k+1)+1)

def grid (j k : ℕ) : Finset (Index j) :=
  Fintype.piFinset fun _ => dyadicBins (mesh k) k

def low (k N : ℕ) (r : ℕ × ℕ) :=
  max (binStart (mesh k) r) ⌈(N:ℝ)^b⌉₊ - 1

def top (k N : ℕ) (l : Fin (j+3)) (r : ℕ × ℕ) :=
  min (binEnd (mesh k) r) (min (N-1) (if l.val < 3 then ⌈(N:ℝ)^a⌉₊ - 1 else N))

def side (k N : ℕ) (l : Fin (j+3)) (r : ℕ × ℕ) :=
  primeInterval (low k N r) (top k N l r)

def assignments (k N : ℕ) (r : Index j) :=
  Fintype.piFinset fun l => side k N l (r l)

def chosen (j k N : ℕ) : Finset (Index j) :=
  (grid j k).filter fun r => Function.Injective r ∧
    ∃ v ∈ pool j N, Middle N (denom k) v ∧ coords v ∈ assignments k N r

abbrev Cell (j k N : ℕ) := ↥(chosen j k N)

def cube (i : Cell j k N) : Finset (Family j) :=
  (assignments k N i.val).image family

theorem mem_cube {i : Cell j k N} {v : Family j} :
    v ∈ cube i ↔ ∀ l, coords v l ∈ side k N l (i.val l) := by
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [coords_family]
    exact Fintype.mem_piFinset.mp hu
  · intro hv
    exact mem_image.mpr ⟨coords v, Fintype.mem_piFinset.mpr hv, family_coords _⟩

theorem mem_side {l : Fin (j+3)} {r : ℕ × ℕ} {p : ℕ} :
    p ∈ side k N l r ↔ p.Prime ∧
      (binStart (mesh k) r ≤ p ∧ p ≤ binEnd (mesh k) r) ∧
      (N:ℝ)^b ≤ p ∧ p < N ∧ (l.val < 3 → (p:ℝ) < (N:ℝ)^a) := by
  simp only [side,primeInterval,mem_filter,mem_Ioc,low,top,← Nat.ceil_le,← Nat.lt_ceil]
  have hs : 0 < binStart (mesh k) r := by unfold binStart; positivity
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have := hp.two_le
    split at hu <;> exact ⟨hp,⟨by omega,by omega⟩,by omega,by omega,by omega⟩
  · rintro ⟨hp,⟨hl,hu⟩,hb,hn,ha⟩
    split <;> exact ⟨⟨by omega,by omega⟩,hp⟩

theorem mesh_bounds (k : ℕ) : (k+1)^4 ≤ 2^mesh k ∧ 2^mesh k ≤ 16*(k+1)^4 := by
  rw [mesh,Nat.mul_comm,pow_mul]
  refine ⟨Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) (k+1)).le _,?_⟩
  rw [pow_succ 2 (Nat.log 2 (k+1)),mul_comm _ 2,mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _)

theorem cell_card (j k N : ℕ) (hj : j ≤ 3) :
    Fintype.card (Cell j k N) ≤ 16^6*(k+1)^30 := by
  rw [Fintype.card_coe]
  refine (card_filter_le _ _).trans ?_
  have hd : (dyadicBins (mesh k) k).card ≤ 16*(k+1)^5 := by
    unfold dyadicBins
    rw [card_product,Nat.card_Ico,card_range]
    exact (Nat.mul_le_mul (by omega : k - mesh k ≤ k+1) (mesh_bounds k).2).trans_eq (by ring)
  rw [grid,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  refine (Nat.pow_le_pow_left hd _).trans ?_
  calc
    _ ≤ (16*(k+1)^5)^6 := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := by rw [mul_pow,← pow_mul]

theorem low_enough (h : ChenMass.Bins.Good k N) : ((2^mesh k:ℕ):ℝ) ≤ (N:ℝ)^b := by
  have ha : ((k:ℝ)+1)^4 ≤ (R k)^6 := by
    calc
      _ ≤ (4*R k)^4 := pow_le_pow_left₀ (by positivity) h.k_le _
      _ = 256 * (R k)^4 := by ring
      _ ≤ (R k)^2 * (R k)^4 := mul_le_mul_of_nonneg_right
        (by nlinarith [h.rbig]) (by positivity)
      _ = _ := by ring
  have hm : ((2^mesh k:ℕ):ℝ) ≤ 16*((k:ℝ)+1)^4 := by exact_mod_cast (mesh_bounds k).2
  exact hm.trans ((mul_le_mul_of_nonneg_left ha (by norm_num)).trans (h.slack (by norm_num [b])))

theorem grid_mem (i : Cell j k N) (l : Fin (j+3)) : i.val l ∈ dyadicBins (mesh k) k :=
  Fintype.mem_piFinset.mp (mem_filter.mp i.property).1 l

theorem cell_inj (i : Cell j k N) : Function.Injective i.val :=
  (mem_filter.mp i.property).2.1

theorem witness (i : Cell j k N) :
    ∃ v ∈ pool j N, Middle N (denom k) v ∧ v ∈ cube i := by
  obtain ⟨v,hv,hm,hu⟩ := (mem_filter.mp i.property).2.2
  exact ⟨v,hv,hm,mem_cube.mpr (Fintype.mem_piFinset.mp hu)⟩

theorem disjoint {i t : Cell j k N} (hne : i ≠ t) : Disjoint (cube i) (cube t) := by
  refine disjoint_left.mpr fun v hv hw => hne (Subtype.ext (funext fun l => ?_))
  exact eq_bin_of_mem (grid_mem i l) (grid_mem t l)
    (mem_side.mp (mem_cube.mp hv l)).2.1 (mem_side.mp (mem_cube.mp hw l)).2.1

theorem side_disjoint (i : Cell j k N) {l m : Fin (j+3)} (hne : l ≠ m) :
    Disjoint (side k N l (i.val l)) (side k N m (i.val m)) := by
  refine disjoint_left.mpr fun p hp hq => hne (cell_inj i ?_)
  exact eq_bin_of_mem (grid_mem i l) (grid_mem i m)
    (mem_side.mp hp).2.1 (mem_side.mp hq).2.1

private theorem near_bin {r : ℕ × ℕ} {p q : ℕ} (hr : r ∈ dyadicBins (mesh k) k)
    (hl : binStart (mesh k) r ≤ p) (hu : q ≤ binEnd (mesh k) r) :
    q * (k+1)^4 ≤ p * (1+(k+1)^4) := by
  have hj := (mem_Ico.mp (mem_product.mp hr).1).1
  have hm : (k+1)^4 * binStep (mesh k) r ≤ p := by
    refine (Nat.mul_le_mul_right _ (mesh_bounds k).1).trans ?_
    rw [binStep,← pow_add,Nat.add_sub_of_le hj]
    exact (Nat.le_add_right ..).trans hl
  have h : q ≤ p + binStep (mesh k) r := by unfold binEnd at hu; omega
  calc
    _ ≤ (p + binStep (mesh k) r)*(k+1)^4 := Nat.mul_le_mul_right _ h
    _ = p*(k+1)^4 + (k+1)^4 * binStep (mesh k) r := by ring
    _ ≤ p*(k+1)^4 + p := Nat.add_le_add_left hm _
    _ = _ := by ring

theorem covered {v : Family j} (h : ChenMass.Bins.Good k N) (hv : v ∈ pool j N)
    (hm : Middle N (denom k) v) (hf : Far k v) :
    ∃ i : Cell j k N, v ∈ cube i := by
  have pick (l : Fin (j+3)) : ∃ r ∈ dyadicBins (mesh k) k,
      binStart (mesh k) r ≤ coords v l ∧ coords v l ≤ binEnd (mesh k) r := by
    obtain ⟨_,hl,hu⟩ := coords_mem hv l
    exact bin_exists (Nat.cast_le.mp ((low_enough h).trans hl)) (hu.trans h.high)
  choose r hr hr' using pick
  have inj : Function.Injective r := by
    intro l m he
    by_contra hn
    rcases le_total (coords v l) (coords v m) with hl|hl
    · exact (hf l m hn hl).not_ge (near_bin (hr l) (hr' l).1 (he.symm ▸ (hr' m).2))
    · exact (hf m l (Ne.symm hn) hl).not_ge (near_bin (hr m) (hr' m).1 (he ▸ (hr' l).2))
  have ha : ∀ l : Fin (j+3), l.val < 3 → (coords v l:ℝ) < (N:ℝ)^a := by
    obtain ⟨_,_,_,_,_,hxy,hyz,hz,_⟩ := mem_filter.mp hv
    have hy := lt_trans (Nat.cast_lt.mpr hyz) hz
    have hx := lt_trans (Nat.cast_lt.mpr hxy) hy
    simp only [coords,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
      Fin.val_zero,Fin.val_succ]
    exact ⟨fun _ => hx,fun _ => hy,fun _ => hz,fun l hl => by omega⟩
  have hs (l : Fin (j+3)) : coords v l ∈ side k N l (r l) := by
    obtain ⟨hp,hb,ht⟩ := coords_mem hv l
    exact mem_side.mpr ⟨hp,hr' l,hb,ht,ha l⟩
  have hi : r ∈ chosen j k N := mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr hr,inj,v,hv,hm,Fintype.mem_piFinset.mpr hs⟩
  exact ⟨⟨r,hi⟩,mem_cube.mpr hs⟩

end WuChen.Cells
end
