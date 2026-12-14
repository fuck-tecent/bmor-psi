import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Windows

namespace Grid443
open Finset

abbrev I := Fin 12
def step (i : I) := [282,409,417,190,360,384,197,266,111,37,148,1].getD i.val 0

theorem steps : ∀ i : I, (step i : F) ≠ 0 ∧ step i < 443 := by decide +kernel

def rowSet (b : I → F) (i : I) := band (step i) (b i * step i) 43
def four (b : I → F) := rowSet b 0 ∪ rowSet b 1 ∪ rowSet b 2 ∪ rowSet b 3
def five (b : I → F) := four b ∪ rowSet b 4
def tailRows (k : ℕ) := univ.filter fun i : I => k ≤ i.val

def Wins (U : Finset F) (k : ℕ) :=
  ∃ cap : I → ℕ, (∀ i ∈ tailRows k, ∀ s : F, (band (step i) s 43 \ U).card ≤ cap i) ∧
    U.card + ∑ i ∈ tailRows k, cap i < 443

def Result (b : I → F) := Wins (four b) 4 ∨ Wins (five b) 5

-- A common subset certifies a whole interval of possible starts.
-- The omitted part costs at most e points, even after taking unions.
def Inner (U : Finset F) (x e n : ℕ) :=
  ∃ S : Finset F, S ⊆ U ∧ U.card ≤ S.card + e ∧ S.card ≤ n ∧ x = code S

theorem Inner.join {U V : Finset F} {x y e d n m : ℕ}
    (hu : Inner U x e n) (hv : Inner V y d m) :
    Inner (U ∪ V) (Nat.lor x y) (e+d) (n+m) := by
  obtain ⟨S, hs, hu, hn, hx⟩ := hu
  obtain ⟨T, ht, hv, hm, hy⟩ := hv
  rw [hx, hy]
  refine ⟨S ∪ T, union_subset_union hs ht, ?_, ?_, code_union S T⟩
  · have := card_le_card (inter_subset_inter hs ht)
    have := card_union_add_card_inter S T
    have := card_union_add_card_inter U V
    omega
  · exact (card_union_le _ _).trans (Nat.add_le_add hn hm)

theorem first (b : I → F) (hb : b 0 = 0) :
    Inner (rowSet b 0) (kernel 282 43) 0 43 := by
  have h := (steps 0).1
  unfold rowSet
  rw [hb, zero_mul]
  refine ⟨_, Subset.rfl, by omega, (band_card h (by decide : 43 ≤ 443) 0).le, ?_⟩
  exact kernel_code h (by decide)

def Within (y : F) (t w : ℕ) := t ≤ y.val ∧ y.val < t+w

theorem inner_cell {b : I → F} {i : I} {t w : ℕ}
    (hw : w ≤ 16) (h : Within (b i) t w) :
    Inner (rowSet b i) (cell (step i) t w) (w-1) 43 := by
  have hp := (steps i).1
  let d := t+w-1
  let S := band (step i) ((d : F)*step i) (44-w)
  have hs : S.card = 44-w := band_card hp (by omega) _
  have hu : (rowSet b i).card = 43 := band_card hp (by decide) _
  unfold Within at h
  refine ⟨S, ?_, by omega, by omega, cell_code hp t w⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := mem_range.mp hj
  have hd : (b i).val ≤ d := by unfold d; omega
  refine mem_image.mpr ⟨d - (b i).val + j, mem_range.mpr (by unfold d; omega), ?_⟩
  rw [Nat.cast_add, Nat.cast_sub hd, ZMod.natCast_zmod_val]
  ring

theorem inner_four {b : I → F} (h0 : b 0 = 0) {a t c u v w : ℕ}
    (hu : u ≤ 16) (hv : v ≤ 16) (hw : w ≤ 16)
    (ha : Within (b 1) a u) (ht : Within (b 2) t v) (hc : Within (b 3) c w) :
    Inner (four b) (core a t c u v w) (0+(u-1)+(v-1)+(w-1)) 172 :=
  (((first b h0).join (inner_cell hu ha)).join (inner_cell hv ht)).join (inner_cell hw hc)

def gain (x k : ℕ) := ∑ i ∈ tailRows k, low x (step i)

theorem Inner.wins {U : Finset F} {x e n k : ℕ} (hs : Inner U x e n)
    (hn : n < 255)
    (h : x % 255 + e + 43 * (tailRows k).card ≤ 442 + gain x k) : Wins U k := by
  obtain ⟨S, hsu, hu, hsize, hx⟩ := hs
  rw [hx] at h
  let cap := fun i => 43 - low (code S) (step i)
  have he (i : I) (s : F) :
      (band (step i) s 43 \ U).card + low (code S) (step i) ≤ 43 := by
    have hle := (low_le S (steps i).1 (steps i).2 s).trans
      (card_le_card (inter_subset_inter (Subset.refl _) hsu))
    exact (Nat.add_le_add_left hle _).trans_eq
      ((card_sdiff_add_card_inter _ _).trans (band_card (steps i).1 (by decide) s))
  refine ⟨cap, fun i _ s => Nat.le_sub_of_add_le (he i s), ?_⟩
  have eq : ∑ i ∈ tailRows k, cap i + gain (code S) k = 43 * (tailRows k).card := by
    unfold gain
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ tailRows k, 43 := sum_congr rfl fun i _ =>
        Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (he i 0))
      _ = _ := by simp [mul_comm]
  rw [card_code S (hsize.trans_lt hn)] at h
  omega

theorem gain_four (x : ℕ) : gain x 4 = low x 360 + bonus x := by
  unfold gain tailRows
  rw [sum_filter]
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero]
  norm_num
  change low x 360 + (low x 384 + (low x 197 + (low x 266 +
    (low x 111 + (low x 37 + (low x 148 + low x 1)))))) = _
  unfold bonus
  omega

theorem gain_five (x : ℕ) : gain x 5 = bonus x := by
  unfold gain tailRows
  rw [sum_filter]
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero]
  norm_num
  change low x 384 + (low x 197 + (low x 266 +
    (low x 111 + (low x 37 + (low x 148 + low x 1))))) = _
  unfold bonus
  omega

theorem four_ok {b : I → F} (h0 : b 0 = 0) {a t c : ℕ}
    (ha : Within (b 1) a 8) (ht : Within (b 2) t 8) (hc : Within (b 3) c 8)
    (hp : let x := core a t c 8 8 8
          Nat.ble (Nat.mod x 255) (77 + low x 360 + bonus x) = true) : Result b := by
  left
  apply (inner_four h0 (by decide) (by decide) (by decide) ha ht hc).wins (by decide)
  rw [gain_four, show (tailRows 4).card = 8 by decide +kernel]
  dsimp only at hp
  rw [Nat.ble_eq] at hp
  change core a t c 8 8 8 % 255 ≤ _ at hp
  omega

theorem fits_ok {b : I → F} (h0 : b 0 = 0) {n a t c d : ℕ} (hn : n ≤ 13)
    (ha : Within (b 1) a (width n 0)) (ht : Within (b 2) t (width n 1))
    (hc : Within (b 3) c (width n 2)) (hd : Within (b 4) d (width n 3))
    (hp : fits n a t c d = true) : Result b := by
  right
  have hw (i : ℕ) (hi : i ≤ 3) : width n i ≤ 16 := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (show (n+i)/4 ≤ 4 by omega)
  have hu := hw 0 (by decide)
  have hv := hw 1 (by decide)
  have hq := hw 2 (by decide)
  have hz := hw 3 (by decide)
  apply ((inner_four h0 hu hv hq ha ht hc).join (inner_cell hz hd)).wins (by decide)
  rw [gain_five, show (tailRows 5).card = 7 by decide +kernel]
  unfold fits at hp
  dsimp only at hp
  rw [Nat.ble_eq] at hp
  rw [show step 4 = 360 from rfl]
  change Nat.lor (core a t c (width n 0) (width n 1) (width n 2))
    (cell 360 d (width n 3)) % 255 ≤ _ at hp
  unfold Within at ha ht hc hd
  omega

end Grid443
