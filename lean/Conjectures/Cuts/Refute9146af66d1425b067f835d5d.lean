import Mathlib

namespace GNPrice
open Finset

def Q (i p : ℕ) := 242898 + 2*i - p
def C (i p : ℕ) := (Q i p - p)^2
def test (p : ℕ) := (List.range 350).all fun i => Nat.mod p (i+2) != 0

theorem passes {p : ℕ} (hp : Nat.Prime p) (hb : 351 < p) : test p = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have := List.mem_range.mp hi
  apply bne_iff_ne.mpr
  intro h
  have hd := Nat.dvd_iff_mod_eq_zero.mpr (show Nat.mod p (i+2) = 0 from h)
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he <;> omega

theorem prime {p : ℕ} (hl : 2 ≤ p) (hu : p < 122500) (ht : test p = true) :
    Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hl, ?_⟩
  intro m hm hle hd
  have : p.sqrt < 350 := Nat.sqrt_lt.mpr hu
  have he := List.all_eq_true.mp ht (m-2) (List.mem_range.mpr (by omega))
  have hne := bne_iff_ne.mp he
  rw [Nat.sub_add_cancel hm] at hne
  exact hne (Nat.dvd_iff_mod_eq_zero.mp hd)

abbrev Prices := List (ℕ × ℕ)
def val (a : Prices) (p : ℕ) : ℕ :=
  (a.map fun e => if p = e.1 then e.2 else 0).sum
def quote (b : List ℕ) (i : ℕ) := b[i]?.getD 0

def good (s : Bool) (a : Prices) (b : List ℕ) : Bool :=
  (List.range 540).all fun d =>
    let p := 121448 - d
    !test p || (List.range 17).all fun i =>
      !(i != 10 || (p == 121309) == s) || !test (Q i p) ||
        decide (quote b i ≤ C i p + val a p + val a (Q i p))

theorem total_bound (a : Prices) (t : Finset ℕ) :
    ∑ p ∈ t, val a p ≤ (a.map Prod.snd).sum := by
  induction a with
  | nil => simp [val]
  | cons e a ih =>
    have haux (p : ℕ) : val (e::a) p = (if p = e.1 then e.2 else 0) + val a p := rfl
    simp only [haux, sum_add_distrib, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    rw [sum_ite_eq' t e.1 (fun _ => e.2)]
    split <;> omega

theorem sum_list (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, List.sum_range_succ, ih]

def P := (Finset.Ico 116536 121449).filter Nat.Prime

theorem lower (s : Bool) (a : Prices) (b : List ℕ)
    (hg : good s a b = true)
    (hbig : (List.range 17).all (fun i => decide (quote b i ≤ 1166400)) = true)
    (hcost : 1230935 + (a.map Prod.snd).sum ≤ ((List.range 17).map (quote b)).sum)
    (f : ℕ → ℕ) (hf : ∀ i ∈ range 17, f i ∈ P ∧ Nat.Prime (Q i (f i)))
    (hi : Set.InjOn f (↑(range 17) : Set ℕ))
    (hj : Set.InjOn (fun i => Q i (f i)) (↑(range 17) : Set ℕ))
    (hs : (f 10 == 121309) = s) :
    1230935 ≤ ∑ i ∈ range 17, C i (f i) := by
  have hrow (i : ℕ) (hit : i ∈ range 17) :
      quote b i ≤ C i (f i) + val a (f i) + val a (Q i (f i)) := by
    obtain ⟨hp, hq⟩ := hf i hit
    obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ico.mp hp0
    have hil := List.mem_range.mpr (mem_range.mp hit)
    by_cases hfar : f i < 120909
    · have hh := of_decide_eq_true (List.all_eq_true.mp hbig i hil)
      have hm : 1080 ≤ Q i (f i) - f i := by unfold Q; omega
      have hc : 1166400 ≤ C i (f i) := Nat.pow_le_pow_left hm 2
      omega
    have hd : 121448 - f i ∈ List.range 540 := List.mem_range.mpr (by omega)
    have hx := List.all_eq_true.mp hg _ hd
    have he : 121448 - (121448 - f i) = f i := by omega
    have ht := passes hp1 (by omega)
    have ht' := passes hq (by unfold Q; omega)
    simp only [he, ht, Bool.not_true, Bool.false_or] at hx
    have hh := List.all_eq_true.mp hx i hil
    have hb : (i != 10 || (f i == 121309) == s) = true := by
      by_cases hi10 : i = 10
      · subst i; simp [hs]
      · simp [hi10]
    simpa only [hb, ht', Bool.not_true, Bool.false_or, decide_eq_true_eq] using hh
  have hdis : Disjoint ((range 17).image f) ((range 17).image fun i => Q i (f i)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj', he⟩ := mem_image.mp hy
    have hlt (r : ℕ) (hr : r ∈ range 17) : f r < 121449 :=
      (mem_Ico.mp (mem_filter.mp (hf r hr).1).1).2
    have := hlt i hi'
    have := hlt j hj'
    unfold Q at he
    omega
  have ht := total_bound a (((range 17).image f) ∪ ((range 17).image fun i => Q i (f i)))
  rw [sum_union hdis, sum_image hi, sum_image hj] at ht
  have hr := sum_le_sum hrow
  rw [sum_add_distrib, sum_add_distrib, sum_list 17 (quote b)] at hr
  omega
def aY : Prices := [(121309, 523117), (121333, 8047), (121343, 18781), (121349, 26444), (121351, 23581), (121357, 25292), (121367, 38937), (121369, 35930), (121379, 49095), (121403, 65795), (121421, 76289), (121439, 9343), (121447, 5311), (121469, 75827), (121487, 79680), (121523, 11132), (121531, 4412), (121547, 14007), (121553, 12903), (121559, 15526), (121571, 10708), (121577, 12899), (121579, 544896), (121591, 36000), (121609, 537517)]
def bY : List ℕ := [70244, 5347, 80963, 75399, 608400, 86070, 76611, 108900, 81473, 81621, 1150634, 86436, 82689, 110611, 91326, 81796, 620461]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem goodY : good true aY bY = true := by decide +kernel
def aN : Prices := [(121321, 1550), (121327, 515081), (121349, 8002), (121351, 2695), (121357, 8400), (121367, 26933), (121369, 19378), (121379, 37430), (121403, 60907), (121421, 75950), (121439, 59256), (121441, 51125), (121447, 56774), (121469, 19814), (121487, 30106), (121523, 16358), (121531, 11189), (121547, 26011), (121553, 27012), (121559, 27869), (121571, 29150), (121577, 31680), (121579, 29815), (121591, 50400)]
def bN : List ℕ := [65018, 56810, 74524, 70511, 608400, 79970, 71723, 90331, 81134, 77072, 635177, 86436, 80245, 116964, 91665, 83346, 84494]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem goodN : good false aN bN = true := by decide +kernel
def lefts : List ℕ := [121367, 121367, 121447, 121447, 121379, 121379, 121403, 121351, 121327, 121063, 121439, 121349, 121441, 121403, 121333, 121291, 121421, 121421, 121369, 121357, 121327, 121309, 121343, 121313, 121369, 121351, 121333, 121291, 121439, 121349, 121441, 121357, 121321, 121309]
def groupA : List ℕ := [121063, 121291, 121309, 121313, 121321, 121327, 121333, 121343, 121349, 121351, 121357, 121367, 121369, 121379, 121403, 121421, 121439, 121441, 121447, 121453, 121469, 121487, 121493, 121501, 121507, 121523, 121531, 121547, 121553, 121559, 121571, 121577, 121579, 121591, 121607, 121609, 121621, 121633, 121843]
def groupB : List ℕ := [121291, 121309, 121327, 121333, 121349, 121351, 121357, 121367, 121369, 121379, 121403, 121421, 121439, 121441, 121447, 121453, 121469, 121487, 121493, 121523, 121531, 121553, 121559, 121571, 121577, 121579, 121591, 121609, 121621]

def L (j : ℕ) := quote lefts j
def R (j : ℕ) := Q (j/2) (L j)
def ends := (List.range 34).map L ++ (List.range 34).map R

theorem group_bound (l : List ℕ) (hn : l.Nodup)
    (ht : l.all (fun p => decide (p < 242932)) = true) (h : ℕ → ℕ) :
    (l.map h).sum ≤ ∑ p ∈ range 242932, h p := by
  rw [← List.sum_toFinset h hn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_toFinset.mp hp)))
  · intros; exact Nat.zero_le _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ends_bound (h : ℕ → ℕ) :
    (∑ j ∈ range 34, h (L j)) + (∑ j ∈ range 34, h (R j)) ≤
      2 * ∑ p ∈ range 242932, h p := by
  have he : ends.insertionSort (fun x y => x ≤ y) =
      (groupA ++ groupB).insertionSort (fun x y => x ≤ y) := by decide +kernel
  have hh : ends.Perm (groupA ++ groupB) := by
    exact (List.perm_insertionSort (fun x y => x ≤ y) ends).symm.trans
      (he.symm ▸ List.perm_insertionSort (fun x y => x ≤ y) (groupA ++ groupB))
  have hs := (hh.map h).sum_eq
  simp only [ends, List.map_append, List.sum_append, List.map_map, Function.comp_def] at hs
  rw [sum_list, sum_list, hs, two_mul]
  exact Nat.add_le_add (group_bound groupA (by decide +kernel) (by decide +kernel) h)
    (group_bound groupB (by decide +kernel) (by decide +kernel) h)

theorem doubled (w : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ range (2*m), w (j/2)) = 2 * ∑ i ∈ range m, w i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ w,
        show (2*m+1)/2 = m by omega, show 2*m/2 = m by omega]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem valid : (List.range 34).all (fun j =>
    decide (116536 ≤ L j ∧ L j < 121449 ∧ 2 ≤ R j ∧ R j < 122500) &&
    test (L j) && test (R j)) = true := by decide +kernel

theorem upper (h w : ℕ → ℕ)
    (hw : ∀ i ∈ range 17, ∀ p ∈ P, Nat.Prime (Q i p) →
      w i ≤ C i p + h p + h (Q i p)) :
    2 * (∑ i ∈ range 17, w i) ≤ 1975680 + 2 * (∑ p ∈ range 242932, h p) := by
  have hj (j : ℕ) (hj : j ∈ range 34) :
      w (j/2) ≤ C (j/2) (L j) + h (L j) + h (R j) := by
    have hj' := mem_range.mp hj
    have hv := List.all_eq_true.mp valid j (List.mem_range.mpr hj')
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hl, hu, hl', hu'⟩, ht⟩, ht'⟩ := hv
    exact hw (j/2) (mem_range.mpr (by omega)) (L j)
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hu⟩, prime (by omega) (by omega) ht⟩)
      (prime hl' hu' ht')
  have hc : (∑ j ∈ range 34, C (j/2) (L j)) = 1975680 := by
    rw [sum_list]
    decide +kernel
  have hm := sum_le_sum hj
  have hd : (∑ j ∈ range 34, w (j/2)) = 2 * ∑ i ∈ range 17, w i := doubled w 17
  rw [hd, sum_add_distrib, sum_add_distrib, hc, Nat.add_assoc] at hm
  exact hm.trans (Nat.add_le_add_left (ends_bound h) _)

end GNPrice

open GNPrice

theorem Conjectures.Cuts.Refute9146af66d1425b067f835d5d : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := Finset.range k
      let P := (Finset.Ico (n/2-k^3) (n/2)).filter Nat.Prime
      let Q := fun i p : ℕ => n+2*i-p
      let V := Finset.range (n+2*k)
      let C := fun i p : ℕ => (Q i p - p)^2
      ∃ f h w : ℕ → ℕ,
        (∀ i ∈ I, f i ∈ P ∧ Nat.Prime (Q i (f i))) ∧
        Set.InjOn f (↑I : Set ℕ) ∧ Set.InjOn (fun i => Q i (f i)) (↑I : Set ℕ) ∧
        (∀ i ∈ I, ∀ p ∈ P, Nat.Prime (Q i p) →
          w i ≤ C i p + h p + h (Q i p)) ∧
        k * (∑ i ∈ I, C i (f i)) + (k+4) * (∑ p ∈ V, h p) ≤
          (k+4) * (∑ i ∈ I, w i)) := by
  intro h
  have hn : Nat.log 2 242898 = 17 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hh := h 242898 (by decide) ⟨121449, rfl⟩
  dsimp only at hh
  rw [hn] at hh
  obtain ⟨f, h, w, hf, hi, hj, hw, ht⟩ := hh
  change 17 * (∑ i ∈ Finset.range 17, C i (f i)) +
    21 * (∑ p ∈ Finset.range 242932, h p) ≤ 21 * (∑ i ∈ Finset.range 17, w i) at ht
  have hu := upper h w hw
  have hl : 1230935 ≤ ∑ i ∈ Finset.range 17, C i (f i) := by
    cases hs : (f 10 == 121309) with
    | true => exact lower true aY bY goodY (by decide +kernel) (by decide +kernel) f hf hi hj hs
    | false => exact lower false aN bN goodN (by decide +kernel) (by decide +kernel) f hf hi hj hs
  omega
