import Mathlib

/-
Task L-erdos-p272 (Erdos Problem 272, Szabo strong variant) - Proof.
Adapted from lefttosolve2/open-math-agents (https://lefttosolve.com),
PR #215818 (arxiv-2111.07595),
commit 85a445020096ff592160599bdf7f614c51004156,
file proofs/Erdos272.erdos_272.variants.szabo_strong.lean,
Copyright 2026 Guillaume Baud and the Left to Solve contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement adapted from google-deepmind/formal-conjectures,
file FormalConjectures/ErdosProblems/272.lean, commit b95b16ced8e2afdb809f0f4ce26f54d78ed680e5,
Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0.

Modifications notice (Apache-2.0 Section 4(b)):
Removed FormalConjectures dependency; split into three modules under
Conjectures.Erdos.P272; inlined Goldbach IsAP, IsArithInterSet, and
maxArithInterCard definitions matching the target statement; replaced
type-of shorthand; adapted to compiler 4.36.0; and proved the verbatim
target theorem Conjectures.Erdos.P272.
-/

namespace OMA.E272
open Finset Filter ArithmeticFunction

def distNat (x y : ℕ) : ℕ := max x y - min x y
lemma distNat_comm (x y : ℕ) : distNat x y = distNat y x := by simp [distNat, max_comm, min_comm]
lemma distNat_self (x : ℕ) : distNat x x = 0 := by simp [distNat]
lemma distNat_pos_of_ne {x y : ℕ} (h : x ≠ y) : 0 < distNat x y := by unfold distNat; omega
lemma distNat_eq_sub {x y : ℕ} (h : x <= y) : distNat x y = y - x := by unfold distNat; omega
lemma distNat_eq_sub' {x y : ℕ} (h : y <= x) : distNat x y = x - y := by unfold distNat; omega
def APSet (X : Finset ℕ) : Prop := ∃ a d : ℕ, ∃ I : ℕ -> Prop, (∀ n m, I n -> m <= n -> I m) /\ I 0 /\ ∀ x, x ∈ X ↔ ∃ n, I n /\ x = a + n * d
def IsAP (S : Finset ℕ) (l : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ S = (Finset.range l).image (fun i => a + i * d)

def IsArithInterSet (N : ℕ) (A : Finset (Finset ℕ)) : Prop :=
  (∀ S ∈ A, S ⊆ Finset.Icc 1 N) ∧
    (A : Set (Finset ℕ)).Pairwise (fun S T => ∃ l : ℕ, 0 < l ∧ IsAP (S ∩ T) l)

noncomputable def maxArithInterCard (N : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ A : Finset (Finset ℕ), IsArithInterSet N A ∧ A.card = m }

lemma apSet_of_isAP (X : Finset ℕ) (l : ℕ) (hl : 0 < l) (h : IsAP X l) : APSet X := by
  obtain ⟨a, d, -, hX⟩ := h
  refine ⟨a, d, fun n => n < l, fun n m hn hmn => lt_of_le_of_lt hmn hn, hl, fun x => ?_⟩
  rw [hX, Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, Finset.mem_range.mp hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, Finset.mem_range.mpr hn, rfl⟩

lemma isAP_of_card_le_two (X : Finset ℕ) (hne : X.Nonempty) (hc : X.card <= 2) :
    ∃ l : ℕ, 0 < l ∧ IsAP X l := by
  rcases Nat.le_iff_lt_or_eq.mp hc with h1 | h2
  · have hcard1 : X.card = 1 := by
      have := card_pos.mpr hne; omega
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard1
    exact ⟨1, by omega, a, 1, by omega, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have htwo : ∀ u v : ℕ, u < v -> ∃ l : ℕ, 0 < l ∧ IsAP ({u, v} : Finset ℕ) l := by
      intro u v huv
      refine ⟨2, by omega, u, v - u, by omega, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨1, by omega, by omega⟩
      · rintro ⟨n, hn, rfl⟩
        interval_cases n
        · left; simp
        · right; omega
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact htwo a b hlt
    · have heq : ({a, b} : Finset ℕ) = {b, a} := by ext x; simp [or_comm]
      rw [heq]; exact htwo b a hgt
lemma ap_gap (a d : ℕ) (I : ℕ -> Prop) (hI : ∀ n m, I n -> m <= n -> I m) (z u : ℕ) (hz : ∃ n, I n /\ z = a + n * d) (hu : ∃ n, I n /\ u = a + n * d) (hzu : z ≠ u) (hadj : ∀ n, I n -> ¬ (min z u < a + n * d /\ a + n * d < max z u)) : 0 < d /\ distNat z u = d := by
 obtain ⟨i, hIi, hzi⟩ := hz;obtain ⟨j, hIj, huj⟩ := hu
 have hd : 0 < d := by
   rcases Nat.eq_zero_or_pos d with rfl | h0
   . exfalso; apply hzu; simp [hzi, huj]
   . exact h0
 refine ⟨hd, ?_⟩
 unfold distNat
 rcases lt_trichotomy i j with hij | rfl | hij
 . obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hij
   have hu' : u = z + t * d + d := by rw [hzi, huj, ht]; ring
   rcases Nat.eq_zero_or_pos t with rfl | ht0
   . rw [Nat.zero_mul] at hu'; omega
   . exfalso
     have hw : a + (i + 1) * d = z + d := by rw [hzi]; ring
     have htd : d <= t * d := Nat.le_mul_of_pos_left d ht0
     refine hadj (i + 1) (hI j (i + 1) hIj (by omega)) ⟨?_, ?_⟩ <;> (rw [hw]; omega)
 . exfalso; exact hzu (by rw [hzi, huj])
 . obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hij
   have hz' : z = u + t * d + d := by rw [hzi, huj, ht]; ring
   rcases Nat.eq_zero_or_pos t with rfl | ht0
   . rw [Nat.zero_mul] at hz'; omega
   . exfalso
     have hw : a + (j + 1) * d = u + d := by rw [huj]; ring
     have htd : d <= t * d := Nat.le_mul_of_pos_left d ht0
     refine hadj (j + 1) (hI i (j + 1) hIi (by omega)) ⟨?_, ?_⟩ <;> (rw [hw]; omega)
lemma ap_fill (a d : ℕ) (hd : 0 < d) (I : ℕ -> Prop) (hI : ∀ n m, I n -> m <= n -> I m) (z v y : ℕ) (hz : ∃ n, I n /\ z = a + n * d) (hv : ∃ n, I n /\ v = a + n * d) (hy1 : min z v <= y) (hy2 : y <= max z v) (hmod : y % d = z % d) : ∃ n, I n /\ y = a + n * d := by
 obtain ⟨i, hIi, hzi⟩ := hz;obtain ⟨h, hIh, hvh⟩ := hv;have hza : a <= z := by rw [hzi]; exact Nat.le_add_right _ _
 have hva : a <= v := by rw [hvh]; exact Nat.le_add_right _ _
 have hay : a <= y := by omega
 have hmod' : a % d = y % d := by rw [hmod, hzi, Nat.add_mul_mod_self_right]
 obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hay).mp hmod';have hyn : y = a + n * d := by rw [Nat.mul_comm n d]; omega
 refine ⟨n, ?_, hyn⟩
 rcases le_total i h with hih | hih
 . have hzv : z <= v := by
     rw [hzi, hvh]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hih) a
   have hnd : n * d <= h * d := by omega
   exact hI h n hIh (Nat.le_of_mul_le_mul_right hnd hd)
 . have hvz : v <= z := by
     rw [hzi, hvh]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hih) a
   have hnd : n * d <= i * d := by omega
   exact hI i n hIi (Nat.le_of_mul_le_mul_right hnd hd)
def runPart (S : Finset ℕ) (z d : ℕ) : Finset ℕ := S.filter (fun x => x % d = z % d /\ ∀ y ∈ Icc (min z x) (max z x), y % d = z % d -> y ∈ S)
lemma mem_runPart (S : Finset ℕ) (z d x : ℕ) : x ∈ runPart S z d ↔ x ∈ S /\ x % d = z % d /\ ∀ y, min z x <= y -> y <= max z x -> y % d = z % d -> y ∈ S := by
 unfold runPart;rw [mem_filter]
 constructor
 . rintro ⟨h1, h2, h3⟩
   exact ⟨h1, h2, fun y hy1 hy2 hy3 => h3 y (mem_Icc.mpr ⟨hy1, hy2⟩) hy3⟩
 . rintro ⟨h1, h2, h3⟩
   exact ⟨h1, h2, fun y hy hy3 => h3 y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 hy3⟩
lemma runPart_subset (S : Finset ℕ) (z d : ℕ) : runPart S z d ⊆ S := filter_subset _ _
lemma self_mem_runPart {S : Finset ℕ} {z : ℕ} (hz : z ∈ S) (d : ℕ) : z ∈ runPart S z d := by
 rw [mem_runPart]
 refine ⟨hz, rfl, fun y hy1 hy2 _ => ?_⟩
 have hyz : y = z := by omega
 rwa [hyz]
lemma runPart_isAP {S : Finset ℕ} {z d : ℕ} (hz : z ∈ S) (hd : 0 < d) : APSet (runPart S z d) := by
 have hne : (runPart S z d).Nonempty := ⟨z, self_mem_runPart hz d⟩
 set a := (runPart S z d).min' hne
 set b := (runPart S z d).max' hne
 have ha : a ∈ runPart S z d := min'_mem _ hne;have hb : b ∈ runPart S z d := max'_mem _ hne;have ham := (mem_runPart S z d a).mp ha;have hbm := (mem_runPart S z d b).mp hb;have haz : a <= z := min'_le _ _ (self_mem_runPart hz d);have hzb : z <= b := le_max' _ _ (self_mem_runPart hz d);obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (le_trans haz hzb)).mp (ham.2.1.trans hbm.2.1.symm)
 refine ⟨a, d, fun n => n <= k, fun _ _ hn hmn => le_trans hmn hn, Nat.zero_le k, ?_⟩
 intro x
 constructor
 . intro hx
   have hxm := (mem_runPart S z d x).mp hx;have hax : a <= x := min'_le _ _ hx;have hxb : x <= b := le_max' _ _ hx;obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hax).mp (ham.2.1.trans hxm.2.1.symm)
   refine ⟨n, ?_, by rw [Nat.mul_comm n d]; omega⟩
   have hnd : n * d <= k * d := by rw [Nat.mul_comm n d, Nat.mul_comm k d]; omega
   exact Nat.le_of_mul_le_mul_right hnd hd
 . rintro ⟨n, hn, rfl⟩
   have hax : a <= a + n * d := Nat.le_add_right _ _
   have hxb : a + n * d <= b := by
     have : n * d <= k * d := Nat.mul_le_mul_right d hn;rw [Nat.mul_comm k d] at this; omega
   have hmod : (a + n * d) % d = z % d := by rw [Nat.add_mul_mod_self_right, ham.2.1]
   rw [mem_runPart]
   refine ⟨?_, hmod, ?_⟩
   . rcases le_total (a + n * d) z with hle | hle
     . exact ham.2.2 (a + n * d) (by omega) (by omega) hmod
     . exact hbm.2.2 (a + n * d) (by omega) (by omega) hmod
   . intro y hy1 hy2 hy3
     rcases le_total y z with hle | hle
     . exact ham.2.2 y (by omega) (by omega) hy3
     . exact hbm.2.2 y (by omega) (by omega) hy3
lemma runPart_eq_of_mem {S : Finset ℕ} {z d w : ℕ} (_hd : 0 < d) (hw : w ∈ runPart S z d) : runPart S w d = runPart S z d := by
 have hwm := (mem_runPart S z d w).mp hw
 ext x
 simp only [mem_runPart]
 constructor
 . rintro ⟨hxS, hxm, hxf⟩
   refine ⟨hxS, hxm.trans hwm.2.1, fun y hy1 hy2 hym => ?_⟩
   by_cases h1 : min z w <= y /\ y <= max z w
   . exact hwm.2.2 y h1.1 h1.2 hym
   . exact hxf y (by omega) (by omega) (hym.trans hwm.2.1.symm)
 . rintro ⟨hxS, hxm, hxf⟩
   refine ⟨hxS, hxm.trans hwm.2.1.symm, fun y hy1 hy2 hym => ?_⟩
   have hymz : y % d = z % d := hym.trans hwm.2.1
   by_cases h1 : min z w <= y /\ y <= max z w
   . exact hwm.2.2 y h1.1 h1.2 hymz
   . exact hxf y (by omega) (by omega) hymz
lemma triple_unique (S T : Finset ℕ) (hAP : APSet (S ∩ T)) (z u v : ℕ) (hzu : z ≠ u) (hadj : ∀ w ∈ S, ¬ (min z u < w /\ w < max z u)) (hvS : v ∈ S) (hvR : v ∉ runPart S z (distNat z u)) (hz : z ∈ S ∩ T) (hu : u ∈ S ∩ T) (hv : v ∈ S ∩ T) : False := by
 obtain ⟨a, d, I, hI, -, hX⟩ := hAP;have hz' := (hX z).mp hz;have hu' := (hX u).mp hu;have hv' := (hX v).mp hv
 obtain ⟨hd, hgap⟩ := ap_gap a d I hI z u hz' hu' hzu (fun n hn hbtw =>
   hadj (a + n * d) (mem_of_mem_inter_left ((hX _).mpr ⟨n, hn, rfl⟩)) hbtw)
 rw [hgap] at hvR;apply hvR;rw [mem_runPart]
 refine ⟨hvS, ?_, ?_⟩
 . obtain ⟨i, -, hzi⟩ := hz'
   obtain ⟨h, -, hvh⟩ := hv';rw [hzi, hvh, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
 . intro y hy1 hy2 hy3
   exact mem_of_mem_inter_left ((hX y).mpr (ap_fill a d hd I hI z v y hz' hv' hy1 hy2 hy3))
lemma exists_adjacent (S : Finset ℕ) (z : ℕ) (hz : z ∈ S) (h2 : 2 <= S.card) : ∃ u, u ∈ S /\ z ≠ u /\ ∀ w ∈ S, ¬ (min z u < w /\ w < max z u) := by
 have hne : (S.erase z).Nonempty := by rw [<- card_pos, card_erase_of_mem hz]; omega
 obtain ⟨u, hu, hmin⟩ := exists_min_image (S.erase z) (fun x => distNat z x) hne;obtain ⟨huz, huS⟩ := Finset.mem_erase.mp hu
 refine ⟨u, huS, fun h => huz h.symm, ?_⟩
 intro w hw hbtw;have hwz : w ≠ z := by intro h; rw [h] at hbtw; omega
 have h3 : distNat z u <= distNat z w := hmin w (Finset.mem_erase.mpr ⟨hwz, hw⟩);unfold distNat at h3; omega
def IsWellInter (N : ℕ) (F : Finset (Finset ℕ)) : Prop := (∀ S ∈ F, S ⊆ Icc 1 N) /\ (∀ S ∈ F, ∀ T ∈ F, S ≠ T -> APSet (S ∩ T))
lemma isWellInter_of_isArithInterSet {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsArithInterSet N F) : IsWellInter N F := by
  obtain ⟨hsub, hpair⟩ := hF
  refine ⟨hsub, fun S hS T hT hST => ?_⟩
  obtain ⟨l, hl, hl'⟩ := hpair (mem_coe.mpr hS) (mem_coe.mpr hT) hST
  exact apSet_of_isAP (S ∩ T) l hl hl'
lemma isWellInter_subset {N : ℕ} {F G : Finset (Finset ℕ)} (hF : IsWellInter N F) (hG : G ⊆ F) : IsWellInter N G := ⟨fun S hS => hF.1 S (hG hS), fun S hS T hT hST => hF.2 S (hG hS) T (hG hT) hST⟩
lemma wellInter_meet {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) {S T : Finset ℕ} (hS : S ∈ F) (hT : T ∈ F) (hST : S ≠ T) : (S ∩ T).Nonempty := by
 obtain ⟨a, d, I, -, hI0, hX⟩ := hF.2 S hS T hT hST;exact ⟨a, (hX a).mpr ⟨0, hI0, by simp⟩⟩
def IsDeltaTriplet (F : Finset (Finset ℕ)) (S : Finset ℕ) (a b c : ℕ) : Prop := a ∈ S /\ b ∈ S /\ c ∈ S /\ a ≠ b /\ a ≠ c /\ b ≠ c /\ ∀ T ∈ F, T ≠ S -> ¬ (a ∈ T /\ b ∈ T /\ c ∈ T)
lemma nu_triplet_fill {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) {S : Finset ℕ} (hS : S ∈ F) {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hnu : ¬ IsDeltaTriplet F S x y z) :
   let g := Nat.gcd (distNat x y) (distNat x z)
   0 < g /\ y ∈ runPart S x g /\ z ∈ runPart S x g /\ ∀ w, min x (min y z) <= w -> w <= max x (max y z) -> w % g = x % g -> w ∈ S := by
 have hex : ∃ T ∈ F, T ≠ S /\ x ∈ T /\ y ∈ T /\ z ∈ T := by
   by_contra h;push Not at h;exact hnu ⟨hx, hy, hz, hxy, hxz, hyz, fun T hTF hTS ⟨h1, h2, h3⟩ => h T hTF hTS h1 h2 h3⟩
 obtain ⟨T, hTF, hTS, hxT, hyT, hzT⟩ := hex;obtain ⟨a, d, I, hI, -, hX⟩ := hF.2 S hS T hTF hTS.symm;have hx' := (hX x).mp (mem_inter.mpr ⟨hx, hxT⟩);have hy' := (hX y).mp (mem_inter.mpr ⟨hy, hyT⟩);have hz' := (hX z).mp (mem_inter.mpr ⟨hz, hzT⟩);obtain ⟨ix, hIx, hxe⟩ := hx';obtain ⟨iy, hIy, hye⟩ := hy';obtain ⟨iz, hIz, hze⟩ := hz'
 have hd : 0 < d := by
   rcases Nat.eq_zero_or_pos d with rfl | h0
   . exfalso; exact hxy (by simp [hxe, hye])
   . exact h0
 have hdxy : d ∣ distNat x y := by
   unfold distNat
   rcases le_total ix iy with hle | hle
   . have hle' : x <= y := by rw [hxe, hye]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
     have : max x y - min x y = (iy - ix) * d := by
       rw [max_eq_right hle', min_eq_left hle', hxe, hye];have : a + iy * d - (a + ix * d) = iy * d - ix * d := by omega
       rw [this, <- Nat.sub_mul]
     rw [this]; exact dvd_mul_left d _
   . have hle' : y <= x := by rw [hxe, hye]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
     have : max x y - min x y = (ix - iy) * d := by
       rw [max_eq_left hle', min_eq_right hle', hxe, hye];have : a + ix * d - (a + iy * d) = ix * d - iy * d := by omega
       rw [this, <- Nat.sub_mul]
     rw [this]; exact dvd_mul_left d _
 have hdxz : d ∣ distNat x z := by
   unfold distNat
   rcases le_total ix iz with hle | hle
   . have hle' : x <= z := by rw [hxe, hze]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
     have : max x z - min x z = (iz - ix) * d := by
       rw [max_eq_right hle', min_eq_left hle', hxe, hze];have : a + iz * d - (a + ix * d) = iz * d - ix * d := by omega
       rw [this, <- Nat.sub_mul]
     rw [this]; exact dvd_mul_left d _
   . have hle' : z <= x := by rw [hxe, hze]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hle) a
     have : max x z - min x z = (ix - iz) * d := by
       rw [max_eq_left hle', min_eq_right hle', hxe, hze];have : a + ix * d - (a + iz * d) = ix * d - iz * d := by omega
       rw [this, <- Nat.sub_mul]
     rw [this]; exact dvd_mul_left d _
 set g := Nat.gcd (distNat x y) (distNat x z)
 have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hxy);have hdg : d ∣ g := Nat.dvd_gcd hdxy hdxz
 have hfill_pair : ∀ u v, (∃ n, I n /\ u = a + n * d) -> (∃ n, I n /\ v = a + n * d) -> ∀ w, min u v <= w -> w <= max u v -> w % g = x % g -> w ∈ S := by
   intro u v hu hv w hw1 hw2 hwg
   have hwd : w % d = x % d := by
     have h1 : w ≡ x [MOD g] := hwg;exact h1.of_dvd hdg
   have hwu : w % d = u % d := by
     obtain ⟨iu, -, hue⟩ := hu;rw [hwd, hxe, hue, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
   exact mem_of_mem_inter_left ((hX w).mpr (ap_fill a d hd I hI u v w hu hv hw1 hw2 hwu))
 have hy_mod : y % g = x % g := by
   have hd1 : g ∣ distNat x y := Nat.gcd_dvd_left _ _;unfold distNat at hd1
   rcases le_total x y with hle | hle
   . rw [max_eq_right hle, min_eq_left hle] at hd1
     exact ((Nat.modEq_iff_dvd' hle).mpr hd1).symm
   . rw [max_eq_left hle, min_eq_right hle] at hd1
     exact (Nat.modEq_iff_dvd' hle).mpr hd1
 have hz_mod : z % g = x % g := by
   have hd2 : g ∣ distNat x z := Nat.gcd_dvd_right _ _;unfold distNat at hd2
   rcases le_total x z with hle | hle
   . rw [max_eq_right hle, min_eq_left hle] at hd2
     exact ((Nat.modEq_iff_dvd' hle).mpr hd2).symm
   . rw [max_eq_left hle, min_eq_right hle] at hd2
     exact (Nat.modEq_iff_dvd' hle).mpr hd2
 refine ⟨hgpos, ?_, ?_, ?_⟩
 . rw [mem_runPart]
   exact ⟨hy, hy_mod, fun w hw1 hw2 hwg => hfill_pair x y ⟨ix, hIx, hxe⟩ ⟨iy, hIy, hye⟩ w hw1 hw2 hwg⟩
 . rw [mem_runPart]
   exact ⟨hz, hz_mod, fun w hw1 hw2 hwg => hfill_pair x z ⟨ix, hIx, hxe⟩ ⟨iz, hIz, hze⟩ w hw1 hw2 hwg⟩
 . intro w hw1 hw2 hwg
   rcases le_total w x with hwx | hxw
   . rcases le_total y z with hyz' | hzy'
     . exact hfill_pair x y ⟨ix, hIx, hxe⟩ ⟨iy, hIy, hye⟩ w (by omega) (by omega) hwg
     . exact hfill_pair x z ⟨ix, hIx, hxe⟩ ⟨iz, hIz, hze⟩ w (by omega) (by omega) hwg
   . rcases le_total y z with hyz' | hzy'
     . exact hfill_pair x z ⟨ix, hIx, hxe⟩ ⟨iz, hIz, hze⟩ w (by omega) (by omega) hwg
     . exact hfill_pair x y ⟨ix, hIx, hxe⟩ ⟨iy, hIy, hye⟩ w (by omega) (by omega) hwg
def reflectSet (N : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun x => N + 1 - x)
lemma reflectSet_involutive {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) : reflectSet N (reflectSet N S) = S := by
 ext x
 simp only [reflectSet, mem_image]
 constructor
 . rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
   have hzI := mem_Icc.mp (hS hz);have : N + 1 - (N + 1 - z) = z := by omega
   rwa [this]
 . intro hx
   have hxI := mem_Icc.mp (hS hx);exact ⟨N + 1 - x, ⟨x, hx, rfl⟩, by omega⟩
lemma reflectSet_inter {N : ℕ} {S T : Finset ℕ} (hS : S ⊆ Icc 1 N) (hT : T ⊆ Icc 1 N) : reflectSet N (S ∩ T) = reflectSet N S ∩ reflectSet N T := by
 ext y
 simp only [reflectSet, mem_inter, mem_image]
 constructor
 . rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
   exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxT, rfl⟩⟩
 . rintro ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩
   have h1I := mem_Icc.mp (hS hx1);have h2I := mem_Icc.mp (hT hx2);have hx : x1 = x2 := by omega
   subst hx;exact ⟨x1, ⟨hx1, hx2⟩, h1⟩
lemma reflectSet_apSet {N : ℕ} {X : Finset ℕ} (hX : X ⊆ Icc 1 N) (hAP : APSet X) : APSet (reflectSet N X) := by
 obtain ⟨a, d, I, hI, hI0, hmem⟩ := hAP;have hne : X.Nonempty := ⟨a, (hmem a).mpr ⟨0, hI0, by simp⟩⟩
 set b := X.max' hne
 have hbX : b ∈ X := max'_mem X hne;obtain ⟨k, hIk, hbk⟩ := (hmem b).mp hbX;have hbI := mem_Icc.mp (hX hbX)
 have hmem_le : ∀ n, I n -> n * d <= k * d := by
   intro n hn;have hxn : a + n * d ∈ X := (hmem _).mpr ⟨n, hn, rfl⟩;have hle : a + n * d <= b := le_max' X _ hxn;omega
 refine ⟨N + 1 - b, d, fun n => n <= k, fun _ _ hn hmn => le_trans hmn hn, Nat.zero_le k, ?_⟩
 intro y;simp only [reflectSet, mem_image]
 constructor
 . rintro ⟨x, hx, rfl⟩
   obtain ⟨n, hIn, rfl⟩ := (hmem x).mp hx;have hnd := hmem_le n hIn
   rcases Nat.eq_zero_or_pos d with rfl | hd
   . refine ⟨0, Nat.zero_le k, ?_⟩
     simp only [Nat.mul_zero, add_zero] at hbk ⊢; rw [hbk]
   . have hnk : n <= k := Nat.le_of_mul_le_mul_right hnd hd
     refine ⟨k - n, Nat.sub_le k n, ?_⟩
     have hxI := mem_Icc.mp (hX ((hmem _).mpr ⟨n, hIn, rfl⟩));have hkn : (k - n) * d = k * d - n * d := Nat.sub_mul k n d;omega
 . rintro ⟨m, hmk, rfl⟩
   refine ⟨a + (k - m) * d, (hmem _).mpr ⟨k - m, hI k (k - m) hIk (Nat.sub_le k m), rfl⟩, ?_⟩
   have hkm : (k - m) * d = k * d - m * d := Nat.sub_mul k m d;have hmd : m * d <= k * d := Nat.mul_le_mul_right d hmk;omega
lemma reflectFamily_wellInter {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) : IsWellInter N (F.image (reflectSet N)) /\ (F.image (reflectSet N)).card = F.card := by
 have hinj : Set.InjOn (reflectSet N) (F : Set (Finset ℕ)) := by
   intro S hS T hT hST;have h1 := reflectSet_involutive (hF.1 S (mem_coe.mp hS));have h2 := reflectSet_involutive (hF.1 T (mem_coe.mp hT));rw [<- h1, hST, h2]
 refine ⟨⟨?_, ?_⟩, card_image_of_injOn hinj⟩
 . intro R hR
   obtain ⟨S, hS, rfl⟩ := mem_image.mp hR;intro y hy;obtain ⟨x, hx, rfl⟩ := mem_image.mp hy;have hxI := mem_Icc.mp (hF.1 S hS hx);exact mem_Icc.mpr ⟨by omega, by omega⟩
 . intro R1 hR1 R2 hR2 hne
   obtain ⟨S1, hS1, rfl⟩ := mem_image.mp hR1;obtain ⟨S2, hS2, rfl⟩ := mem_image.mp hR2;have hS12 : S1 ≠ S2 := fun h => hne (by rw [h])
   rw [<- reflectSet_inter (hF.1 S1 hS1) (hF.1 S2 hS2)];exact reflectSet_apSet (Finset.inter_subset_left.trans (hF.1 S1 hS1)) (hF.2 S1 hS1 S2 hS2 hS12)
lemma lower_bound_maxArithInterCard (N : ℕ) (hN : 3 <= N) : (N - 1) * (N - 2) / 2 <= maxArithInterCard N := by
 let P2 : Finset (Finset ℕ) := (Icc 2 N).powersetCard 2
 let F : Finset (Finset ℕ) := P2.image (fun p => insert 1 p)
 have h1notin : ∀ p ∈ P2, 1 ∉ p := by
   intro p hp h1;have hsub := (mem_powersetCard.mp hp).1;have := (mem_Icc.mp (hsub h1)).1;omega
 have hinj : Set.InjOn (fun p => insert 1 p) (P2 : Set (Finset ℕ)) := by
   intro p hp q hq heq;have hp1 := h1notin p (mem_coe.mp hp);have hq1 := h1notin q (mem_coe.mp hq)
   ext x
   by_cases hx1 : x = 1
   . subst hx1; simp [hp1, hq1]
   . have := Finset.ext_iff.mp heq x
     simpa [mem_insert, hx1] using this
 have hcardF : F.card = (N - 1) * (N - 2) / 2 := by
   rw [card_image_of_injOn hinj, card_powersetCard, Nat.card_Icc];have hsub : N + 1 - 2 = N - 1 := by omega
   have hsub2 : N - 1 - 1 = N - 2 := by omega
   rw [hsub, Nat.choose_two_right, hsub2]
 have hF : IsArithInterSet N F := by
   refine ⟨?_, ?_⟩
   . intro S hS
     obtain ⟨p, hp, rfl⟩ := mem_image.mp hS;intro x hx
     rcases mem_insert.mp hx with rfl | hxp
     . exact mem_Icc.mpr ⟨le_rfl, by omega⟩
     . have := mem_Icc.mp ((mem_powersetCard.mp hp).1 hxp)
       exact mem_Icc.mpr ⟨by omega, this.2⟩
   . intro S hS T hT hST
     obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hS);obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_coe.mp hT);have hpq : p ≠ q := fun h => hST (by rw [h])
     have hpcard : p.card = 2 := (mem_powersetCard.mp hp).2;have hqcard : q.card = 2 := (mem_powersetCard.mp hq).2;have hne : (insert 1 p ∩ insert 1 q).Nonempty := ⟨1, mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
     have hint_eq : insert 1 p ∩ insert 1 q = insert 1 (p ∩ q) := by
       ext x; simp only [mem_inter, mem_insert]; tauto
     have hpq_le : (p ∩ q).card <= 1 := by
       by_contra hgt;push Not at hgt;have hle : (p ∩ q).card <= p.card := card_le_card Finset.inter_subset_left;have heq1 : p ∩ q = p := eq_of_subset_of_card_le Finset.inter_subset_left (by omega);have heq2 : p ∩ q = q := eq_of_subset_of_card_le Finset.inter_subset_right (by omega);exact hpq (heq1.symm.trans heq2)
     have hcard2 : (insert 1 p ∩ insert 1 q).card <= 2 := by
       rw [hint_eq];exact le_trans (card_insert_le _ _) (by omega)
     exact isAP_of_card_le_two _ hne hcard2
 unfold maxArithInterCard;rw [<- hcardF]
 refine le_csSup ?_ ⟨F, hF, rfl⟩
 refine ⟨((Icc 1 N).powerset).card, ?_⟩
 rintro b ⟨G, hG, rfl⟩;exact card_le_card (fun S hS => mem_powerset.mpr (hG.1 S hS))
lemma card_size_le_two {N : ℕ} {F : Finset (Finset ℕ)} (hF : IsWellInter N F) : (F.filter (fun S => S.card <= 2)).card <= N + 3 := by
 let F1 := F.filter (fun S => S.card <= 1)
 let F2 := F.filter (fun S => S.card = 2)
 have hcov : F.filter (fun S => S.card <= 2) ⊆ F1 ∪ F2 := by
   intro S hS;obtain ⟨hSF, hSc⟩ := mem_filter.mp hS
   rcases Nat.le_iff_lt_or_eq.mp hSc with hlt | heq
   . exact mem_union_left _ (mem_filter.mpr ⟨hSF, by omega⟩)
   . exact mem_union_right _ (mem_filter.mpr ⟨hSF, heq⟩)
 have hF1 : F1.card <= 1 := by
   rw [card_le_one];intro S hS T hT;by_contra hne;obtain ⟨hSF, hSc⟩ := mem_filter.mp hS;obtain ⟨hTF, hTc⟩ := mem_filter.mp hT;obtain ⟨x, hx⟩ := wellInter_meet hF hSF hTF hne;have hxS := mem_of_mem_inter_left hx;have hxT := mem_of_mem_inter_right hx
   have hS1 : S = {x} := eq_singleton_iff_unique_mem.mpr ⟨hxS, fun y hy => by
     by_contra hyx;have := one_lt_card.mpr ⟨x, hxS, y, hy, Ne.symm hyx⟩
     omega⟩
   have hT1 : T = {x} := eq_singleton_iff_unique_mem.mpr ⟨hxT, fun y hy => by
     by_contra hyx;have := one_lt_card.mpr ⟨x, hxT, y, hy, Ne.symm hyx⟩
     omega⟩
   exact hne (hS1.trans hT1.symm)
 have hF2 : F2.card <= N + 2 := by
   rcases F2.eq_empty_or_nonempty with hE | ⟨A0, hA0⟩
   . rw [hE]; simp
   obtain ⟨hA0F, hA0c⟩ := mem_filter.mp hA0;obtain ⟨a, b, hab, hA0eq⟩ := card_eq_two.mp hA0c
   by_cases hall_a : ∀ S ∈ F2, a ∈ S
   . have hsub : F2 ⊆ (Icc 1 N).image (fun y => ({a, y} : Finset ℕ)) := by
       intro S hS;obtain ⟨hSF, hSc⟩ := mem_filter.mp hS;have haS := hall_a S hS;have hne' : (S.erase a).Nonempty := by rw [<- card_pos, card_erase_of_mem haS]; omega
       obtain ⟨y, hy⟩ := hne';obtain ⟨hya, hyS⟩ := Finset.mem_erase.mp hy
       have hSeq : S = {a, y} := by
         refine (eq_of_subset_of_card_le ?_ ?_).symm
         . intro z hz
           rcases mem_insert.mp hz with rfl | hz'
           . exact haS
           . rw [mem_singleton.mp hz']; exact hyS
         . rw [card_pair (Ne.symm hya), hSc]
       exact mem_image.mpr ⟨y, hF.1 S hSF hyS, hSeq.symm⟩
     calc F2.card <= ((Icc 1 N).image (fun y => ({a, y} : Finset ℕ))).card :=
           card_le_card hsub
       _ <= (Icc 1 N).card := card_image_le
       _ = N := by rw [Nat.card_Icc]; omega
       _ <= N + 2 := by omega
   . push Not at hall_a
     obtain ⟨A1, hA1, haA1⟩ := hall_a;obtain ⟨hA1F, hA1c⟩ := mem_filter.mp hA1;have hA1ne : A1 ≠ A0 := fun h => haA1 (by rw [h, hA0eq]; simp)
     obtain ⟨u, hu⟩ := wellInter_meet hF hA1F hA0F hA1ne;have huA1 := mem_of_mem_inter_left hu;have huA0 := mem_of_mem_inter_right hu
     have hub : u = b := by
       rw [hA0eq] at huA0
       rcases mem_insert.mp huA0 with rfl | hu'
       . exact absurd huA1 haA1
       . exact mem_singleton.mp hu'
     subst u;have hne1 : (A1.erase b).Nonempty := by rw [<- card_pos, card_erase_of_mem huA1]; omega
     obtain ⟨c, hc⟩ := hne1;obtain ⟨hcb, hcA1⟩ := Finset.mem_erase.mp hc;have hca : c ≠ a := fun h => haA1 (h ▸ hcA1)
     have hA1eq : A1 = {b, c} := by
       refine (eq_of_subset_of_card_le ?_ ?_).symm
       . intro z hz
         rcases mem_insert.mp hz with rfl | hz'
         . exact huA1
         . rw [mem_singleton.mp hz']; exact hcA1
       . rw [card_pair (Ne.symm hcb), hA1c]
     by_cases hall_b : ∀ S ∈ F2, b ∈ S
     . have hsub : F2 ⊆ (Icc 1 N).image (fun y => ({b, y} : Finset ℕ)) := by
         intro S hS;obtain ⟨hSF, hSc⟩ := mem_filter.mp hS;have hbS := hall_b S hS;have hne' : (S.erase b).Nonempty := by rw [<- card_pos, card_erase_of_mem hbS]; omega
         obtain ⟨y, hy⟩ := hne';obtain ⟨hyb, hyS⟩ := Finset.mem_erase.mp hy
         have hSeq : S = {b, y} := by
           refine (eq_of_subset_of_card_le ?_ ?_).symm
           . intro z hz
             rcases mem_insert.mp hz with rfl | hz'
             . exact hbS
             . rw [mem_singleton.mp hz']; exact hyS
           . rw [card_pair (Ne.symm hyb), hSc]
         exact mem_image.mpr ⟨y, hF.1 S hSF hyS, hSeq.symm⟩
       calc F2.card <= ((Icc 1 N).image (fun y => ({b, y} : Finset ℕ))).card :=
             card_le_card hsub
         _ <= (Icc 1 N).card := card_image_le
         _ = N := by rw [Nat.card_Icc]; omega
         _ <= N + 2 := by omega
     . push Not at hall_b
       obtain ⟨A2, hA2, hbA2⟩ := hall_b;obtain ⟨hA2F, hA2c⟩ := mem_filter.mp hA2;have hA2ne0 : A2 ≠ A0 := fun h => hbA2 (by rw [h, hA0eq]; simp)
       have hA2ne1 : A2 ≠ A1 := fun h => hbA2 (by rw [h, hA1eq]; simp)
       obtain ⟨x0, hx0⟩ := wellInter_meet hF hA2F hA0F hA2ne0;obtain ⟨x1, hx1⟩ := wellInter_meet hF hA2F hA1F hA2ne1
       have haA2 : a ∈ A2 := by
         have h0 := mem_of_mem_inter_right hx0;rw [hA0eq] at h0
         rcases mem_insert.mp h0 with rfl | h0'
         . exact mem_of_mem_inter_left hx0
         . rw [mem_singleton.mp h0'] at hx0
           exact absurd (mem_of_mem_inter_left hx0) hbA2
       have hcA2 : c ∈ A2 := by
         have h1 := mem_of_mem_inter_right hx1;rw [hA1eq] at h1
         rcases mem_insert.mp h1 with rfl | h1'
         . exact absurd (mem_of_mem_inter_left hx1) hbA2
         . rw [mem_singleton.mp h1'] at hx1
           exact mem_of_mem_inter_left hx1
       have hA2eq : A2 = {a, c} := by
         refine (eq_of_subset_of_card_le ?_ ?_).symm
         . intro z hz
           rcases mem_insert.mp hz with rfl | hz'
           . exact haA2
           . rw [mem_singleton.mp hz']; exact hcA2
         . rw [card_pair (Ne.symm hca), hA2c]
       have hsub : F2 ⊆ ({A0, A1, A2} : Finset (Finset ℕ)) := by
         intro S hS
         by_cases h0 : S = A0
         . simp [h0]
         by_cases h1 : S = A1
         . simp [h1]
         by_cases h2 : S = A2
         . simp [h2]
         exfalso
         obtain ⟨hSF, hSc⟩ := mem_filter.mp hS;obtain ⟨y0, hy0⟩ := wellInter_meet hF hSF hA0F h0;obtain ⟨y1, hy1⟩ := wellInter_meet hF hSF hA1F h1;obtain ⟨y2, hy2⟩ := wellInter_meet hF hSF hA2F h2;have hy0' : y0 = a \/ y0 = b := by have := mem_of_mem_inter_right hy0; rw [hA0eq] at this; simpa using this
         have hy1' : y1 = b \/ y1 = c := by have := mem_of_mem_inter_right hy1; rw [hA1eq] at this; simpa using this
         have hy2' : y2 = a \/ y2 = c := by have := mem_of_mem_inter_right hy2; rw [hA2eq] at this; simpa using this
         have hm0 := mem_of_mem_inter_left hy0;have hm1 := mem_of_mem_inter_left hy1;have hm2 := mem_of_mem_inter_left hy2
         have hEq : ∀ x y : ℕ, x ∈ S -> y ∈ S -> x ≠ y -> S = {x, y} := by
           intro x y hxS hyS hxy
           refine (eq_of_subset_of_card_le ?_ ?_).symm
           . intro z hz; rcases mem_insert.mp hz with rfl | hz'
             . exact hxS
             . rw [mem_singleton.mp hz']; exact hyS
           . rw [card_pair hxy, hSc]
         rcases hy0' with hy0a | hy0b
         . rcases hy1' with hy1b | hy1c
           . exact h0 ((hEq a b (hy0a ▸ hm0) (hy1b ▸ hm1) hab).trans hA0eq.symm)
           . exact h2 ((hEq a c (hy0a ▸ hm0) (hy1c ▸ hm1) (Ne.symm hca)).trans hA2eq.symm)
         . rcases hy2' with hy2a | hy2c
           . exact h0 ((hEq a b (hy2a ▸ hm2) (hy0b ▸ hm0) hab).trans hA0eq.symm)
           . exact h1 ((hEq b c (hy0b ▸ hm0) (hy2c ▸ hm2) (Ne.symm hcb)).trans hA1eq.symm)
       calc F2.card <= ({A0, A1, A2} : Finset (Finset ℕ)).card := card_le_card hsub
         _ <= 3 := by
           refine le_trans (card_insert_le _ _) ?_
           refine Nat.add_le_add_right (le_trans (card_insert_le _ _) ?_) 1
           simp
         _ <= N + 2 := by
           have h1N : 1 <= N := by
             have haA0 : a ∈ A0 := by rw [hA0eq]; exact Finset.mem_insert_self a {b}
             have := mem_Icc.mp (hF.1 A0 hA0F haA0);omega
           omega
 calc (F.filter (fun S => S.card <= 2)).card
     <= (F1 ∪ F2).card := card_le_card hcov
   _ <= F1.card + F2.card := card_union_le _ _
   _ <= N + 3 := by omega
lemma apSet_canonical {X : Finset ℕ} (hAP : APSet X) (hc : 2 <= X.card) : ∃ d : ℕ, 0 < d /\
     let a := X.min' (card_pos.mp (by omega))
     let b := X.max' (card_pos.mp (by omega))
     a < b /\ d ∣ (b - a) /\
     (∀ x, x ∈ X ↔ a <= x /\ x <= b /\ x % d = a % d) /\
     (X.card - 1) * d = b - a := by
 have hne : X.Nonempty := card_pos.mp (by omega);obtain ⟨a0, d, I, hI, hI0, hX⟩ := hAP
 set a := X.min' hne
 set b := X.max' hne
 have ha : a ∈ X := min'_mem X hne;have hb : b ∈ X := max'_mem X hne
 have hab : a < b := by
   by_contra hle;have heq : a = b := le_antisymm (min'_le X b hb) (by omega)
   have hsub : X ⊆ {a} := fun x hx => mem_singleton.mpr (by
     have h1 := min'_le X x hx;have h2 := le_max' X x hx
     omega)
   have := card_le_card hsub;simp at this; omega
 obtain ⟨ia, hIa, hae⟩ := (hX a).mp ha;obtain ⟨ib, hIb, hbe⟩ := (hX b).mp hb
 have hd : 0 < d := by
   rcases Nat.eq_zero_or_pos d with rfl | h0
   . simp at hae hbe; omega
   . exact h0
 have ha0_eq : a = a0 := by
   have ha0X : a0 ∈ X := (hX a0).mpr ⟨0, hI0, by simp⟩;have h1 : a <= a0 := min'_le X a0 ha0X;omega
 have hiab : ia = 0 := by
   have : ia * d = 0 := by omega
   rcases Nat.mul_eq_zero.mp this with h | h
   . exact h
   . omega
 have hmem_iff : ∀ x, x ∈ X ↔ a <= x /\ x <= b /\ x % d = a % d := by
   intro x
   constructor
   . intro hx
     obtain ⟨ix, -, hxe⟩ := (hX x).mp hx
     refine ⟨min'_le X x hx, le_max' X x hx, ?_⟩
     rw [hxe, ha0_eq, Nat.add_mul_mod_self_right]
   . rintro ⟨h1, h2, h3⟩
     exact (hX x).mpr (ap_fill a0 d hd I hI a b x ⟨ia, hIa, hae⟩ ⟨ib, hIb, hbe⟩ (by omega) (by omega) h3)
 have hba : b - a = ib * d := by omega
 have hcard : X.card = ib + 1 := by
   have hbij : X = (range (ib + 1)).image (fun n => a + n * d) := by
     ext x
     rw [hmem_iff, mem_image]
     constructor
     . rintro ⟨h1, h2, h3⟩
       obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' h1).mp h3.symm;have hnd : n * d <= ib * d := by rw [Nat.mul_comm n d]; omega
       have hnle : n <= ib := Nat.le_of_mul_le_mul_right hnd hd;exact ⟨n, mem_range.mpr (by omega), by rw [Nat.mul_comm n d]; omega⟩
     . rintro ⟨n, hn, rfl⟩
       have hnle : n <= ib := Nat.lt_succ_iff.mp (mem_range.mp hn);have hnd : n * d <= ib * d := Nat.mul_le_mul_right d hnle;exact ⟨Nat.le_add_right _ _, by omega, Nat.add_mul_mod_self_right _ _ _⟩
   rw [hbij, card_image_of_injective _ (fun n1 n2 h =>
     Nat.eq_of_mul_eq_mul_right hd (by omega)), card_range]
 refine ⟨d, hd, hab, ⟨ib, by rw [Nat.mul_comm]; exact hba⟩, hmem_iff, ?_⟩
 rw [hcard]; simp [hba]
lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 <= M) : ∑ d ∈ Icc 1 M, (1 : ℝ) / d <= 1 + Real.log M := by
 induction M with
 | zero => omega
 | succ m ih =>
   rcases Nat.eq_zero_or_pos m with rfl | hm
   . simp
   . have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
       ext x; simp only [mem_Icc, mem_insert]; omega
     rw [hIcc, sum_insert (by simp)];have hm1 : 1 <= m := hm;have hih := ih hm1;have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
     have hstep : (1 : ℝ) / (m + 1 : ℕ) <= Real.log (m + 1 : ℕ) - Real.log m := by
       have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / m by positivity);have h1 : 1 - (((m + 1 : ℕ) : ℝ) / m)⁻¹ = (1 : ℝ) / (m + 1 : ℕ) := by push_cast; field_simp; ring
       rw [h1, Real.log_div (by positivity) (by positivity)] at hlog;exact hlog
     linarith
lemma sum_inv_sq_from_four (M : ℕ) : ∑ d ∈ Icc 4 M, (1 : ℝ) / (d : ℝ) ^ 2 <= 1 / 3 := by
 have h1 : ∑ d ∈ Icc 4 M, (1 : ℝ) / (d : ℝ) ^ 2
     <= ∑ d ∈ Icc 4 M, ((1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ)) := by
   apply sum_le_sum;intro d hd;have hd4 : 4 <= d := (mem_Icc.mp hd).1;have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
   have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
   rw [hdm]
   have hdmpos : (0 : ℝ) < (d : ℝ) - 1 := by
     have : (4 : ℝ) <= (d : ℝ) := by exact_mod_cast hd4
     linarith
   rw [div_sub_div _ _ (ne_of_gt hdmpos) (ne_of_gt hdpos)];have hnum : 1 * (d : ℝ) - ((d : ℝ) - 1) * 1 = 1 := by ring
   rw [hnum];apply one_div_le_one_div_of_le (by positivity);nlinarith
 refine le_trans h1 ?_
 induction M with
 | zero => simp
 | succ m ih =>
   by_cases hm : m < 3
   . have : Icc 4 (m + 1) = ∅ := by
       ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
     rw [this]; norm_num
   . by_cases hm3 : m = 3
     . subst hm3; norm_num
     . have hm4 : 4 <= m := by omega
       have hIcc : Icc 4 (m + 1) = insert (m + 1) (Icc 4 m) := by
         ext x; simp only [mem_Icc, mem_insert]; omega
       have htel : ∀ k : ℕ, ∑ d ∈ Icc 4 (k + 4), ((1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ)) = 1 / 3 - 1 / (k + 4 : ℕ) := by
         intro k
         induction k with
         | zero => norm_num
         | succ j ihj =>
           have hI : Icc 4 (j + 1 + 4) = insert (j + 1 + 4) (Icc 4 (j + 4)) := by
             ext x; simp only [mem_Icc, mem_insert]; omega
           rw [hI, sum_insert (by simp), ihj];have hsub : j + 1 + 4 - 1 = j + 4 := by omega
           rw [hsub]; ring
       have hk : m + 1 = (m - 3) + 4 := by omega
       rw [hk, htel (m - 3)];have hpos : (0 : ℝ) <= 1 / (((m - 3) + 4 : ℕ) : ℝ) := by positivity
       linarith
lemma sum_inv_sq_le_61_36 (M : ℕ) : ∑ d ∈ Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2 <= 61 / 36 := by
 have hsub : Icc 1 M ⊆ {1, 2, 3} ∪ Icc 4 M := by
   intro d hd;have := mem_Icc.mp hd
   by_cases h4 : d <= 3
   . apply mem_union_left; simp; omega
   . apply mem_union_right; exact mem_Icc.mpr ⟨by omega, this.2⟩
 have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Icc 4 M) := by
   rw [Finset.disjoint_left];intro x hx1 hx2;have := (mem_Icc.mp hx2).1;simp at hx1; omega
 calc ∑ d ∈ Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2
     <= ∑ d ∈ ({1, 2, 3} ∪ Icc 4 M), (1 : ℝ) / (d : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
   _ = ∑ d ∈ ({1, 2, 3} : Finset ℕ), (1 : ℝ) / (d : ℝ) ^ 2 + ∑ d ∈ Icc 4 M, (1 : ℝ) / (d : ℝ) ^ 2 := sum_union hdisj
   _ <= (1 + 1 / 4 + 1 / 9) + 1 / 3 := by
       have h123 : ∑ d ∈ ({1, 2, 3} : Finset ℕ), (1 : ℝ) / (d : ℝ) ^ 2 = 1 + 1 / 4 + 1 / 9 := by norm_num
       linarith [h123, sum_inv_sq_from_four M]
   _ = 61 / 36 := by norm_num
lemma sum_inv_sq_from_two (M : ℕ) : ∑ d ∈ Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 2 <= 25 / 36 := by
 by_cases hM : M < 2
 . have : Icc 2 M = ∅ := by
     ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
   rw [this]; norm_num
 . have hI : Icc 1 M = insert 1 (Icc 2 M) := by
     ext x; simp only [mem_Icc, mem_insert]; omega
   have h1 := sum_inv_sq_le_61_36 M;rw [hI, sum_insert (by simp)] at h1;norm_num at h1 ⊢;linarith
lemma sum_inv_sq_tail (K M : ℕ) (hK : 1 <= K) : ∑ d ∈ Icc (K + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 <= 1 / (K : ℝ) := by
 have h1 : ∑ d ∈ Icc (K + 1) M, (1 : ℝ) / (d : ℝ) ^ 2
     <= ∑ d ∈ Icc (K + 1) M, ((1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ)) := by
   apply sum_le_sum;intro d hd;have hdK : K + 1 <= d := (mem_Icc.mp hd).1;have hd2 : 2 <= d := by omega
   have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
   have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
   rw [hdm]
   have hdmpos : (0 : ℝ) < (d : ℝ) - 1 := by
     have : (2 : ℝ) <= (d : ℝ) := by exact_mod_cast hd2
     linarith
   rw [div_sub_div _ _ (ne_of_gt hdmpos) (ne_of_gt hdpos)];have hnum : 1 * (d : ℝ) - ((d : ℝ) - 1) * 1 = 1 := by ring
   rw [hnum];apply one_div_le_one_div_of_le (by positivity);nlinarith
 refine le_trans h1 ?_
 by_cases hM : M < K + 1
 . have : Icc (K + 1) M = ∅ := by
     ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
   rw [this]; simp
 . have htel : ∀ j : ℕ, ∑ d ∈ Icc (K + 1) (j + K + 1), ((1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ)) = 1 / (K : ℝ) - 1 / (j + K + 1 : ℕ) := by
     intro j
     induction j with
     | zero =>
       simp only [zero_add, Finset.Icc_self, sum_singleton, add_tsub_cancel_right]
     | succ t iht =>
       have hI : Icc (K + 1) (t + 1 + K + 1) = insert (t + 1 + K + 1) (Icc (K + 1) (t + K + 1)) := by
         ext x; simp only [mem_Icc, mem_insert]; omega
       rw [hI, sum_insert (by simp), iht];have hsub : t + 1 + K + 1 - 1 = t + K + 1 := by omega
       rw [hsub]; ring
   have hMeq : M = (M - (K + 1)) + K + 1 := by omega
   rw [hMeq, htel (M - (K + 1))];have hpos : (0 : ℝ) <= 1 / ((M - (K + 1) + K + 1 : ℕ) : ℝ) := by positivity
   linarith
lemma card_AP_step_endpoints {N d : ℕ} (hd : 1 <= d) {F : Finset (Finset ℕ)} (hF : IsWellInter N F) (hstep : ∀ S ∈ F, 2 <= S.card /\ APSet S /\ ∀ x ∈ S, ∀ y ∈ S, x % d = y % d /\ (∀ z, min x y <= z -> z <= max x y -> z % d = x % d -> z ∈ S)) {a1 a2 b1 b2 : ℕ} (hend : ∀ S ∈ F, (∃ hne : S.Nonempty, S.min' hne ∈ Icc a1 a2 /\ S.max' hne ∈ Icc b1 b2)) : (F.card : ℝ) <= ((a2 + 1 - a1 : ℕ) / (d : ℝ) + 1) * ((b2 + 1 - b1 : ℕ) / (d : ℝ) + 1) := by
 rcases F.eq_empty_or_nonempty with rfl | ⟨S0, hS0⟩
 . simp; positivity
 obtain ⟨hne0, -, -⟩ := hend S0 hS0
 set r := S0.min' hne0 % d
 have hmod : ∀ S ∈ F, ∀ x ∈ S, x % d = r := by
   intro S hS x hx
   by_cases hSS0 : S = S0
   . subst hSS0
     exact (hstep S hS).2.2 x hx (S.min' hne0) (min'_mem S hne0) |>.1
   . obtain ⟨w, hw⟩ := wellInter_meet hF hS hS0 hSS0
     have h1 := ((hstep S hS).2.2 x hx w (mem_of_mem_inter_left hw)).1;have h2 := ((hstep S0 hS0).2.2 w (mem_of_mem_inter_right hw) (S0.min' hne0) (min'_mem S0 hne0)).1;exact h1.trans h2
 let Aset := (Icc a1 a2).filter (fun x => x % d = r)
 let Bset := (Icc b1 b2).filter (fun x => x % d = r)
 have hcard_cls : ∀ u v : ℕ, (((Icc u v).filter (fun x => x % d = r)).card : ℝ) <= (v + 1 - u : ℕ) / (d : ℝ) + 1 := by
   intro u v
   by_cases huv : v < u
   . have : Icc u v = ∅ := by
       ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
     rw [this]; simp; positivity
   . let K := (v + 1 - u) / d + 1
     have hinj : Set.InjOn (fun x => (x - u) / d) (((Icc u v).filter (fun x => x % d = r)) : Set ℕ) := by
       intro x hx y hy hxy;have hxm := mem_filter.mp (mem_coe.mp hx);have hym := mem_filter.mp (mem_coe.mp hy);have hxI := mem_Icc.mp hxm.1;have hyI := mem_Icc.mp hym.1;have hmx : x % d = y % d := hxm.2.trans hym.2.symm
       have hsub_mod : (x - u) % d = (y - u) % d := by
         have hmeq : x ≡ y [MOD d] := hmx;have h1 : x - u + u = x := Nat.sub_add_cancel hxI.1;have h2 : y - u + u = y := Nat.sub_add_cancel hyI.1;rw [<- h1, <- h2] at hmeq;exact Nat.ModEq.add_right_cancel' u hmeq
       have hdx := Nat.div_add_mod (x - u) d;have hdy := Nat.div_add_mod (y - u) d;have hxy' : (x - u) / d = (y - u) / d := hxy;rw [hxy', hsub_mod] at hdx;omega
     have hmaps : ∀ x ∈ ((Icc u v).filter (fun x => x % d = r)), (x - u) / d ∈ range K := by
       intro x hx;have hxI := mem_Icc.mp (mem_filter.mp hx).1;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
     have hle := card_le_card_of_injOn (fun x => (x - u) / d) (fun x hx => mem_coe.mpr (hmaps x (mem_coe.mp hx))) hinj;rw [card_range] at hle;have hleR : (((Icc u v).filter (fun x => x % d = r)).card : ℝ) <= (K : ℝ) := by exact_mod_cast hle
     have hdiv : (((v + 1 - u) / d : ℕ) : ℝ) <= (v + 1 - u : ℕ) / (d : ℝ) := by
       have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
       rw [le_div_iff₀ hdpos];exact_mod_cast Nat.div_mul_le_self (v + 1 - u) d
     dsimp only [K] at hleR;push_cast at hleR;linarith
 have hmapsF : ∀ S ∈ F, (if h : S.Nonempty then (S.min' h, S.max' h) else (0, 0)) ∈ Aset ×ˢ Bset := by
   intro S hS;obtain ⟨hne, hmin, hmax⟩ := hend S hS;rw [dif_pos hne, mem_product];exact ⟨mem_filter.mpr ⟨hmin, hmod S hS _ (min'_mem S hne)⟩, mem_filter.mpr ⟨hmax, hmod S hS _ (max'_mem S hne)⟩⟩
 have hinjF : Set.InjOn (fun S => if h : S.Nonempty then (S.min' h, S.max' h) else (0, 0)) (F : Set (Finset ℕ)) := by
   intro S hS T hT heq;have hSF := mem_coe.mp hS;have hTF := mem_coe.mp hT;obtain ⟨hneS, -, -⟩ := hend S hSF;obtain ⟨hneT, -, -⟩ := hend T hTF;dsimp only at heq;rw [dif_pos hneS, dif_pos hneT] at heq;have hlo : S.min' hneS = T.min' hneT := congrArg Prod.fst heq;have hhi : S.max' hneS = T.max' hneT := congrArg Prod.snd heq
   ext x
   constructor
   . intro hx
     have h1 := min'_le S x hx;have h2 := le_max' S x hx;have h3 := (hmod S hSF x hx).trans (hmod T hTF (T.min' hneT) (min'_mem T hneT)).symm;exact (hstep T hTF).2.2 (T.min' hneT) (min'_mem T hneT) (T.max' hneT) (max'_mem T hneT) |>.2 x (by omega) (by omega) h3
   . intro hx
     have h1 := min'_le T x hx;have h2 := le_max' T x hx;have h3 := (hmod T hTF x hx).trans (hmod S hSF (S.min' hneS) (min'_mem S hneS)).symm;exact (hstep S hSF).2.2 (S.min' hneS) (min'_mem S hneS) (S.max' hneS) (max'_mem S hneS) |>.2 x (by omega) (by omega) h3
 have hFcard : F.card <= Aset.card * Bset.card := by
   have := card_le_card_of_injOn _ (fun S hS => mem_coe.mpr (hmapsF S (mem_coe.mp hS))) hinjF;rwa [card_product] at this
 have hFR : (F.card : ℝ) <= (Aset.card : ℝ) * (Bset.card : ℝ) := by exact_mod_cast hFcard
 exact le_trans hFR (mul_le_mul (hcard_cls a1 a2) (hcard_cls b1 b2) (Nat.cast_nonneg _) (by positivity))
lemma card_AP_fixed_step {N d : ℕ} (hd : 1 <= d) {F : Finset (Finset ℕ)} (hF : IsWellInter N F) (hstep : ∀ S ∈ F, 2 <= S.card /\ APSet S /\ ∀ x ∈ S, ∀ y ∈ S, x % d = y % d /\ (∀ z, min x y <= z -> z <= max x y -> z % d = x % d -> z ∈ S)) : (F.card : ℝ) <= ((N : ℝ) / (2 * d) + 1) ^ 2 := by
 rcases F.eq_empty_or_nonempty with rfl | hneF
 . simp; positivity
 have hneS : ∀ S ∈ F, S.Nonempty := fun S hS => card_pos.mp (by have := (hstep S hS).1; omega)
 let mins := F.attach.image (fun S => S.1.min' (hneS S.1 S.2))
 let maxs := F.attach.image (fun S => S.1.max' (hneS S.1 S.2))
 have hne_m : mins.Nonempty := by
   obtain ⟨S0, hS0⟩ := hneF;exact ⟨S0.min' (hneS S0 hS0), mem_image.mpr ⟨⟨S0, hS0⟩, mem_attach _ _, rfl⟩⟩
 set c := mins.max' hne_m
 have hc_mem : c ∈ mins := max'_mem _ hne_m;obtain ⟨⟨Sc, hSc⟩, -, hceq⟩ := mem_image.mp hc_mem
 have hcI : 1 <= c /\ c <= N := by
   rw [<- hceq];exact mem_Icc.mp (hF.1 Sc hSc (min'_mem Sc _))
 have hle_c : ∀ S (hS : S ∈ F), S.min' (hneS S hS) <= c := fun S hS =>
   le_max' mins _ (mem_image.mpr ⟨⟨S, hS⟩, mem_attach _ _, rfl⟩)
 have hc_le : ∀ S (hS : S ∈ F), c <= S.max' (hneS S hS) := by
   intro S hS
   by_cases hSSc : S = Sc
   . subst hSSc; rw [<- hceq]; exact min'_le _ _ (max'_mem _ _)
   . obtain ⟨w, hw⟩ := wellInter_meet hF hS hSc hSSc
     have h1 : c <= w := by rw [<- hceq]; exact min'_le Sc w (mem_of_mem_inter_right hw)
     have h2 : w <= S.max' (hneS S hS) := le_max' S w (mem_of_mem_inter_left hw);omega
 have hmod : ∀ S ∈ F, ∀ x ∈ S, x % d = c % d := by
   intro S hS x hx
   by_cases hSSc : S = Sc
   . subst hSSc; rw [<- hceq]
     exact ((hstep S hS).2.2 x hx (S.min' (hneS S hS)) (min'_mem _ _)).1
   . obtain ⟨w, hw⟩ := wellInter_meet hF hS hSc hSSc
     have h1 := ((hstep S hS).2.2 x hx w (mem_of_mem_inter_left hw)).1;have h2 := ((hstep Sc hSc).2.2 w (mem_of_mem_inter_right hw) (Sc.min' (hneS Sc hSc)) (min'_mem _ _)).1;rw [<- hceq]; exact h1.trans h2
 let Aset := (Icc 1 c).filter (fun x => x % d = c % d)
 let Bset := (Icc c N).filter (fun x => x % d = c % d)
 have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hA : (Aset.card : ℝ) <= (c - 1 : ℕ) / (d : ℝ) + 1 := by
   have hinj : Set.InjOn (fun x => (c - x) / d) (Aset : Set ℕ) := by
     intro x hx y hy hxy;have hxm := mem_filter.mp (mem_coe.mp hx);have hym := mem_filter.mp (mem_coe.mp hy);have hxI := mem_Icc.mp hxm.1;have hyI := mem_Icc.mp hym.1;have hdx : d ∣ c - x := (Nat.modEq_iff_dvd' hxI.2).mp hxm.2;have hdy : d ∣ c - y := (Nat.modEq_iff_dvd' hyI.2).mp hym.2;have h1 : (c - x) / d * d = c - x := Nat.div_mul_cancel hdx;have h2 : (c - y) / d * d = c - y := Nat.div_mul_cancel hdy;have hxy' : (c - x) / d = (c - y) / d := hxy;rw [hxy'] at h1;omega
   have hmaps : ∀ x ∈ Aset, (c - x) / d ∈ range ((c - 1) / d + 1) := by
     intro x hx;have hxI := mem_Icc.mp (mem_filter.mp hx).1;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   have hle := card_le_card_of_injOn (fun x => (c - x) / d) (fun x hx => mem_coe.mpr (hmaps x (mem_coe.mp hx))) hinj;rw [card_range] at hle;have hleR : (Aset.card : ℝ) <= ((c - 1) / d : ℕ) + 1 := by exact_mod_cast hle
   have hdiv : (((c - 1) / d : ℕ) : ℝ) <= (c - 1 : ℕ) / (d : ℝ) := by rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self (c - 1) d
   linarith
 have hB : (Bset.card : ℝ) <= (N - c : ℕ) / (d : ℝ) + 1 := by
   have hinj : Set.InjOn (fun x => (x - c) / d) (Bset : Set ℕ) := by
     intro x hx y hy hxy;have hxm := mem_filter.mp (mem_coe.mp hx);have hym := mem_filter.mp (mem_coe.mp hy);have hxI := mem_Icc.mp hxm.1;have hyI := mem_Icc.mp hym.1;have hdx : d ∣ x - c := (Nat.modEq_iff_dvd' hxI.1).mp hxm.2.symm;have hdy : d ∣ y - c := (Nat.modEq_iff_dvd' hyI.1).mp hym.2.symm;have h1 : (x - c) / d * d = x - c := Nat.div_mul_cancel hdx;have h2 : (y - c) / d * d = y - c := Nat.div_mul_cancel hdy;have hxy' : (x - c) / d = (y - c) / d := hxy;rw [hxy'] at h1;omega
   have hmaps : ∀ x ∈ Bset, (x - c) / d ∈ range ((N - c) / d + 1) := by
     intro x hx;have hxI := mem_Icc.mp (mem_filter.mp hx).1;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   have hle := card_le_card_of_injOn (fun x => (x - c) / d) (fun x hx => mem_coe.mpr (hmaps x (mem_coe.mp hx))) hinj;rw [card_range] at hle;have hleR : (Bset.card : ℝ) <= ((N - c) / d : ℕ) + 1 := by exact_mod_cast hle
   have hdiv : (((N - c) / d : ℕ) : ℝ) <= (N - c : ℕ) / (d : ℝ) := by rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self (N - c) d
   linarith
 have hmapsF : ∀ S ∈ F, (if h : S.Nonempty then (S.min' h, S.max' h) else (0, 0)) ∈ Aset ×ˢ Bset := by
   intro S hS;have hne := hneS S hS;rw [dif_pos hne, mem_product];exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 S hS (min'_mem S hne))).1, hle_c S hS⟩, hmod S hS _ (min'_mem S hne)⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hc_le S hS, (mem_Icc.mp (hF.1 S hS (max'_mem S hne))).2⟩, hmod S hS _ (max'_mem S hne)⟩⟩
 have hinjF : Set.InjOn (fun S => if h : S.Nonempty then (S.min' h, S.max' h) else (0, 0)) (F : Set (Finset ℕ)) := by
   intro S hS T hT heq;have hSF := mem_coe.mp hS;have hTF := mem_coe.mp hT;have hneS' := hneS S hSF;have hneT' := hneS T hTF;dsimp only at heq;rw [dif_pos hneS', dif_pos hneT'] at heq;have hlo : S.min' hneS' = T.min' hneT' := congrArg Prod.fst heq;have hhi : S.max' hneS' = T.max' hneT' := congrArg Prod.snd heq
   ext x
   constructor
   . intro hx
     have h1 := min'_le S x hx;have h2 := le_max' S x hx;have h3 := (hmod S hSF x hx).trans (hmod T hTF (T.min' hneT') (min'_mem T hneT')).symm;exact (hstep T hTF).2.2 (T.min' hneT') (min'_mem T hneT') (T.max' hneT') (max'_mem T hneT') |>.2 x (by omega) (by omega) h3
   . intro hx
     have h1 := min'_le T x hx;have h2 := le_max' T x hx;have h3 := (hmod T hTF x hx).trans (hmod S hSF (S.min' hneS') (min'_mem S hneS')).symm;exact (hstep S hSF).2.2 (S.min' hneS') (min'_mem S hneS') (S.max' hneS') (max'_mem S hneS') |>.2 x (by omega) (by omega) h3
 have hFcard : F.card <= Aset.card * Bset.card := by
   have := card_le_card_of_injOn _ (fun S hS => mem_coe.mpr (hmapsF S (mem_coe.mp hS))) hinjF;rwa [card_product] at this
 have hFR : (F.card : ℝ) <= ((c - 1 : ℕ) / (d : ℝ) + 1) * ((N - c : ℕ) / (d : ℝ) + 1) := le_trans (by exact_mod_cast hFcard) (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity))
 have hsum : ((c - 1 : ℕ) : ℝ) + ((N - c : ℕ) : ℝ) <= (N : ℝ) := by
   have : (c - 1) + (N - c) <= N := by omega
   exact_mod_cast this
 have hamgm : (((c - 1 : ℕ) : ℝ) / d + 1) * (((N - c : ℕ) : ℝ) / d + 1) <= (((N : ℝ) / (2 * d) + 1)) ^ 2 := by
   set u := ((c - 1 : ℕ) : ℝ) / d + 1
   set v := ((N - c : ℕ) : ℝ) / d + 1
   have huv : u + v <= (N : ℝ) / d + 2 := by
     dsimp only [u, v];have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hdpos);rw [add_div] at hdiv; linarith
   have hsq : u * v <= ((u + v) / 2) ^ 2 := by nlinarith [sq_nonneg (u - v)]
   have havg : (u + v) / 2 <= (N : ℝ) / (2 * d) + 1 := by
     have : ((N : ℝ) / d + 2) / 2 = (N : ℝ) / (2 * d) + 1 := by ring
     linarith
   have huv0 : 0 <= (u + v) / 2 := by dsimp only [u, v]; positivity
   nlinarith
 exact le_trans hFR hamgm
lemma card_AP_all {N : ℕ} (hN : 2 <= N) {F FAP : Finset (Finset ℕ)} (hF : IsWellInter N F) (hFAP_sub : FAP ⊆ F) (hFAP : ∀ S ∈ FAP, 3 <= S.card /\ APSet S) : (FAP.card : ℝ) <= (61 / 144 : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * Real.log N + 2 * N := by
 have hstep_ex : ∀ S : {S // S ∈ FAP}, ∃ d : ℕ, 1 <= d /\ d <= N / 2 /\ ∀ x ∈ S.1, ∀ y ∈ S.1, x % d = y % d /\ (∀ z, min x y <= z -> z <= max x y -> z % d = x % d -> z ∈ S.1) := by
   rintro ⟨S, hS⟩;have hSF : S ∈ F := hFAP_sub hS;obtain ⟨h3, hAP⟩ := hFAP S hS;obtain ⟨d, hd, hab, -, hmem, hcard_d⟩ := apSet_canonical hAP (by omega);have hne : S.Nonempty := card_pos.mp (by omega);have hmin1 := (mem_Icc.mp (hF.1 S hSF (min'_mem S hne))).1;have hmaxN := (mem_Icc.mp (hF.1 S hSF (max'_mem S hne))).2
   have hd_le : d <= N / 2 := by
     have h2d : 2 * d <= (S.card - 1) * d := Nat.mul_le_mul_right d (by omega);have hba : S.max' hne - S.min' hne <= N := by omega
     omega
   refine ⟨d, hd, hd_le, fun x hx y hy => ?_⟩
   have hxm := (hmem x).mp hx;have hym := (hmem y).mp hy
   refine ⟨hxm.2.2.trans hym.2.2.symm, fun z hz1 hz2 hzm => (hmem z).mpr ?_⟩
   exact ⟨by omega, by omega, hzm.trans hxm.2.2⟩
 choose dS' hdS' using hstep_ex
 classical
 let dS : Finset ℕ -> ℕ := fun S => if h : S ∈ FAP then dS' ⟨S, h⟩ else 0
 have hdS : ∀ S (hS : S ∈ FAP), 1 <= dS S /\ dS S <= N / 2 /\ ∀ x ∈ S, ∀ y ∈ S, x % dS S = y % dS S /\ (∀ z, min x y <= z -> z <= max x y -> z % dS S = x % dS S -> z ∈ S) := by
   intro S hS
   simpa [dS, dif_pos hS] using hdS' ⟨S, hS⟩
 have hcov : FAP ⊆ (Icc 1 (N / 2)).biUnion (fun d => FAP.filter (fun S => dS S = d)) := by
   intro S hS;obtain ⟨h1, h2, -⟩ := hdS S hS;exact mem_biUnion.mpr ⟨dS S, mem_Icc.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨hS, rfl⟩⟩
 have hcard_le : (FAP.card : ℝ) <= ∑ d ∈ Icc 1 (N / 2), ((FAP.filter (fun S => dS S = d)).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
 have hterm : ∀ d ∈ Icc 1 (N / 2), ((FAP.filter (fun S => dS S = d)).card : ℝ) <= ((N : ℝ) / (2 * d) + 1) ^ 2 := by
   intro d hd;have hd1 : 1 <= d := (mem_Icc.mp hd).1
   refine card_AP_fixed_step hd1 (isWellInter_subset hF (fun S hS =>
     hFAP_sub (mem_filter.mp hS).1)) ?_
   intro S hS;obtain ⟨hSFAP, hdeq⟩ := mem_filter.mp hS;obtain ⟨h3, hAP⟩ := hFAP S hSFAP
   refine ⟨by omega, hAP, ?_⟩
   rw [<- hdeq];exact (hdS S hSFAP).2.2
 have hsum1 : (FAP.card : ℝ) <= ∑ d ∈ Icc 1 (N / 2), ((N : ℝ) / (2 * d) + 1) ^ 2 := le_trans hcard_le (sum_le_sum hterm)
 have hexpand : ∑ d ∈ Icc 1 (N / 2), ((N : ℝ) / (2 * d) + 1) ^ 2 = ((N : ℝ) ^ 2 / 4) * (∑ d ∈ Icc 1 (N / 2), (1 : ℝ) / (d : ℝ) ^ 2) + (N : ℝ) * (∑ d ∈ Icc 1 (N / 2), (1 : ℝ) / (d : ℝ)) + ((Icc 1 (N / 2)).card : ℝ) := by
   rw [mul_sum, mul_sum, <- sum_add_distrib];have hc : ((Icc 1 (N / 2)).card : ℝ) = ∑ _d ∈ Icc 1 (N / 2), (1 : ℝ) := by simp
   rw [hc, <- sum_add_distrib];apply sum_congr rfl;intro d hd;have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hd).1; omega : d ≠ 0)
   field_simp; ring
 rw [hexpand] at hsum1;have h1 := sum_inv_sq_le_61_36 (N / 2);have hN2pos : 1 <= N / 2 := by omega
 have h2 := harmonic_le_one_add_log (N / 2) hN2pos
 have hlog : Real.log ((N / 2 : ℕ) : ℝ) <= Real.log (N : ℝ) := by
   apply Real.log_le_log (by exact_mod_cast hN2pos);exact_mod_cast Nat.div_le_self N 2
 have h3 : ((Icc 1 (N / 2)).card : ℝ) <= (N : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N / 2 + 1 - 1 <= N)
 have hN0 : (0 : ℝ) <= (N : ℝ) := Nat.cast_nonneg N
 have h1' : ((N : ℝ) ^ 2 / 4) * (∑ d ∈ Icc 1 (N / 2), (1 : ℝ) / (d : ℝ) ^ 2) <= (61 / 144 : ℝ) * (N : ℝ) ^ 2 := by
   have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) <= (N : ℝ) ^ 2 / 4 by positivity);linarith
 have h2' : (N : ℝ) * (∑ d ∈ Icc 1 (N / 2), (1 : ℝ) / (d : ℝ)) <= (N : ℝ) * (1 + Real.log (N : ℝ)) := by exact mul_le_mul_of_nonneg_left (le_trans h2 (by linarith)) hN0
 linarith
lemma card_divisors_pow_four_le {m : ℕ} (hm : 1 <= m) : m.divisors.card ^ 4 <= 19680 * m := by
 have hm0 : m ≠ 0 := by omega
 rw [Nat.card_divisors hm0];have hfac_eq : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := (Nat.prod_factorization_pow_eq_self hm0).symm
 have hge16 : ∀ p e : ℕ, 16 <= p -> (e + 1) ^ 4 <= p ^ e := by
   intro p e hp
   refine le_trans ?_ (Nat.pow_le_pow_left hp e)
   induction e with
   | zero => norm_num
   | succ k ih =>
     have h1 : (k + 1 + 1) <= 2 * (k + 1) := by omega
     have h2 : (k + 1 + 1) ^ 4 <= (2 * (k + 1)) ^ 4 := Nat.pow_le_pow_left h1 4;have h3 : (2 * (k + 1)) ^ 4 = 16 * (k + 1) ^ 4 := by ring
     calc (k + 1 + 1) ^ 4 <= 16 * (k + 1) ^ 4 := by omega
       _ <= 16 * 16 ^ k := Nat.mul_le_mul_left 16 ih
       _ = 16 ^ (k + 1) := by ring
 have h2 : ∀ e : ℕ, (e + 1) ^ 4 <= 41 * 2 ^ e := by
   intro e
   induction e with
   | zero => norm_num
   | succ k ih =>
     by_cases hk : k < 5
     . interval_cases k <;> norm_num
     . have h1 : (k + 2) ^ 4 <= 2 * (k + 1) ^ 4 := by
         have hk5 : (5 : ℤ) <= (k : ℤ) := by exact_mod_cast (by omega : 5 <= k)
         have hZ : ((k : ℤ) + 2) ^ 4 <= 2 * ((k : ℤ) + 1) ^ 4 := by
           have hk0 : (0 : ℤ) <= (k : ℤ) := by omega
           have hsq : 0 <= ((k : ℤ) - 5) * ((k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 + 13 * (k : ℤ) + 41) := mul_nonneg (by linarith) (by positivity);linarith
         exact_mod_cast hZ
       calc (k + 1 + 1) ^ 4 <= 2 * (k + 1) ^ 4 := h1
         _ <= 2 * (41 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
         _ = 41 * 2 ^ (k + 1) := by ring
 have h3 : ∀ e : ℕ, (e + 1) ^ 4 <= 10 * 3 ^ e := by
   intro e
   induction e with
   | zero => norm_num
   | succ k ih =>
     by_cases hk : k < 3
     . interval_cases k <;> norm_num
     . have h1 : (k + 2) ^ 4 <= 3 * (k + 1) ^ 4 := by
         have hk3 : (3 : ℤ) <= (k : ℤ) := by exact_mod_cast (by omega : 3 <= k)
         have hZ : ((k : ℤ) + 2) ^ 4 <= 3 * ((k : ℤ) + 1) ^ 4 := by
           have hk0 : (0 : ℤ) <= (k : ℤ) := by omega
           have hsq : 0 <= ((k : ℤ) - 3) * (2 * (k : ℤ) ^ 3 + 10 * (k : ℤ) ^ 2 + 24 * (k : ℤ) + 52) := mul_nonneg (by linarith) (by positivity);linarith
         exact_mod_cast hZ
       calc (k + 1 + 1) ^ 4 <= 3 * (k + 1) ^ 4 := h1
         _ <= 3 * (10 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
         _ = 10 * 3 ^ (k + 1) := by ring
 have h5 : ∀ e : ℕ, (e + 1) ^ 4 <= 4 * 5 ^ e := by
   intro e
   induction e with
   | zero => norm_num
   | succ k ih =>
     by_cases hk : k < 2
     . interval_cases k <;> norm_num
     . have h1 : (k + 2) ^ 4 <= 5 * (k + 1) ^ 4 := by
         have hk2 : 2 <= k := by omega
         nlinarith [sq_nonneg k]
       calc (k + 1 + 1) ^ 4 <= 5 * (k + 1) ^ 4 := h1
         _ <= 5 * (4 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
         _ = 4 * 5 ^ (k + 1) := by ring
 have h7 : ∀ e : ℕ, (e + 1) ^ 4 <= 3 * 7 ^ e := by
   intro e
   induction e with
   | zero => norm_num
   | succ k ih =>
     by_cases hk : k < 1
     . interval_cases k; norm_num
     . have h1 : (k + 2) ^ 4 <= 7 * (k + 1) ^ 4 := by
         have hk1 : 1 <= k := by omega
         nlinarith [sq_nonneg k]
       calc (k + 1 + 1) ^ 4 <= 7 * (k + 1) ^ 4 := h1
         _ <= 7 * (3 * 7 ^ k) := Nat.mul_le_mul_left 7 ih
         _ = 3 * 7 ^ (k + 1) := by ring
 have h11 : ∀ e : ℕ, (e + 1) ^ 4 <= 2 * 11 ^ e := by
   intro e
   induction e with
   | zero => norm_num
   | succ k ih =>
     by_cases hk : k < 1
     . interval_cases k; norm_num
     . have h1 : (k + 2) ^ 4 <= 11 * (k + 1) ^ 4 := by
         have hk1 : 1 <= k := by omega
         nlinarith [sq_nonneg k]
       calc (k + 1 + 1) ^ 4 <= 11 * (k + 1) ^ 4 := h1
         _ <= 11 * (2 * 11 ^ k) := Nat.mul_le_mul_left 11 ih
         _ = 2 * 11 ^ (k + 1) := by ring
 have h13 : ∀ e : ℕ, (e + 1) ^ 4 <= 2 * 13 ^ e := by
   intro e
   induction e with
   | zero => norm_num
   | succ k ih =>
     by_cases hk : k < 1
     . interval_cases k; norm_num
     . have h1 : (k + 2) ^ 4 <= 13 * (k + 1) ^ 4 := by
         have hk1 : 1 <= k := by omega
         nlinarith [sq_nonneg k]
       calc (k + 1 + 1) ^ 4 <= 13 * (k + 1) ^ 4 := h1
         _ <= 13 * (2 * 13 ^ k) := Nat.mul_le_mul_left 13 ih
         _ = 2 * 13 ^ (k + 1) := by ring
 let C : ℕ -> ℕ := fun p =>
   if p = 2 then 41 else if p = 3 then 10 else if p = 5 then 4
   else if p = 7 then 3 else if p = 11 then 2 else if p = 13 then 2 else 1
 have hterm : ∀ p ∈ m.primeFactors, (m.factorization p + 1) ^ 4 <= C p * p ^ (m.factorization p) := by
   intro p hp;have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
   by_cases hp16 : 16 <= p
   . have hC : C p = 1 := by
       dsimp only [C]; split_ifs <;> omega
     rw [hC, one_mul]; exact hge16 p _ hp16
   . have hlt : p < 16 := by omega
     interval_cases p
     . exact absurd hpr (by decide)
     . exact absurd hpr (by decide)
     . simpa [C] using h2 (m.factorization 2)
     . simpa [C] using h3 (m.factorization 3)
     . exact absurd hpr (by decide)
     . simpa [C] using h5 (m.factorization 5)
     . exact absurd hpr (by decide)
     . simpa [C] using h7 (m.factorization 7)
     . exact absurd hpr (by decide)
     . exact absurd hpr (by decide)
     . exact absurd hpr (by decide)
     . simpa [C] using h11 (m.factorization 11)
     . exact absurd hpr (by decide)
     . simpa [C] using h13 (m.factorization 13)
     . exact absurd hpr (by decide)
     . exact absurd hpr (by decide)
 have hprod : (∏ p ∈ m.primeFactors, (m.factorization p + 1)) ^ 4 <= (∏ p ∈ m.primeFactors, C p) * (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) := by
   rw [<- prod_pow, <- prod_mul_distrib];exact prod_le_prod' hterm
 rw [<- hfac_eq] at hprod
 have hCprod : ∏ p ∈ m.primeFactors, C p <= 19680 := by
   let Ssmall : Finset ℕ := {2, 3, 5, 7, 11, 13}
   have h1 : ∏ p ∈ m.primeFactors, C p = ∏ p ∈ m.primeFactors ∩ Ssmall, C p := by
     symm
     refine prod_subset Finset.inter_subset_left ?_
     intro p hp hnot;have hpS : p ∉ Ssmall := fun h => hnot (mem_inter.mpr ⟨hp, h⟩)
     dsimp only [Ssmall] at hpS;dsimp only [C];simp only [mem_insert, mem_singleton, not_or] at hpS;simp [hpS]
   rw [h1]
   have h2 : ∏ p ∈ m.primeFactors ∩ Ssmall, C p <= ∏ p ∈ Ssmall, C p := prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right (fun p _ _ => by
       dsimp only [C]; split_ifs <;> omega)
   exact le_trans h2 (by decide)
 exact le_trans hprod (Nat.mul_le_mul_right m hCprod)
lemma card_divisors_sq_le_sqrt {m : ℕ} (hm : 1 <= m) : ((m.divisors.card : ℝ) ^ 2) <= 141 * Real.sqrt (m : ℝ) := by
 have h4 : ((m.divisors.card : ℝ) ^ 4) <= 19680 * (m : ℝ) := by exact_mod_cast card_divisors_pow_four_le hm
 have hsq : ((m.divisors.card : ℝ) ^ 2) ^ 2 <= (141 * Real.sqrt (m : ℝ)) ^ 2 := by
   rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)];have h1 : ((m.divisors.card : ℝ) ^ 2) ^ 2 = (m.divisors.card : ℝ) ^ 4 := by ring
   rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
 have hnn : 0 <= 141 * Real.sqrt (m : ℝ) := by positivity
 nlinarith [sq_nonneg ((m.divisors.card : ℝ) ^ 2 - 141 * Real.sqrt (m : ℝ))]
lemma primorial_le_four_pow : ∀ k : ℕ, ∏ p ∈ (Icc 1 k).filter Nat.Prime, p <= 4 ^ k := by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
   by_cases hk2 : k <= 2
   . interval_cases k <;> decide
   . rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
     . have h2m : 2 * m = m + m := by ring
       have hm0 : 1 <= m := by omega
       have hnotp : ¬ Nat.Prime (m + m) := by
         intro hp;have h2dvd : 2 ∣ m + m := ⟨m, by omega⟩
         rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
       have heq : (Icc 1 (m + m)).filter Nat.Prime = (Icc 1 (m + m - 1)).filter Nat.Prime := by
         ext p
         simp only [mem_filter, mem_Icc]
         constructor
         . rintro ⟨⟨h1, h2⟩, hp⟩
           have hne : p ≠ m + m := fun h => hnotp (h ▸ hp)
           exact ⟨⟨h1, by omega⟩, hp⟩
         . rintro ⟨⟨h1, h2⟩, hp⟩
           exact ⟨⟨h1, by omega⟩, hp⟩
       rw [heq]
       calc ∏ p ∈ (Icc 1 (m + m - 1)).filter Nat.Prime, p
           <= 4 ^ (m + m - 1) := ih (m + m - 1) (by omega)
         _ <= 4 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
     . have hm1 : 1 <= m := by omega
       let S1 := (Icc 1 (m + 1)).filter Nat.Prime
       let S2 := (Icc (m + 2) (2 * m + 1)).filter Nat.Prime
       have hunion : (Icc 1 (2 * m + 1)).filter Nat.Prime = S1 ∪ S2 := by
         ext p
         simp only [S1, S2, mem_union, mem_filter, mem_Icc]
         constructor
         . rintro ⟨⟨h1, h2⟩, hp⟩
           by_cases hpm : p <= m + 1
           . left; exact ⟨⟨h1, hpm⟩, hp⟩
           . right; exact ⟨⟨by omega, h2⟩, hp⟩
         . rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
       have hdisj : Disjoint S1 S2 := by
         rw [Finset.disjoint_left];intro p h1 h2;have := (mem_Icc.mp (mem_filter.mp h1).1).2;have := (mem_Icc.mp (mem_filter.mp h2).1).1;omega
       rw [hunion, prod_union hdisj];have hS1 : ∏ p ∈ S1, p <= 4 ^ (m + 1) := ih (m + 1) (by omega)
       have hS2_dvd : (∏ p ∈ S2, p) ∣ Nat.choose (2 * m + 1) m := by
         refine prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) ?_
         intro p hp;obtain ⟨hpI, hpr⟩ := mem_filter.mp hp;obtain ⟨hpm1, hpm2⟩ := mem_Icc.mp hpI;have hfact := Nat.choose_mul_factorial_mul_factorial (show m <= 2 * m + 1 by omega);have hsub : 2 * m + 1 - m = m + 1 := by omega
         rw [hsub] at hfact;have hdvd_top : p ∣ Nat.factorial (2 * m + 1) := hpr.dvd_factorial.mpr hpm2;rw [<- hfact] at hdvd_top
         have hndvd1 : ¬ p ∣ Nat.factorial m := fun h => by
           have := hpr.dvd_factorial.mp h; omega
         have hndvd2 : ¬ p ∣ Nat.factorial (m + 1) := fun h => by
           have := hpr.dvd_factorial.mp h; omega
         rcases hpr.dvd_mul.mp hdvd_top with h1 | h2
         . rcases hpr.dvd_mul.mp h1 with h3 | h4
           . exact h3
           . exact absurd h4 hndvd1
         . exact absurd h2 hndvd2
       have hchoose_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega);have hS2_le : ∏ p ∈ S2, p <= Nat.choose (2 * m + 1) m := Nat.le_of_dvd hchoose_pos hS2_dvd
       have hchoose_le : Nat.choose (2 * m + 1) m <= 4 ^ m := by
         have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
           have := Nat.choose_symm (show m <= 2 * m + 1 by omega);have hsub : 2 * m + 1 - m = m + 1 := by omega
           rw [hsub] at this; exact this.symm
         have hsum := Nat.sum_range_choose (2 * m + 1)
         have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) <= ∑ i ∈ range (2 * m + 1 + 1), Nat.choose (2 * m + 1) i := by
           have hsub2 : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 1 + 1) := by
             intro x hx;simp only [mem_insert, mem_singleton] at hx;rw [mem_range]; omega
           have hle := sum_le_sum_of_subset hsub2 (f := fun i => Nat.choose (2 * m + 1) i);rw [sum_pair (by omega)] at hle;exact hle
         rw [hsum, <- hsym] at hpair;have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; ring
         omega
       calc (∏ p ∈ S1, p) * (∏ p ∈ S2, p)
           <= 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hS1 (le_trans hS2_le hchoose_le)
         _ = 4 ^ (2 * m + 1) := by rw [<- pow_add]; congr 1; omega
lemma totient_div_ge_inv_card_primeFactors {Q : ℕ} (hQ : 1 <= Q) : (1 : ℝ) / (Q.primeFactors.card + 1 : ℕ) <= (Q.totient : ℝ) / (Q : ℝ) := by
 have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
 have htot_R : (Q.totient : ℝ) = (Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := by
   have hq := Nat.totient_eq_mul_prod_factors Q;have hR := congrArg (Rat.cast (K := ℝ)) hq
   simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using hR
 rw [htot_R, mul_div_cancel_left₀ _ hQ0]
 let ps := Q.primeFactors.sort (· <= ·)
 have hlen : ps.length = Q.primeFactors.card := length_sort _;have hnodup : ps.Nodup := Q.primeFactors.sort_nodup (· <= ·);have hsorted : ps.Pairwise (· < ·) := ((Q.primeFactors.pairwise_sort (· <= ·)).and hnodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
 have hmem : ∀ p ∈ ps, p.Prime := fun p hp =>
   Nat.prime_of_mem_primeFactors ((mem_sort (· <= ·)).mp hp)
 have hprod_eq : ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) = (ps.map (fun p : ℕ => (1 : ℝ) - (p : ℝ)⁻¹)).prod := by
   have htf : ps.toFinset = Q.primeFactors := by
     ext x; simp [ps]
   rw [<- htf, List.prod_toFinset _ hnodup]
 rw [hprod_eq, <- hlen]
 have hgen : ∀ (l : List ℕ) (a : ℕ), 2 <= a -> l.Pairwise (· < ·) -> (∀ x ∈ l, a <= x) -> ((a - 1 : ℕ) : ℝ) / ((a - 1 + l.length : ℕ) : ℝ) <= (l.map (fun p : ℕ => (1 : ℝ) - (p : ℝ)⁻¹)).prod := by
   intro l
   induction l with
   | nil =>
     intro a ha _ _;simp only [List.length_nil, add_zero, List.map_nil, List.prod_nil];have ha1 : ((a - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : a - 1 ≠ 0)
     rw [div_self ha1]
   | cons x xs ih =>
     intro a ha hsort hge;have hax : a <= x := hge x List.mem_cons_self;have hxs_sort : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
     have hxs_ge : ∀ y ∈ xs, a + 1 <= y := fun y hy => by
       have hxy : x < y := (List.pairwise_cons.mp hsort).1 y hy;omega
     have hih := ih (a + 1) (by omega) hxs_sort hxs_ge;simp only [List.map_cons, List.prod_cons, List.length_cons]
     have h1x : (1 : ℝ) - (a : ℝ)⁻¹ <= 1 - (x : ℝ)⁻¹ := by
       have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
       have hle : (a : ℝ) <= (x : ℝ) := by exact_mod_cast hax
       have := inv_anti₀ hapos hle;linarith
     have h1a_eq : (1 : ℝ) - (a : ℝ)⁻¹ = ((a - 1 : ℕ) : ℝ) / (a : ℝ) := by
       have hapos : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
       rw [Nat.cast_sub (by omega)]; field_simp; ring
     have hih_nn : 0 <= (xs.map (fun p : ℕ => (1 : ℝ) - (p : ℝ)⁻¹)).prod := by
       apply List.prod_nonneg;intro r hr;obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr;have hy1 : (1 : ℝ) <= (y : ℝ) := by exact_mod_cast (by have := hxs_ge y hy; omega : 1 <= y)
       have : (y : ℝ)⁻¹ <= 1 := inv_le_one_of_one_le₀ hy1;linarith
     have hsub1 : a + 1 - 1 = a := by omega
     have hsub2 : a + xs.length = a - 1 + (xs.length + 1) := by omega
     rw [hsub1, hsub2] at hih
     have hmul : ((a - 1 : ℕ) : ℝ) / (a : ℝ) * ((a : ℝ) / ((a - 1 + (xs.length + 1) : ℕ) : ℝ)) <= (1 - (x : ℝ)⁻¹) * (xs.map (fun p : ℕ => (1 : ℝ) - (p : ℝ)⁻¹)).prod := by
       refine mul_le_mul (h1a_eq ▸ h1x) hih (by positivity) ?_
       have hx1 : (1 : ℝ) <= (x : ℝ) := by exact_mod_cast (by omega : 1 <= x)
       have : (x : ℝ)⁻¹ <= 1 := inv_le_one_of_one_le₀ hx1;linarith
     have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
     have hsimp : ((a - 1 : ℕ) : ℝ) / (a : ℝ) * ((a : ℝ) / ((a - 1 + (xs.length + 1) : ℕ) : ℝ)) = ((a - 1 : ℕ) : ℝ) / ((a - 1 + (xs.length + 1) : ℕ) : ℝ) := by field_simp
     linarith
 have hres := hgen ps 2 le_rfl hsorted (fun p hp => (hmem p hp).two_le);have h21 : (2 - 1 : ℕ) = 1 := rfl;have h22 : 2 - 1 + ps.length = ps.length + 1 := by omega
 simpa [h21, h22] using hres
lemma card_primeFactors_le_log2 {b : ℕ} (hb : 1 <= b) : b.primeFactors.card <= Nat.log 2 b := by
 have hpow : 2 ^ b.primeFactors.card <= b := by
   calc 2 ^ b.primeFactors.card
       = ∏ _p ∈ b.primeFactors, 2 := by simp
     _ <= ∏ p ∈ b.primeFactors, p := prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
     _ <= b := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)
 exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow
lemma card_coprime_block {Q : ℕ} (hQ : 1 <= Q) (u : ℕ) : ((Ioc u (u + Q)).filter (fun q => Nat.Coprime q Q)).card = Q.totient := by
 rw [Nat.totient_eq_card_coprime]
 refine card_bij (fun q _ => q % Q) ?_ ?_ ?_
 . intro q hq
   obtain ⟨-, hcop⟩ := mem_filter.mp hq
   refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt q (by omega)), ?_⟩
   rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, <- Nat.gcd_rec, Nat.gcd_comm];exact hcop.gcd_eq_one
 . intro q1 hq1 q2 hq2 hmod
   have h1 := mem_Ioc.mp (mem_filter.mp hq1).1;have h2 := mem_Ioc.mp (mem_filter.mp hq2).1;have hmod' : q1 % Q = q2 % Q := hmod;have hd1 := Nat.div_add_mod q1 Q;have hd2 := Nat.div_add_mod q2 Q
   have hqeq : q1 / Q = q2 / Q := by
     by_contra hne
     rcases lt_or_gt_of_ne hne with h | h
     . have : Q * (q1 / Q + 1) <= Q * (q2 / Q) := Nat.mul_le_mul_left Q h
       rw [mul_add, mul_one] at this; omega
     . have : Q * (q2 / Q + 1) <= Q * (q1 / Q) := Nat.mul_le_mul_left Q h
       rw [mul_add, mul_one] at this; omega
   rw [hqeq, hmod'] at hd1;omega
 . intro r hr
   obtain ⟨hrR, hcop⟩ := mem_filter.mp hr;have hrlt : r < Q := mem_range.mp hrR
   let q := u + 1 + ((r + Q - (u + 1) % Q) % Q)
   have hqI : q ∈ Ioc u (u + Q) := by
     refine mem_Ioc.mpr ⟨by omega, ?_⟩
     have hlt : (r + Q - (u + 1) % Q) % Q < Q := Nat.mod_lt _ (by omega);omega
   have hqmod : q % Q = r := by
     have h1 : (u + 1) % Q < Q := Nat.mod_lt _ (by omega);have h2 : (u + 1) % Q + (r + Q - (u + 1) % Q) = r + Q := by omega
     dsimp only [q];rw [Nat.add_mod (u + 1), Nat.mod_mod, Nat.add_mod_mod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
   refine ⟨q, mem_filter.mpr ⟨hqI, ?_⟩, hqmod⟩
   rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hqmod, Nat.gcd_comm];exact hcop.gcd_eq_one
lemma card_coprime_Ioc_bounds {Q : ℕ} (hQ : 1 <= Q) (U V : ℕ) (hUV : U <= V) : ((V - U) / Q) * Q.totient <= ((Ioc U V).filter (fun q => Nat.Coprime q Q)).card /\ ((Ioc U V).filter (fun q => Nat.Coprime q Q)).card <= ((V - U) / Q + 1) * Q.totient := by
 let k := (V - U) / Q
 have hk1 : U + k * Q <= V := by have := Nat.div_mul_le_self (V - U) Q; dsimp only [k]; omega
 have hk2 : V <= U + (k + 1) * Q := by
   have hlt : V - U < (k + 1) * Q := by
     have := Nat.lt_div_mul_add (a := V - U) (b := Q) (by omega);dsimp only [k]; rw [add_mul, one_mul]; exact this
   omega
 have hsum_blocks : ∀ m : ℕ, ((Ioc U (U + m * Q)).filter (fun q => Nat.Coprime q Q)).card = m * Q.totient := by
   intro m
   induction m with
   | zero => simp
   | succ j ih =>
     have hunion : Ioc U (U + (j + 1) * Q) = Ioc U (U + j * Q) ∪ Ioc (U + j * Q) (U + j * Q + Q) := by
       ext x; simp only [mem_Ioc, mem_union]
       have heq : U + (j + 1) * Q = U + j * Q + Q := by ring
       rw [heq]; omega
     have hdisj : Disjoint (Ioc U (U + j * Q)) (Ioc (U + j * Q) (U + j * Q + Q)) := by
       rw [Finset.disjoint_left];intro x h1 h2;have := (mem_Ioc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
     rw [hunion, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), ih, card_coprime_block hQ];ring
 constructor
 . rw [<- hsum_blocks k]
   exact card_le_card (filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hk1))
 . rw [<- hsum_blocks (k + 1)]
   exact card_le_card (filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hk2))
lemma card_coprime_div_p_le {Q p U V : ℕ} (hQ : 1 <= Q) (hp : p.Prime) (hUV : U <= V) : ((((Ioc U V).filter (fun q => Nat.Coprime q Q)).filter (fun q => p ∣ q)).card : ℝ) <= (((V - U : ℕ) : ℝ) / ((p : ℝ) * (Q : ℝ)) + 2) * (Q.totient : ℝ) := by
 let Sj := (Ioc U V).filter (fun q => Nat.Coprime q Q)
 have hppos : 0 < p := hp.pos
 have hmaps : ∀ q ∈ Sj.filter (fun q => p ∣ q), q / p ∈ (Ioc (U / p) (V / p)).filter (fun q' => Nat.Coprime q' Q) := by
   intro q hq;obtain ⟨hqSj, hpq⟩ := mem_filter.mp hq;obtain ⟨hqI, hcopQj⟩ := mem_filter.mp hqSj;obtain ⟨hUq, hqV⟩ := mem_Ioc.mp hqI;have hqp : p * (q / p) = q := Nat.mul_div_cancel' hpq
   refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
   . exact (Nat.div_lt_iff_lt_mul hppos).mpr (by rw [Nat.mul_comm]; omega)
   . exact Nat.div_le_div_right hqV
   . exact hcopQj.coprime_dvd_left (Nat.div_dvd_of_dvd hpq)
 have hinj : Set.InjOn (fun q => q / p) ((Sj.filter (fun q => p ∣ q)) : Set ℕ) := by
   intro q1 hq1 q2 hq2 heq;have hp1 := (mem_filter.mp (mem_coe.mp hq1)).2;have hp2 := (mem_filter.mp (mem_coe.mp hq2)).2;have h1 := Nat.mul_div_cancel' hp1;have h2 := Nat.mul_div_cancel' hp2;have heq' : q1 / p = q2 / p := heq;rw [<- h1, <- h2, heq']
 have hcard_le := card_le_card_of_injOn (fun q => q / p) (fun q hq => mem_coe.mpr (hmaps q (mem_coe.mp hq))) hinj;have hub := (card_coprime_Ioc_bounds hQ (U / p) (V / p) (Nat.div_le_div_right hUV)).2;have hleR : ((Sj.filter (fun q => p ∣ q)).card : ℝ) <= ((((V / p - U / p) / Q : ℕ) : ℝ) + 1) * (Q.totient : ℝ) := by exact_mod_cast le_trans hcard_le hub
 have hsub_le : V / p - U / p <= (V - U) / p + 1 := by
   have h1 := Nat.div_add_mod U p;have h2 := Nat.div_add_mod V p;have h4 : U % p < p := Nat.mod_lt U hppos;have h5 : V % p < p := Nat.mod_lt V hppos;have h7 : p * (V / p - U / p) <= (V - U) + p := by rw [Nat.mul_sub_left_distrib]; omega
   have h8 : V / p - U / p <= ((V - U) + p) / p := (Nat.le_div_iff_mul_le hppos).mpr (by rw [Nat.mul_comm]; exact h7);rwa [Nat.add_div_right (V - U) hppos] at h8
 have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
 have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
 have hdiv1 : (((V / p - U / p) / Q : ℕ) : ℝ) <= (((V - U : ℕ) : ℝ) / (p : ℝ) + 1) / (Q : ℝ) := by
   calc (((V / p - U / p) / Q : ℕ) : ℝ)
       <= ((V / p - U / p : ℕ) : ℝ) / (Q : ℝ) := by rw [le_div_iff₀ hQposR]; exact_mod_cast Nat.div_mul_le_self _ _
     _ <= ((((V - U) / p + 1 : ℕ) : ℝ)) / (Q : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hsub_le) (le_of_lt hQposR)
     _ <= (((V - U : ℕ) : ℝ) / (p : ℝ) + 1) / (Q : ℝ) := by
         apply div_le_div_of_nonneg_right _ (le_of_lt hQposR);push_cast;have : (((V - U) / p : ℕ) : ℝ) <= ((V - U : ℕ) : ℝ) / (p : ℝ) := by rw [le_div_iff₀ hpposR]; exact_mod_cast Nat.div_mul_le_self (V - U) p
         linarith
 have hQge1 : (1 : ℝ) / (Q : ℝ) <= 1 := by rw [div_le_one hQposR]; exact_mod_cast hQ
 have hcoeff : (((V / p - U / p) / Q : ℕ) : ℝ) + 1 <= ((V - U : ℕ) : ℝ) / ((p : ℝ) * (Q : ℝ)) + 2 := by
   have hrew : (((V - U : ℕ) : ℝ) / (p : ℝ) + 1) / (Q : ℝ) = ((V - U : ℕ) : ℝ) / ((p : ℝ) * (Q : ℝ)) + 1 / (Q : ℝ) := by field_simp
   linarith
 exact le_trans hleR (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))
lemma card_coprime_Ioc_ge_eventually : ∀ᶠ N : ℕ in atTop, ∀ (b U V : ℕ), 1 <= b -> b <= N -> U < V -> N <= (V - U) ^ 6 -> ((V - U : ℕ) : ℝ) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (((Ioc U V).filter (fun q => Nat.Coprime q b)).card : ℝ) := by
 have hlog_ge : ∀ K : ℕ, ∀ᶠ N : ℕ in atTop, K <= Nat.log 2 N /\ 1 <= N := fun K =>
   Filter.eventually_atTop.mpr ⟨2 ^ K, fun N hN =>
     ⟨(Nat.le_log_iff_pow_le (by norm_num) (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hN))).mpr hN, le_trans (Nat.one_le_pow K 2 (by norm_num)) hN⟩⟩
 filter_upwards [hlog_ge (2 ^ 68)] with N hN b U V hb1 hbN hUV hW6
 set L := Nat.log 2 N
 have hN_pos : 0 < N := by omega
 have hL_ge68 : 2 ^ 68 <= L := hN.1
 have hL_ge : 4096 <= L := by
   have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
   rw [h4096];exact le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 12 <= 68)) hL_ge68
 have hN_le_pow : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
 set W := V - U
 have hW_pos : 1 <= W := by omega
 have hL_small : 8 * (L + 1) <= 2 ^ (L / 24) := by
   have hlin : ∀ k : ℕ, 170 <= k -> 8 * (24 * k + 24) <= 2 ^ k := by
     intro k hk
     induction k with
     | zero => omega
     | succ j ih =>
       by_cases hj : j < 170
       . have hj169 : j = 169 := by omega
         subst hj169; norm_num
       . have hih := ih (by omega)
         have : 8 * (24 * (j + 1) + 24) <= 2 * (8 * (24 * j + 24)) := by omega
         calc 8 * (24 * (j + 1) + 24) <= 2 * (8 * (24 * j + 24)) := this
           _ <= 2 * 2 ^ j := Nat.mul_le_mul_left 2 hih
           _ = 2 ^ (j + 1) := by ring
   have hdiv : 170 <= L / 24 := by omega
   have h1 := hlin (L / 24) hdiv;have h2 : L + 1 <= 24 * (L / 24) + 24 := by omega
   omega
 have hW_pow : 2 ^ (L / 6) <= W := by
   by_contra hlt;push Not at hlt;have h1 : W ^ 6 < (2 ^ (L / 6)) ^ 6 := Nat.pow_lt_pow_left hlt (by norm_num);have h2 : (2 ^ (L / 6)) ^ 6 = 2 ^ (6 * (L / 6)) := by rw [<- pow_mul, mul_comm]
   have h3 : 2 ^ (6 * (L / 6)) <= 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega);have h4 : 2 ^ L <= N := Nat.pow_log_le_self 2 (by omega);omega
 let ps := b.primeFactors.sort (· <= ·)
 let r := ps.length
 have hr_le : r <= L := by
   have h1 : r = b.primeFactors.card := length_sort _;rw [h1];exact le_trans (card_primeFactors_le_log2 hb1) (Nat.log_mono_right hbN)
 have hps_prime : ∀ i : Fin r, (ps.get i).Prime := fun i =>
   Nat.prime_of_mem_primeFactors ((mem_sort (· <= ·)).mp (List.get_mem ps i))
 have hps_nodup : ps.Nodup := b.primeFactors.sort_nodup (· <= ·);have hps_sorted : ps.Pairwise (· < ·) := ((b.primeFactors.pairwise_sort (· <= ·)).and hps_nodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
 let Q : ℕ -> ℕ := fun j => (ps.take j).prod
 have hQ_pos : ∀ j, 1 <= Q j := by
   intro j;dsimp only [Q]
   have hpos : ∀ x ∈ ps.take j, 1 <= x := fun x hx =>
     (Nat.prime_of_mem_primeFactors ((mem_sort (· <= ·)).mp (List.mem_of_mem_take hx))).one_le
   exact Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (fun h => by have := hpos 0 h; omega))
 have hQ_dvd : ∀ j, Q j ∣ b := by
   intro j;dsimp only [Q]
   have hsub : (ps.take j).toFinset ⊆ b.primeFactors := by
     intro p hp;exact (mem_sort (· <= ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
   have hnd : (ps.take j).Nodup := hps_nodup.take;have hpeq : (ps.take j).prod = ∏ p ∈ (ps.take j).toFinset, p := by simpa using (List.prod_toFinset (id : ℕ -> ℕ) hnd).symm
   rw [hpeq];exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd b)
 have hQ_pf : ∀ j, (Q j).primeFactors.card <= L := fun j =>
   le_trans (card_primeFactors_le_log2 (hQ_pos j)) (Nat.log_mono_right (le_trans (Nat.le_of_dvd (by omega) (hQ_dvd j)) hbN))
 let T : ℕ := W / (8 * (L + 1))
 have hT_ge : 1 <= T := by
   have h1 : 8 * (L + 1) <= W := le_trans hL_small (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW_pow);exact (Nat.one_le_div_iff (by omega)).mpr h1
 let goodJ := (range (r + 1)).filter (fun j => Q j <= T)
 have h0good : 0 ∈ goodJ := mem_filter.mpr ⟨mem_range.mpr (by omega), by
   dsimp only [Q]; simp; exact hT_ge⟩
 set j := goodJ.max' ⟨0, h0good⟩
 have hj_mem : j ∈ goodJ := max'_mem _ _;have hj_le_r : j <= r := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj_mem).1);have hQj_le : Q j <= T := (mem_filter.mp hj_mem).2;have hQj_mul : Q j * (8 * (L + 1)) <= W := le_trans (Nat.mul_le_mul_right _ hQj_le) (Nat.div_mul_le_self W (8 * (L + 1)))
 have htot_j : (1 : ℝ) / ((L + 1 : ℕ) : ℝ) <= ((Q j).totient : ℝ) / ((Q j : ℕ) : ℝ) := by
   refine le_trans ?_ (totient_div_ge_inv_card_primeFactors (hQ_pos j))
   apply one_div_le_one_div_of_le (by positivity);exact_mod_cast Nat.add_le_add_right (hQ_pf j) 1
 by_cases hjr : j = r
 . have hcop_eq : ∀ q, Nat.Coprime q b ↔ Nat.Coprime q (Q j) := by
     intro q
     constructor
     . intro h; exact h.coprime_dvd_right (hQ_dvd j)
     . intro h
       rw [Nat.coprime_iff_gcd_eq_one];by_contra hne;obtain ⟨p, hpr, hpdvd⟩ := Nat.exists_prime_and_dvd hne;have hpq : p ∣ q := dvd_trans hpdvd (Nat.gcd_dvd_left q b);have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right q b);have hpmem : p ∈ ps := (mem_sort (· <= ·)).mpr (Nat.mem_primeFactors.mpr ⟨hpr, hpb, by omega⟩)
       have hpQj : p ∣ Q j := by
         dsimp only [Q]; rw [hjr, List.take_length];exact List.dvd_prod hpmem
       exact hpr.not_dvd_one (h ▸ Nat.dvd_gcd hpq hpQj)
   have hfeq : (Ioc U V).filter (fun q => Nat.Coprime q b) = (Ioc U V).filter (fun q => Nat.Coprime q (Q j)) := by
     ext q; simp only [mem_filter, hcop_eq]
   rw [hfeq];have hlb := (card_coprime_Ioc_bounds (hQ_pos j) U V (by omega)).1;have hlbR : (((W / Q j : ℕ) : ℝ) * ((Q j).totient : ℝ)) <= (((Ioc U V).filter (fun q => Nat.Coprime q (Q j))).card : ℝ) := by exact_mod_cast hlb
   have hWQ : (W : ℝ) / (2 * (Q j : ℝ)) <= ((W / Q j : ℕ) : ℝ) := by
     have hQj_posR : (0 : ℝ) < (Q j : ℝ) := by exact_mod_cast hQ_pos j
     have h8 : 2 * Q j <= W := by nlinarith
     have hdiv_ge : (W : ℝ) / (Q j : ℝ) - 1 <= ((W / Q j : ℕ) : ℝ) := by
       have hlt : W < (W / Q j + 1) * Q j := by
         have := Nat.lt_div_mul_add (a := W) (b := Q j) (hQ_pos j);rw [add_mul, one_mul]; exact this
       have hltR : (W : ℝ) < (((W / Q j : ℕ) : ℝ) + 1) * (Q j : ℝ) := by exact_mod_cast hlt
       rw [sub_le_iff_le_add, div_le_iff₀ hQj_posR];linarith
     have hhalf : (1 : ℝ) <= (W : ℝ) / (2 * (Q j : ℝ)) := by
       rw [le_div_iff₀ (by positivity)];have : (2 * (Q j : ℝ)) <= (W : ℝ) := by exact_mod_cast h8
       linarith
     have h2eq : (W : ℝ) / (Q j : ℝ) = 2 * ((W : ℝ) / (2 * (Q j : ℝ))) := by ring
     linarith
   have hQj_posR : (0 : ℝ) < (Q j : ℝ) := by exact_mod_cast hQ_pos j
   have htot_mul : (Q j : ℝ) / ((L + 1 : ℕ) : ℝ) <= ((Q j).totient : ℝ) := by
     have := (le_div_iff₀ hQj_posR).mp htot_j;linarith [show (1 : ℝ) / ((L + 1 : ℕ) : ℝ) * (Q j : ℝ) = (Q j : ℝ) / ((L + 1 : ℕ) : ℝ) by ring]
   calc ((W : ℕ) : ℝ) / (4 * ((L + 1 : ℕ) : ℝ))
       <= ((W : ℕ) : ℝ) / (2 * ((L + 1 : ℕ) : ℝ)) := by
         apply div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by positivity);linarith [show (0 : ℝ) < ((L + 1 : ℕ) : ℝ) by positivity]
     _ = ((W : ℝ) / (2 * (Q j : ℝ))) * ((Q j : ℝ) / ((L + 1 : ℕ) : ℝ)) := by field_simp
     _ <= ((W / Q j : ℕ) : ℝ) * ((Q j).totient : ℝ) := mul_le_mul hWQ htot_mul (by positivity) (by positivity)
     _ <= (((Ioc U V).filter (fun q => Nat.Coprime q (Q j))).card : ℝ) := hlbR
 . have hj_lt : j < r := by omega
   have hQj1_gt : T < Q (j + 1) := by
     by_contra hle;push Not at hle;have hmem : j + 1 ∈ goodJ := mem_filter.mpr ⟨mem_range.mpr (by omega), hle⟩;have := le_max' goodJ (j + 1) hmem;omega
   set P := ps.get ⟨j, hj_lt⟩
   have hP_prime : P.Prime := hps_prime ⟨j, hj_lt⟩
   have hQj1_le_prim : Q (j + 1) <= ∏ p ∈ (Icc 1 P).filter Nat.Prime, p := by
     dsimp only [Q];have hnd : (ps.take (j + 1)).Nodup := hps_nodup.take;have hpeq : (ps.take (j + 1)).prod = ∏ p ∈ (ps.take (j + 1)).toFinset, p := by simpa using (List.prod_toFinset (id : ℕ -> ℕ) hnd).symm
     rw [hpeq]
     refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_le)
     intro p hp;have hpmem : p ∈ ps.take (j + 1) := List.mem_toFinset.mp hp;obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hpmem
     have hidx_j : idx.1 <= j := by
       have hlen_le : (ps.take (j + 1)).length <= j + 1 := List.length_take_le _ _;have h1 := idx.2;omega
     have hp_eq : p = ps.get ⟨idx.1, by omega⟩ := by rw [<- hidx_eq]; simp [List.get_eq_getElem]
     have hp_le_P : p <= P := by
       rw [hp_eq]
       rcases Nat.eq_or_lt_of_le hidx_j with heq | hlt
       . have hfin : (⟨idx.1, by omega⟩ : Fin r) = ⟨j, hj_lt⟩ := Fin.ext heq
         rw [hfin]
       . exact le_of_lt (List.pairwise_iff_get.mp hps_sorted ⟨idx.1, by omega⟩ ⟨j, hj_lt⟩ hlt)
     have hpr := hps_prime ⟨idx.1, by omega⟩;rw [<- hp_eq] at hpr;exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hp_le_P⟩, hpr⟩
   have h4P_gt : T < 4 ^ P := lt_of_lt_of_le hQj1_gt (le_trans hQj1_le_prim (primorial_le_four_pow P))
   have hT_pow : 2 ^ (L / 8) <= T := by
     have h1 : 2 ^ (L / 8) * (8 * (L + 1)) <= 2 ^ (L / 8) * 2 ^ (L / 24) := Nat.mul_le_mul_left _ hL_small;have h2 : 2 ^ (L / 8) * 2 ^ (L / 24) = 2 ^ (L / 8 + L / 24) := (pow_add _ _ _).symm;have h3 : 2 ^ (L / 8 + L / 24) <= 2 ^ (L / 6) := Nat.pow_le_pow_right (by norm_num) (by omega);exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 (le_trans (h2 ▸ h3) hW_pow))
   have hP_ge : L / 16 <= P := by
     have h1 : 2 ^ (L / 8) < 2 ^ (2 * P) := by
       have h4 : 4 ^ P = 2 ^ (2 * P) := by rw [pow_mul]; norm_num
       omega
     have h2 : L / 8 < 2 * P := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1;omega
   have hP_ge64 : 2 ^ 64 <= P := by
     have h16 : 16 * 2 ^ 64 = 2 ^ 68 := by
       have : (16 : ℕ) = 2 ^ 4 := by norm_num
       rw [this, <- pow_add]
     omega
   set m := r - j
   have hPm_le : P ^ m <= N := by
     have hdrop_len : (ps.drop j).length = m := by simp [m, r]
     have hgeP : ∀ x ∈ ps.drop j, P <= x := by
       intro x hx;obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hx;have hxj : x = ps.get ⟨j + idx.1, by have := idx.2; simp at this; omega⟩ := by rw [<- hidx_eq]; simp [List.get_eq_getElem]
       rw [hxj]
       rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
       . simp [h0]; rfl
       . exact le_of_lt (List.pairwise_iff_get.mp hps_sorted ⟨j, hj_lt⟩ ⟨j + idx.1, by have := idx.2; simp at this; omega⟩ (by simp; omega))
     have h1 : P ^ m <= (ps.drop j).prod := by
       rw [<- hdrop_len]
       have hpow_list : ∀ l : List ℕ, (∀ x ∈ l, P <= x) -> P ^ l.length <= l.prod := by
         intro l
         induction l with
         | nil => intro _; simp
         | cons x xs ih =>
           intro h;simp only [List.length_cons, pow_succ', List.prod_cons];exact Nat.mul_le_mul (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
       exact hpow_list (ps.drop j) hgeP
     have hnd : (ps.drop j).Nodup := hps_nodup.drop
     have hsub : (ps.drop j).toFinset ⊆ b.primeFactors := by
       intro p hp;exact (mem_sort (· <= ·)).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hp))
     have h2 : (ps.drop j).prod ∣ b := by
       have hpeq : (ps.drop j).prod = ∏ p ∈ (ps.drop j).toFinset, p := by simpa using (List.prod_toFinset (id : ℕ -> ℕ) hnd).symm
       rw [hpeq];exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd b)
     exact le_trans h1 (le_trans (Nat.le_of_dvd (by omega) h2) hbN)
   have h4m_le_P : 4 * m <= P := by
     have hpow1 : 2 ^ (64 * m) <= N := by
       calc 2 ^ (64 * m) = (2 ^ 64) ^ m := by rw [pow_mul]
         _ <= P ^ m := Nat.pow_le_pow_left hP_ge64 m
         _ <= N := hPm_le
     have hlt : 2 ^ (64 * m) < 2 ^ (L + 1) := lt_of_le_of_lt hpow1 hN_le_pow
     have h64m : 64 * m <= L := by
       have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt;omega
     omega
   let Sj := (Ioc U V).filter (fun q => Nat.Coprime q (Q j))
   let remPrimes := (ps.drop j).toFinset
   have hrem_card : remPrimes.card = m := by
     rw [List.toFinset_card_of_nodup hps_nodup.drop];simp [m, r]
   have hrem_geP : ∀ p ∈ remPrimes, P <= p /\ p.Prime := by
     intro p hp;have hpm := List.mem_toFinset.mp hp;obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hpm;have hxj : p = ps.get ⟨j + idx.1, by have := idx.2; simp at this; omega⟩ := by rw [<- hidx_eq]; simp [List.get_eq_getElem]
     refine ⟨?_, hxj ▸ hps_prime ⟨j + idx.1, by have := idx.2; simp at this; omega⟩⟩
     rw [hxj]
     rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
     . simp [h0]; rfl
     . exact le_of_lt (List.pairwise_iff_get.mp hps_sorted ⟨j, hj_lt⟩ ⟨j + idx.1, by have := idx.2; simp at this; omega⟩ (by simp; omega))
   have hrem_cop_Qj : ∀ p ∈ remPrimes, Nat.Coprime p (Q j) := by
     intro p hp;have ⟨hPlep, hpr⟩ := hrem_geP p hp
     refine hpr.coprime_iff_not_dvd.mpr ?_
     intro hdvd;have hnd : (ps.take j).Nodup := hps_nodup.take
     have hmem_take : p ∈ ps.take j := by
       dsimp only [Q] at hdvd;have hpeq : (ps.take j).prod = ∏ q ∈ (ps.take j).toFinset, q := by simpa using (List.prod_toFinset (id : ℕ -> ℕ) hnd).symm
       have h1 := (hpr.prime.dvd_finsetProd_iff id).mp (hpeq ▸ hdvd);obtain ⟨q, hq, hpq⟩ := h1;have hqm := List.mem_toFinset.mp hq;have hqpr := Nat.prime_of_mem_primeFactors ((mem_sort (· <= ·)).mp (List.mem_of_mem_take hqm));have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq;rwa [heq]
     obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hmem_take
     have hidx_lt : idx.1 < j := by
       have hlen_le : (ps.take j).length <= j := List.length_take_le _ _;have := idx.2;omega
     have hpeq : p = ps.get ⟨idx.1, by omega⟩ := by rw [<- hidx_eq]; simp [List.get_eq_getElem]
     have hplt : p < P := by
       rw [hpeq];exact List.pairwise_iff_get.mp hps_sorted ⟨idx.1, by omega⟩ ⟨j, hj_lt⟩ hidx_lt
     omega
   have hcov_bad : Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b)) ⊆ remPrimes.biUnion (fun p => Sj.filter (fun q => p ∣ q)) := by
     intro q hq;obtain ⟨hqSj, hqnot⟩ := Finset.mem_sdiff.mp hq;obtain ⟨hqI, hcopQj⟩ := mem_filter.mp hqSj;have hncopb : ¬ Nat.Coprime q b := fun hc => hqnot (mem_filter.mpr ⟨hqI, hc⟩)
     rw [Nat.coprime_iff_gcd_eq_one] at hncopb;obtain ⟨p, hpr, hpdvd⟩ := Nat.exists_prime_and_dvd hncopb;have hpq : p ∣ q := dvd_trans hpdvd (Nat.gcd_dvd_left q b);have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right q b);have hpm : p ∈ ps := (mem_sort (· <= ·)).mpr (Nat.mem_primeFactors.mpr ⟨hpr, hpb, by omega⟩)
     have hnot_take : p ∉ ps.take j := by
       intro hmem;have hpQj : p ∣ Q j := List.dvd_prod hmem;exact hpr.not_dvd_one (hcopQj ▸ Nat.dvd_gcd hpq hpQj)
     have hmem_drop : p ∈ ps.drop j := by
       have hsp : ps.take j ++ ps.drop j = ps := List.take_append_drop j ps;rw [<- hsp, List.mem_append] at hpm
       rcases hpm with h | h
       . exact absurd h hnot_take
       . exact h
     exact mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hmem_drop, mem_filter.mpr ⟨hqSj, hpq⟩⟩
   have hbad_p : ∀ p ∈ remPrimes, ((Sj.filter (fun q => p ∣ q)).card : ℝ) <= ((W : ℝ) / ((p : ℝ) * (Q j : ℝ)) + 2) * ((Q j).totient : ℝ) := fun p hp =>
     card_coprime_div_p_le (hQ_pos j) (hrem_geP p hp).2 (by omega)
   have hbad_total : ((Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))).card : ℝ) <= ((m : ℝ) / (P : ℝ) * ((W : ℝ) / (Q j : ℝ)) + 2 * (m : ℝ)) * ((Q j).totient : ℝ) := by
     have h1 : ((Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))).card : ℝ) <= ∑ p ∈ remPrimes, ((Sj.filter (fun q => p ∣ q)).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov_bad) card_biUnion_le
     refine le_trans h1 ?_
     have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_prime.pos
     have hQj_posR : (0 : ℝ) < (Q j : ℝ) := by exact_mod_cast hQ_pos j
     have h2 : ∑ p ∈ remPrimes, ((Sj.filter (fun q => p ∣ q)).card : ℝ) <= ∑ _p ∈ remPrimes, ((W : ℝ) / ((P : ℝ) * (Q j : ℝ)) + 2) * ((Q j).totient : ℝ) := by
       apply sum_le_sum;intro p hp
       refine le_trans (hbad_p p hp) ?_
       apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _);have hPlep : (P : ℝ) <= (p : ℝ) := by exact_mod_cast (hrem_geP p hp).1
       have hdiv : (W : ℝ) / ((p : ℝ) * (Q j : ℝ)) <= (W : ℝ) / ((P : ℝ) * (Q j : ℝ)) := div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by positivity) (mul_le_mul_of_nonneg_right hPlep (le_of_lt hQj_posR));linarith
     refine le_trans h2 ?_
     rw [sum_const, nsmul_eq_mul, hrem_card];have heq : (m : ℝ) * (((W : ℝ) / ((P : ℝ) * (Q j : ℝ)) + 2) * ((Q j).totient : ℝ)) = ((m : ℝ) / (P : ℝ) * ((W : ℝ) / (Q j : ℝ)) + 2 * (m : ℝ)) * ((Q j).totient : ℝ) := by field_simp
     rw [heq]
   have hSj_lb : (((W : ℝ) / (Q j : ℝ)) - 1) * ((Q j).totient : ℝ) <= (Sj.card : ℝ) := by
     have hQj_posR : (0 : ℝ) < (Q j : ℝ) := by exact_mod_cast hQ_pos j
     have h1 : (((W / Q j : ℕ) : ℝ) * ((Q j).totient : ℝ)) <= (Sj.card : ℝ) := by exact_mod_cast (card_coprime_Ioc_bounds (hQ_pos j) U V (by omega)).1
     have hlt : W < (W / Q j + 1) * Q j := by
       have := Nat.lt_div_mul_add (a := W) (b := Q j) (hQ_pos j);rw [add_mul, one_mul]; exact this
     have hltR : (W : ℝ) < (((W / Q j : ℕ) : ℝ) + 1) * (Q j : ℝ) := by exact_mod_cast hlt
     have hdiv_ge : (W : ℝ) / (Q j : ℝ) - 1 <= ((W / Q j : ℕ) : ℝ) := by rw [sub_le_iff_le_add, div_le_iff₀ hQj_posR]; linarith
     exact le_trans (mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg _)) h1
   have hsub_sdiff : (Sj.card : ℝ) - ((Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))).card : ℝ) <= (((Ioc U V).filter (fun q => Nat.Coprime q b)).card : ℝ) := by
     have h1 : Sj.card <= ((Ioc U V).filter (fun q => Nat.Coprime q b)).card + (Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))).card := by
       have hsub : Sj ⊆ ((Ioc U V).filter (fun q => Nat.Coprime q b)) ∪ (Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))) := by
         intro q hq
         by_cases h : q ∈ (Ioc U V).filter (fun q => Nat.Coprime q b)
         . exact mem_union_left _ h
         . exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, h⟩)
       exact le_trans (card_le_card hsub) (card_union_le _ _)
     have h1R : (Sj.card : ℝ) <= (((Ioc U V).filter (fun q => Nat.Coprime q b)).card : ℝ) + ((Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))).card : ℝ) := by exact_mod_cast h1
     linarith
   have hQj_posR : (0 : ℝ) < (Q j : ℝ) := by exact_mod_cast hQ_pos j
   have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_prime.pos
   have hmP : (m : ℝ) / (P : ℝ) <= 1 / 4 := by
     rw [div_le_div_iff₀ hPposR (by norm_num)];have : (4 * (m : ℝ)) <= (P : ℝ) := by exact_mod_cast h4m_le_P
     linarith
   have hWQ_ge : (8 * ((L + 1 : ℕ) : ℝ)) <= (W : ℝ) / (Q j : ℝ) := by
     rw [le_div_iff₀ hQj_posR];have : (8 * ((L + 1 : ℕ) : ℝ)) * (Q j : ℝ) = ((Q j * (8 * (L + 1)) : ℕ) : ℝ) := by push_cast; ring
     rw [this];exact_mod_cast hQj_mul
   have hm_le_L : (m : ℝ) <= (L : ℝ) := by exact_mod_cast (by omega : m <= L)
   have h1_2m : 1 + 2 * (m : ℝ) <= (3 / 8 : ℝ) * ((W : ℝ) / (Q j : ℝ)) := by
     have : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
     linarith
   have hcoeff_lb : (1 / 4 : ℝ) * ((W : ℝ) / (Q j : ℝ)) <= ((W : ℝ) / (Q j : ℝ) - 1) - ((m : ℝ) / (P : ℝ) * ((W : ℝ) / (Q j : ℝ)) + 2 * (m : ℝ)) := by
     have hWQ0 : 0 <= (W : ℝ) / (Q j : ℝ) := by positivity
     have hprod : (m : ℝ) / (P : ℝ) * ((W : ℝ) / (Q j : ℝ)) <= (1 / 4 : ℝ) * ((W : ℝ) / (Q j : ℝ)) := mul_le_mul_of_nonneg_right hmP hWQ0;linarith
   have htot_mul : (Q j : ℝ) / ((L + 1 : ℕ) : ℝ) <= ((Q j).totient : ℝ) := by
     have := (le_div_iff₀ hQj_posR).mp htot_j;linarith [show (1 : ℝ) / ((L + 1 : ℕ) : ℝ) * (Q j : ℝ) = (Q j : ℝ) / ((L + 1 : ℕ) : ℝ) by ring]
   calc ((W : ℕ) : ℝ) / (4 * ((L + 1 : ℕ) : ℝ))
       = ((1 / 4 : ℝ) * ((W : ℝ) / (Q j : ℝ))) * ((Q j : ℝ) / ((L + 1 : ℕ) : ℝ)) := by field_simp
     _ <= ((1 / 4 : ℝ) * ((W : ℝ) / (Q j : ℝ))) * ((Q j).totient : ℝ) := mul_le_mul_of_nonneg_left htot_mul (by positivity)
     _ <= (((W : ℝ) / (Q j : ℝ) - 1) - ((m : ℝ) / (P : ℝ) * ((W : ℝ) / (Q j : ℝ)) + 2 * (m : ℝ))) * ((Q j).totient : ℝ) := mul_le_mul_of_nonneg_right hcoeff_lb (Nat.cast_nonneg _)
     _ = (((W : ℝ) / (Q j : ℝ) - 1) * ((Q j).totient : ℝ)) - (((m : ℝ) / (P : ℝ) * ((W : ℝ) / (Q j : ℝ)) + 2 * (m : ℝ)) * ((Q j).totient : ℝ)) := by ring
     _ <= (Sj.card : ℝ) - ((Sj \ ((Ioc U V).filter (fun q => Nat.Coprime q b))).card : ℝ) := by linarith
     _ <= (((Ioc U V).filter (fun q => Nat.Coprime q b)).card : ℝ) := hsub_sdiff
noncomputable def zeta2Sum (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2
noncomputable def moebius2Sum (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, ((moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2
lemma zeta2Sum_bounds {N : ℕ} (hN : 100 <= N) : (159 / 100 : ℝ) <= zeta2Sum N /\ zeta2Sum N <= 165 / 100 := by
 constructor
 . have hsub : Icc 1 20 ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
   have h1 : zeta2Sum 20 <= zeta2Sum N := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
   refine le_trans ?_ h1
   unfold zeta2Sum
   have hdec : (159 / 100 : ℝ) <= ∑ d ∈ Icc (1 : ℕ) 20, (1 : ℝ) / (d : ℝ) ^ 2 := by
     have : Icc (1 : ℕ) 20 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} := by decide
     rw [this]; norm_num
   exact hdec
 . have hsub : Icc 1 N ⊆ Icc 1 20 ∪ Icc 21 N := by
     intro d hd; have := mem_Icc.mp hd
     by_cases h20 : d <= 20
     . exact mem_union_left _ (mem_Icc.mpr ⟨this.1, h20⟩)
     . exact mem_union_right _ (mem_Icc.mpr ⟨by omega, this.2⟩)
   have hdisj : Disjoint (Icc 1 20) (Icc 21 N) := by
     rw [Finset.disjoint_left]; intro x h1 h2;have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
   unfold zeta2Sum
   calc ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2
       <= ∑ d ∈ Icc 1 20 ∪ Icc 21 N, (1 : ℝ) / (d : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
     _ = ∑ d ∈ Icc (1 : ℕ) 20, (1 : ℝ) / (d : ℝ) ^ 2 + ∑ d ∈ Icc 21 N, (1 : ℝ) / (d : ℝ) ^ 2 := sum_union hdisj
     _ <= (15962 / 10000 : ℝ) + 1 / 20 := by
         have h20 : ∑ d ∈ Icc (1 : ℕ) 20, (1 : ℝ) / (d : ℝ) ^ 2 <= 15962 / 10000 := by
           have : Icc (1 : ℕ) 20 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} := by decide
           rw [this]; norm_num
         linarith [h20, sum_inv_sq_tail 20 N (by omega)]
     _ <= 165 / 100 := by norm_num
lemma moebius_abs_le_one (d : ℕ) : |((moebius d : ℤ) : ℝ)| <= 1 := by
 have h1 : |moebius d| <= 1 := by
   by_cases h0 : d = 0
   . subst h0; simp
   . by_cases hsf : Squarefree d
     . rw [moebius_apply_of_squarefree hsf]
       rcases Nat.even_or_odd (ArithmeticFunction.cardFactors d) with ⟨k, hk⟩ | ⟨k, hk⟩
       . rw [hk, <- two_mul, pow_mul]; norm_num
       . rw [hk, pow_add, pow_mul]; norm_num
     . rw [moebius_eq_zero_of_not_squarefree hsf]; simp
 exact_mod_cast h1
lemma moebius2Sum_mul_zeta2Sum_approx {N : ℕ} (hN : 1 <= N) : |moebius2Sum N * zeta2Sum N - 1| <= 7 / Real.sqrt (N : ℝ) := by
 unfold moebius2Sum zeta2Sum;rw [sum_mul]
 have h1 : ∑ d ∈ Icc 1 N, ((moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 * ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
   rw [sum_product]
   refine sum_congr rfl fun d _ => ?_
   rw [mul_sum]
   refine sum_congr rfl fun k _ => ?_
   push_cast; ring
 rw [h1]
 let P1 := (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 <= N)
 let P2 := (Icc 1 N ×ˢ Icc 1 N).filter (fun p => N < p.1 * p.2)
 have hsplit : ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = (∑ p ∈ P1, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) + (∑ p ∈ P2, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) := by
   rw [<- sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 * p.2 <= N)]
   congr 1; apply sum_congr ?_ (fun _ _ => rfl)
   ext p; simp only [P2, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
 rw [hsplit]
 have hP1 : ∑ p ∈ P1, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = 1 := by
   have hfib : ∑ p ∈ P1, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = ∑ m ∈ Icc 1 N, ∑ p ∈ P1.filter (fun p => p.1 * p.2 = m), ((moebius p.1 : ℤ) : ℝ) / (m : ℝ) ^ 2 := by
     rw [<- sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) (t := Icc 1 N)]
     . apply sum_congr rfl; intro m _
       apply sum_congr rfl; intro p hp;rw [(mem_filter.mp hp).2]
     . intro p hp
       obtain ⟨hpP, hmul⟩ := mem_filter.mp hp;obtain ⟨h1, h2⟩ := mem_product.mp hpP;have hp1 := (mem_Icc.mp h1).1;have hp2 := (mem_Icc.mp h2).1;exact mem_Icc.mpr ⟨by nlinarith, hmul⟩
   rw [hfib]
   have hterm : ∀ m ∈ Icc 1 N, ∑ p ∈ P1.filter (fun p => p.1 * p.2 = m), ((moebius p.1 : ℤ) : ℝ) / (m : ℝ) ^ 2 = if m = 1 then 1 else 0 := by
     intro m hm;have hm1 := (mem_Icc.mp hm).1;have hmN := (mem_Icc.mp hm).2;rw [<- sum_div]
     have hbij : ∑ p ∈ P1.filter (fun p => p.1 * p.2 = m), ((moebius p.1 : ℤ) : ℝ) = ∑ d ∈ m.divisors, ((moebius d : ℤ) : ℝ) := by
       refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
       . intro p hp
         obtain ⟨hpP1, hpm⟩ := mem_filter.mp hp;exact Nat.mem_divisors.mpr ⟨⟨p.2, hpm.symm⟩, by omega⟩
       . intro p1 hp1 p2 hp2 heq
         have h1 := (mem_filter.mp hp1).2;have h2 := (mem_filter.mp hp2).2;have hdpos : 0 < p1.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp1).1).1).1).1;have heq' : p1.1 = p2.1 := heq;have h2eq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hdpos (by rw [h1, <- h2, heq']);exact Prod.ext heq' h2eq
       . intro d hd
         obtain ⟨⟨k, hk⟩, -⟩ := Nat.mem_divisors.mp hd;have hd1 : 1 <= d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
         have hk1 : 1 <= k := by
           rcases Nat.eq_zero_or_pos k with rfl | h0
           . simp at hk; omega
           . exact h0
         have hdN : d <= N := by nlinarith
         have hkN : k <= N := by nlinarith
         refine ⟨(d, k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, hdN⟩, mem_Icc.mpr ⟨hk1, hkN⟩⟩, show d * k <= N by omega⟩, hk.symm⟩, rfl⟩
     rw [hbij]
     have hmz : ∑ d ∈ m.divisors, (moebius d : ℤ) = if m = 1 then 1 else 0 := by
       have h := congrFun (congrArg DFunLike.coe moebius_mul_coe_zeta) m;rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
       rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
         moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))] at h
       have hsimp : ∑ d ∈ m.divisors, moebius d * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d)) = ∑ d ∈ m.divisors, moebius d := by
         apply sum_congr rfl;intro d hd;have hd0 : m / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)));simp [ArithmeticFunction.zeta_apply_ne hd0]
       rwa [hsimp] at h
     have hmzR : ∑ d ∈ m.divisors, ((moebius d : ℤ) : ℝ) = if m = 1 then (1 : ℝ) else 0 := by rw [<- Int.cast_sum, hmz]; split_ifs <;> simp
     rw [hmzR]; split_ifs with hm1'
     . subst hm1'; norm_num
     . simp
   rw [sum_congr rfl hterm, sum_ite_eq'];simp [mem_Icc.mpr ⟨le_rfl, hN⟩]
 rw [hP1, add_sub_cancel_left]
 have hP2_le : |∑ p ∈ P2, ((moebius p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2| <= ∑ p ∈ P2, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
   refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun p _ => ?_)
   rw [abs_div, abs_of_nonneg (sq_nonneg ((p.1 * p.2 : ℕ) : ℝ))];exact div_le_div_of_nonneg_right (moebius_abs_le_one p.1) (sq_nonneg _)
 refine le_trans hP2_le ?_
 set S := Nat.sqrt N
 have hS1 : 1 <= S := Nat.le_sqrt.mpr (by nlinarith);have hS_sq : S * S <= N := Nat.sqrt_le N;have hN_lt_S1 : N < (S + 1) * (S + 1) := Nat.lt_succ_sqrt N
 have hP2_sub : P2 ⊆ (Icc 1 S ×ˢ Icc (S + 1) N) ∪ (Icc (S + 1) N ×ˢ Icc 1 N) := by
   intro p hp;obtain ⟨hpP, hgt⟩ := mem_filter.mp hp;obtain ⟨h1, h2⟩ := mem_product.mp hpP;obtain ⟨h1a, h1b⟩ := mem_Icc.mp h1;obtain ⟨h2a, h2b⟩ := mem_Icc.mp h2
   by_cases hp1 : p.1 <= S
   . apply mem_union_left
     refine mem_product.mpr ⟨mem_Icc.mpr ⟨h1a, hp1⟩, mem_Icc.mpr ⟨?_, h2b⟩⟩
     by_contra hlt;have : p.1 * p.2 <= S * S := Nat.mul_le_mul hp1 (by omega);omega
   . apply mem_union_right
     exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, h1b⟩, h2⟩
 have hsum_P2 : ∑ p ∈ P2, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 <= (∑ d ∈ Icc 1 S, (1 : ℝ) / (d : ℝ) ^ 2) * (∑ k ∈ Icc (S + 1) N, (1 : ℝ) / (k : ℝ) ^ 2) + (∑ d ∈ Icc (S + 1) N, (1 : ℝ) / (d : ℝ) ^ 2) * (∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) := by
   have hdisj : Disjoint (Icc 1 S ×ˢ Icc (S + 1) N) (Icc (S + 1) N ×ˢ Icc 1 N) := by
     rw [Finset.disjoint_left]; intro p h1 h2;have := (mem_Icc.mp (mem_product.mp h1).1).2;have := (mem_Icc.mp (mem_product.mp h2).1).1;omega
   have h1 := sum_le_sum_of_subset_of_nonneg hP2_sub (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) (fun _ _ _ => div_nonneg zero_le_one (sq_nonneg _));rw [sum_union hdisj] at h1
   have hfac : ∀ A B : Finset ℕ, ∑ p ∈ A ×ˢ B, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = (∑ d ∈ A, (1 : ℝ) / (d : ℝ) ^ 2) * (∑ k ∈ B, (1 : ℝ) / (k : ℝ) ^ 2) := by
     intro A B;rw [sum_product, sum_mul]
     refine sum_congr rfl fun d _ => ?_
     rw [mul_sum]
     refine sum_congr rfl fun k _ => ?_
     push_cast; ring
   rw [hfac, hfac] at h1;exact h1
 refine le_trans hsum_P2 ?_
 have htail := sum_inv_sq_tail S N hS1;have hfull1 := sum_inv_sq_le_61_36 S;have hfull2 := sum_inv_sq_le_61_36 N;have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
 have hsqrt_le : Real.sqrt (N : ℝ) <= 2 * (S : ℝ) := by
   have h1 : (N : ℝ) <= (2 * (S : ℝ)) ^ 2 := by
     have : N <= 4 * S * S := by nlinarith
     have hR : (N : ℝ) <= (4 * S * S : ℕ) := by exact_mod_cast this
     push_cast at hR; linarith
   have h2 : Real.sqrt (N : ℝ) <= Real.sqrt ((2 * (S : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1;rwa [Real.sqrt_sq (by positivity)] at h2
 have hinv : (1 : ℝ) / (S : ℝ) <= 2 / Real.sqrt (N : ℝ) := by
   have hsqpos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN);rw [div_le_div_iff₀ hSposR hsqpos]; linarith
 have hbd : (61 / 36 : ℝ) * (1 / (S : ℝ)) + (1 / (S : ℝ)) * (61 / 36 : ℝ) <= 7 / Real.sqrt (N : ℝ) := by
   have h1 : (61 / 36 : ℝ) * (1 / (S : ℝ)) + (1 / (S : ℝ)) * (61 / 36 : ℝ) = (61 / 18 : ℝ) * (1 / (S : ℝ)) := by ring
   have h2 : (61 / 18 : ℝ) * (1 / (S : ℝ)) <= (61 / 18 : ℝ) * (2 / Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hinv (by norm_num);have h3 : (61 / 18 : ℝ) * (2 / Real.sqrt (N : ℝ)) = (61 / 9 : ℝ) / Real.sqrt (N : ℝ) := by ring
   have h4 : (61 / 9 : ℝ) / Real.sqrt (N : ℝ) <= 7 / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _);linarith
 have hmul1 : (∑ d ∈ Icc 1 S, (1 : ℝ) / (d : ℝ) ^ 2) * (∑ k ∈ Icc (S + 1) N, (1 : ℝ) / (k : ℝ) ^ 2) <= (61 / 36 : ℝ) * (1 / (S : ℝ)) := mul_le_mul hfull1 htail (sum_nonneg fun _ _ => by positivity) (by norm_num);have hmul2 : (∑ d ∈ Icc (S + 1) N, (1 : ℝ) / (d : ℝ) ^ 2) * (∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) <= (1 / (S : ℝ)) * (61 / 36 : ℝ) := mul_le_mul htail hfull2 (sum_nonneg fun _ _ => by positivity) (by positivity);linarith
lemma card_coprime_rect_le {M a1 a2 b1 b2 : ℕ} (hM : 1 <= M) (ha1 : 1 <= a1) (ha2 : a2 <= M) (hb1 : 1 <= b1) (hb2 : b2 <= M) : (((Icc a1 a2 ×ˢ Icc b1 b2).filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) <= moebius2Sum M * ((Icc a1 a2).card : ℝ) * ((Icc b1 b2).card : ℝ) + 2 * (M : ℝ) * (1 + Real.log M) + (M : ℝ) := by
 let R := Icc a1 a2 ×ˢ Icc b1 b2
 have hmob : ((R.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) = ∑ d ∈ Icc 1 M, ((moebius d : ℤ) : ℝ) * (((Icc a1 a2).filter (fun x => d ∣ x)).card : ℝ) * (((Icc b1 b2).filter (fun y => d ∣ y)).card : ℝ) := by
   have h1 : ∀ p ∈ R, (if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) = ∑ d ∈ (Nat.gcd p.1 p.2).divisors, ((moebius d : ℤ) : ℝ) := by
     intro p hp;obtain ⟨hpa, hpb⟩ := mem_product.mp hp;have hpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by have := (mem_Icc.mp hpa).1; omega)
     have hmz : ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (moebius d : ℤ) = if Nat.gcd p.1 p.2 = 1 then 1 else 0 := by
       have h := congrFun (congrArg DFunLike.coe moebius_mul_coe_zeta) (Nat.gcd p.1 p.2);rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
       rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
         moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))] at h
       have hsimp : ∑ d ∈ (Nat.gcd p.1 p.2).divisors, moebius d * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd p.1 p.2 / d)) = ∑ d ∈ (Nat.gcd p.1 p.2).divisors, moebius d := by
         apply sum_congr rfl;intro d hd;have hd0 : Nat.gcd p.1 p.2 / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hpos));simp [ArithmeticFunction.zeta_apply_ne hd0]
       rwa [hsimp] at h
     have hmzR : ∑ d ∈ (Nat.gcd p.1 p.2).divisors, ((moebius d : ℤ) : ℝ) = if Nat.gcd p.1 p.2 = 1 then (1 : ℝ) else 0 := by rw [<- Int.cast_sum, hmz]; split_ifs <;> simp
     simp only [hmzR, Nat.coprime_iff_gcd_eq_one]
   have h2 : ((R.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) = ∑ p ∈ R, (if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) := by rw [sum_boole]
   rw [h2, sum_congr rfl h1]
   have h3 : ∑ p ∈ R, ∑ d ∈ (Nat.gcd p.1 p.2).divisors, ((moebius d : ℤ) : ℝ) = ∑ p ∈ R, ∑ d ∈ Icc 1 M, if d ∣ p.1 /\ d ∣ p.2 then ((moebius d : ℤ) : ℝ) else 0 := by
     apply sum_congr rfl;intro p hp;obtain ⟨hpa, hpb⟩ := mem_product.mp hp;have hp1 := mem_Icc.mp hpa;have hpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by omega);rw [<- sum_filter];apply sum_congr ?_ (fun _ _ => rfl)
     ext d
     simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
     constructor
     . rintro ⟨⟨hd1, hd2⟩, -⟩
       have hdpos : 1 <= d := Nat.pos_of_dvd_of_pos hd1 (by omega);have hdle : d <= M := le_trans (Nat.le_of_dvd (by omega) hd1) (by omega);exact ⟨⟨hdpos, hdle⟩, hd1, hd2⟩
     . rintro ⟨-, hd1, hd2⟩
       exact ⟨⟨hd1, hd2⟩, by omega⟩
   rw [h3, sum_comm];apply sum_congr rfl;intro d _;rw [<- sum_filter, sum_const, nsmul_eq_mul]
   have hprod_eq : R.filter (fun p => d ∣ p.1 /\ d ∣ p.2) = ((Icc a1 a2).filter (fun x => d ∣ x)) ×ˢ ((Icc b1 b2).filter (fun y => d ∣ y)) := by
     ext p; simp only [R, mem_filter, mem_product]; tauto
   rw [hprod_eq, card_product, Nat.cast_mul];ring
 rw [hmob]
 have hdiv_err : ∀ (u v d : ℕ), 1 <= u -> 1 <= d -> ∃ e : ℝ, |e| <= 1 /\ ((((Icc u v).filter (fun x => d ∣ x)).card : ℝ) = ((Icc u v).card : ℝ) / (d : ℝ) + e) := by
   intro u v d hu1 hd
   set c : ℝ := (((Icc u v).filter (fun x => d ∣ x)).card : ℝ)
   set q : ℝ := ((Icc u v).card : ℝ) / (d : ℝ)
   refine ⟨c - q, ?_, by ring⟩
   rw [abs_le]
   by_cases huv : v < u
   . have : Icc u v = ∅ := by
       ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
     simp [c, q, this]
   . have hcard : (Icc u v).card = v + 1 - u := Nat.card_Icc u v
     have hcnt : ((Icc u v).filter (fun x => d ∣ x)).card = v / d - (u - 1) / d := by
       have h1 : ∀ n : ℕ, ((Icc 1 n).filter (fun x => d ∣ x)).card = n / d := by
         intro n;have hcardI : (Icc 1 (n / d)).card = n / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
         rw [<- hcardI]
         refine card_bij (fun x _ => x / d) ?_ ?_ ?_
         . intro x hx
           obtain ⟨hxI, hdx⟩ := mem_filter.mp hx;have hx1 := (mem_Icc.mp hxI).1;have hxn := (mem_Icc.mp hxI).2;exact mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hdx), Nat.div_le_div_right hxn⟩
         . intro x1 hx1 x2 hx2 hq
           have h1 := Nat.mul_div_cancel' (mem_filter.mp hx1).2;have h2 := Nat.mul_div_cancel' (mem_filter.mp hx2).2;have hq' : x1 / d = x2 / d := hq;rw [hq'] at h1;omega
         . intro k hk
           obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk;have hkdv : d * k <= n := le_trans (Nat.mul_le_mul_left d hkn) (Nat.mul_div_le n d)
           refine ⟨d * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hkdv⟩, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k (by omega)⟩
       have hunion : Icc 1 v = Icc 1 (u - 1) ∪ Icc u v := by
         ext x; simp only [mem_Icc, mem_union]; omega
       have hdisj : Disjoint (Icc 1 (u - 1)) (Icc u v) := by
         rw [Finset.disjoint_left]; intro x h1 h2;have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
       have hsum := congrArg Finset.card (by rw [hunion, filter_union] : (Icc 1 v).filter (fun x => d ∣ x) = (Icc 1 (u - 1)).filter (fun x => d ∣ x) ∪ (Icc u v).filter (fun x => d ∣ x));rw [card_union_of_disjoint (disjoint_filter_filter hdisj), h1 v, h1 (u - 1)] at hsum;omega
     have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
     have hv1 : (v : ℝ) / (d : ℝ) - 1 < ((v / d : ℕ) : ℝ) /\ ((v / d : ℕ) : ℝ) <= (v : ℝ) / (d : ℝ) := by
       constructor
       . rw [sub_lt_iff_lt_add, div_lt_iff₀ hdposR]
         have hlt := Nat.lt_div_mul_add (a := v) (b := d) (by omega);have hltR : (v : ℝ) < ((v / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
         linarith
       . rw [le_div_iff₀ hdposR]; exact_mod_cast Nat.div_mul_le_self v d
     have hu1' : (((u - 1 : ℕ) : ℝ) / (d : ℝ) - 1 < (((u - 1) / d : ℕ) : ℝ) /\ (((u - 1) / d : ℕ) : ℝ) <= ((u - 1 : ℕ) : ℝ) / (d : ℝ)) := by
       constructor
       . rw [sub_lt_iff_lt_add, div_lt_iff₀ hdposR]
         have hlt := Nat.lt_div_mul_add (a := u - 1) (b := d) (by omega);have hltR : ((u - 1 : ℕ) : ℝ) < (((u - 1) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
         linarith
       . rw [le_div_iff₀ hdposR]; exact_mod_cast Nat.div_mul_le_self (u - 1) d
     have hcntR : c = ((v / d : ℕ) : ℝ) - (((u - 1) / d : ℕ) : ℝ) := by dsimp only [c]; rw [hcnt, Nat.cast_sub (Nat.div_le_div_right (by omega))]
     have hqR : q = ((v : ℝ) - ((u - 1 : ℕ) : ℝ)) / (d : ℝ) := by
       dsimp only [q]; rw [hcard];have : v + 1 - u = v - (u - 1) := by omega
       rw [this, Nat.cast_sub (by omega)]
     rw [hcntR, hqR, sub_div]
     constructor <;> linarith
 have hterm : ∀ d ∈ Icc 1 M, ((moebius d : ℤ) : ℝ) * (((Icc a1 a2).filter (fun x => d ∣ x)).card : ℝ) * (((Icc b1 b2).filter (fun y => d ∣ y)).card : ℝ) <= (((moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2) * ((Icc a1 a2).card : ℝ) * ((Icc b1 b2).card : ℝ) + (2 * (M : ℝ) / (d : ℝ) + 1) := by
   intro d hd;have hd1 : 1 <= d := (mem_Icc.mp hd).1;obtain ⟨ea, hea, hae⟩ := hdiv_err a1 a2 d ha1 hd1;obtain ⟨eb, heb, hbe⟩ := hdiv_err b1 b2 d hb1 hd1;rw [hae, hbe]
   set A : ℝ := ((Icc a1 a2).card : ℝ)
   set B : ℝ := ((Icc b1 b2).card : ℝ)
   set mu : ℝ := ((moebius d : ℤ) : ℝ)
   have hA_le : A <= (M : ℝ) := by dsimp only [A]; rw [Nat.card_Icc]; exact_mod_cast (by omega : a2 + 1 - a1 <= M)
   have hB_le : B <= (M : ℝ) := by dsimp only [B]; rw [Nat.card_Icc]; exact_mod_cast (by omega : b2 + 1 - b1 <= M)
   have hA0 : 0 <= A := Nat.cast_nonneg _;have hB0 : 0 <= B := Nat.cast_nonneg _;have hmu : |mu| <= 1 := moebius_abs_le_one d;have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
   have hexp : mu * (A / (d : ℝ) + ea) * (B / (d : ℝ) + eb) - mu / (d : ℝ) ^ 2 * A * B = mu * (A / (d : ℝ) * eb + B / (d : ℝ) * ea + ea * eb) := by ring
   have herr : |mu * (A / (d : ℝ) * eb + B / (d : ℝ) * ea + ea * eb)| <= 2 * (M : ℝ) / (d : ℝ) + 1 := by
     rw [abs_mul];have h1 : |A / (d : ℝ) * eb + B / (d : ℝ) * ea + ea * eb| <= |A / (d : ℝ) * eb| + |B / (d : ℝ) * ea| + |ea * eb| := by linarith [abs_add_le (A / (d : ℝ) * eb + B / (d : ℝ) * ea) (ea * eb), abs_add_le (A / (d : ℝ) * eb) (B / (d : ℝ) * ea)]
     have h2 : |A / (d : ℝ) * eb| <= (M : ℝ) / (d : ℝ) := by
       rw [abs_mul, abs_of_nonneg (by positivity)];exact le_trans (mul_le_mul_of_nonneg_left heb (by positivity)) (by rw [mul_one]; exact div_le_div_of_nonneg_right hA_le (le_of_lt hdposR))
     have h3 : |B / (d : ℝ) * ea| <= (M : ℝ) / (d : ℝ) := by
       rw [abs_mul, abs_of_nonneg (by positivity)];exact le_trans (mul_le_mul_of_nonneg_left hea (by positivity)) (by rw [mul_one]; exact div_le_div_of_nonneg_right hB_le (le_of_lt hdposR))
     have h4 : |ea * eb| <= 1 := by rw [abs_mul]; nlinarith [abs_nonneg ea, abs_nonneg eb]
     have hsum3 : |A / (d : ℝ) * eb + B / (d : ℝ) * ea + ea * eb| <= 2 * (M : ℝ) / (d : ℝ) + 1 := by
       have : (M : ℝ) / (d : ℝ) + (M : ℝ) / (d : ℝ) = 2 * (M : ℝ) / (d : ℝ) := by ring
       linarith
     calc |mu| * |A / (d : ℝ) * eb + B / (d : ℝ) * ea + ea * eb|
         <= 1 * (2 * (M : ℝ) / (d : ℝ) + 1) := mul_le_mul hmu hsum3 (abs_nonneg _) (by norm_num)
       _ = 2 * (M : ℝ) / (d : ℝ) + 1 := one_mul _
   have hle := (abs_le.mp herr).2;linarith
 have hsum_le := sum_le_sum hterm
 refine le_trans hsum_le ?_
 rw [sum_add_distrib]
 have hmain : ∑ d ∈ Icc 1 M, ((moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 * ((Icc a1 a2).card : ℝ) * ((Icc b1 b2).card : ℝ) = moebius2Sum M * ((Icc a1 a2).card : ℝ) * ((Icc b1 b2).card : ℝ) := by
   unfold moebius2Sum;rw [sum_mul, sum_mul]
 have herr_sum : ∑ d ∈ Icc 1 M, (2 * (M : ℝ) / (d : ℝ) + 1) <= 2 * (M : ℝ) * (1 + Real.log M) + (M : ℝ) := by
   rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc];have hMsub : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by simp
   rw [hMsub];have hmul : ∑ d ∈ Icc 1 M, 2 * (M : ℝ) / (d : ℝ) = 2 * (M : ℝ) * ∑ d ∈ Icc 1 M, (1 : ℝ) / (d : ℝ) := by rw [mul_sum]; apply sum_congr rfl; intro d _; ring
   rw [hmul];linarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M hM) (show (0 : ℝ) <= 2 * (M : ℝ) by positivity)]
 linarith
lemma moebius2Sum_bounds {N : ℕ} (hN : 1 <= N) : 0 <= moebius2Sum N /\ moebius2Sum N <= 2 := by
 constructor
 . unfold moebius2Sum
   have hI : Icc 1 N = insert 1 (Icc 2 N) := by
     ext k; simp only [mem_Icc, mem_insert]; omega
   rw [hI, sum_insert (by simp)];have h1_val : ((moebius 1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by simp
   rw [h1_val]
   have hle : -(∑ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2) <= ∑ k ∈ Icc 2 N, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 := by
     rw [<- sum_neg_distrib];apply sum_le_sum; intro k _;have := (abs_le.mp (moebius_abs_le_one k)).1;have : -(1 / (k : ℝ) ^ 2) = (-1 : ℝ) / (k : ℝ) ^ 2 := by ring
     rw [this];exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
   linarith [sum_inv_sq_from_two N]
 . unfold moebius2Sum
   calc ∑ k ∈ Icc 1 N, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2
       <= ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
         apply sum_le_sum; intro k _;exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) (moebius_abs_le_one k)) (sq_nonneg _)
     _ <= 61 / 36 := sum_inv_sq_le_61_36 N
     _ <= 2 := by norm_num
lemma card_gcd_rect_one_side {N d a1 a2 b1 b2 : ℕ} (hd : 1 <= d) (hdN : d <= N) (ha1 : 1 <= a1) (ha2 : a2 <= N) (hb1 : 1 <= b1) (hb2 : b2 <= N) : (((Icc a1 a2 ×ˢ Icc b1 b2).filter (fun p => Nat.gcd p.1 p.2 = d)).card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * ((Icc a1 a2).card : ℝ) * ((Icc b1 b2).card : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 2 := by
 let M := N / d
 have hM1 : 1 <= M := (Nat.one_le_div_iff (by omega)).mpr hdN
 have hmap_le : ((Icc a1 a2 ×ˢ Icc b1 b2).filter (fun p => Nat.gcd p.1 p.2 = d)).card <= ((Icc ((a1 + d - 1) / d) (a2 / d) ×ˢ Icc ((b1 + d - 1) / d) (b2 / d)).filter (fun q => Nat.Coprime q.1 q.2)).card := by
   refine card_le_card_of_injOn (fun p => (p.1 / d, p.2 / d)) ?_ ?_
   . intro p hp
     obtain ⟨hpP, hgcd⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨hpa, hpb⟩ := mem_product.mp hpP;have haI := mem_Icc.mp hpa;have hbI := mem_Icc.mp hpb;have hd1 : d ∣ p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2;have hd2 : d ∣ p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2;have hp1eq : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' hd1;have hp2eq : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hd2
     refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
     . dsimp only
       refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right haI.2⟩
       exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
     . dsimp only
       refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hbI.2⟩
       exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
     . rw [Nat.coprime_iff_gcd_eq_one]
       have hmul : d * Nat.gcd (p.1 / d) (p.2 / d) = d := by rw [<- Nat.gcd_mul_left, hp1eq, hp2eq, hgcd]
       exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by simpa using hmul)
   . intro p1 hp1 p2 hp2 heq
     have hgcd1 := (mem_filter.mp (mem_coe.mp hp1)).2;have hgcd2 := (mem_filter.mp (mem_coe.mp hp2)).2;have h1a := Nat.mul_div_cancel' (hgcd1 ▸ Nat.gcd_dvd_left p1.1 p1.2);have h1b := Nat.mul_div_cancel' (hgcd1 ▸ Nat.gcd_dvd_right p1.1 p1.2);have h2a := Nat.mul_div_cancel' (hgcd2 ▸ Nat.gcd_dvd_left p2.1 p2.2);have h2b := Nat.mul_div_cancel' (hgcd2 ▸ Nat.gcd_dvd_right p2.1 p2.2);have hfst : p1.1 / d = p2.1 / d := congrArg Prod.fst heq;have hsnd : p1.2 / d = p2.2 / d := congrArg Prod.snd heq;exact Prod.ext (by rw [<- h1a, <- h2a, hfst]) (by rw [<- h1b, <- h2b, hsnd])
 have hA1 : 1 <= (a1 + d - 1) / d := (Nat.one_le_div_iff (by omega)).mpr (by omega);have hB1 : 1 <= (b1 + d - 1) / d := (Nat.one_le_div_iff (by omega)).mpr (by omega);have hrect := card_coprime_rect_le hM1 hA1 (Nat.div_le_div_right ha2) hB1 (Nat.div_le_div_right hb2);have h1 : (((Icc a1 a2 ×ˢ Icc b1 b2).filter (fun p => Nat.gcd p.1 p.2 = d)).card : ℝ) <= moebius2Sum M * ((Icc ((a1 + d - 1) / d) (a2 / d)).card : ℝ) * ((Icc ((b1 + d - 1) / d) (b2 / d)).card : ℝ) + 2 * (M : ℝ) * (1 + Real.log M) + (M : ℝ) := le_trans (by exact_mod_cast hmap_le) hrect
 have hmob_diff : moebius2Sum M <= moebius2Sum N + 1 / (M : ℝ) := by
   unfold moebius2Sum
   have hsub : Icc 1 N = Icc 1 M ∪ Icc (M + 1) N := by
     ext k; simp only [mem_Icc, mem_union]
     have hMN : M <= N := Nat.div_le_self N d;omega
   have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) N) := by
     rw [Finset.disjoint_left]; intro k h1 h2;have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
   rw [hsub, sum_union hdisj]
   have htail : |∑ k ∈ Icc (M + 1) N, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2| <= 1 / (M : ℝ) := by
     refine le_trans (abs_sum_le_sum_abs _ _) ?_
     refine le_trans (sum_le_sum fun k _ => ?_) (sum_inv_sq_tail M N hM1)
     rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))];exact div_le_div_of_nonneg_right (moebius_abs_le_one k) (sq_nonneg _)
   linarith [(abs_le.mp htail).1]
 have hlen : ∀ u v : ℕ, 1 <= u -> ((Icc ((u + d - 1) / d) (v / d)).card : ℝ) <= ((Icc u v).card : ℝ) / (d : ℝ) + 1 := by
   intro u v hu1
   by_cases huv : v / d < (u + d - 1) / d
   . have : Icc ((u + d - 1) / d) (v / d) = ∅ := by
       ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
     rw [this]; simp; positivity
   . rw [Nat.card_Icc, Nat.card_Icc]
     have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
     have hv_ge_u : u <= v := by
       by_contra hlt; push Not at hlt
       have h1 : v / d < (u + d - 1) / d := by
         have : v + 1 <= u := hlt;have h2 : (v / d) * d <= v := Nat.div_mul_le_self v d;have h3 : (v / d + 1) * d <= u + d - 1 := by rw [add_mul, one_mul]; omega
         have h4 : v / d + 1 <= (u + d - 1) / d := (Nat.le_div_iff_mul_le (by omega)).mpr h3;omega
       omega
     have hmul : (v / d - (u + d - 1) / d) * d <= v + 1 - u := by
       have h1 : (v / d) * d <= v := Nat.div_mul_le_self v d
       have h2 : u <= ((u + d - 1) / d) * d := by
         have := Nat.lt_div_mul_add (a := u + d - 1) (b := d) (by omega);omega
       rw [Nat.sub_mul]; omega
     have hdiv : ((v / d - (u + d - 1) / d : ℕ) : ℝ) <= ((v + 1 - u : ℕ) : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hdposR]; exact_mod_cast hmul
     have hsub : v / d + 1 - (u + d - 1) / d = (v / d - (u + d - 1) / d) + 1 := by omega
     rw [hsub, Nat.cast_add, Nat.cast_one];linarith
 have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
 have hM_le : (M : ℝ) <= (N : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hdposR]; exact_mod_cast Nat.div_mul_le_self N d
 have hN_ge1 : (1 : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : 1 <= N)
 have hlogM : Real.log (M : ℝ) <= Real.log (N : ℝ) := Real.log_le_log hMposR (by exact_mod_cast Nat.div_le_self N d);have hlogN_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg hN_ge1;have hmobN_ge0 : 0 <= moebius2Sum N := (moebius2Sum_bounds (by omega)).1;have hmobN_pos_ub : moebius2Sum N <= 2 := (moebius2Sum_bounds (by omega)).2
 set A : ℝ := ((Icc a1 a2).card : ℝ)
 set B : ℝ := ((Icc b1 b2).card : ℝ)
 have hA_le : A <= (N : ℝ) := by dsimp only [A]; rw [Nat.card_Icc]; exact_mod_cast (by omega : a2 + 1 - a1 <= N)
 have hB_le : B <= (N : ℝ) := by dsimp only [B]; rw [Nat.card_Icc]; exact_mod_cast (by omega : b2 + 1 - b1 <= N)
 have hA0 : 0 <= A := Nat.cast_nonneg _;have hB0 : 0 <= B := Nat.cast_nonneg _
 set A' : ℝ := ((Icc ((a1 + d - 1) / d) (a2 / d)).card : ℝ)
 set B' : ℝ := ((Icc ((b1 + d - 1) / d) (b2 / d)).card : ℝ)
 have hA'le : A' <= (M : ℝ) := by
   dsimp only [A']; rw [Nat.card_Icc]; exact_mod_cast (by
     have := Nat.div_le_div_right (c := d) ha2; omega : a2 / d + 1 - (a1 + d - 1) / d <= M)
 have hB'le : B' <= (M : ℝ) := by
   dsimp only [B']; rw [Nat.card_Icc]; exact_mod_cast (by
     have := Nat.div_le_div_right (c := d) hb2; omega : b2 / d + 1 - (b1 + d - 1) / d <= M)
 have h1' : moebius2Sum M * A' * B' <= moebius2Sum N * A' * B' + (M : ℝ) := by
   have hprod : A' * B' <= (M : ℝ) * (M : ℝ) := mul_le_mul hA'le hB'le (Nat.cast_nonneg _) (by positivity)
   have h1a : (1 / (M : ℝ)) * (A' * B') <= (M : ℝ) := by
     have : (1 / (M : ℝ)) * ((M : ℝ) * (M : ℝ)) = (M : ℝ) := by field_simp
     nlinarith [mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) <= 1 / (M : ℝ) by positivity)]
   have h2a : moebius2Sum M * (A' * B') <= (moebius2Sum N + 1 / (M : ℝ)) * (A' * B') := mul_le_mul_of_nonneg_right hmob_diff (by positivity);nlinarith
 have hA'B' : A' * B' <= (A / (d : ℝ) + 1) * (B / (d : ℝ) + 1) := mul_le_mul (hlen a1 a2 ha1) (hlen b1 b2 hb1) (Nat.cast_nonneg _) (by positivity)
 have h2' : moebius2Sum N * A' * B' <= (moebius2Sum N / (d : ℝ) ^ 2) * A * B + 2 * (N : ℝ) / (d : ℝ) * 2 + 2 := by
   have hmul : moebius2Sum N * (A' * B') <= moebius2Sum N * ((A / (d : ℝ) + 1) * (B / (d : ℝ) + 1)) := mul_le_mul_of_nonneg_left hA'B' hmobN_ge0;have hexp : moebius2Sum N * ((A / (d : ℝ) + 1) * (B / (d : ℝ) + 1)) = (moebius2Sum N / (d : ℝ) ^ 2) * A * B + moebius2Sum N * (A / (d : ℝ) + B / (d : ℝ) + 1) := by ring
   have hAB : A / (d : ℝ) + B / (d : ℝ) + 1 <= 2 * (N : ℝ) / (d : ℝ) + 1 := by
     have h1a := div_le_div_of_nonneg_right hA_le (le_of_lt hdposR);have h1b := div_le_div_of_nonneg_right hB_le (le_of_lt hdposR);have h2eq : 2 * (N : ℝ) / (d : ℝ) = (N : ℝ) / (d : ℝ) + (N : ℝ) / (d : ℝ) := by ring
     linarith
   have h3 : moebius2Sum N * (A / (d : ℝ) + B / (d : ℝ) + 1) <= 2 * (2 * (N : ℝ) / (d : ℝ) + 1) := mul_le_mul hmobN_pos_ub hAB (by positivity) (by norm_num);linarith
 have hMlog : 2 * (M : ℝ) * (1 + Real.log M) + (M : ℝ) + (M : ℝ) <= 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by
   have h1a : 2 * (M : ℝ) * (1 + Real.log M) <= 2 * ((N : ℝ) / (d : ℝ)) * (1 + Real.log N) := mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by linarith) (by linarith [Real.log_nonneg (show (1 : ℝ) <= (M : ℝ) by exact_mod_cast hM1)]) (by positivity);have h2a : (M : ℝ) + (M : ℝ) <= 2 * ((N : ℝ) / (d : ℝ)) * (1 + Real.log N) := by nlinarith [hM_le, hlogN_nn]
   have hrew : 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 2 * ((N : ℝ) / (d : ℝ)) * (1 + Real.log N) + 2 * ((N : ℝ) / (d : ℝ)) * (1 + Real.log N) := by ring
   linarith
 have h4N : 2 * (N : ℝ) / (d : ℝ) * 2 <= 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by
   have : 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 2 * (N : ℝ) / (d : ℝ) * 2 + 4 * (N : ℝ) * Real.log N / (d : ℝ) := by ring
   have hnn : 0 <= 4 * (N : ℝ) * Real.log N / (d : ℝ) := by positivity
   linarith
 have hcomb : 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by ring
 exact le_trans h1 (by linarith [h1', h2', hMlog, h4N, hcomb])
lemma coprime_density_of_div_bound_aux {M : ℕ} {T : Finset (ℕ × ℕ)} (P : Finset ℕ) (hP_mem : ∀ q < 32, q.Prime -> q ∈ P) (hP_sub : ∀ m ∈ P, 1 <= m /\ m <= 31) (hP_sum : ∑ m ∈ P, (1 : ℝ) / (m : ℝ) ^ 2 <= 447 / 1000) (hbd1 : ∀ p ∈ T, 1 <= p.1 /\ p.1 <= M) (hdiv_bound : ∀ m : ℕ, 1 <= m -> m ^ 2 * (T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card <= T.card) : (52 / 100 : ℝ) * (T.card : ℝ) <= ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := by
 let B := P ∪ Icc 32 M
 have hcov : T.filter (fun p => ¬ Nat.Coprime p.1 p.2) ⊆ B.biUnion (fun m => T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)) := by
   intro p hp;have hpT : p ∈ T := (mem_filter.mp hp).1;have hncop : ¬ Nat.Coprime p.1 p.2 := (mem_filter.mp hp).2;rw [Nat.coprime_iff_gcd_eq_one] at hncop;obtain ⟨q, hqpr, hqdvd⟩ := Nat.exists_prime_and_dvd hncop;have hq1 : q ∣ p.1 := dvd_trans hqdvd (Nat.gcd_dvd_left p.1 p.2);have hq2 : q ∣ p.2 := dvd_trans hqdvd (Nat.gcd_dvd_right p.1 p.2);have hp1I := hbd1 p hpT;have hqle : q <= M := le_trans (Nat.le_of_dvd (by omega) hq1) hp1I.2
   refine mem_biUnion.mpr ⟨q, ?_, mem_filter.mpr ⟨hpT, hq1, hq2⟩⟩
   by_cases hq32 : 32 <= q
   . exact mem_union_right _ (mem_Icc.mpr ⟨hq32, hqle⟩)
   . exact mem_union_left _ (hP_mem q (by omega) hqpr)
 have hbad : ((T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card : ℝ) <= (48 / 100 : ℝ) * (T.card : ℝ) := by
   have h1 : ((T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card : ℝ) <= ∑ m ∈ B, ((T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
   refine le_trans h1 ?_
   have h2 : ∑ m ∈ B, ((T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card : ℝ) <= ∑ m ∈ B, (T.card : ℝ) / (m : ℝ) ^ 2 := by
     apply sum_le_sum;intro m hm
     have hm1 : 1 <= m := by
       rcases mem_union.mp hm with h | h
       . exact (hP_sub m h).1
       . have := (mem_Icc.mp h).1; omega
     have hleR : ((m : ℝ) ^ 2) * ((T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card : ℝ) <= (T.card : ℝ) := by exact_mod_cast hdiv_bound m hm1
     have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
     rw [le_div_iff₀ hmpos]; linarith
   refine le_trans h2 ?_
   have hdisj : Disjoint P (Icc 32 M) := by
     rw [Finset.disjoint_left]; intro m h1 h2;have := (hP_sub m h1).2;have := (mem_Icc.mp h2).1;omega
   have hsum_eq : ∑ m ∈ B, (T.card : ℝ) / (m : ℝ) ^ 2 = (T.card : ℝ) * ((∑ m ∈ P, (1 : ℝ) / (m : ℝ) ^ 2) + (∑ m ∈ Icc 32 M, (1 : ℝ) / (m : ℝ) ^ 2)) := by
     rw [sum_union hdisj, mul_add, mul_sum, mul_sum]
     congr 1 <;> (apply sum_congr rfl; intro m _; ring)
   rw [hsum_eq];have hTsum := sum_inv_sq_tail 31 M (by norm_num);have htot : (∑ m ∈ P, (1 : ℝ) / (m : ℝ) ^ 2) + (∑ m ∈ Icc 32 M, (1 : ℝ) / (m : ℝ) ^ 2) <= 48 / 100 := by linarith [hP_sum, hTsum]
   have hmul := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg (α := ℝ) T.card);linarith
 have hpart : (T.filter (fun p => Nat.Coprime p.1 p.2)).card + (T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card = T.card := by rw [<- card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
 have hpartR : ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) + ((T.filter (fun p => ¬ Nat.Coprime p.1 p.2)).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
 linarith
lemma coprime_density_of_div_bound {M : ℕ} {T : Finset (ℕ × ℕ)} (hbd1 : ∀ p ∈ T, 1 <= p.1 /\ p.1 <= M) (hdiv_bound : ∀ m : ℕ, 1 <= m -> m ^ 2 * (T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card <= T.card) : (52 / 100 : ℝ) * (T.card : ℝ) <= ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := coprime_density_of_div_bound_aux {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} (by decide) (by decide) (by norm_num) hbd1 hdiv_bound
lemma downward_closed_coprime_rect {L R : ℕ} {T : Finset (ℕ × ℕ)} (hsub : T ⊆ Icc 1 L ×ˢ Icc 1 R) (hdown : ∀ i j i' j', (i, j) ∈ T -> 1 <= i' -> i' <= i -> 1 <= j' -> j' <= j -> (i', j') ∈ T) : (52 / 100 : ℝ) * (T.card : ℝ) <= ((T.filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := by
 refine coprime_density_of_div_bound (M := L) (fun p hp => mem_Icc.mp (mem_product.mp (hsub hp)).1) ?_
 intro m hm
 let Tm := T.filter (fun p => m ∣ p.1 /\ m ∣ p.2)
 let U := Tm ×ˢ (range m ×ˢ range m)
 have hmaps : ∀ x ∈ U, (x.1.1 - x.2.1, x.1.2 - x.2.2) ∈ T := by
   intro x hx;obtain ⟨hx1, hx2⟩ := mem_product.mp hx;obtain ⟨hxT, hm1, hm2⟩ := mem_filter.mp hx1;obtain ⟨hu, hv⟩ := mem_product.mp hx2;have hult : x.2.1 < m := mem_range.mp hu;have hvlt : x.2.2 < m := mem_range.mp hv;have h1pos : 1 <= x.1.1 := (mem_Icc.mp (mem_product.mp (hsub hxT)).1).1;have h2pos : 1 <= x.1.2 := (mem_Icc.mp (mem_product.mp (hsub hxT)).2).1;have h1ge : m <= x.1.1 := Nat.le_of_dvd (by omega) hm1;have h2ge : m <= x.1.2 := Nat.le_of_dvd (by omega) hm2;exact hdown x.1.1 x.1.2 (x.1.1 - x.2.1) (x.1.2 - x.2.2) hxT (by omega) (Nat.sub_le _ _) (by omega) (Nat.sub_le _ _)
 have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1 - x.2.1, x.1.2 - x.2.2)) (U : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
   intro x hx y hy heq;obtain ⟨hx1, hx2⟩ := mem_product.mp (mem_coe.mp hx);obtain ⟨hy1, hy2⟩ := mem_product.mp (mem_coe.mp hy);obtain ⟨hxT, hxm1, hxm2⟩ := mem_filter.mp hx1;obtain ⟨hyT, hym1, hym2⟩ := mem_filter.mp hy1;obtain ⟨hxu, hxv⟩ := mem_product.mp hx2;obtain ⟨hyu, hyv⟩ := mem_product.mp hy2;have hxult := mem_range.mp hxu;have hxvlt := mem_range.mp hxv;have hyult := mem_range.mp hyu;have hyvlt := mem_range.mp hyv;have hfst : x.1.1 - x.2.1 = y.1.1 - y.2.1 := congrArg Prod.fst heq;have hsnd : x.1.2 - x.2.2 = y.1.2 - y.2.2 := congrArg Prod.snd heq
   have h1pos_x : m <= x.1.1 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hxT)).1).1; omega) hxm1;have h1pos_y : m <= y.1.1 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hyT)).1).1; omega) hym1;have h2pos_x : m <= x.1.2 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hxT)).2).1; omega) hxm2;have h2pos_y : m <= y.1.2 := Nat.le_of_dvd (by have := (mem_Icc.mp (mem_product.mp (hsub hyT)).2).1; omega) hym2
   have huniq : ∀ a b u v : ℕ, m ∣ a -> m ∣ b -> u < m -> v < m -> m <= a -> m <= b -> a - u = b - v -> a = b /\ u = v := by
     intro a b u v hma hmb hu hv ha hb hsub';obtain ⟨ka, rfl⟩ := hma;obtain ⟨kb, rfl⟩ := hmb
     have hkeq : ka = kb := by
       by_contra hne
       rcases lt_or_gt_of_ne hne with h | h
       . have : m * (ka + 1) <= m * kb := Nat.mul_le_mul_left m h
         rw [mul_add, mul_one] at this; omega
       . have : m * (kb + 1) <= m * ka := Nat.mul_le_mul_left m h
         rw [mul_add, mul_one] at this; omega
     subst hkeq; exact ⟨rfl, by omega⟩
   have ⟨h1a, h1u⟩ := huniq x.1.1 y.1.1 x.2.1 y.2.1 hxm1 hym1 hxult hyult h1pos_x h1pos_y hfst;have ⟨h2a, h2v⟩ := huniq x.1.2 y.1.2 x.2.2 y.2.2 hxm2 hym2 hxvlt hyvlt h2pos_x h2pos_y hsnd;exact Prod.ext (Prod.ext h1a h2a) (Prod.ext h1u h2v)
 have hcard := card_le_card_of_injOn _ (fun x hx => mem_coe.mpr (hmaps x (mem_coe.mp hx))) hinj;rw [card_product, card_product, card_range] at hcard;have hmul : Tm.card * (m * m) = m ^ 2 * Tm.card := by ring
 dsimp only [Tm] at hcard hmul;omega
lemma coprime_pairs_triangle_ge (L : ℕ) : (52 / 100 : ℝ) * ((L * (L - 1) / 2 : ℕ) : ℝ) <= ((((Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).card) : ℝ) := by
 have htri_card : ∀ n : ℕ, ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 < p.2)).card = n * (n - 1) / 2 := by
   intro n
   have hbij : ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 < p.2)).card = ((Icc 1 n).powersetCard 2).card := by
     refine card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
     . intro p hp
       obtain ⟨hpP, hlt⟩ := mem_filter.mp hp;obtain ⟨h1, h2⟩ := mem_product.mp hpP
       refine mem_powersetCard.mpr ⟨?_, card_pair (by omega)⟩
       intro x hx; rcases mem_insert.mp hx with rfl | hx'
       . exact h1
       . rw [mem_singleton.mp hx']; exact h2
     . intro p1 hp1 p2 hp2 heq
       have hlt1 := (mem_filter.mp hp1).2;have hlt2 := (mem_filter.mp hp2).2;have h1mem : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := by rw [<- heq]; simp
       have h2mem : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) := by rw [<- heq]; simp
       have h3mem : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := by rw [heq]; simp
       have h4mem : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) := by rw [heq]; simp
       simp only [mem_insert, mem_singleton] at h1mem h2mem h3mem h4mem;exact Prod.ext (by omega) (by omega)
     . intro s hs
       obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs;obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
       rcases lt_or_gt_of_ne hab with hlt | hgt
       . exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨hsub (by simp), hsub (by simp)⟩, hlt⟩, rfl⟩
       . exact ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hsub (by simp), hsub (by simp)⟩, hgt⟩, by ext x; simp [or_comm]⟩
   rw [hbij, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right]
 let Tri := (Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2)
 have hTri_card : Tri.card = L * (L - 1) / 2 := htri_card L
 have hfeq : Tri.filter (fun p => Nat.Coprime p.1 p.2) = (Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2) := by
   ext p; simp only [Tri, mem_filter]; tauto
 rw [<- hTri_card, <- hfeq]
 refine coprime_density_of_div_bound (M := L) (fun p hp => mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1) ?_
 intro m hm
 set q := L / m
 have hTm_le : (Tri.filter (fun p => m ∣ p.1 /\ m ∣ p.2)).card <= q * (q - 1) / 2 := by
   rw [<- htri_card q]
   refine card_le_card_of_injOn (fun p => (p.1 / m, p.2 / m)) ?_ ?_
   . intro p hp
     obtain ⟨hpTri, hm1, hm2⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨hpP, hlt⟩ := mem_filter.mp hpTri;obtain ⟨h1, h2⟩ := mem_product.mp hpP;have h1I := mem_Icc.mp h1;have h2I := mem_Icc.mp h2;have hp1 := Nat.mul_div_cancel' hm1;have hp2 := Nat.mul_div_cancel' hm2
     refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
     . dsimp only
       exact mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hm1), Nat.div_le_div_right h1I.2⟩
     . dsimp only
       exact mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hm2), Nat.div_le_div_right h2I.2⟩
     . dsimp only
       by_contra hge;have : m * (p.2 / m) <= m * (p.1 / m) := Nat.mul_le_mul_left m (by omega);omega
   . intro p1 hp1 p2 hp2 heq
     obtain ⟨-, hm1a, hm1b⟩ := mem_filter.mp (mem_coe.mp hp1);obtain ⟨-, hm2a, hm2b⟩ := mem_filter.mp (mem_coe.mp hp2);have hfst : p1.1 / m = p2.1 / m := congrArg Prod.fst heq;have hsnd : p1.2 / m = p2.2 / m := congrArg Prod.snd heq;exact Prod.ext (by rw [<- Nat.mul_div_cancel' hm1a, <- Nat.mul_div_cancel' hm2a, hfst]) (by rw [<- Nat.mul_div_cancel' hm1b, <- Nat.mul_div_cancel' hm2b, hsnd])
 rw [hTri_card]
 refine le_trans (Nat.mul_le_mul_left (m ^ 2) hTm_le) ?_
 have hmq : m * q <= L := Nat.mul_div_le L m
 have heven_mul : ∀ n : ℕ, 2 ∣ n * (n - 1) := by
   intro n
   rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
   . rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
   . rw [hk]
     have hsub : 2 * k + 1 - 1 = 2 * k := by omega
     rw [hsub]; exact ⟨(2 * k + 1) * k, by ring⟩
 rcases Nat.eq_zero_or_pos q with hq0 | hqpos
 . rw [hq0]; simp
 . have h2dvd := heven_mul q
   have h2L := heven_mul L
   have hineq : m ^ 2 * (q * (q - 1)) <= L * (L - 1) := by
     have h1 : m * (q - 1) <= m * q - 1 := by
       rw [Nat.mul_sub_left_distrib, mul_one];have : 1 <= m * q := Nat.mul_pos (by omega) hqpos;omega
     calc m ^ 2 * (q * (q - 1)) = (m * q) * (m * (q - 1)) := by ring
       _ <= L * (L - 1) := Nat.mul_le_mul hmq (le_trans h1 (Nat.sub_le_sub_right hmq 1))
   have hmul2 : 2 * (m ^ 2 * (q * (q - 1) / 2)) <= 2 * (L * (L - 1) / 2) := by
     rw [Nat.mul_div_cancel' h2L];have : 2 * (m ^ 2 * (q * (q - 1) / 2)) = m ^ 2 * (2 * (q * (q - 1) / 2)) := by ring
     rw [this, Nat.mul_div_cancel' h2dvd];exact hineq
   omega
lemma sum_card_divisors_le {N : ℕ} (hN : 1 <= N) : ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) <= (N : ℝ) * (1 + Real.log N) := by
 have hswap : (∑ m ∈ Icc 1 N, m.divisors.card) = ∑ d ∈ Icc 1 N, ((Icc 1 N).filter (fun m => d ∣ m)).card := by
   have h1 : ∀ m ∈ Icc 1 N, m.divisors.card = ∑ d ∈ Icc 1 N, if d ∣ m then 1 else 0 := by
     intro m hm;have hm1 := (mem_Icc.mp hm).1;have hmN := (mem_Icc.mp hm).2;rw [<- card_filter]
     congr 1; ext d
     simp only [Nat.mem_divisors, mem_filter, mem_Icc]
     constructor
     . rintro ⟨hd, -⟩
       exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hmN⟩, hd⟩
     . rintro ⟨-, hd⟩
       exact ⟨hd, by omega⟩
   rw [sum_congr rfl h1, sum_comm]
   refine sum_congr rfl fun d _ => ?_
   rw [sum_boole, Nat.cast_id]
 have hcnt : ∀ d ∈ Icc 1 N, ((Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
   intro d hd;have hd1 := (mem_Icc.mp hd).1;have hcardI : (Icc 1 (N / d)).card = N / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
   rw [<- hcardI]
   refine card_bij (fun x _ => x / d) ?_ ?_ ?_
   . intro x hx
     obtain ⟨hxI, hdx⟩ := mem_filter.mp hx;have hx1 := (mem_Icc.mp hxI).1;have hxN := (mem_Icc.mp hxI).2;exact mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hdx), Nat.div_le_div_right hxN⟩
   . intro x1 hx1 x2 hx2 hq
     have h1 := Nat.mul_div_cancel' (mem_filter.mp hx1).2;have h2 := Nat.mul_div_cancel' (mem_filter.mp hx2).2;have hq' : x1 / d = x2 / d := hq;rw [hq'] at h1; omega
   . intro k hk
     obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk;have hkdv : d * k <= N := le_trans (Nat.mul_le_mul_left d hkN) (Nat.mul_div_le N d)
     refine ⟨d * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hkdv⟩, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k (by omega)⟩
 have hR : ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) := by
   have hN' : (∑ m ∈ Icc 1 N, m.divisors.card) = ∑ d ∈ Icc 1 N, (N / d) := by rw [hswap]; exact sum_congr rfl hcnt
   exact_mod_cast hN'
 rw [hR]
 have hle : ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) <= ∑ d ∈ Icc 1 N, (N : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
   apply sum_le_sum; intro d hd;have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hd).1; omega : 0 < d)
   have hdiv : ((N / d : ℕ) : ℝ) <= (N : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self N d
   linarith [show (N : ℝ) * ((1 : ℝ) / (d : ℝ)) = (N : ℝ) / (d : ℝ) by ring]
 refine le_trans hle ?_
 rw [<- mul_sum];exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N hN) (Nat.cast_nonneg N)
lemma szabo_lemma_3_2 {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {H : Finset (Finset ℕ)} (hsub : ∀ S ∈ H, S ⊆ Icc 1 N) (xH yH : Finset ℕ -> ℕ) (hdelta : ∀ S ∈ H, IsDeltaTriplet H S c (xH S) (yH S)) (hfill : ∀ S ∈ H,
     let g := Nat.gcd (distNat c (xH S)) (distNat c (yH S))
     ∀ w, min c (min (xH S) (yH S)) <= w -> w <= max c (max (xH S) (yH S)) -> w % g = c % g -> w ∈ S) :
   (H.card : ℝ) <= (N : ℝ) * (2 + Real.log N) := by
 let gS : Finset ℕ -> ℕ := fun S => Nat.gcd (distNat c (xH S)) (distNat c (yH S))
 let loS : Finset ℕ -> ℕ := fun S => min c (min (xH S) (yH S))
 let hiS : Finset ℕ -> ℕ := fun S => max c (max (xH S) (yH S))
 have hg_bounds : ∀ S ∈ H, 1 <= gS S /\ gS S <= N := by
   intro S hS;have hd := hdelta S hS;have hpos : 0 < distNat c (xH S) := distNat_pos_of_ne hd.2.2.2.1;have hgp : 0 < gS S := Nat.gcd_pos_of_pos_left _ hpos;have hxI := mem_Icc.mp (hsub S hS hd.2.1);have hcI := mem_Icc.mp hc;have hdist : distNat c (xH S) <= N := by unfold distNat; omega
   exact ⟨hgp, le_trans (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hdist⟩
 have hcov : H ⊆ (Icc 1 N).biUnion (fun d => H.filter (fun S => gS S = d)) := by
   intro S hS;obtain ⟨h1, h2⟩ := hg_bounds S hS;exact mem_biUnion.mpr ⟨gS S, mem_Icc.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨hS, rfl⟩⟩
 have hcard_le : (H.card : ℝ) <= ∑ d ∈ Icc 1 N, ((H.filter (fun S => gS S = d)).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
 have hmod_xy : ∀ S ∈ H, xH S % gS S = c % gS S /\ yH S % gS S = c % gS S := by
   intro S hS;have h1 : gS S ∣ distNat c (xH S) := Nat.gcd_dvd_left _ _;have h2 : gS S ∣ distNat c (yH S) := Nat.gcd_dvd_right _ _
   have hmod_of_dvd : ∀ a b d : ℕ, d ∣ distNat a b -> b % d = a % d := by
     intro a b d hdvd;unfold distNat at hdvd
     rcases le_total a b with hle | hle
     . rw [max_eq_right hle, min_eq_left hle] at hdvd
       exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
     . rw [max_eq_left hle, min_eq_right hle] at hdvd
       exact (Nat.modEq_iff_dvd' hle).mpr hdvd
   exact ⟨hmod_of_dvd c (xH S) (gS S) h1, hmod_of_dvd c (yH S) (gS S) h2⟩
 have hfixed : ∀ d ∈ Icc 1 N, ((H.filter (fun S => gS S = d)).card : ℝ) <= (N : ℝ) / (d : ℝ) + 1 := by
   intro d hd;have hd1 : 1 <= d := (mem_Icc.mp hd).1
   have hmaps : ∀ S ∈ H.filter (fun S => gS S = d), (c - loS S) / d ∈ range (N / d + 1) := by
     intro S hS;have hSH := (mem_filter.mp hS).1;have hcI := mem_Icc.mp hc;have hlo_le : loS S <= c := min_le_left _ _;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   have hinj : Set.InjOn (fun S => (c - loS S) / d) ((H.filter (fun S => gS S = d)) : Set (Finset ℕ)) := by
     intro S hS T hT heq;have hSm := mem_filter.mp (mem_coe.mp hS);have hTm := mem_filter.mp (mem_coe.mp hT);have hSH := hSm.1; have hgS := hSm.2;have hTH := hTm.1; have hgT := hTm.2
     have hlo_mod : ∀ U ∈ H, loS U % gS U = c % gS U := by
       intro U hU;have hm := hmod_xy U hU;dsimp only [loS]
       rcases le_total (xH U) (yH U) with h1 | h1
       . rw [min_eq_left h1]
         rcases le_total c (xH U) with h2 | h2
         . rw [min_eq_left h2]
         . rw [min_eq_right h2]; exact hm.1
       . rw [min_eq_right h1]
         rcases le_total c (yH U) with h2 | h2
         . rw [min_eq_left h2]
         . rw [min_eq_right h2]; exact hm.2
     have hmodS : loS S % d = c % d := by rw [<- hgS]; exact hlo_mod S hSH
     have hmodT : loS T % d = c % d := by rw [<- hgT]; exact hlo_mod T hTH
     have hdvdS : d ∣ c - loS S := (Nat.modEq_iff_dvd' (min_le_left _ _)).mp hmodS;have hdvdT : d ∣ c - loS T := (Nat.modEq_iff_dvd' (min_le_left _ _)).mp hmodT;have h1 := Nat.div_mul_cancel hdvdS;have h2 := Nat.div_mul_cancel hdvdT;have heq' : (c - loS S) / d = (c - loS T) / d := heq;rw [heq'] at h1
     have hlo_eq : loS S = loS T := by
       have : loS S <= c := min_le_left _ _;have : loS T <= c := min_le_left _ _;omega
     by_contra hST
     rcases le_total (hiS S) (hiS T) with hhi | hhi
     . exfalso
       have hdt := (hdelta S hSH).2.2.2.2.2.2 T hTH (Ne.symm hST);apply hdt
       refine ⟨(hdelta T hTH).1, ?_, ?_⟩
       . have hxmod : xH S % gS T = c % gS T := by rw [hgT, <- hgS]; exact (hmod_xy S hSH).1
         exact hfill T hTH (xH S) (by dsimp only [loS] at hlo_eq ⊢; omega) (by dsimp only [hiS] at hhi ⊢; omega) hxmod
       . have hymod : yH S % gS T = c % gS T := by rw [hgT, <- hgS]; exact (hmod_xy S hSH).2
         exact hfill T hTH (yH S) (by dsimp only [loS] at hlo_eq ⊢; omega) (by dsimp only [hiS] at hhi ⊢; omega) hymod
     . exfalso
       have hdt := (hdelta T hTH).2.2.2.2.2.2 S hSH hST;apply hdt
       refine ⟨(hdelta S hSH).1, ?_, ?_⟩
       . have hxmod : xH T % gS S = c % gS S := by rw [hgS, <- hgT]; exact (hmod_xy T hTH).1
         exact hfill S hSH (xH T) (by dsimp only [loS] at hlo_eq ⊢; omega) (by dsimp only [hiS] at hhi ⊢; omega) hxmod
       . have hymod : yH T % gS S = c % gS S := by rw [hgS, <- hgT]; exact (hmod_xy T hTH).2
         exact hfill S hSH (yH T) (by dsimp only [loS] at hlo_eq ⊢; omega) (by dsimp only [hiS] at hhi ⊢; omega) hymod
   have hle := card_le_card_of_injOn (fun S => (c - loS S) / d) (fun S hS => mem_coe.mpr (hmaps S (mem_coe.mp hS))) hinj;rw [card_range] at hle;have hleR : ((H.filter (fun S => gS S = d)).card : ℝ) <= ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast hle
   have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
   have hdiv : ((N / d : ℕ) : ℝ) <= (N : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self N d
   linarith
 have hsum : (H.card : ℝ) <= ∑ d ∈ Icc 1 N, ((N : ℝ) / (d : ℝ) + 1) := le_trans hcard_le (sum_le_sum hfixed);rw [sum_add_distrib] at hsum;have h1 : ∑ d ∈ Icc 1 N, (N : ℝ) / (d : ℝ) = (N : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) := by rw [mul_sum]; apply sum_congr rfl; intro d _; ring
 have h2 : ∑ _d ∈ Icc 1 N, (1 : ℝ) = (N : ℝ) := by simp [Nat.card_Icc]
 rw [h1, h2] at hsum;have h3 := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N hN) (Nat.cast_nonneg N);linarith
lemma szabo_lemma_3_1 {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {Sfam : Finset (Finset ℕ)} (hF : IsWellInter N Sfam) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) {P : Finset ℕ} (hPsub : P ⊆ Icc 1 N) (hcP : c ∉ P) (hmeetP : ∀ S ∈ Sfam, (S ∩ P).Nonempty) : ∃ H : Finset (Finset ℕ), H ⊆ Sfam /\ (∀ S ∈ H, ∃ p ∈ S ∩ P, ∃ x ∈ S, IsDeltaTriplet Sfam S c p x) /\ (((Sfam \ H).card : ℝ) <= 4 * (N : ℝ) * (1 + Real.log N) + 141 * (P.card : ℝ) * Real.sqrt N) := by
 classical
 let H := Sfam.filter (fun S => ∃ p ∈ S ∩ P, ∃ x ∈ S, IsDeltaTriplet Sfam S c p x)
 refine ⟨H, filter_subset _ _, fun S hS => (mem_filter.mp hS).2, ?_⟩
 let R := Sfam \ H
 have hR_sub : ∀ S ∈ R, S ∈ Sfam := fun S hS => (Finset.mem_sdiff.mp hS).1
 have hR_notH : ∀ S ∈ R, ∀ p ∈ S ∩ P, ∀ x ∈ S, ¬ IsDeltaTriplet Sfam S c p x := by
   intro S hS p hp x hx hdt;exact (Finset.mem_sdiff.mp hS).2 (mem_filter.mpr ⟨hR_sub S hS, p, hp, x, hx, hdt⟩)
 have hp_ex : ∀ S : {S // S ∈ R}, ∃ p, p ∈ S.1 ∩ P := fun ⟨S, hS⟩ => hmeetP S (hR_sub S hS)
 choose pS' hpS' using hp_ex
 let pS : Finset ℕ -> ℕ := fun S => if h : S ∈ R then pS' ⟨S, h⟩ else 0
 have hpS_mem : ∀ S ∈ R, pS S ∈ S /\ pS S ∈ P /\ pS S ≠ c := by
   intro S hS;have hm : pS S ∈ S ∩ P := by simpa [pS, dif_pos hS] using hpS' ⟨S, hS⟩
   have h1 := mem_of_mem_inter_left hm;have h2 := mem_of_mem_inter_right hm;exact ⟨h1, h2, fun h => hcP (h ▸ h2)⟩
 let IS : Finset ℕ -> Finset ℕ := fun S =>
   S.filter (fun w => min c (pS S) <= w /\ w <= max c (pS S))
 let S1 := R.filter (fun S => APSet (IS S))
 let S2 := R.filter (fun S => ¬ APSet (IS S))
 have hR_split : R.card = S1.card + S2.card := by rw [<- card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
 have hnu_S : ∀ S ∈ R, ∀ z ∈ S, z ≠ c -> z ≠ pS S ->
     let g := Nat.gcd (distNat c (pS S)) (distNat c z)
     0 < g /\ ∀ w, min c (min (pS S) z) <= w -> w <= max c (max (pS S) z) -> w % g = c % g -> w ∈ S := by
   intro S hS z hz hzc hzp;have hSF := hR_sub S hS;have ⟨hpS1, hpS2, hpc⟩ := hpS_mem S hS;have hnotdt := hR_notH S hS (pS S) (mem_inter.mpr ⟨hpS1, hpS2⟩) z hz;have hfill := nu_triplet_fill hF hSF (hSfam S hSF).1 hpS1 hz hpc.symm hzc.symm hzp.symm hnotdt;exact ⟨hfill.1, hfill.2.2.2⟩
 have hS1_card : (S1.card : ℝ) <= 4 * (N : ℝ) * (1 + Real.log N) := by
   have hS1_data : ∀ S : {S // S ∈ S1}, ∃ (z d : ℕ) (dir : Bool), z ∈ Icc 1 N /\ z ≠ c /\ d ∣ distNat c z /\ 1 <= d /\
       let y := if dir then c + d else c - d
       IsDeltaTriplet Sfam S.1 c y z := by
     rintro ⟨S, hS⟩;obtain ⟨hSR, hIS_ap⟩ := mem_filter.mp hS;have hSF := hR_sub S hSR;have hcS := (hSfam S hSF).1;have hnotAP := (hSfam S hSF).2;obtain ⟨hpS1, -, hpc⟩ := hpS_mem S hSR;have hcIS : c ∈ IS S := mem_filter.mpr ⟨hcS, min_le_left _ _, le_max_left _ _⟩;have hpIS : pS S ∈ IS S := mem_filter.mpr ⟨hpS1, min_le_right _ _, le_max_right _ _⟩
     have hIS2 : 2 <= (IS S).card := by
       have hsub2 : ({c, pS S} : Finset ℕ) ⊆ IS S := by
         intro x hx; rcases mem_insert.mp hx with rfl | hx'
         . exact hcIS
         . rw [mem_singleton.mp hx']; exact hpIS
       exact le_trans (by rw [card_pair hpc.symm]) (card_le_card hsub2)
     obtain ⟨d, hd, hminmax, -, hIS_mem, -⟩ := apSet_canonical hIS_ap hIS2
     have hd_dvd_all : ∀ z ∈ S, d ∣ distNat c z := by
       intro z hz
       by_cases hzc : z = c
       . subst hzc; simp [distNat]
       by_cases hzp : z = pS S
       . subst hzp
         have hcm := (hIS_mem c).mp hcIS;have hpm := (hIS_mem (pS S)).mp hpIS;have hmod : pS S % d = c % d := hpm.2.2.trans hcm.2.2.symm;unfold distNat
         rcases le_total c (pS S) with hle | hle
         . rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
         . rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp hmod
       . obtain ⟨hgpos, hfill⟩ := hnu_S S hSR z hz hzc hzp
         set g := Nat.gcd (distNat c (pS S)) (distNat c z)
         have hgle : g <= distNat c (pS S) := Nat.le_of_dvd (distNat_pos_of_ne hpc.symm) (Nat.gcd_dvd_left _ _);have hcm := (hIS_mem c).mp hcIS
         have hdg : d ∣ g := by
           rcases lt_or_gt_of_ne hpc.symm with hlt | hgt
           . have hcgS : c + g ∈ S := hfill (c + g) (by omega) (by unfold distNat at hgle; omega) (by rw [Nat.add_mod_right])
             have hcgIS : c + g ∈ IS S := mem_filter.mpr ⟨hcgS, by omega, by unfold distNat at hgle; omega⟩;have hcgm := (hIS_mem (c + g)).mp hcgIS;have hmod : (c + g) % d = c % d := hcgm.2.2.trans hcm.2.2.symm;have hdvd := (Nat.modEq_iff_dvd' (Nat.le_add_right c g)).mp hmod.symm;rwa [Nat.add_sub_cancel_left] at hdvd
           . have hle_g : g <= c := by unfold distNat at hgle; omega
             have hcgS : c - g ∈ S := hfill (c - g) (by unfold distNat at hgle; omega) (by omega) (by
                 have h1 : c - g + g = c := Nat.sub_add_cancel hle_g
                 conv_rhs => rw [<- h1]
                 rw [Nat.add_mod_right])
             have hcgIS : c - g ∈ IS S := mem_filter.mpr ⟨hcgS, by unfold distNat at hgle; omega, by omega⟩;have hcgm := (hIS_mem (c - g)).mp hcgIS;have hmod : (c - g) % d = c % d := hcgm.2.2.trans hcm.2.2.symm;have hdvd := (Nat.modEq_iff_dvd' (Nat.sub_le c g)).mp hmod;have hsub_eq : c - (c - g) = g := by omega
             rwa [hsub_eq] at hdvd
         exact dvd_trans hdg (Nat.gcd_dvd_right _ _)
     let dir : Bool := decide (c < pS S)
     let y : ℕ := if dir then c + d else c - d
     have hd_le_dist : d <= distNat c (pS S) := Nat.le_of_dvd (distNat_pos_of_ne hpc.symm) (hd_dvd_all (pS S) hpS1)
     have hyS : y ∈ S := by
       have hcm := (hIS_mem c).mp hcIS;have hpm := (hIS_mem (pS S)).mp hpIS
       have hyIS : y ∈ IS S := (hIS_mem y).mpr (by
         dsimp only [y, dir]
         by_cases hlt : c < pS S
         . rw [if_pos (decide_eq_true hlt)]
           unfold distNat at hd_le_dist
           refine ⟨by omega, by omega, by rw [Nat.add_mod_right]; exact hcm.2.2⟩
         . rw [if_neg (by simp [hlt])]
           unfold distNat at hd_le_dist;have hle_d : d <= c := by omega
           refine ⟨by omega, by omega, ?_⟩
           have h1 : c - d + d = c := Nat.sub_add_cancel hle_d;rw [<- hcm.2.2]
           conv_rhs => rw [<- h1]
           rw [Nat.add_mod_right])
       exact (mem_filter.mp hyIS).1
     have hcy : c ≠ y := by
       by_cases hlt : c < pS S <;>
         simp only [y, dir, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
         (unfold distNat at hd_le_dist; omega)
     have hdist_cy : distNat c y = d := by
       by_cases hlt : c < pS S <;>
         simp only [y, dir, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
         (unfold distNat at hd_le_dist ⊢; omega)
     have hadj : ∀ w ∈ S, ¬ (min c y < w /\ w < max c y) := by
       intro w hw hbtw;have hdvd := hd_dvd_all w hw;have hwne : c ≠ w := by omega
       have hle := Nat.le_of_dvd (distNat_pos_of_ne hwne) hdvd;unfold distNat at hle hdist_cy; omega
     have hex_z : ∃ z ∈ S, z ∉ runPart S c d := by
       by_contra hall;push Not at hall;have heq : S = runPart S c d := Finset.Subset.antisymm (fun x hx => hall x hx) (runPart_subset S c d);exact hnotAP (heq ▸ runPart_isAP hcS (by omega))
     obtain ⟨z, hzS, hznotR⟩ := hex_z;have hcz : c ≠ z := fun h => hznotR (h ▸ self_mem_runPart hcS d)
     have hyz : y ≠ z := by
       intro h; subst h; apply hznotR;rw [mem_runPart]
       refine ⟨hyS, ?_, fun w hw1 hw2 hwm => ?_⟩
       . have hdvd := hd_dvd_all y hyS
         unfold distNat at hdvd
         rcases le_total c y with hle | hle
         . rw [max_eq_right hle, min_eq_left hle] at hdvd; exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
         . rw [max_eq_left hle, min_eq_right hle] at hdvd; exact (Nat.modEq_iff_dvd' hle).mpr hdvd
       . have : w = c \/ w = y := by
           unfold distNat at hdist_cy
           rcases le_total c y with hle | hle
           . by_cases hwc : w = c
             . left; exact hwc
             . have hdvd := (Nat.modEq_iff_dvd' (by omega : c <= w)).mp hwm.symm
               have := Nat.le_of_dvd (by omega) hdvd; right; omega
           . by_cases hwc : w = c
             . left; exact hwc
             . have hdvd := (Nat.modEq_iff_dvd' (by omega : w <= c)).mp hwm
               have := Nat.le_of_dvd (by omega) hdvd; right; omega
         rcases this with rfl | rfl <;> assumption
     refine ⟨z, d, dir, hF.1 S hSF hzS, hcz.symm, hd_dvd_all z hzS, hd, ?_⟩
     refine ⟨hcS, hyS, hzS, hcy, hcz, hyz, fun T hTF hTS ⟨hcT, hyT, hzT⟩ => ?_⟩
     exact triple_unique S T (hF.2 S hSF T hTF hTS.symm) c y z hcy hadj hzS (by rwa [hdist_cy]) (mem_inter.mpr ⟨hcS, hcT⟩) (mem_inter.mpr ⟨hyS, hyT⟩) (mem_inter.mpr ⟨hzS, hzT⟩)
   choose z1 d1 dir1 h1data using hS1_data
   let U1 := ((Icc 1 N).erase c).biUnion (fun z =>
     ((distNat c z).divisors ×ˢ (Finset.univ : Finset Bool)).image (fun p => (z, p.1, p.2)))
   have hS1_le : S1.card <= U1.card := by
     have hcard_att : S1.card = S1.attach.card := (card_attach).symm;rw [hcard_att]
     refine card_le_card_of_injOn (fun S => (z1 S, d1 S, dir1 S)) ?_ ?_
     . intro S _
       obtain ⟨hzI, hzc, hdvd, hd1, -⟩ := h1data S
       refine mem_coe.mpr (mem_biUnion.mpr ⟨z1 S, Finset.mem_erase.mpr ⟨hzc, hzI⟩, mem_image.mpr ⟨(d1 S, dir1 S), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_of_gt (distNat_pos_of_ne hzc.symm)⟩, Finset.mem_univ _⟩, rfl⟩⟩)
     . intro S _ T _ heq
       have hz_eq : z1 S = z1 T := congrArg Prod.fst heq;have hd_eq : d1 S = d1 T := congrArg (fun p => p.2.1) heq;have hdir_eq : dir1 S = dir1 T := congrArg (fun p => p.2.2) heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
       have hdtS := (h1data S).2.2.2.2;have hdtT := (h1data T).2.2.2.2;have hSF := hR_sub S.1 (mem_filter.mp S.2).1;have hTF := hR_sub T.1 (mem_filter.mp T.2).1;apply hdtS.2.2.2.2.2.2 T.1 hTF hST.symm
       refine ⟨hdtT.1, ?_, ?_⟩
       . have hy_eq : (if dir1 S then c + d1 S else c - d1 S) = (if dir1 T then c + d1 T else c - d1 T) := by rw [hd_eq, hdir_eq]
         rw [hy_eq]; exact hdtT.2.1
       . rw [hz_eq]; exact hdtT.2.2.1
   have hU1_le : U1.card <= ∑ z ∈ (Icc 1 N).erase c, 2 * (distNat c z).divisors.card := by
     refine le_trans card_biUnion_le (sum_le_sum fun z _ => ?_)
     refine le_trans card_image_le ?_
     rw [card_product, card_univ, Fintype.card_bool, mul_comm]
   have hsum_dist : ∑ z ∈ (Icc 1 N).erase c, (distNat c z).divisors.card <= 2 * ∑ m ∈ Icc 1 N, m.divisors.card := by
     let Lz := ((Icc 1 N).erase c).filter (fun z => z < c)
     let Rz := ((Icc 1 N).erase c).filter (fun z => c < z)
     have hcov_z : (Icc 1 N).erase c ⊆ Lz ∪ Rz := by
       intro z hz;have hzc := (Finset.mem_erase.mp hz).1
       rcases lt_or_gt_of_ne hzc with hlt | hgt
       . exact mem_union_left _ (mem_filter.mpr ⟨hz, hlt⟩)
       . exact mem_union_right _ (mem_filter.mpr ⟨hz, hgt⟩)
     have hsum_sub : ∑ z ∈ (Icc 1 N).erase c, (distNat c z).divisors.card <= (∑ z ∈ Lz, (distNat c z).divisors.card) + (∑ z ∈ Rz, (distNat c z).divisors.card) := by
       refine le_trans (sum_le_sum_of_subset hcov_z) ?_
       have hdisj : Disjoint Lz Rz := by
         rw [Finset.disjoint_left]; intro z h1 h2;have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
       rw [sum_union hdisj]
     have hL : ∑ z ∈ Lz, (distNat c z).divisors.card <= ∑ m ∈ Icc 1 N, m.divisors.card := by
       have h1 : ∑ z ∈ Lz, (distNat c z).divisors.card = ∑ m ∈ Lz.image (fun z => c - z), m.divisors.card := by
         rw [sum_image]
         . apply sum_congr rfl; intro z hz
           have := (mem_filter.mp hz).2;rw [distNat_eq_sub' (le_of_lt this)]
         . intro a ha b hb hab
           have := (mem_filter.mp (mem_coe.mp ha)).2;have := (mem_filter.mp (mem_coe.mp hb)).2;dsimp only at hab; omega
       rw [h1]
       refine sum_le_sum_of_subset ?_
       intro m hm;obtain ⟨z, hz, rfl⟩ := mem_image.mp hm;have hzc := (mem_filter.mp hz).2;have hzI := mem_Icc.mp (Finset.mem_erase.mp (mem_filter.mp hz).1).2;have hcI := mem_Icc.mp hc;exact mem_Icc.mpr ⟨by omega, by omega⟩
     have hR : ∑ z ∈ Rz, (distNat c z).divisors.card <= ∑ m ∈ Icc 1 N, m.divisors.card := by
       have h1 : ∑ z ∈ Rz, (distNat c z).divisors.card = ∑ m ∈ Rz.image (fun z => z - c), m.divisors.card := by
         rw [sum_image]
         . apply sum_congr rfl; intro z hz
           have := (mem_filter.mp hz).2;rw [distNat_eq_sub (le_of_lt this)]
         . intro a ha b hb hab
           have := (mem_filter.mp (mem_coe.mp ha)).2;have := (mem_filter.mp (mem_coe.mp hb)).2;dsimp only at hab; omega
       rw [h1]
       refine sum_le_sum_of_subset ?_
       intro m hm;obtain ⟨z, hz, rfl⟩ := mem_image.mp hm;have hzc := (mem_filter.mp hz).2;have hzI := mem_Icc.mp (Finset.mem_erase.mp (mem_filter.mp hz).1).2;have hcI := mem_Icc.mp hc;exact mem_Icc.mpr ⟨by omega, by omega⟩
     omega
   have hS1_nat : S1.card <= 4 * ∑ m ∈ Icc 1 N, m.divisors.card := by
     have h2 := le_trans hS1_le hU1_le;rw [<- mul_sum] at h2;omega
   have hS1_R : (S1.card : ℝ) <= 4 * ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) := by exact_mod_cast hS1_nat
   linarith [hS1_R, sum_card_divisors_le hN]
 have hS2_card : (S2.card : ℝ) <= 141 * (P.card : ℝ) * Real.sqrt N := by
   have hS2_data : ∀ S : {S // S ∈ S2}, ∃ (d1 d2 : ℕ), d1 ∣ distNat c (pS S.1) /\ d2 ∣ distNat c (pS S.1) /\
       let w1 := if c < pS S.1 then c + d1 else c - d1
       let w2 := if c < pS S.1 then c + d2 else c - d2
       IsDeltaTriplet Sfam S.1 c w1 w2 := by
     rintro ⟨S, hS⟩;obtain ⟨hSR, hIS_notap⟩ := mem_filter.mp hS;have hSF := hR_sub S hSR;have hcS := (hSfam S hSF).1;obtain ⟨hpS1, -, hpc⟩ := hpS_mem S hSR;have hcIS : c ∈ IS S := mem_filter.mpr ⟨hcS, min_le_left _ _, le_max_left _ _⟩;have hpIS : pS S ∈ IS S := mem_filter.mpr ⟨hpS1, min_le_right _ _, le_max_right _ _⟩;have hne_er : ((IS S).erase c).Nonempty := ⟨pS S, Finset.mem_erase.mpr ⟨hpc, hpIS⟩⟩;obtain ⟨u, hu_mem, hu_min⟩ := exists_min_image ((IS S).erase c) (fun x => distNat c x) hne_er;obtain ⟨huc, huIS⟩ := Finset.mem_erase.mp hu_mem;have huS : u ∈ S := (mem_filter.mp huIS).1
     have huB := (mem_filter.mp huIS).2
     set D := distNat c (pS S)
     set d1 := distNat c u
     have hD_def : D = max c (pS S) - min c (pS S) := rfl;have hd1_def : d1 = max c u - min c u := rfl;have hd1_pos : 0 < d1 := distNat_pos_of_ne huc.symm
     have hd1_dvd : d1 ∣ D := by
       by_cases hup : u = pS S
       . have : d1 = D := by dsimp only [D, d1]; rw [hup]
         rw [this]
       . obtain ⟨hgpos, hfill⟩ := hnu_S S hSR u huS huc hup
         set g := Nat.gcd D d1
         have hgle : g <= d1 := Nat.le_of_dvd hd1_pos (Nat.gcd_dvd_right _ _);have hgleD : g <= D := Nat.le_of_dvd (distNat_pos_of_ne hpc.symm) (Nat.gcd_dvd_left _ _)
         have hge_d1 : d1 <= g := by
           rcases lt_or_gt_of_ne hpc.symm with hlt | hgt
           . have hcgS : c + g ∈ S := hfill (c + g) (by omega) (by omega) (by rw [Nat.add_mod_right])
             have hcgIS : c + g ∈ IS S := mem_filter.mpr ⟨hcgS, by omega, by omega⟩;have hmin : d1 <= distNat c (c + g) := hu_min (c + g) (Finset.mem_erase.mpr ⟨by omega, hcgIS⟩);unfold distNat at hmin; omega
           . have hle_g : g <= c := by omega
             have hcgS : c - g ∈ S := hfill (c - g) (by omega) (by omega) (by
               have h1 : c - g + g = c := Nat.sub_add_cancel hle_g
               conv_rhs => rw [<- h1]
               rw [Nat.add_mod_right])
             have hcgIS : c - g ∈ IS S := mem_filter.mpr ⟨hcgS, by omega, by omega⟩;have hmin : d1 <= distNat c (c - g) := hu_min (c - g) (Finset.mem_erase.mpr ⟨by omega, hcgIS⟩);unfold distNat at hmin; omega
         have hgeq : g = d1 := by omega
         exact hgeq ▸ Nat.gcd_dvd_left D d1
     have hu_eq : u = if c < pS S then c + d1 else c - d1 := by split_ifs with hlt <;> omega
     have hex_v : ∃ v ∈ IS S, ¬ (d1 ∣ distNat c v) := by
       by_contra hall;push Not at hall;apply hIS_notap
       have hIS_eq : IS S = runPart (IS S) c d1 := by
         refine Finset.Subset.antisymm (fun v hv => ?_) (runPart_subset _ _ _)
         rw [mem_runPart];have hdvd_v := hall v hv;have hvB := (mem_filter.mp hv).2
         have hv_mod : v % d1 = c % d1 := by
           unfold distNat at hdvd_v
           rcases le_total c v with hle | hle
           . rw [max_eq_right hle, min_eq_left hle] at hdvd_v
             exact ((Nat.modEq_iff_dvd' hle).mpr hdvd_v).symm
           . rw [max_eq_left hle, min_eq_right hle] at hdvd_v
             exact (Nat.modEq_iff_dvd' hle).mpr hdvd_v
         refine ⟨hv, hv_mod, fun y hy1 hy2 hym => ?_⟩
         by_cases hup : u = pS S
         . have hD_eq : D = d1 := by dsimp only [D, d1]; rw [hup]
           have : y = c \/ y = pS S := by
             rcases lt_or_gt_of_ne hpc.symm with hlt | hgt
             . have hyc : d1 ∣ y - c := (Nat.modEq_iff_dvd' (by omega)).mp hym.symm
               by_cases hyc0 : y = c
               . left; exact hyc0
               . have := Nat.le_of_dvd (by omega) hyc; right; omega
             . have hcy : d1 ∣ c - y := (Nat.modEq_iff_dvd' (by omega)).mp hym
               by_cases hyc0 : y = c
               . left; exact hyc0
               . have := Nat.le_of_dvd (by omega) hcy; right; omega
           rcases this with rfl | rfl
           . exact hcIS
           . exact hpIS
         . obtain ⟨-, hfill⟩ := hnu_S S hSR u huS huc hup
           have hg_eq : Nat.gcd D d1 = d1 := Nat.gcd_eq_right hd1_dvd;have hyS : y ∈ S := hfill y (by omega) (by omega) (by rwa [hg_eq]);exact mem_filter.mpr ⟨hyS, by omega, by omega⟩
       rw [hIS_eq];exact runPart_isAP hcIS hd1_pos
     obtain ⟨v, hvIS, hv_ndvd⟩ := hex_v;have hvS : v ∈ S := (mem_filter.mp hvIS).1;have hvc : v ≠ c := by intro h; subst h; apply hv_ndvd; simp [distNat]
     have hvp : v ≠ pS S := by intro h; subst h; exact hv_ndvd hd1_dvd
     obtain ⟨hd2_pos, hfill_v⟩ := hnu_S S hSR v hvS hvc hvp
     set d2 := Nat.gcd D (distNat c v)
     have hd2_dvd : d2 ∣ D := Nat.gcd_dvd_left _ _;have hd1_ndvd_d2 : ¬ (d1 ∣ d2) := fun h => hv_ndvd (dvd_trans h (Nat.gcd_dvd_right _ _))
     have hd2_le_D : d2 <= D := Nat.le_of_dvd (distNat_pos_of_ne hpc.symm) hd2_dvd
     let w2 := if c < pS S then c + d2 else c - d2
     have hw2S : w2 ∈ S := by
       dsimp only [w2];split_ifs with hlt
       . exact hfill_v (c + d2) (by omega) (by omega) (by rw [Nat.add_mod_right])
       . have hle : d2 <= c := by omega
         exact hfill_v (c - d2) (by omega) (by omega) (by
           have h1 : c - d2 + d2 = c := Nat.sub_add_cancel hle
           conv_rhs => rw [<- h1]
           rw [Nat.add_mod_right])
     have hadj : ∀ w ∈ S, ¬ (min c u < w /\ w < max c u) := by
       intro w hw hbtw;have hwIS : w ∈ IS S := mem_filter.mpr ⟨hw, by omega, by omega⟩;have hwc : w ≠ c := by omega
       have hmin : d1 <= distNat c w := hu_min w (Finset.mem_erase.mpr ⟨hwc, hwIS⟩);unfold distNat at hmin; omega
     have hw2_notR : w2 ∉ runPart S c d1 := by
       intro hmem;have hmod := (mem_runPart S c d1 w2).mp hmem |>.2.1;apply hd1_ndvd_d2;dsimp only [w2] at hmod;split_ifs at hmod with hlt
       . have hdvd := (Nat.modEq_iff_dvd' (Nat.le_add_right c d2)).mp hmod.symm
         rwa [Nat.add_sub_cancel_left] at hdvd
       . have hle : d2 <= c := by omega
         have hdvd := (Nat.modEq_iff_dvd' (Nat.sub_le c d2)).mp hmod;have hsub_eq : c - (c - d2) = d2 := by omega
         rwa [hsub_eq] at hdvd
     have hcw2 : c ≠ w2 := fun h => hw2_notR (h ▸ self_mem_runPart hcS d1)
     have huw2 : u ≠ w2 := fun h => by
       apply hd1_ndvd_d2
       have : d1 = d2 := by
         rw [hu_eq] at h; dsimp only [w2] at h;split_ifs at h with hlt <;> omega
       rw [this]
     refine ⟨d1, d2, hd1_dvd, hd2_dvd, ?_⟩
     rw [<- hu_eq]
     refine ⟨hcS, huS, hw2S, huc.symm, hcw2, huw2, fun T hTF hTS ⟨hcT, huT, hw2T⟩ => ?_⟩
     exact triple_unique S T (hF.2 S hSF T hTF hTS.symm) c u w2 huc.symm hadj hw2S
       hw2_notR (mem_inter.mpr ⟨hcS, hcT⟩) (mem_inter.mpr ⟨huS, huT⟩)
       (mem_inter.mpr ⟨hw2S, hw2T⟩)
   choose d1 d2 h2data using hS2_data
   let U2 := P.biUnion (fun p =>
     ((distNat c p).divisors ×ˢ (distNat c p).divisors).image (fun q => (p, q.1, q.2)))
   have hS2_le : S2.card <= U2.card := by
     rw [<- card_attach]
     refine card_le_card_of_injOn (fun S => (pS S.1, d1 S, d2 S)) ?_ ?_
     . intro S _
       have hSR := (mem_filter.mp S.2).1;obtain ⟨-, hpP, hpc⟩ := hpS_mem S.1 hSR;obtain ⟨hd1, hd2, -⟩ := h2data S;have hD0 : distNat c (pS S.1) ≠ 0 := Nat.ne_of_gt (distNat_pos_of_ne hpc.symm)
       refine mem_coe.mpr (mem_biUnion.mpr ⟨pS S.1, hpP, mem_image.mpr ⟨(d1 S, d2 S), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1, hD0⟩, Nat.mem_divisors.mpr ⟨hd2, hD0⟩⟩, rfl⟩⟩)
     . intro S _ T _ heq
       have hp_eq : pS S.1 = pS T.1 := congrArg Prod.fst heq;have hd1_eq : d1 S = d1 T := congrArg (fun q => q.2.1) heq;have hd2_eq : d2 S = d2 T := congrArg (fun q => q.2.2) heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
       have hdtS := (h2data S).2.2;have hdtT := (h2data T).2.2;have hTF := hR_sub T.1 (mem_filter.mp T.2).1;apply hdtS.2.2.2.2.2.2 T.1 hTF hST.symm
       refine ⟨hdtT.1, ?_, ?_⟩
       . have hw1 : (if c < pS S.1 then c + d1 S else c - d1 S) = (if c < pS T.1 then c + d1 T else c - d1 T) := by rw [hp_eq, hd1_eq]
         rw [hw1]; exact hdtT.2.1
       . have hw2 : (if c < pS S.1 then c + d2 S else c - d2 S) = (if c < pS T.1 then c + d2 T else c - d2 T) := by rw [hp_eq, hd2_eq]
         rw [hw2]; exact hdtT.2.2.1
   have hU2_le : U2.card <= ∑ p ∈ P, (distNat c p).divisors.card ^ 2 := by
     refine le_trans card_biUnion_le (sum_le_sum fun p _ => ?_)
     refine le_trans card_image_le ?_
     rw [card_product, sq]
   have hS2_R : (S2.card : ℝ) <= ∑ p ∈ P, ((distNat c p).divisors.card : ℝ) ^ 2 := by exact_mod_cast le_trans hS2_le hU2_le
   refine le_trans hS2_R ?_
   calc ∑ p ∈ P, ((distNat c p).divisors.card : ℝ) ^ 2
       <= ∑ _p ∈ P, (141 : ℝ) * Real.sqrt (N : ℝ) := by
         apply sum_le_sum; intro p hp;have hpc : p ≠ c := fun h => hcP (h ▸ hp)
         have hDpos : 1 <= distNat c p := distNat_pos_of_ne hpc.symm
         have hDle : distNat c p <= N := by
           have := mem_Icc.mp (hPsub hp);have := mem_Icc.mp hc;unfold distNat; omega
         refine le_trans (card_divisors_sq_le_sqrt hDpos) ?_
         exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hDle)) (by norm_num)
     _ = 141 * (P.card : ℝ) * Real.sqrt (N : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
 have hR_R : (R.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hR_split
 linarith

end OMA.E272
