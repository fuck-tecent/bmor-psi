import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching (Apache-2.0).
Upstream https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9/1+a/OnePlusA/Certificates/MultiBandCert.lean
Source OnePlusA.Certificates.MultiBandCert (bd6b2eeb802459cd7be6f2c1a357faed43134ae9).
Adapted for Goldbach Proofs.
-/

private def peer22Sv (i : Fin 22) : Fin 22 → ℕ := fun t => if t = i then 1 else 0

private def peer22Pv (i j : Fin 22) : Fin 22 → ℕ := fun t => peer22Sv i t + peer22Sv j t

private def peer22Pair (f : Fin 22 → ℕ) (i j : Fin 22) : ℕ :=
  if j ≤ i then (if i = j then (f i).choose 2 else f i * f j) else 0

private def peer22Triple (f : Fin 22 → ℕ) (i j k : Fin 22) : ℕ :=
  if k ≤ j ∧ j ≤ i then
    (if i = j ∧ j = k then (f i).choose 3
     else if i = j then (f i).choose 2 * f k
     else if j = k then f i * (f j).choose 2
     else f i * f j * f k) else 0

private def peer22Phi : Fin 22 → ℕ := fun i =>
  ([817333850, 749811924, 710656179, 668671136, 634667700, 607497417, 589163748, 575745358, 550727208, 466996331, 424254643, 410836253, 392502584, 365332301, 331328865, 289343822, 250188077] : List ℕ).getD i.val 0

private def peer22Psi : Fin 22 → Fin 22 → ℕ := fun i j =>
  ((([(0, 634667699), (22, 567145773), (23, 499623846), (44, 527990028), (45, 460468101), (46, 421312356),
   (66, 486004985), (67, 418483059), (68, 379327314), (69, 337342271), (88, 452001549), (89, 384479623),
   (90, 345323878), (91, 303338835), (92, 269335399), (110, 424831266), (111, 357309339), (112, 318153595),
   (113, 276168552), (114, 242165116), (115, 214994833), (132, 406497597), (133, 338975671), (134, 299819926),
   (135, 257834883), (136, 223831447), (137, 196661164), (138, 178327495), (154, 393079207), (155, 325557280),
   (156, 286401535), (157, 244416492), (158, 210413056), (159, 183242773), (160, 164909104), (161, 151490714),
   (176, 368061057), (177, 300539131), (178, 261383386), (179, 219398343), (180, 185394907), (181, 158224624),
   (182, 139890955), (183, 126472564), (198, 284330180), (199, 216808253), (200, 177652508), (201, 135667466),
   (202, 101664030), (203, 74493747), (204, 56160078), (220, 241588492), (221, 174066566), (222, 134910821),
   (223, 92925778), (224, 58922342), (225, 31752059), (242, 228170102), (243, 160648175), (244, 121492430),
   (245, 79507388), (246, 45503952), (264, 209836433), (265, 142314506), (266, 103158761), (267, 61173719),
   (286, 182666150), (287, 115144223), (288, 75988478), (308, 148662714), (309, 81140787), (330, 106677671),
   (331, 13288988), (352, 51397058)] : List (ℕ × ℕ)).find? (fun p => p.1 == i.val * 22 + j.val)).map Prod.snd).getD 0

private def peer22Chi : Fin 22 → Fin 22 → Fin 22 → ℕ := fun i j k =>
  ((([(0, 452001550), (484, 384479623), (506, 316957697), (507, 249623847), (968, 345323878), (990, 277801952),
   (991, 224351102), (1012, 242175395), (1013, 197160777), (1014, 172078587), (1452, 303338836), (1474, 241098663),
   (1475, 195252960), (1496, 214994833), (1497, 169149130), (1498, 142469624), (1518, 185065605), (1519, 141713159),
   (1520, 115609329), (1521, 86511186), (1936, 269335400), (1958, 220739023), (1959, 172861031), (1980, 192174349),
   (1981, 146341658), (1982, 120103721), (2002, 162124026), (2003, 118758567), (2004, 93364520), (2005, 62993931),
   (2024, 135386085), (2025, 96098215), (2026, 69442012), (2027, 24075942), (2420, 245400265), (2442, 200433079),
   (2443, 154747509), (2464, 173913707), (2465, 128228136), (2466, 102284439), (2486, 144304744), (2487, 100792165),
   (2488, 75103878), (2489, 34198832), (2508, 119464984), (2509, 77984693), (2510, 39230802), (2530, 93217400),
   (2531, 42979526), (2904, 224870625), (2926, 181551052), (2927, 142525063), (2948, 162154576), (2949, 114358713),
   (2950, 89135362), (2970, 138741880), (2971, 88569719), (2972, 55758534), (2973, 4502753), (2992, 108139955),
   (2993, 59871752), (2994, 20465966), (3014, 76729129), (3015, 24425129), (3036, 51181203), (3388, 210413057),
   (3410, 171267550), (3411, 135292120), (3432, 156902331), (3433, 102451725), (3434, 72803071), (3454, 132126511),
   (3455, 78214609), (3456, 30818028), (3476, 94721564), (3477, 38905704), (3498, 61465340), (3520, 30959790),
   (3872, 185394908), (3894, 150755705), (3895, 116900703), (3916, 137279328), (3917, 86359402), (3918, 22766773),
   (3938, 109699172), (3939, 28178311), (3960, 67987126), (3982, 28763819), (4356, 130427849), (4378, 68701407),
   (4400, 6145637), (4840, 58922343), (5324, 45503952), (5808, 27170283)] : List (ℕ × ℕ)).find? (fun p => p.1 == (i.val * 22 + j.val) * 22 + k.val)).map Prod.snd).getD 0

private def peer22W (f : Fin 22 → ℕ) : ℤ :=
  (∑ r : Fin 1, if (∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → f t = 0) then (1000000000 : ℤ) else 0) -
  (∑ i : Fin 22, (peer22Phi i : ℤ) * (f i : ℤ)) +
  (∑ i : Fin 22, ∑ j : Fin 22, (peer22Psi i j : ℤ) * (peer22Pair f i j : ℤ)) -
  (∑ i : Fin 22, ∑ j : Fin 22, ∑ k : Fin 22, (peer22Chi i j k : ℤ) * (peer22Triple f i j k : ℤ))

private lemma peer22_ite_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private lemma peer22_ite_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private lemma sum_peer22Pv (i j : Fin 22) :
    (∑ t : Fin 22, peer22Pv i j t) = 2 := by
  unfold peer22Pv
  rw [Finset.sum_add_distrib]
  have hs : ∀ k : Fin 22, (∑ t : Fin 22, peer22Sv k t) = 1 := fun k => by simp [peer22Sv]
  rw [hs i, hs j]

private lemma choose_two_eq_zero_of_le_one {n : ℕ} (h : n ≤ 1) : Nat.choose n 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

private lemma choose_three_eq_zero_of_le_two {n : ℕ} (h : n ≤ 2) : Nat.choose n 3 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

private lemma add_le_sum_two (c : Fin 22 → ℕ) {a b : Fin 22} (hab : a ≠ b) :
    c a + c b ≤ ∑ x : Fin 22, c x := by
  have hsub : ({a, b} : Finset (Fin 22)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (∑ x ∈ ({a, b} : Finset (Fin 22)), c x) ≤ ∑ x ∈ Finset.univ, c x :=
    Finset.sum_le_sum_of_subset (f := c) hsub
  rwa [Finset.sum_pair hab] at hle

private lemma add_le_sum_three (c : Fin 22 → ℕ) {a b d : Fin 22}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    c a + c b + c d ≤ ∑ x : Fin 22, c x := by
  have hsub : ({a, b, d} : Finset (Fin 22)) ⊆ Finset.univ := Finset.subset_univ _
  have ha_not : a ∉ ({b, d} : Finset (Fin 22)) := by simp [hab, had]
  have hsum3 : (∑ x ∈ ({a, b, d} : Finset (Fin 22)), c x) = c a + (c b + c d) := by
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbd]
  have hle : (∑ x ∈ ({a, b, d} : Finset (Fin 22)), c x) ≤ ∑ x ∈ Finset.univ, c x :=
    Finset.sum_le_sum_of_subset (f := c) hsub
  rw [hsum3] at hle
  omega

private lemma peer22Pair_eq_zero_of_sum_le_one {f : Fin 22 → ℕ}
    (hsum : (∑ x : Fin 22, f x) ≤ 1) (a b : Fin 22) :
    peer22Pair f a b = 0 := by
  unfold peer22Pair
  by_cases hba : b ≤ a
  · rw [peer22_ite_pos hba]
    by_cases hab : a = b
    · rw [peer22_ite_pos hab]
      have hle : f a ≤ ∑ x : Fin 22, f x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      exact choose_two_eq_zero_of_le_one (by omega)
    · rw [peer22_ite_neg hab]
      have h2 := add_le_sum_two f hab
      have hz : f a = 0 ∨ f b = 0 := by omega
      rcases hz with ha0 | hb0
      · rw [ha0, zero_mul]
      · rw [hb0, mul_zero]
  · rw [peer22_ite_neg hba]

private lemma peer22Triple_eq_zero_of_sum_le_two {c : Fin 22 → ℕ}
    (hsum : (∑ x : Fin 22, c x) ≤ 2) (a b d : Fin 22) :
    peer22Triple c a b d = 0 := by
  unfold peer22Triple
  by_cases hord : d ≤ b ∧ b ≤ a
  · rw [peer22_ite_pos hord]
    by_cases h3 : a = b ∧ b = d
    · rw [peer22_ite_pos h3]
      have hle : c a ≤ ∑ x : Fin 22, c x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      exact choose_three_eq_zero_of_le_two (by omega)
    · rw [peer22_ite_neg h3]
      by_cases hab : a = b
      · rw [peer22_ite_pos hab]
        have hbd : b ≠ d := fun h => h3 ⟨hab, h⟩
        have had : a ≠ d := hab ▸ hbd
        have h2 := add_le_sum_two c had
        by_cases hca : c a ≤ 1
        · rw [choose_two_eq_zero_of_le_one hca, zero_mul]
        · have hcd : c d = 0 := by omega
          rw [hcd, mul_zero]
      · rw [peer22_ite_neg hab]
        by_cases hbd : b = d
        · rw [peer22_ite_pos hbd]
          have h2 := add_le_sum_two c hab
          by_cases hcb : c b ≤ 1
          · rw [choose_two_eq_zero_of_le_one hcb, mul_zero]
          · have hca : c a = 0 := by omega
            rw [hca, zero_mul]
        · rw [peer22_ite_neg hbd]
          have had : a ≠ d := by
            intro heq
            subst heq
            exact hab (le_antisymm hord.1 hord.2)
          have h3sum := add_le_sum_three c hab had hbd
          have hzero : c a = 0 ∨ c b = 0 ∨ c d = 0 := by omega
          rcases hzero with hza | hzb | hzd
          · simp [hza]
          · simp [hzb]
          · simp [hzd]
  · rw [peer22_ite_neg hord]

private lemma peer22Pair_peer22Pv_eq {i j : Fin 22} (hji : j ≤ i) (a b : Fin 22) :
    peer22Pair (peer22Pv i j) a b = if a = i ∧ b = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases htarget : a = i ∧ b = i
    · rcases htarget with ⟨rfl, rfl⟩
      simp [peer22Pair, peer22Pv, peer22Sv]
    · rw [peer22_ite_neg htarget]
      unfold peer22Pair
      by_cases hba : b ≤ a
      · rw [peer22_ite_pos hba]
        by_cases hab : a = b
        · subst hab
          rw [peer22_ite_pos rfl]
          have hai : a ≠ i := fun h => htarget ⟨h, h⟩
          simp [peer22Pv, peer22Sv, hai]
        · rw [peer22_ite_neg hab]
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := Ne.symm hab
            simp [peer22Pv, peer22Sv, hbi]
          · simp [peer22Pv, peer22Sv, hai]
      · rw [peer22_ite_neg hba]
  · by_cases htarget : a = i ∧ b = j
    · rcases htarget with ⟨rfl, rfl⟩
      have hba_ne : b ≠ a := Ne.symm hij
      simp [peer22Pair, hji, hij, hba_ne, peer22Pv, peer22Sv]
    · rw [peer22_ite_neg htarget]
      unfold peer22Pair
      by_cases hba : b ≤ a
      · rw [peer22_ite_pos hba]
        by_cases hab : a = b
        · subst hab
          rw [peer22_ite_pos rfl]
          have hle1 : peer22Pv i j a ≤ 1 := by
            unfold peer22Pv peer22Sv
            by_cases hai : a = i
            · subst hai
              have hne : a ≠ j := hij
              simp [hne]
            · by_cases haj : a = j
              · subst haj
                have hji' : a ≠ i := Ne.symm hij
                simp [hji']
              · simp [hai, haj]
          exact choose_two_eq_zero_of_le_one hle1
        · rw [peer22_ite_neg hab]
          have hlt_ab : b < a := lt_of_le_of_ne hba (Ne.symm hab)
          have hlt_ji : j < i := lt_of_le_of_ne hji (Ne.symm hij)
          by_cases hai : a = i
          · subst hai
            have hbj : b ≠ j := fun h => htarget ⟨rfl, h⟩
            have hbi : b ≠ a := Ne.symm hab
            simp [peer22Pv, peer22Sv, hbi, hbj]
          · by_cases haj : a = j
            · subst haj
              have hbi : b ≠ i := by
                intro hbi; subst hbi
                exact absurd (lt_trans hlt_ab hlt_ji) (lt_irrefl _)
              have hbj : b ≠ a := Ne.symm hab
              simp [peer22Pv, peer22Sv, hbi, hbj]
            · simp [peer22Pv, peer22Sv, hai, haj]
      · rw [peer22_ite_neg hba]

private theorem peer22W_zero : peer22W (fun _ => (0 : ℕ)) = (1000000000 : ℤ) := by
  unfold peer22W
  dsimp only
  have hroot :
      (∑ r : Fin 1, if (∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → 0 = 0) then (1000000000 : ℤ) else 0) =
        (1000000000 : ℤ) := by
    rw [Fin.sum_univ_one]
    have hcond : ∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → 0 = 0 := by
      intro t ht
      rfl
    rw [if_pos hcond]
  have hs1 : (∑ a : Fin 22, (peer22Phi a : ℤ) * ((0 : ℕ) : ℤ)) = 0 := by simp
  have hs2 :
      (∑ a : Fin 22, ∑ b : Fin 22, (peer22Psi a b : ℤ) * (peer22Pair (fun _ => 0) a b : ℤ)) = 0 := by
    have hpair0 : ∀ a b : Fin 22, peer22Pair (fun _ => 0) a b = 0 :=
      fun a b => peer22Pair_eq_zero_of_sum_le_one (by simp) a b
    simp [hpair0]
  have hs3 :
      (∑ a : Fin 22, ∑ b : Fin 22, ∑ d : Fin 22,
          (peer22Chi a b d : ℤ) * (peer22Triple (fun _ => 0) a b d : ℤ)) = 0 := by
    have hle2 : (∑ x : Fin 22, (fun _ : Fin 22 => (0 : ℕ)) x) ≤ 2 := by simp
    simp [peer22Triple_eq_zero_of_sum_le_two hle2]
  rw [hroot, hs1, hs2, hs3]
  ring

private theorem peer22W_single (i : Fin 22) :
    peer22W (peer22Sv i) = (1000000000 : ℤ) - (peer22Phi i : ℤ) := by
  unfold peer22W
  have hroot :
      (∑ r : Fin 1, if (∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → peer22Sv i t = 0) then
          (1000000000 : ℤ) else 0) = (1000000000 : ℤ) := by
    rw [Fin.sum_univ_one]
    have hcond : ∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → peer22Sv i t = 0 := by
      intro t ht
      have ht' : t.val < 0 := ht
      exact absurd ht' (Nat.not_lt_zero _)
    rw [if_pos hcond]
  have hs1 : (∑ a : Fin 22, (peer22Phi a : ℤ) * (peer22Sv i a : ℤ)) = (peer22Phi i : ℤ) := by
    simp [peer22Sv]
  have hs2 :
      (∑ a : Fin 22, ∑ b : Fin 22, (peer22Psi a b : ℤ) * (peer22Pair (peer22Sv i) a b : ℤ)) = 0 := by
    have hpair0 : ∀ a b : Fin 22, peer22Pair (peer22Sv i) a b = 0 :=
      fun a b => peer22Pair_eq_zero_of_sum_le_one (by simp [peer22Sv]) a b
    simp [hpair0]
  have hs3 :
      (∑ a : Fin 22, ∑ b : Fin 22, ∑ d : Fin 22,
          (peer22Chi a b d : ℤ) * (peer22Triple (peer22Sv i) a b d : ℤ)) = 0 := by
    have hle2 : (∑ x : Fin 22, peer22Sv i x) ≤ 2 := by simp [peer22Sv]
    simp [peer22Triple_eq_zero_of_sum_le_two hle2]
  rw [hroot, hs1, hs2, hs3]
  ring

private theorem peer22W_pair (i j : Fin 22) (hji : j ≤ i) :
    peer22W (peer22Pv i j) =
      (1000000000 : ℤ) - (peer22Phi i : ℤ) - (peer22Phi j : ℤ) + (peer22Psi i j : ℤ) := by
  unfold peer22W
  have hroot :
      (∑ r : Fin 1, if (∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → peer22Pv i j t = 0) then
          (1000000000 : ℤ) else 0) = (1000000000 : ℤ) := by
    rw [Fin.sum_univ_one]
    have hcond : ∀ t : Fin 22, t < (⟨0, by decide⟩ : Fin 22) → peer22Pv i j t = 0 := by
      intro t ht
      have ht' : t.val < 0 := ht
      exact absurd ht' (Nat.not_lt_zero _)
    rw [if_pos hcond]
  have hs1 :
      (∑ a : Fin 22, (peer22Phi a : ℤ) * (peer22Pv i j a : ℤ)) =
        (peer22Phi i : ℤ) + (peer22Phi j : ℤ) := by
    have hcast : ∀ a : Fin 22,
        (peer22Phi a : ℤ) * (peer22Pv i j a : ℤ) =
          (peer22Phi a : ℤ) * (peer22Sv i a : ℤ) + (peer22Phi a : ℤ) * (peer22Sv j a : ℤ) := by
      intro a
      unfold peer22Pv
      push_cast
      ring
    simp_rw [hcast]
    rw [Finset.sum_add_distrib]
    simp [peer22Sv]
  have hs2 :
      (∑ a : Fin 22, ∑ b : Fin 22, (peer22Psi a b : ℤ) * (peer22Pair (peer22Pv i j) a b : ℤ)) =
        (peer22Psi i j : ℤ) := by
    have hinner : ∀ a : Fin 22,
        (∑ b : Fin 22, (peer22Psi a b : ℤ) * (peer22Pair (peer22Pv i j) a b : ℤ)) =
          if a = i then (peer22Psi i j : ℤ) else 0 := by
      intro a
      by_cases hai : a = i
      · subst hai
        have hterm : ∀ b : Fin 22,
            (peer22Psi a b : ℤ) * (peer22Pair (peer22Pv a j) a b : ℤ) =
              if b = j then (peer22Psi a j : ℤ) else 0 := by
          intro b
          rw [peer22Pair_peer22Pv_eq hji a b]
          by_cases hbj : b = j
          · subst hbj
            simp
          · simp [hbj]
        simp_rw [hterm]
        simp
      · have hterm : ∀ b : Fin 22,
            (peer22Psi a b : ℤ) * (peer22Pair (peer22Pv i j) a b : ℤ) = 0 := by
          intro b
          rw [peer22Pair_peer22Pv_eq hji a b]
          simp [hai]
        simp [hterm, hai]
    simp_rw [hinner]
    simp
  have hs3 :
      (∑ a : Fin 22, ∑ b : Fin 22, ∑ d : Fin 22,
          (peer22Chi a b d : ℤ) * (peer22Triple (peer22Pv i j) a b d : ℤ)) = 0 := by
    have hle2 : (∑ x : Fin 22, peer22Pv i j x) ≤ 2 := by
      rw [sum_peer22Pv]
    simp [peer22Triple_eq_zero_of_sum_le_two hle2]
  rw [hroot, hs1, hs2, hs3]
  ring

private theorem peer22_bounds :
    peer22W (fun _ => (0 : ℕ)) ≤ (1000000000 : ℤ) ∧
    (∀ i : Fin 22, peer22W (peer22Sv i) ≤ (1000000000 : ℤ)) ∧
    (∀ i j : Fin 22, j ≤ i → peer22W (peer22Pv i j) ≤ (1000000000 : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [peer22W_zero]
  · intro i
    rw [peer22W_single i]
    have hphi : (0 : ℤ) ≤ (peer22Phi i : ℤ) := Nat.cast_nonneg (peer22Phi i)
    exact sub_le_self _ hphi
  · intro i j hji
    rw [peer22W_pair i j hji]
    have hfinal : ∀ a b : Fin 22, b ≤ a →
        (1000000000 : ℤ) - (peer22Phi a : ℤ) - (peer22Phi b : ℤ) + (peer22Psi a b : ℤ) ≤
          (1000000000 : ℤ) := by
      decide
    exact hfinal i j hji

theorem Conjectures.EmberEdisonNumberTheory.BuchstabPeer22BandWeights :
    (let e := fun (i j : Fin 22) => if i = j then (1 : ℕ) else 0
      let pair := fun (f : Fin 22 → ℕ) (i j : Fin 22) =>
          if j ≤ i then (if i = j then (f i).choose 2 else f i * f j) else 0
      let triple := fun (f : Fin 22 → ℕ) (i j k : Fin 22) =>
          if k ≤ j ∧ j ≤ i then
            (if i = j ∧ j = k then (f i).choose 3
             else if i = j then (f i).choose 2 * f k
             else if j = k then f i * (f j).choose 2
             else f i * f j * f k) else 0
      let b : Fin 22 → ℕ := fun i =>
        ([817333850, 749811924, 710656179, 668671136, 634667700, 607497417, 589163748, 575745358, 550727208, 466996331, 424254643, 410836253, 392502584, 365332301, 331328865, 289343822, 250188077] : List ℕ).getD i.val 0
      let c : Fin 22 → Fin 22 → ℕ := fun i j =>
        ((([(0, 634667699), (22, 567145773), (23, 499623846), (44, 527990028), (45, 460468101), (46, 421312356),
          (66, 486004985), (67, 418483059), (68, 379327314), (69, 337342271), (88, 452001549), (89, 384479623),
          (90, 345323878), (91, 303338835), (92, 269335399), (110, 424831266), (111, 357309339), (112, 318153595),
          (113, 276168552), (114, 242165116), (115, 214994833), (132, 406497597), (133, 338975671), (134, 299819926),
          (135, 257834883), (136, 223831447), (137, 196661164), (138, 178327495), (154, 393079207), (155, 325557280),
          (156, 286401535), (157, 244416492), (158, 210413056), (159, 183242773), (160, 164909104), (161, 151490714),
          (176, 368061057), (177, 300539131), (178, 261383386), (179, 219398343), (180, 185394907), (181, 158224624),
          (182, 139890955), (183, 126472564), (198, 284330180), (199, 216808253), (200, 177652508), (201, 135667466),
          (202, 101664030), (203, 74493747), (204, 56160078), (220, 241588492), (221, 174066566), (222, 134910821),
          (223, 92925778), (224, 58922342), (225, 31752059), (242, 228170102), (243, 160648175), (244, 121492430),
          (245, 79507388), (246, 45503952), (264, 209836433), (265, 142314506), (266, 103158761), (267, 61173719),
          (286, 182666150), (287, 115144223), (288, 75988478), (308, 148662714), (309, 81140787), (330, 106677671),
          (331, 13288988), (352, 51397058)] : List (ℕ × ℕ)).find? (fun p => p.1 == i.val * 22 + j.val)).map Prod.snd).getD 0
      let d : Fin 22 → Fin 22 → Fin 22 → ℕ := fun i j k =>
        ((([(0, 452001550), (484, 384479623), (506, 316957697), (507, 249623847), (968, 345323878), (990, 277801952),
          (991, 224351102), (1012, 242175395), (1013, 197160777), (1014, 172078587), (1452, 303338836), (1474, 241098663),
          (1475, 195252960), (1496, 214994833), (1497, 169149130), (1498, 142469624), (1518, 185065605), (1519, 141713159),
          (1520, 115609329), (1521, 86511186), (1936, 269335400), (1958, 220739023), (1959, 172861031), (1980, 192174349),
          (1981, 146341658), (1982, 120103721), (2002, 162124026), (2003, 118758567), (2004, 93364520), (2005, 62993931),
          (2024, 135386085), (2025, 96098215), (2026, 69442012), (2027, 24075942), (2420, 245400265), (2442, 200433079),
          (2443, 154747509), (2464, 173913707), (2465, 128228136), (2466, 102284439), (2486, 144304744), (2487, 100792165),
          (2488, 75103878), (2489, 34198832), (2508, 119464984), (2509, 77984693), (2510, 39230802), (2530, 93217400),
          (2531, 42979526), (2904, 224870625), (2926, 181551052), (2927, 142525063), (2948, 162154576), (2949, 114358713),
          (2950, 89135362), (2970, 138741880), (2971, 88569719), (2972, 55758534), (2973, 4502753), (2992, 108139955),
          (2993, 59871752), (2994, 20465966), (3014, 76729129), (3015, 24425129), (3036, 51181203), (3388, 210413057),
          (3410, 171267550), (3411, 135292120), (3432, 156902331), (3433, 102451725), (3434, 72803071), (3454, 132126511),
          (3455, 78214609), (3456, 30818028), (3476, 94721564), (3477, 38905704), (3498, 61465340), (3520, 30959790),
          (3872, 185394908), (3894, 150755705), (3895, 116900703), (3916, 137279328), (3917, 86359402), (3918, 22766773),
          (3938, 109699172), (3939, 28178311), (3960, 67987126), (3982, 28763819), (4356, 130427849), (4378, 68701407),
          (4400, 6145637), (4840, 58922343), (5324, 45503952), (5808, 27170283)] : List (ℕ × ℕ)).find? (fun p => p.1 == (i.val * 22 + j.val) * 22 + k.val)).map Prod.snd).getD 0
      let w := fun (f : Fin 22 → ℕ) =>
          (∑ r : Fin 1, if (∀ t : Fin 22, t < (⟨0, Nat.zero_lt_succ 21⟩ : Fin 22) → f t = 0) then (1000000000 : ℤ) else 0) -
          (∑ i : Fin 22, (b i : ℤ) * (f i : ℤ)) +
          (∑ i : Fin 22, ∑ j : Fin 22, (c i j : ℤ) * (pair f i j : ℤ)) -
          (∑ i : Fin 22, ∑ j : Fin 22, ∑ k : Fin 22, (d i j k : ℤ) * (triple f i j k : ℤ))
      w (fun _ => 0) ≤ (1000000000 : ℤ) ∧
      (∀ i : Fin 22, w (e i) ≤ (1000000000 : ℤ)) ∧
      (∀ i j : Fin 22, j ≤ i → w (fun t => e i t + e j t) ≤ (1000000000 : ℤ))) := by
  dsimp only
  have he : ∀ i t : Fin 22, (if i = t then (1 : ℕ) else 0) = peer22Sv i t := by
    intro i t
    dsimp only [peer22Sv]
    by_cases h : i = t
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  refine ⟨?_, ?_, ?_⟩
  · exact peer22_bounds.1
  · intro i
    have hfi : (fun t : Fin 22 => if i = t then (1 : ℕ) else 0) = peer22Sv i := by
      funext t
      exact he i t
    change peer22W (fun t => if i = t then 1 else 0) ≤ 1000000000
    rw [hfi]
    exact peer22_bounds.2.1 i
  · intro i j hji
    have hpij : (fun t : Fin 22 => (if i = t then (1 : ℕ) else 0) + (if j = t then (1 : ℕ) else 0)) =
        peer22Pv i j := by
      funext t
      dsimp only [peer22Pv]
      rw [he i t, he j t]
    change peer22W (fun t => (if i = t then 1 else 0) + (if j = t then 1 else 0)) ≤ 1000000000
    rw [hpij]
    exact peer22_bounds.2.2 i j hji
