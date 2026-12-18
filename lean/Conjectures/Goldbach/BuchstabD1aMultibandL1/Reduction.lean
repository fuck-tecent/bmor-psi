import Mathlib

set_option maxHeartbeats 2000000 in
theorem multiband_of_count : (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let R : ℕ := 1
    let M : ℕ := 22
    let root : Fin R → Fin M := fun _ => 0
    let D : ℕ := 1000000000
    let γ : Fin R → ℕ := fun _ => 1000000000
    let φ : Fin 22 → ℕ := fun i =>
      ([817333850, 749811924, 710656179, 668671136, 634667700, 607497417, 589163748, 575745358, 550727208, 466996331, 424254643, 410836253, 392502584, 365332301, 331328865, 289343822, 250188077] : List ℕ).getD i.val 0
    let ψ : Fin 22 → Fin 22 → ℕ := fun i j =>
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
    let χ : Fin 22 → Fin 22 → Fin 22 → ℕ := fun i j k =>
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
    (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2373979 / 1000000 - η) * Θ N ≤
        (((Finset.range N).filter fun p => p.Prime ∧ Nat.Coprime (N - p) N ∧
          (N - p).primeFactorsList.length ≤ 2).card : ℝ)) →
    ∃ B : ℕ → Fin (M + 1) → ℝ,
      let pairWays (c : Fin M → ℕ) (i j : Fin M) : ℕ :=
        if j ≤ i then (if i = j then (c i).choose 2 else c i * c j) else 0
      let tripleWays (c : Fin M → ℕ) (i j k : Fin M) : ℕ :=
        if k ≤ j ∧ j ≤ i then
          if i = j ∧ j = k then (c i).choose 3
          else if i = j then (c i).choose 2 * c k
          else if j = k then c i * (c j).choose 2
          else c i * c j * c k
        else 0
      let weight (c : Fin M → ℕ) : ℤ :=
        (∑ r : Fin R, if (∀ j : Fin M, j < root r → c j = 0) then (γ r : ℤ) else 0) -
        (∑ i : Fin M, (φ i : ℤ) * (c i : ℤ)) +
        (∑ i : Fin M, ∑ j : Fin M, (ψ i j : ℤ) * (pairWays c i j : ℤ)) -
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (χ i j k : ℤ) * (tripleWays c i j k : ℤ))
      (∀ N : ℕ, 4 ≤ N → (∀ i : Fin M, B N i.castSucc < B N i.succ) ∧
        B N (Fin.last M) = (N : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let P := (Finset.range N).filter fun p : ℕ => p.Prime ∧ Nat.Coprime (N - p) N ∧
          (∀ q : ℕ, q.Prime → q ∣ N - p → B N 0 ≤ (q : ℝ))
        let total : ℤ := ∑ p ∈ P,
          let factors := (N - p).primeFactorsList
          let c (i : Fin M) := factors.countP (fun q : ℕ =>
            decide (B N i.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B N i.succ))
          let w := weight c
          w - (if 3 ≤ factors.length then max 0 w else 0)
        (D : ℝ) * ((2373979 / 1000000 - η) * Θ N) ≤ (total : ℝ))) := by
  classical
  intro C2 Θ R M root D γ φ ψ χ h
  let B : ℕ → Fin 23 → ℝ := fun N i => if i.val = 22 then N else (i.val : ℝ) - 22
  refine ⟨B, ?_⟩
  intro pairWays tripleWays weight
  constructor
  · intro N hN
    refine ⟨fun i => ?_, by simp [B, M]⟩
    change Fin 22 at i
    simp only [B, Fin.val_castSucc, Fin.val_succ, ite_eq_right (Nat.ne_of_lt i.isLt)]
    split <;> push_cast <;> linarith [show (i.val : ℝ) < 22 by exact_mod_cast i.isLt, Nat.cast_nonneg (α := ℝ) N]
  intro η hη
  obtain ⟨T, ht⟩ := h η hη
  refine ⟨T, fun N hN he => ?_⟩
  intro P total
  have hp : P = (Finset.range N).filter fun p => p.Prime ∧ Nat.Coprime (N - p) N := by
    ext p
    simp only [P, Finset.mem_filter, B, Fin.val_zero, Nat.cast_zero, OfNat.zero_ne_ofNat,
      ite_false]
    exact ⟨fun x => ⟨x.1,x.2.1,x.2.2.1⟩, fun x => ⟨x.1,x.2.1,x.2.2,fun q _ _ => by
      linarith [Nat.cast_nonneg (α := ℝ) q]⟩⟩
  have hw (c : Fin 22 → ℕ) (hc : ∀ i, i.val < 21 → c i = 0) : weight c = (D : ℤ) := by
    have hs : ∀ i, (φ i : ℤ) * (c i : ℤ) = 0 := by
      intro i
      by_cases hi : i.val < 21
      · rw [hc i hi]; simp
      have hi' : i.val = 21 := by omega
      simp [φ, hi', List.getD]
    have lookup (l : List (ℕ × ℕ)) (x m : ℕ) (hx : m ≤ x)
        (hl : l.all (fun p => decide (p.1 < m)) = true) :
        (((l.find? (fun p => p.1 == x)).map Prod.snd).getD 0) = 0 := by
      have hn : l.find? (fun p => p.1 == x) = none := by
        apply List.find?_eq_none.mpr
        intro p hp
        have hlt := of_decide_eq_true (List.all_eq_true.mp hl p hp)
        simp [ne_of_lt (lt_of_lt_of_le hlt hx)]
      rw [hn]; rfl
    have hψ (i j : Fin 22) (hi : i.val = 21) : ψ i j = 0 := by
      unfold ψ
      apply lookup _ _ 462 (by omega)
      decide +kernel
    have hχ (i j k : Fin 22) (hi : i.val = 21) : χ i j k = 0 := by
      unfold χ
      apply lookup _ _ 6000 (by omega)
      decide +kernel
    have hpair (i j : Fin 22) : (ψ i j : ℤ) * (pairWays c i j : ℤ) = 0 := by
      by_cases hi : i.val < 21
      · simp [pairWays, hc i hi]
      rw [hψ i j (by omega)]; simp
    have htriple (i j k : Fin 22) : (χ i j k : ℤ) * (tripleWays c i j k : ℤ) = 0 := by
      by_cases hi : i.val < 21
      · simp [tripleWays, hc i hi]
      rw [hχ i j k (by omega)]; simp
    simp only [weight, hs, hpair, htriple, Finset.sum_const_zero, sub_zero, add_zero]
    simp [R, root, γ, D]
  have ht' : total = (D : ℤ) * ((P.filter fun p => (N-p).primeFactorsList.length ≤ 2).card : ℤ) := by
    unfold total
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter (s := P)]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [hw _ (by
      intro i hi
      apply List.countP_eq_zero.mpr
      intro q _
      simp only [B, Fin.val_succ, ite_eq_right (show i.val + 1 ≠ 22 by omega), decide_eq_true_eq]
      push_cast
      intro hq
      linarith [show (i.val : ℝ) < 21 by exact_mod_cast hi, hq.2, Nat.cast_nonneg (α := ℝ) q])]
    by_cases hl : 3 ≤ (N-p).primeFactorsList.length
    · simp [hl, show ¬ (N-p).primeFactorsList.length ≤ 2 by omega]
    simp [hl, show (N-p).primeFactorsList.length ≤ 2 by omega]
  rw [ht', hp, Finset.filter_filter]
  push_cast
  simp only [and_assoc]
  exact mul_le_mul_of_nonneg_left (ht N hN he) (by positivity)
