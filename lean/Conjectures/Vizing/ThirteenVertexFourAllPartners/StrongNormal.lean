import Conjectures.Vizing.ThirteenVertexFourAllPartners.Swar

section

open Finset
open scoped Classical

namespace Vizing13

noncomputable section

def nonClosed (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter fun y => ¬ Cvr G x y

theorem mem_nonClosed {G : SimpleGraph V} {x y : V} :
    y ∈ nonClosed G x ↔ ¬ Cvr G x y := by
  simp [nonClosed]

private theorem map_neighbors (G : SimpleGraph V) (e : Equiv.Perm V) (x : V) :
    (neighbors (relabel G e) x).map e.toEmbedding = neighbors G (e x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    have hadj : (relabel G e).Adj x z := mem_neighbors.mp hz
    exact mem_neighbors.mpr hadj
  · intro hy
    apply mem_map.mpr
    refine ⟨e.symm y, mem_neighbors.mpr ?_, by simp⟩
    change G.Adj (e x) (e (e.symm y))
    simpa using mem_neighbors.mp hy

def eN2 (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter fun p : V × V => G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2).card

def eN (G : SimpleGraph V) (v : V) : ℕ := eN2 G v / 2

def dSum (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ x ∈ neighbors G v, degree G x

def ea2 (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter fun p : V × V => ¬ Cvr G v p.1 ∧ ¬ Cvr G v p.2 ∧ G.Adj p.1 p.2).card

def ea (G : SimpleGraph V) (v : V) : ℕ := ea2 G v / 2

def tsN (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ x ∈ neighbors G v, eN G x

def w3N (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ x ∈ neighbors G v, dSum G x

def rootScore (G : SimpleGraph V) (v : V) : ℕ :=
  (((ea G v * 128 + eN G v) * 256 + dSum G v) * 1024 + tsN G v) * 2048 + w3N G v

private theorem card_symm_pairs (P : V → V → Prop)
    (hsym : ∀ x y, P x y → P y x) (hirr : ∀ x, ¬ P x x) :
    (univ.filter fun p : V × V => P p.1 p.2).card =
      2 * (univ.filter fun p : V × V => p.1 < p.2 ∧ P p.1 p.2).card := by
  let S := univ.filter fun p : V × V => P p.1 p.2
  let A := univ.filter fun p : V × V => p.1 < p.2 ∧ P p.1 p.2
  let B := univ.filter fun p : V × V => p.2 < p.1 ∧ P p.1 p.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have h1 := (mem_filter.mp hpa).2.1
    have h2 := (mem_filter.mp hpb).2.1
    exact lt_asymm h1 h2
  have hunion : S = A ∪ B := by
    ext p
    simp only [S, A, B, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, hp⟩
      · exact (hirr p.1 (heq ▸ hp)).elim
      · exact Or.inr ⟨hgt, hp⟩
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      have h := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _, h.1, hsym _ _ h.2⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, h.1, hsym _ _ h.2⟩, rfl⟩
  change S.card = 2 * A.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB, two_mul]

theorem eN_eq_upper (G : SimpleGraph V) (v : V) :
    eN G v = (univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2).card := by
  unfold eN eN2
  have h := card_symm_pairs (fun x y => G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)
    (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩) (fun _ ⟨_, _, h3⟩ => G.ne_of_adj h3 rfl)
  have heq : (univ.filter fun p : V × V => G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2).card =
      2 * (univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2).card := by
    convert h
  rw [heq]
  exact Nat.mul_div_right _ (by decide)

theorem ea_eq_upper (G : SimpleGraph V) (v : V) :
    ea G v = (univ.filter fun p : V × V => p.1 < p.2 ∧ ¬ Cvr G v p.1 ∧ ¬ Cvr G v p.2 ∧ G.Adj p.1 p.2).card := by
  unfold ea ea2
  have h := card_symm_pairs (fun x y => ¬ Cvr G v x ∧ ¬ Cvr G v y ∧ G.Adj x y)
    (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩) (fun _ ⟨_, _, h3⟩ => G.ne_of_adj h3 rfl)
  have heq : (univ.filter fun p : V × V => ¬ Cvr G v p.1 ∧ ¬ Cvr G v p.2 ∧ G.Adj p.1 p.2).card =
      2 * (univ.filter fun p : V × V => p.1 < p.2 ∧ ¬ Cvr G v p.1 ∧ ¬ Cvr G v p.2 ∧ G.Adj p.1 p.2).card := by
    convert h
  rw [heq]
  exact Nat.mul_div_right _ (by decide)

theorem degree_le_twelve (G : SimpleGraph V) (v : V) : degree G v ≤ 12 := by
  have hsub : neighbors G v ⊆ univ.erase v := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_neighbors.mp hx).ne', mem_univ _⟩
  calc degree G v = (neighbors G v).card := rfl
    _ ≤ (univ.erase v).card := card_le_card hsub
    _ = 12 := by simp [card_erase_of_mem (mem_univ v)]

theorem eN_lt (G : SimpleGraph V) (v : V) : eN G v < 128 := by
  rw [eN_eq_upper]
  have hsub : (univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2) ⊆
      univ.filter (fun p : V × V => p.1 < p.2) := by
    intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  have hc : (univ.filter (fun p : V × V => p.1 < p.2)).card = 78 := by decide
  exact (card_le_card hsub).trans_lt (by omega)

theorem ea_lt (G : SimpleGraph V) (v : V) : ea G v < 128 := by
  rw [ea_eq_upper]
  have hsub : (univ.filter fun p : V × V => p.1 < p.2 ∧ ¬ Cvr G v p.1 ∧ ¬ Cvr G v p.2 ∧ G.Adj p.1 p.2) ⊆
      univ.filter (fun p : V × V => p.1 < p.2) := by
    intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  have hc : (univ.filter (fun p : V × V => p.1 < p.2)).card = 78 := by decide
  exact (card_le_card hsub).trans_lt (by omega)

theorem dSum_lt (G : SimpleGraph V) (v : V) : dSum G v < 256 := by
  have h1 : dSum G v ≤ ∑ _x ∈ neighbors G v, 12 :=
    sum_le_sum fun x _ => degree_le_twelve G x
  rw [sum_const, smul_eq_mul] at h1
  have h2 := degree_le_twelve G v
  change (neighbors G v).card ≤ 12 at h2
  omega

theorem tsN_lt (G : SimpleGraph V) (v : V) : tsN G v < 1024 := by
  have h1 : tsN G v ≤ ∑ _x ∈ neighbors G v, 78 := by
    refine sum_le_sum fun x _ => ?_
    rw [eN_eq_upper]
    have hsub : (univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2) ⊆
        univ.filter (fun p : V × V => p.1 < p.2) := by
      intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
    have hc : (univ.filter (fun p : V × V => p.1 < p.2)).card = 78 := by decide
    exact (card_le_card hsub).trans (by omega)
  rw [sum_const, smul_eq_mul] at h1
  have h2 := degree_le_twelve G v
  change (neighbors G v).card ≤ 12 at h2
  omega

theorem w3N_lt (G : SimpleGraph V) (v : V) : w3N G v < 2048 := by
  have h1 : w3N G v ≤ ∑ _x ∈ neighbors G v, 144 := by
    refine sum_le_sum fun x _ => ?_
    have hd : dSum G x ≤ ∑ _y ∈ neighbors G x, 12 := sum_le_sum fun y _ => degree_le_twelve G y
    rw [sum_const, smul_eq_mul] at hd
    have hdx := degree_le_twelve G x
    change (neighbors G x).card ≤ 12 at hdx
    omega
  rw [sum_const, smul_eq_mul] at h1
  have h2 := degree_le_twelve G v
  change (neighbors G v).card ≤ 12 at h2
  omega

theorem rootScore_lt (G : SimpleGraph V) (v : V) : rootScore G v < 2 ^ 45 := by
  have h1 := ea_lt G v
  have h2 := eN_lt G v
  have h3 := dSum_lt G v
  have h4 := tsN_lt G v
  have h5 := w3N_lt G v
  unfold rootScore
  omega

private theorem eN2_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    eN2 (relabel G e) v = eN2 G (e v) := by
  unfold eN2
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, h.1, h.2.1, h.2.2⟩
  · intro p _ q _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro p hp
    have h := (mem_filter.mp hp).2
    refine ⟨(e.symm p.1, e.symm p.2), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, by simp⟩
    · change G.Adj (e v) (e (e.symm p.1)); simpa using h.1
    · change G.Adj (e v) (e (e.symm p.2)); simpa using h.2.1
    · change G.Adj (e (e.symm p.1)) (e (e.symm p.2)); simpa using h.2.2

theorem eN_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    eN (relabel G e) v = eN G (e v) := by
  simp only [eN, eN2_relabel]

private theorem ea2_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    ea2 (relabel G e) v = ea2 G (e v) := by
  unfold ea2
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,
      fun hc => h.1 ((cvr_relabel e).mpr hc),
      fun hc => h.2.1 ((cvr_relabel e).mpr hc), h.2.2⟩
  · intro p _ q _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro p hp
    have h := (mem_filter.mp hp).2
    refine ⟨(e.symm p.1, e.symm p.2), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, by simp⟩
    · intro hc; have hc' := (cvr_relabel e).mp hc; simp only [Equiv.apply_symm_apply] at hc'; exact h.1 hc'
    · intro hc; have hc' := (cvr_relabel e).mp hc; simp only [Equiv.apply_symm_apply] at hc'; exact h.2.1 hc'
    · change G.Adj (e (e.symm p.1)) (e (e.symm p.2)); simpa using h.2.2

theorem ea_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    ea (relabel G e) v = ea G (e v) := by
  simp only [ea, ea2_relabel]

theorem dSum_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    dSum (relabel G e) v = dSum G (e v) := by
  unfold dSum
  rw [← map_neighbors G e v, sum_map]
  refine sum_congr rfl fun x _ => ?_
  exact degree_relabel G e x

theorem tsN_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    tsN (relabel G e) v = tsN G (e v) := by
  unfold tsN
  rw [← map_neighbors G e v, sum_map]
  refine sum_congr rfl fun x _ => ?_
  exact eN_relabel G e x

theorem w3N_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    w3N (relabel G e) v = w3N G (e v) := by
  unfold w3N
  rw [← map_neighbors G e v, sum_map]
  refine sum_congr rfl fun x _ => ?_
  exact dSum_relabel G e x

theorem rootScore_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (v : V) :
    rootScore (relabel G e) v = rootScore G (e v) := by
  simp only [rootScore, ea_relabel, eN_relabel, dSum_relabel, tsN_relabel, w3N_relabel]

structure StrongNormal (G : SimpleGraph V) (m : ℕ) : Prop extends Normal G m where
  rootMax : ∀ x : V, degree G x = 12 - m → rootScore G x ≤ rootScore G 12

theorem reduction_strongNormal
    (hn : ∀ (G : SimpleGraph V) (m : ℕ), 4 ≤ m → m ≤ 8 → Good G → StrongNormal G m → Transfer G)
    (G : SimpleGraph V) (hg : Good G) : Transfer G := by
  let key (v : V) : ℕ := degree G v * 2 ^ 45 + rootScore G v
  obtain ⟨r, _, hr⟩ := exists_max_image (univ : Finset V) key ⟨0, mem_univ _⟩
  have hmax (x : V) : degree G x ≤ degree G r := by
    have hk : key x ≤ key r := hr x (mem_univ _)
    have hsx := rootScore_lt G x
    have hsr := rootScore_lt G r
    dsimp only [key] at hk
    by_contra hlt
    have hgt : degree G r + 1 ≤ degree G x := by omega
    have : (degree G r + 1) * 2 ^ 45 ≤ degree G x * 2 ^ 45 := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hscore (x : V) (heq : degree G x = degree G r) : rootScore G x ≤ rootScore G r := by
    have hk : key x ≤ key r := hr x (mem_univ _)
    dsimp only [key] at hk
    rw [heq] at hk
    omega
  have hlo : 4 ≤ degree G r := by
    by_contra h
    exact degree_at_least_four hg (fun x => (hmax x).trans (by omega))
  have hhi := degree_le_eight hg.1 hg.2.2 r
  let m := 12 - degree G r
  have hm₁ : 4 ≤ m := by dsimp [m]; omega
  have hm₂ : m ≤ 8 := by dsimp [m]; omega
  have hd : degree G r = 12 - m := by dsimp [m]; omega
  obtain ⟨f, hf, hfroot⟩ := root_relabel G r m (by omega) hd
  let F := relabel G f
  have hFr (x : V) : Cvr F 12 x ↔ m ≤ x.val := by
    rw [cvr_relabel f, hf]
    exact hfroot x
  obtain ⟨k, hk, hcut, horder⟩ := normalize_order F m
  have hroot (x : V) : Cvr (relabel F k) 12 x ↔ m ≤ x.val := by
    rw [cvr_relabel k, hk, hFr]
    simpa only [Nat.not_lt] using not_congr (hcut x)
  have hcap (x : V) : degree (relabel F k) x ≤ 12 - m := by
    rw [degree_relabel]
    change degree (relabel G f) (k x) ≤ 12 - m
    rw [degree_relabel, ← hd]
    exact hmax _
  have hrmax (x : V) (hdx : degree (relabel F k) x = 12 - m) :
      rootScore (relabel F k) x ≤ rootScore (relabel F k) 12 := by
    rw [degree_relabel] at hdx
    change degree (relabel G f) (k x) = 12 - m at hdx
    rw [degree_relabel, ← hd] at hdx
    rw [rootScore_relabel F k x, rootScore_relabel F k 12, hk]
    change rootScore (relabel G f) (k x) ≤ rootScore (relabel G f) 12
    rw [rootScore_relabel G f (k x), rootScore_relabel G f 12, hf]
    exact hscore (f (k x)) hdx
  exact transfer_relabel f (transfer_relabel k
    (hn _ m hm₁ hm₂ (good_relabel k (good_relabel f hg)) ⟨⟨hroot, hcap, horder⟩, hrmax⟩))

end

/-! # Bit-parallel rootMax5 filter -/

private def snL := Nat.land
private def snO := Nat.lor
private def snX := Nat.xor

private def adjBit (M : Matrix) (i j : ℕ) : ℕ :=
  if i = j then 0 else M i j

private def upperPairs : List (ℕ × ℕ) :=
  (List.range 13).flatMap fun x => (List.range 13).filterMap fun y =>
    if x < y then some (x, y) else none

private def constBits (full : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => (if n.testBit 0 then full else 0) :: constBits full k (n / 2)

private theorem bpVal_constBits {full h : ℕ} (hf : full.testBit h = true) :
    ∀ k n, n < 2 ^ k → bpVal (constBits full k n) h = n
  | 0, n, hn => by simp [constBits, bpVal]; omega
  | k + 1, n, hn => by
    simp only [constBits, bpVal]
    have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    rw [bpVal_constBits hf k (n / 2) hdiv]
    have htb : (Nat.mod n 2).testBit 0 = n.testBit 0 := by
      simpa using natMod_tb n 1 0
    have hlt2 := natMod_lt n 2 (by decide)
    have hd := natDiv_add_mod n 2
    have h01 : Nat.mod n 2 = 0 ∨ Nat.mod n 2 = 1 := by omega
    rcases h01 with hm | hm
    · have hbit : n.testBit 0 = false := by rw [← htb, hm]; rfl
      simp only [hbit, Bool.false_eq_true, ite_false, Nat.zero_testBit, Bool.toNat_false, Nat.zero_add]
      omega
    · have hbit : n.testBit 0 = true := by rw [← htb, hm]; rfl
      simp only [hbit, ite_true, hf, Bool.toNat_true]
      omega


private def snPairNums : List (List ℕ) → List (List ℕ)
  | [] => []
  | [x] => [x]
  | a :: b :: rest => bpAdd a b :: snPairNums rest

private def snSumLinear : List (List ℕ) → List ℕ
  | [] => []
  | x :: xs => bpAdd x (snSumLinear xs)

private def snSumNumsGo : ℕ → List (List ℕ) → List ℕ
  | 0, xs => snSumLinear xs
  | k + 1, xs =>
    match xs with
    | [] => []
    | [x] => x
    | _ => snSumNumsGo k (snPairNums xs)

private def snSumNums (xs : List (List ℕ)) : List ℕ := snSumNumsGo 7 xs

private def snSumBits (xs : List ℕ) : List ℕ := snSumNums ((xs.filter (· != 0)).map fun x => [x])

private theorem bpVal_snPairNums (xs : List (List ℕ)) (h : ℕ) :
    ((snPairNums xs).map fun x => bpVal x h).sum = (xs.map fun x => bpVal x h).sum := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | a :: b :: rest =>
    simp only [snPairNums, List.map_cons, List.sum_cons, bpVal_bpAdd, bpVal_snPairNums rest h]
    omega

private theorem bpVal_snSumLinear (xs : List (List ℕ)) (h : ℕ) :
    bpVal (snSumLinear xs) h = (xs.map fun x => bpVal x h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [snSumLinear, bpVal_bpAdd, ih, List.map_cons, List.sum_cons]

private theorem bpVal_snSumNumsGo (k : ℕ) (xs : List (List ℕ)) (h : ℕ) :
    bpVal (snSumNumsGo k xs) h = (xs.map fun x => bpVal x h).sum := by
  induction k generalizing xs with
  | zero => exact bpVal_snSumLinear xs h
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [snSumNumsGo]
      | cons b rest' =>
        simp only [snSumNumsGo]
        rw [ih, bpVal_snPairNums]

private theorem bpVal_snSumNums (xs : List (List ℕ)) (h : ℕ) :
    bpVal (snSumNums xs) h = (xs.map fun x => bpVal x h).sum :=
  bpVal_snSumNumsGo 7 xs h

private theorem sum_filter_nz (xs : List ℕ) (h : ℕ) :
    ((xs.filter (· != 0)).map fun x => (x.testBit h).toNat).sum =
      (xs.map fun x => (x.testBit h).toNat).sum := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · have hne : (a != 0) = true := bne_iff_ne.mpr ha
      simp [hne, ih]

private theorem bpVal_snSumBits (xs : List ℕ) (h : ℕ) :
    bpVal (snSumBits xs) h = (xs.map fun x => (x.testBit h).toNat).sum := by
  rw [snSumBits, bpVal_snSumNums, List.map_map]
  exact sum_filter_nz xs h

private def bpDegRow (M : Matrix) (v : ℕ) : List ℕ :=
  snSumBits ((List.range 13).map (adjBit M v))

private def bpENRow (M : Matrix) (v : ℕ) : List ℕ :=
  snSumBits (upperPairs.map fun p => snL (adjBit M v p.1) (snL (adjBit M v p.2) (adjBit M p.1 p.2)))

private def bpEARow (full : ℕ) (M : Matrix) (v : ℕ) : List ℕ :=
  snSumBits (upperPairs.map fun p =>
    snL (snX full (M v p.1)) (snL (snX full (M v p.2)) (adjBit M p.1 p.2)))

private structure SnR13 where
  v0 : List ℕ
  v1 : List ℕ
  v2 : List ℕ
  v3 : List ℕ
  v4 : List ℕ
  v5 : List ℕ
  v6 : List ℕ
  v7 : List ℕ
  v8 : List ℕ
  v9 : List ℕ
  v10 : List ℕ
  v11 : List ℕ
  v12 : List ℕ

private def SnR13.get (r : SnR13) : ℕ → List ℕ
  | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | 5 => r.v5 | 6 => r.v6
  | 7 => r.v7 | 8 => r.v8 | 9 => r.v9 | 10 => r.v10 | 11 => r.v11 | 12 => r.v12 | _ => []

private def SnR13.ofFn (f : ℕ → List ℕ) : SnR13 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12⟩

private theorem SnR13.get_ofFn (f : ℕ → List ℕ) {i : ℕ} (hi : i < 13) :
    (SnR13.ofFn f).get i = f i := by
  interval_cases i <;> rfl

private def bpSumMasked (M : Matrix) (vals : SnR13) (v : ℕ) : List ℕ :=
  snSumNums ((List.range 13).filterMap fun x =>
    let a := adjBit M v x
    if a == 0 then none else some (bpMask a (vals.get x)))

private def bpRootMaxGo (full : ℕ) (degArr : SnR13) (scoreOf : ℕ → List ℕ)
    (s12 targetDeg : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | v + 1, acc =>
    let eqD := bpEq full (degArr.get v) targetDeg
    if eqD == 0 then bpRootMaxGo full degArr scoreOf s12 targetDeg v acc
    else
      let okV := snO (snX full eqD) (bpLe full (scoreOf v) s12)
      bpRootMaxGo full degArr scoreOf s12 targetDeg v (snL acc okV)

private def anyEqDeg (full : ℕ) (degArr : SnR13) (targetDeg : List ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => snO (bpEq full (degArr.get v) targetDeg) (anyEqDeg full degArr targetDeg v)

def bpRootMaxPass (full m : ℕ) (M : Matrix) : ℕ :=
  let degArr : SnR13 := SnR13.ofFn fun v => bpDegRow M v
  let targetDeg := constBits full 4 (12 - m)
  if anyEqDeg full degArr targetDeg 12 == 0 then full
  else
    let eNArr : SnR13 := SnR13.ofFn fun v => bpENRow M v
    let dSumArr : SnR13 := SnR13.ofFn fun v => bpSumMasked M degArr v
    let scoreOf (v : ℕ) : List ℕ :=
      let w3 := bpSumMasked M dSumArr v
      let ts := bpSumMasked M eNArr v
      let eaV := bpEARow full M v
      bpPad 11 w3 ++ bpPad 10 ts ++ bpPad 8 (dSumArr.get v) ++
        bpPad 7 (eNArr.get v) ++ bpPad 7 eaV
    let s12 := scoreOf 12
    bpRootMaxGo full degArr scoreOf s12 targetDeg 12 full

private theorem adjBit_enc {G : SimpleGraph V} {M : Matrix} {h : ℕ}
    (he : Encodes G M h) (x y : V) :
    (adjBit M x.val y.val).testBit h = true ↔ G.Adj x y := by
  unfold adjBit
  by_cases hxy : x.val = y.val
  · have hxe : x = y := Fin.ext hxy
    subst hxe
    simp
  · rw [ite_eq_right hxy, he x y]
    exact ⟨fun hc => hc.resolve_left (fun e => hxy (congrArg Fin.val e)), Or.inr⟩

private theorem list_sum_range13 (f : V → ℕ) :
    ((List.range 13).map fun i => if hi : i < 13 then f ⟨i, hi⟩ else 0).sum = ∑ x : V, f x := by
  have hfin : ∑ x : V, f x = ∑ i ∈ Finset.range 13, (if hi : i < 13 then f ⟨i, hi⟩ else 0) := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr x.isLt
    · intro x _ y _ h; exact Fin.ext h
    · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, mem_univ _, rfl⟩
    · intro x _; simp [x.isLt]
  rw [hfin, ← List.sum_toFinset _ (List.nodup_range)]
  have h1 : (List.range 13).toFinset = Finset.range 13 := by
    ext i; simp
  rw [h1]

private theorem sum_range13_bool (P : V → Prop) (f : ℕ → ℕ) (h : ℕ)
    (hf : ∀ x : V, (f x.val).testBit h = true ↔ P x) :
    ((List.range 13).map fun i => ((f i).testBit h).toNat).sum = (univ.filter P).card := by
  have hmap : ((List.range 13).map fun i => ((f i).testBit h).toNat) =
      ((List.range 13).map fun i => if hi : i < 13 then (if P ⟨i, hi⟩ then 1 else 0) else 0) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < 13 := List.mem_range.mp hi
    rw [dite_eq_left hi']
    have hiff := hf ⟨i, hi'⟩
    by_cases hp : P ⟨i, hi'⟩
    · rw [ite_eq_left hp, hiff.mpr hp]; rfl
    · rw [ite_eq_right hp]
      have hfalse : (f i).testBit h = false := Bool.eq_false_iff.mpr (fun ht => hp (hiff.mp ht))
      rw [hfalse]; rfl
  rw [hmap, list_sum_range13 (fun x => if P x then 1 else 0), Finset.card_filter]

private theorem upperPairs_nodup : upperPairs.Nodup := by decide

private theorem mem_upperPairs {p : ℕ × ℕ} :
    p ∈ upperPairs ↔ p.1 < p.2 ∧ p.2 < 13 := by
  unfold upperPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, hif⟩
    split at hif
    next hlt =>
      have heq := Option.some.inj hif
      subst heq
      exact ⟨hlt, hy⟩
    next => cases hif
  · rintro ⟨hlt, hy⟩
    exact ⟨p.1, hlt.trans hy, p.2, hy, by simp [hlt]⟩

private theorem sum_upperPairs_bool (P : V → V → Prop) (f : ℕ × ℕ → ℕ) (h : ℕ)
    (hf : ∀ x y : V, x < y → ((f (x.val, y.val)).testBit h = true ↔ P x y)) :
    (upperPairs.map fun p => ((f p).testBit h).toNat).sum =
      (univ.filter fun p : V × V => p.1 < p.2 ∧ P p.1 p.2).card := by
  have hsum : (upperPairs.map fun p => ((f p).testBit h).toNat).sum =
      ∑ p ∈ upperPairs.toFinset, ((f p).testBit h).toNat := by
    rw [← List.sum_toFinset _ upperPairs_nodup]
  rw [hsum, Finset.card_filter]
  have hsplit : ∑ p : V × V, (if p.1 < p.2 ∧ P p.1 p.2 then 1 else 0) =
      ∑ p ∈ univ.filter (fun p : V × V => p.1 < p.2), (if P p.1 p.2 then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 < p.2 <;> by_cases h2 : P p.1 p.2 <;> simp [h1, h2]
  rw [hsplit]
  refine Finset.sum_bij (fun p _ => (⟨p.1, by
      have hm := mem_upperPairs.mp (List.mem_toFinset.mp ‹_›); omega⟩,
      ⟨p.2, (mem_upperPairs.mp (List.mem_toFinset.mp ‹_›)).2⟩)) ?_ ?_ ?_ ?_
  · intro p hp
    have hm := mem_upperPairs.mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_univ _, hm.1⟩
  · intro p _ q _ heq
    have h1 := congrArg (fun x : V × V => x.1.val) heq
    have h2 := congrArg (fun x : V × V => x.2.val) heq
    exact Prod.ext h1 h2
  · intro p hp
    have hlt : p.1.val < p.2.val := (mem_filter.mp hp).2
    refine ⟨(p.1.val, p.2.val), List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨hlt, p.2.isLt⟩), ?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  · intro p hp
    have hm := mem_upperPairs.mp (List.mem_toFinset.mp hp)
    let x : V := ⟨p.1, hm.1.trans hm.2⟩
    let y : V := ⟨p.2, hm.2⟩
    have hiff := hf x y hm.1
    by_cases hP : P x y
    · rw [ite_eq_left hP, hiff.mpr hP]; rfl
    · rw [ite_eq_right hP]
      have hfalse : (f (p.1, p.2)).testBit h = false :=
        Bool.eq_false_iff.mpr fun ht => hP (hiff.mp ht)
      rw [hfalse]; rfl

private theorem bpVal_degRow {G : SimpleGraph V} {M : Matrix} {h : ℕ}
    (he : Encodes G M h) (v : V) :
    bpVal (bpDegRow M v.val) h = degree G v := by
  rw [bpDegRow, bpVal_snSumBits, List.map_map]
  exact sum_range13_bool (G.Adj v) (adjBit M v.val) h (adjBit_enc he v)

private theorem bpVal_eNRow {G : SimpleGraph V} {M : Matrix} {h : ℕ}
    (he : Encodes G M h) (v : V) :
    bpVal (bpENRow M v.val) h = eN G v := by
  rw [bpENRow, bpVal_snSumBits, List.map_map, eN_eq_upper]
  simp only [Function.comp_def]
  convert sum_upperPairs_bool (fun x y => G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)
    (fun p => snL (adjBit M v.val p.1) (snL (adjBit M v.val p.2) (adjBit M p.1 p.2))) h (by
      intro x y _
      simp only [snL, natLand_bit, adjBit_enc he])

private theorem bpVal_eaRow {G : SimpleGraph V} {M : Matrix} {full h : ℕ}
    (hf : full.testBit h = true) (he : Encodes G M h) (v : V) :
    bpVal (bpEARow full M v.val) h = ea G v := by
  rw [bpEARow, bpVal_snSumBits, List.map_map, ea_eq_upper]
  simp only [Function.comp_def]
  convert sum_upperPairs_bool (fun x y => ¬ Cvr G v x ∧ ¬ Cvr G v y ∧ G.Adj x y)
    (fun p => snL (snX full (M v.val p.1)) (snL (snX full (M v.val p.2)) (adjBit M p.1 p.2))) h (by
      intro x y _
      simp only [snL, snX, natLand_bit, natNeg_bit hf, adjBit_enc he]
      rw [← he v x, ← he v y])

private theorem sum_filterMap_bpMask (M : Matrix) (vals : SnR13) (v h : ℕ) (xs : List ℕ) :
    ((xs.filterMap fun x => let a := adjBit M v x; if a == 0 then none else some (bpMask a (vals.get x))).map
      fun l => bpVal l h).sum =
    (xs.map fun x => bpVal (bpMask (adjBit M v x) (vals.get x)) h).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons]
    by_cases ha : adjBit M v x = 0
    · simp only [ha, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, bpVal_bpMask,
        Nat.zero_testBit, Bool.false_eq_true, Nat.zero_add, ih]
    · have hne : (adjBit M v x == 0) = false := beq_eq_false_iff_ne.mpr ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]

private theorem bpVal_sumMasked {G : SimpleGraph V} {M : Matrix} {h : ℕ}
    (he : Encodes G M h) (vals : SnR13) (f : V → ℕ)
    (hvals : ∀ x : V, bpVal (vals.get x.val) h = f x) (v : V) :
    bpVal (bpSumMasked M vals v.val) h = ∑ x ∈ neighbors G v, f x := by
  rw [bpSumMasked, bpVal_snSumNums, sum_filterMap_bpMask]
  have hmap : ((List.range 13).map fun i => bpVal (bpMask (adjBit M v.val i) (vals.get i)) h) =
      ((List.range 13).map fun i => if hi : i < 13 then (if G.Adj v ⟨i, hi⟩ then f ⟨i, hi⟩ else 0) else 0) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < 13 := List.mem_range.mp hi
    rw [dite_eq_left hi', bpVal_bpMask]
    have hiff := adjBit_enc he v ⟨i, hi'⟩
    by_cases ha : G.Adj v ⟨i, hi'⟩
    · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha), hvals ⟨i, hi'⟩]
    · rw [ite_eq_right ha, ite_eq_right (fun ht => ha (hiff.mp ht))]
  rw [hmap, list_sum_range13 (fun x => if G.Adj v x then f x else 0), ← Finset.sum_filter]
  rfl

private theorem go_bpRootMax_bit {full h : ℕ} (hf : full.testBit h = true)
    (degArr : SnR13) (scoreOf : ℕ → List ℕ) (s12 targetDeg : List ℕ) :
    ∀ n acc,
      acc.testBit h = true →
      (∀ v < n, bpVal (degArr.get v) h = bpVal targetDeg h → bpVal (scoreOf v) h ≤ bpVal s12 h) →
      (bpRootMaxGo full degArr scoreOf s12 targetDeg n acc).testBit h = true
  | 0, acc, hacc, _ => hacc
  | n + 1, acc, hacc, hall => by
    unfold bpRootMaxGo
    by_cases h0 : (bpEq full (degArr.get n) targetDeg == 0) = true
    · simp only [h0, ↓reduceIte]
      exact go_bpRootMax_bit hf degArr scoreOf s12 targetDeg n acc hacc
        (fun v hv => hall v (hv.trans (Nat.lt_succ_self n)))
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      apply go_bpRootMax_bit hf degArr scoreOf s12 targetDeg n _
      · rw [snL, natLand_bit]
        refine ⟨hacc, ?_⟩
        rw [snO, natLor_bit, snX, natNeg_bit hf, bpLe_bit hf]
        by_cases heq : (bpEq full (degArr.get n) targetDeg).testBit h = true
        · exact Or.inr (hall n (Nat.lt_succ_self n) ((bpEq_bit hf _ _).mp heq))
        · exact Or.inl heq
      · intro v hv
        exact hall v (hv.trans (Nat.lt_succ_self n))

theorem bpRootMaxPass_bit {G : SimpleGraph V} {M : Matrix} {full m h : ℕ}
    (hf : full.testBit h = true) (hm : 4 ≤ m) (hmx : m ≤ 8)
    (he : Encodes G M h) (hs : StrongNormal G m) :
    (bpRootMaxPass full m M).testBit h = true := by
  unfold bpRootMaxPass
  dsimp only
  by_cases hany : (anyEqDeg full (SnR13.ofFn fun v => bpDegRow M v) (constBits full 4 (12 - m)) 12 == 0) = true
  · simp only [hany, ↓reduceIte]; exact hf
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    set degArr : SnR13 := SnR13.ofFn fun v => bpDegRow M v
    set eNArr : SnR13 := SnR13.ofFn fun v => bpENRow M v
    set dSumArr : SnR13 := SnR13.ofFn fun v => bpSumMasked M degArr v
    set scoreOf : ℕ → List ℕ := fun v =>
      bpPad 11 (bpSumMasked M dSumArr v) ++ bpPad 10 (bpSumMasked M eNArr v) ++
        bpPad 8 (dSumArr.get v) ++ bpPad 7 (eNArr.get v) ++ bpPad 7 (bpEARow full M v)
    have hdeg (x : V) : bpVal (degArr.get x.val) h = degree G x := by
      rw [SnR13.get_ofFn _ x.isLt]; exact bpVal_degRow he x
    have heN (x : V) : bpVal (eNArr.get x.val) h = eN G x := by
      rw [SnR13.get_ofFn _ x.isLt]; exact bpVal_eNRow he x
    have hdSum (x : V) : bpVal (dSumArr.get x.val) h = dSum G x := by
      rw [SnR13.get_ofFn _ x.isLt]; exact bpVal_sumMasked he degArr (degree G) hdeg x
    have hscore (x : V) : bpVal (scoreOf x.val) h = rootScore G x := by
      have hw3 : bpVal (bpSumMasked M dSumArr x.val) h = w3N G x :=
        bpVal_sumMasked he dSumArr (dSum G) hdSum x
      have hts : bpVal (bpSumMasked M eNArr x.val) h = tsN G x :=
        bpVal_sumMasked he eNArr (eN G) heN x
      have hea : bpVal (bpEARow full M x.val) h = ea G x :=
        bpVal_eaRow hf he x
      simp only [scoreOf, bpVal_append, bpPad_length, List.length_append]
      rw [bpVal_bpPad 11 _ h (hw3.symm ▸ w3N_lt G x), hw3]
      rw [bpVal_bpPad 10 _ h (hts.symm ▸ tsN_lt G x), hts]
      rw [bpVal_bpPad 8 _ h ((hdSum x).symm ▸ dSum_lt G x), hdSum x]
      rw [bpVal_bpPad 7 _ h ((heN x).symm ▸ eN_lt G x), heN x]
      rw [bpVal_bpPad 7 _ h (hea.symm ▸ ea_lt G x), hea]
      unfold rootScore
      omega
    have htgt : bpVal (constBits full 4 (12 - m)) h = 12 - m :=
      bpVal_constBits hf 4 (12 - m) (by omega)
    apply go_bpRootMax_bit hf degArr scoreOf (scoreOf 12) (constBits full 4 (12 - m)) 12 full hf
    intro v hv hdeq
    let x : V := ⟨v, by omega⟩
    rw [hdeg x, htgt] at hdeq
    have hx : bpVal (scoreOf v) h = rootScore G x := hscore x
    have h12 : bpVal (scoreOf 12) h = rootScore G 12 := hscore 12
    rw [hx, h12]
    exact hs.rootMax x hdeq

end Vizing13

end
