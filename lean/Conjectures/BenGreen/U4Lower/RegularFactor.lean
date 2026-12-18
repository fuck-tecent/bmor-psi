import Mathlib
import Conjectures.BenGreen.U4Lower.PolyDeg

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 1: Schmidt rank and subset-indexed discrete derivatives -/

/-- `HasSchmidtRank d R P`: `P` equals a sum of at most `R` products of strictly lower-degree
polynomials plus a polynomial of degree `≤ d - 1`. -/
def HasSchmidtRank {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (d R : ℕ) (P : V → ZMod p) : Prop :=
  ∃ (A B : Fin R → V → ZMod p) (a b : Fin R → ℕ) (Plow : V → ZMod p),
    IsPolyDeg (d - 1) Plow ∧
    (∀ k : Fin R, 1 ≤ a k ∧ 1 ≤ b k ∧ a k + b k = d ∧
      IsPolyDeg (a k) (A k) ∧ IsPolyDeg (b k) (B k)) ∧
    ∀ x : V, P x = (∑ k : Fin R, A k x * B k x) + Plow x

lemma hasSchmidtRank_mono {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {d R₁ R₂ : ℕ} (hd : 2 ≤ d) (hR : R₁ ≤ R₂) {P : V → ZMod p} (hP : HasSchmidtRank d R₁ P) :
    HasSchmidtRank d R₂ P := by
  obtain ⟨A, B, a, b, Plow, hPlow, hdeg, heq⟩ := hP
  refine ⟨fun k => if hk : k.1 < R₁ then A ⟨k.1, hk⟩ else fun _ => 0,
    fun k => if hk : k.1 < R₁ then B ⟨k.1, hk⟩ else fun _ => 0,
    fun k => if hk : k.1 < R₁ then a ⟨k.1, hk⟩ else 1,
    fun k => if hk : k.1 < R₁ then b ⟨k.1, hk⟩ else d - 1,
    Plow, hPlow, fun k => ?_, fun x => ?_⟩
  · by_cases hk : k.1 < R₁
    · simp only [hk, ↓reduceDIte]; exact hdeg ⟨k.1, hk⟩
    · simp only [hk, ↓reduceDIte]
      exact ⟨le_rfl, by omega, by omega, isPolyDeg_const 1 0, isPolyDeg_const (d - 1) 0⟩
  · rw [heq x]; congr 1
    have hsum : ∑ k : Fin R₂,
        (if hk : k.1 < R₁ then A ⟨k.1, hk⟩ else fun _ => 0) x *
        (if hk : k.1 < R₁ then B ⟨k.1, hk⟩ else fun _ => 0) x =
        ∑ k : Fin R₁, A k x * B k x := by
      let emb : Fin R₁ ↪ Fin R₂ := Fin.castLEEmb hR
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt : (emb k).1 < R₁ := k.2
        have heq_k : (⟨(emb k).1, hlt⟩ : Fin R₁) = k := Fin.ext rfl
        simp only [hlt, ↓reduceDIte, heq_k]
      · intro k _ hk
        have hnot : ¬ k.1 < R₁ := by
          intro hlt
          exact hk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
    exact hsum.symm

lemma hasSchmidtRank_smul {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {d R : ℕ} (c : ZMod p) {P : V → ZMod p} (hP : HasSchmidtRank d R P) :
    HasSchmidtRank d R (fun x => c * P x) := by
  obtain ⟨A, B, a, b, Plow, hPlow, hdeg, heq⟩ := hP
  refine ⟨fun k x => c * A k x, B, a, b, fun x => c * Plow x,
    isPolyDeg_smul c hPlow, fun k => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, hA, hB⟩ := hdeg k
    exact ⟨h1, h2, h3, isPolyDeg_smul c hA, hB⟩
  · dsimp only
    rw [heq x, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring

/-- Subset-indexed discrete derivative `D_{h_I} f(x) = ∑_{J ⊆ I} (-1)^{|I| - |J|} f(x + ∑_{i ∈ J} h_i)`. -/
def subsetDiff {V R : Type*} [AddCommGroup V] [CommRing R] {K : ℕ}
    (I : Finset (Fin K)) (h : Fin K → V) (f : V → R) (x : V) : R :=
  ∑ J ∈ I.powerset, ((-1 : R) ^ (I.card - J.card)) * f (x + ∑ i ∈ J, h i)

lemma subsetDiff_eq_diffFin {V R : Type*} [AddCommGroup V] [CommRing R] {K : ℕ}
    (I : Finset (Fin K)) (h : Fin K → V) (f : V → R) (x : V)
    (e : Fin I.card ≃ I) :
    subsetDiff I h f x = diffFin I.card (fun j => h (e j).1) f x := by
  rw [subsetDiff, diffFin_eq_sum_subsets]
  refine (Finset.sum_nbij (fun S : Finset (Fin I.card) => S.image fun j => (e j).1) ?_ ?_ ?_ ?_).symm
  · intro S _
    rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e j).2
  · intro S1 _ S2 _ heq
    ext j
    have h1 := Finset.ext_iff.mp heq (e j).1
    simp only [Finset.mem_image] at h1
    constructor
    · intro hj
      obtain ⟨j', hj', he⟩ := h1.mp ⟨j, hj, rfl⟩
      have : j' = j := e.injective (Subtype.ext he)
      rwa [← this]
    · intro hj
      obtain ⟨j', hj', he⟩ := h1.mpr ⟨j, hj, rfl⟩
      have : j' = j := e.injective (Subtype.ext he)
      rwa [← this]
  · intro J hJ
    rw [Finset.mem_coe, Finset.mem_powerset] at hJ
    refine ⟨Finset.univ.filter fun j : Fin I.card => (e j).1 ∈ J, Finset.mem_univ _, ?_⟩
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha
      refine ⟨e.symm ⟨a, hJ ha⟩, ?_, ?_⟩ <;> simp [ha]
  · intro S _
    have hinj : Function.Injective (fun j : Fin I.card => (e j).1) :=
      Subtype.val_injective.comp e.injective
    rw [Finset.card_image_of_injective _ hinj, Finset.sum_image (fun _ _ _ _ h => hinj h)]

lemma subsetDiff_eq_zero_of_lt {V R : Type*} [AddCommGroup V] [CommRing R] {K d : ℕ}
    (I : Finset (Fin K)) (h : Fin K → V) {f : V → R} (hf : IsPolyDeg d f) (hcard : d < I.card)
    (x : V) : subsetDiff I h f x = 0 := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  rw [subsetDiff_eq_diffFin I h f x e]
  have hf' : IsPolyDeg (I.card - 1) f := isPolyDeg_mono (by omega) hf
  have h1 : I.card - 1 + 1 = I.card := by omega
  have hf'' : ∀ (g : Fin I.card → V) (y : V), diffFin I.card g f y = 0 := by
    rw [← h1]; exact hf'
  exact hf'' (fun j => h (e j).1) x

/-- Möbius inversion on the Boolean lattice: `f (x + ∑_{i ∈ S} h_i) = ∑_{I ⊆ S} subsetDiff I h f x`. -/
lemma sum_subsetDiff_eq {V R : Type*} [AddCommGroup V] [CommRing R] {K : ℕ}
    (S : Finset (Fin K)) (h : Fin K → V) (f : V → R) (x : V) :
    ∑ I ∈ S.powerset, subsetDiff I h f x = f (x + ∑ i ∈ S, h i) := by
  simp only [subsetDiff]
  have hswap : ∑ I ∈ S.powerset, ∑ J ∈ I.powerset, (-1 : R) ^ (I.card - J.card) * f (x + ∑ i ∈ J, h i) =
      ∑ J ∈ S.powerset, (∑ I ∈ S.powerset.filter (fun I => J ⊆ I), (-1 : R) ^ (I.card - J.card)) *
        f (x + ∑ i ∈ J, h i) := by
    have h1 : ∀ I ∈ S.powerset,
        ∑ J ∈ I.powerset, (-1 : R) ^ (I.card - J.card) * f (x + ∑ i ∈ J, h i) =
        ∑ J ∈ S.powerset, if J ⊆ I then (-1 : R) ^ (I.card - J.card) * f (x + ∑ i ∈ J, h i) else 0 := by
      intro I hI
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext J; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hJI => ⟨le_trans hJI (Finset.mem_powerset.mp hI), hJI⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hcoeff : ∀ J ∈ S.powerset,
      ∑ I ∈ S.powerset.filter (fun I => J ⊆ I), (-1 : R) ^ (I.card - J.card) =
        if J = S then 1 else 0 := by
    intro J hJ
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    have hbij : ∑ I ∈ S.powerset.filter (fun I => J ⊆ I), (-1 : R) ^ (I.card - J.card) =
        ∑ T ∈ (S \ J).powerset, (-1 : R) ^ T.card := by
      refine (Finset.sum_nbij (fun T => J ∪ T) ?_ ?_ ?_ ?_).symm
      · intro T hT
        rw [Finset.mem_powerset] at hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hJS (le_trans hT Finset.sdiff_subset)),
          Finset.subset_union_left⟩
      · intro T1 hT1 T2 hT2 heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hT1 hT2
        have hd1 : Disjoint J T1 := Disjoint.mono_right hT1 disjoint_sdiff_self_right
        have hd2 : Disjoint J T2 := Disjoint.mono_right hT2 disjoint_sdiff_self_right
        ext a
        have ha := Finset.ext_iff.mp heq a
        simp only [Finset.mem_union] at ha
        constructor
        · intro h1
          have hnotJ : a ∉ J := Finset.disjoint_right.mp hd1 h1
          exact (ha.mp (Or.inr h1)).resolve_left hnotJ
        · intro h2
          have hnotJ : a ∉ J := Finset.disjoint_right.mp hd2 h2
          exact (ha.mpr (Or.inr h2)).resolve_left hnotJ
      · intro I hI
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hI
        refine ⟨I \ J, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hI.1 le_rfl),
          Finset.union_sdiff_of_subset hI.2⟩
      · intro T hT
        rw [Finset.mem_powerset] at hT
        have hd : Disjoint J T := Disjoint.mono_right hT disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hd, Nat.add_sub_cancel_left]
    rw [hbij]
    by_cases heq : J = S
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hne : (S \ J).Nonempty := Finset.sdiff_nonempty.mpr (fun hSJ => heq (Finset.Subset.antisymm hJS hSJ))
      obtain ⟨a, ha⟩ := hne
      let T_in := (S \ J).powerset.filter (fun T => a ∈ T)
      let T_out := (S \ J).powerset.filter (fun T => a ∉ T)
      rw [← Finset.sum_filter_add_sum_filter_not (S \ J).powerset (fun T => a ∈ T)]
      have hpair : ∑ T ∈ T_in, (-1 : R) ^ T.card = -∑ T ∈ T_out, (-1 : R) ^ T.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun T => T.erase a) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (le_trans (Finset.erase_subset a T) hT.1),
            Finset.notMem_erase a T⟩
        · intro T1 hT1 T2 hT2 h
          dsimp only at h
          rw [Finset.mem_coe, Finset.mem_filter] at hT1 hT2
          rw [← Finset.insert_erase hT1.2, ← Finset.insert_erase hT2.2, h]
        · intro T hT
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
          refine ⟨insert a T, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hT.1), Finset.mem_insert_self a T⟩,
            Finset.erase_insert hT.2⟩
        · intro T hT
          have haT : a ∈ T := (Finset.mem_filter.mp hT).2
          have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, haT⟩
          rw [Finset.card_erase_of_mem haT]
          have hc : T.card = (T.card - 1) + 1 := by omega
          conv_lhs => rw [hc]
          rw [pow_succ]; ring
      change (∑ T ∈ T_in, (-1 : R) ^ T.card) + ∑ T ∈ T_out, (-1 : R) ^ T.card = 0
      rw [hpair, neg_add_cancel]
  have hterm : ∀ J ∈ S.powerset,
      (∑ I ∈ S.powerset.filter (fun I => J ⊆ I), (-1 : R) ^ (I.card - J.card)) *
        f (x + ∑ i ∈ J, h i) =
      if J = S then f (x + ∑ i ∈ S, h i) else 0 := by
    intro J hJ
    rw [hcoeff J hJ]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_powerset]

/-! ### Part 2: Regular polynomial factors and coordinate-wise equidistribution -/

/-- A list of `r` polynomials `R : Fin r → V → ZMod p` with degrees `deg : Fin r → ℕ` in `[1, d)`
is `ε`-regular if every nontrivial linear combination of equal-degree members has `polyBias < ε`. -/
def IsRegularFactor {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (d : ℕ) {r : ℕ} (R : Fin r → V → ZMod p) (deg : Fin r → ℕ) (ε : ℝ) : Prop :=
  (∀ k : Fin r, 1 ≤ deg k ∧ deg k < d ∧ IsPolyDeg (deg k) (R k)) ∧
  ∀ (D : ℕ), 1 ≤ D → D < d → ∀ (c : Fin r → ZMod p),
    (∃ k : Fin r, deg k = D ∧ c k ≠ 0) →
    polyBias D (fun x => ∑ k : Fin r, if deg k = D then c k * R k x else 0) < ε

/-- Helper: applying `diffFin D` along coordinate shifts `e_{idx j} (u j)` on `Fin K → V` to
`h ↦ f (x + ∑_{i ∈ J} h i)`. -/
private lemma diffFin_coord_eval {V R : Type*} [AddCommGroup V] [CommRing R] {K : ℕ}
    (J : Finset (Fin K)) (x : V) (f : V → R) :
    ∀ (D : ℕ) (idx : Fin D → Fin K) (u : Fin D → V) (h : Fin K → V),
      diffFin D (fun j => Pi.single (idx j) (u j)) (fun g => f (x + ∑ i ∈ J, g i)) h =
        if ∀ j : Fin D, idx j ∈ J then diffFin D u f (x + ∑ i ∈ J, h i) else 0
  | 0, _, _, h => by simp [diffFin]
  | D + 1, idx, u, h => by
    simp only [diffFin, diff1]
    have h1 := diffFin_coord_eval J x f D (fun j => idx j.succ) (fun j => u j.succ)
      (h + (Pi.single (idx 0) (u 0) : Fin K → V))
    have h2 := diffFin_coord_eval J x f D (fun j => idx j.succ) (fun j => u j.succ) h
    rw [h1, h2]
    by_cases hrest : ∀ j : Fin D, idx j.succ ∈ J
    · simp only [iff_true_intro hrest, ↓reduceIte]
      by_cases h0 : idx 0 ∈ J
      · have hall : ∀ j : Fin (D + 1), idx j ∈ J := Fin.cases h0 hrest
        simp only [iff_true_intro hall, ↓reduceIte]
        have hsum : ∑ i ∈ J, (h + (Pi.single (idx 0) (u 0) : Fin K → V)) i = (∑ i ∈ J, h i) + u 0 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (idx 0)]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro hnot; exact absurd h0 hnot
        rw [hsum, add_assoc]
      · have hnot : ¬ ∀ j : Fin (D + 1), idx j ∈ J := fun hall => h0 (hall 0)
        simp only [iff_false_intro hnot, ↓reduceIte]
        have hsum : ∑ i ∈ J, (h + (Pi.single (idx 0) (u 0) : Fin K → V)) i = ∑ i ∈ J, h i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ idx 0 := fun heq => h0 (heq ▸ hi)
          simp [Pi.add_apply, Pi.single_eq_of_ne hne]
        rw [hsum, sub_self]
    · have hnot : ¬ ∀ j : Fin (D + 1), idx j ∈ J := fun hall => hrest (fun j => hall j.succ)
      simp only [iff_false_intro hrest, iff_false_intro hnot, ↓reduceIte, sub_self]

/-- Helper: applying `diffFin D` along mixed `(y, h)` shifts on `V × (Fin K → V)` to
`(y, h) ↦ f (y + ∑_{i ∈ J} h i)`. Here `idx j = none` shifts `y` and `idx j = some i` shifts `h i`. -/
private lemma diffFin_mixed_eval {V R : Type*} [AddCommGroup V] [CommRing R] {K : ℕ}
    (J : Finset (Fin K)) (f : V → R) :
    ∀ (D : ℕ) (idx : Fin D → Option (Fin K)) (u : Fin D → V) (yh : V × (Fin K → V)),
      diffFin D (fun j => match idx j with | none => (u j, 0) | some i => (0, Pi.single i (u j)))
          (fun p => f (p.1 + ∑ i ∈ J, p.2 i)) yh =
        if ∀ j : Fin D, ∀ i : Fin K, idx j = some i → i ∈ J then
          diffFin D u f (yh.1 + ∑ i ∈ J, yh.2 i)
        else 0
  | 0, _, _, yh => by simp [diffFin]
  | D + 1, idx, u, yh => by
    simp only [diffFin, diff1]
    let shift0 : V × (Fin K → V) := match idx 0 with | none => (u 0, 0) | some i => (0, Pi.single i (u 0))
    have h1 := diffFin_mixed_eval J f D (fun j => idx j.succ) (fun j => u j.succ) (yh + shift0)
    have h2 := diffFin_mixed_eval J f D (fun j => idx j.succ) (fun j => u j.succ) yh
    rw [h1, h2]
    by_cases hrest : ∀ j : Fin D, ∀ i : Fin K, idx j.succ = some i → i ∈ J
    · simp only [iff_true_intro hrest, ↓reduceIte]
      cases h0 : idx 0 with
      | none =>
        have hall : ∀ j : Fin (D + 1), ∀ i : Fin K, idx j = some i → i ∈ J := by
          intro j; refine Fin.cases ?_ (fun j' => hrest j') j
          intro i hi; rw [h0] at hi; exact nomatch hi
        simp only [iff_true_intro hall, ↓reduceIte]
        have harg : (yh + shift0).1 + ∑ i ∈ J, (yh + shift0).2 i = (yh.1 + ∑ i ∈ J, yh.2 i) + u 0 := by
          simp only [shift0, h0, Prod.fst_add, Prod.snd_add, add_zero]
          abel
        rw [harg]
      | some i0 =>
        by_cases hi0 : i0 ∈ J
        · have hall : ∀ j : Fin (D + 1), ∀ i : Fin K, idx j = some i → i ∈ J := by
            intro j; refine Fin.cases ?_ (fun j' => hrest j') j
            intro i hi; rw [h0] at hi; cases hi; exact hi0
          simp only [iff_true_intro hall, ↓reduceIte]
          have harg : (yh + shift0).1 + ∑ i ∈ J, (yh + shift0).2 i = (yh.1 + ∑ i ∈ J, yh.2 i) + u 0 := by
            simp only [shift0, h0, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply,
              Finset.sum_add_distrib]
            have h1' : ∑ i ∈ J, (Pi.single i0 (u 0) : Fin K → V) i = u 0 := by
              rw [Finset.sum_eq_single i0]
              · simp
              · intro b _ hb; simp [Pi.single_eq_of_ne hb]
              · intro hn; exact absurd hi0 hn
            rw [h1', add_assoc]
          rw [harg]
        · have hnot : ¬ ∀ j : Fin (D + 1), ∀ i : Fin K, idx j = some i → i ∈ J := fun hall =>
            hi0 (hall 0 i0 h0)
          simp only [iff_false_intro hnot, ↓reduceIte]
          have harg : (yh + shift0).1 + ∑ i ∈ J, (yh + shift0).2 i = yh.1 + ∑ i ∈ J, yh.2 i := by
            simp only [shift0, h0, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i0 := fun heq => hi0 (heq ▸ hi)
            simp [Pi.single_eq_of_ne hne]
          rw [harg, sub_self]
    · have hnot : ¬ ∀ j : Fin (D + 1), ∀ i : Fin K, idx j = some i → i ∈ J := fun hall =>
        hrest (fun j => hall j.succ)
      simp only [iff_false_intro hrest, iff_false_intro hnot, ↓reduceIte, sub_self]

/-- **Variant A (fixed `x`)**: For an `ε`-regular factor `(R, deg)`, every nontrivial character sum
over `h : Fin (d + 1) → V` of `(subsetDiff I h (R k) x)` (`I ≠ ∅, |I| ≤ deg k`) has norm `< ε^(1/2^d)`. -/
lemma regular_deriv_char_sum_fixed {p d r : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V]
    (R : Fin r → V → ZMod p) (deg : Fin r → ℕ) (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
    (hreg : IsRegularFactor d R deg ε) (x : V)
    (lam : Fin r → Finset (Fin (d + 1)) → ZMod p)
    (hsupp : ∀ k I, lam k I ≠ 0 → I.Nonempty ∧ I.card ≤ deg k)
    (hne : ∃ k I, lam k I ≠ 0) :
    ‖(Fintype.card (Fin (d + 1) → V) : ℂ)⁻¹ *
      ∑ h : Fin (d + 1) → V,
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I h (R k) x)‖ ^ (2 ^ d) < ε := by
  let active := (Finset.univ : Finset (Fin r × Finset (Fin (d + 1)))).filter fun p => lam p.1 p.2 ≠ 0
  have hact_ne : active.Nonempty := by
    obtain ⟨k, I, hne'⟩ := hne
    exact ⟨(k, I), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
  obtain ⟨⟨kD, ID⟩, hkD_mem, hD_max⟩ := active.exists_max_image (fun p => deg p.1) hact_ne
  have hD_bounds0 : 1 ≤ deg kD ∧ deg kD < d := ⟨(hreg.1 kD).1, (hreg.1 kD).2.1⟩
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg kD ≠ 0)
  have hD_max' : ∀ q ∈ active, deg q.1 ≤ D' + 1 := fun q hq => by
    have h := hD_max q hq; dsimp only at h; omega
  let activeD := active.filter fun p => deg p.1 = D' + 1
  have hactD_ne : activeD.Nonempty := ⟨(kD, ID), Finset.mem_filter.mpr ⟨hkD_mem, hD'⟩⟩
  obtain ⟨⟨k0, I0⟩, hk0_mem, hI0_max⟩ := activeD.exists_max_image (fun p => p.2.card) hactD_ne
  have hk0_act : (k0, I0) ∈ active := (Finset.mem_filter.mp hk0_mem).1
  have hk0_deg : deg k0 = D' + 1 := (Finset.mem_filter.mp hk0_mem).2
  have hk0_ne : lam k0 I0 ≠ 0 := (Finset.mem_filter.mp hk0_act).2
  have hI0_supp : I0.Nonempty ∧ I0.card ≤ D' + 1 := by
    have := hsupp k0 I0 hk0_ne; rwa [hk0_deg] at this
  obtain ⟨i_star, hi_star⟩ := hI0_supp.1
  let eI0 : Fin I0.card ≃ I0 := (Fintype.equivFinOfCardEq (Fintype.card_coe I0)).symm
  let idx : Fin (D' + 1) → Fin (d + 1) := fun j =>
    if hj : j.1 < I0.card then (eI0 ⟨j.1, hj⟩).1 else i_star
  have hidx_range : ∀ i : Fin (d + 1), (∃ j : Fin (D' + 1), idx j = i) ↔ i ∈ I0 := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩
      simp only [idx]
      split_ifs with hj
      · exact (eI0 ⟨j.1, hj⟩).2
      · exact hi_star
    · intro hi
      let j0 : Fin I0.card := eI0.symm ⟨i, hi⟩
      refine ⟨⟨j0.1, lt_of_lt_of_le j0.2 hI0_supp.2⟩, ?_⟩
      simp [idx, j0.2, j0]
  let ι : Fin (D' + 1) → V →+ (Fin (d + 1) → V) := fun j =>
    AddMonoidHom.single (fun _ => V) (idx j)
  have hweyl := weyl_iterated D' ι
    (fun h => ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I h (R k) x)
  let Rcomb : V → ZMod p := fun y => ∑ k : Fin r, if deg k = D' + 1 then lam k I0 * R k y else 0
  have hdiff_phase : ∀ (u : Fin (D' + 1) → V) (h : Fin (d + 1) → V),
      diffFin (D' + 1) (fun j => ι j (u j))
        (fun g => ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I g (R k) x) h =
      polyPolar (D' + 1) Rcomb u := by
    intro u h
    have hι_eq : (fun j : Fin (D' + 1) => ι j (u j)) = fun j => Pi.single (idx j) (u j) := rfl
    rw [hι_eq, diffFin_sum]; dsimp only
    have hterm_k : ∀ k : Fin r,
        diffFin (D' + 1) (fun j => Pi.single (idx j) (u j))
          (fun g => ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I g (R k) x) h =
        if deg k = D' + 1 then lam k I0 * polyPolar (D' + 1) (R k) u else 0 := by
      intro k
      rw [diffFin_sum]; dsimp only
      have hterm_I : ∀ I : Finset (Fin (d + 1)),
          diffFin (D' + 1) (fun j => Pi.single (idx j) (u j))
            (fun g => lam k I * subsetDiff I g (R k) x) h =
          if deg k = D' + 1 ∧ I = I0 then lam k I0 * polyPolar (D' + 1) (R k) u else 0 := by
        intro I
        rw [diffFin_smul]; dsimp only
        by_cases hlam : lam k I = 0
        · rw [hlam, zero_mul]
          split_ifs with hc
          · rw [hc.2] at hlam; rw [hlam, zero_mul]
          · rfl
        · have hmem : (k, I) ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩
          have hdeg_le : deg k ≤ D' + 1 := hD_max' (k, I) hmem
          have hexp : diffFin (D' + 1) (fun j => Pi.single (idx j) (u j))
              (fun g => subsetDiff I g (R k) x) h =
              ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                if ∀ j : Fin (D' + 1), idx j ∈ J then diffFin (D' + 1) u (R k) (x + ∑ i ∈ J, h i) else 0 := by
            simp only [subsetDiff]
            rw [diffFin_sum]; dsimp only
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [diffFin_smul]; dsimp only
            congr 1
            exact diffFin_coord_eval J x (R k) (D' + 1) idx u h
          rw [hexp]
          by_cases hdk : deg k = D' + 1
          · have hmemD : (k, I) ∈ activeD := Finset.mem_filter.mpr ⟨hmem, hdk⟩
            have hcard_le : I.card ≤ I0.card := hI0_max (k, I) hmemD
            have hJ_cond : ∀ J ∈ I.powerset,
                (∀ j : Fin (D' + 1), idx j ∈ J) ↔ I0 ⊆ J := by
              intro J _
              constructor
              · intro hall i hi
                obtain ⟨j, rfl⟩ := (hidx_range i).mpr hi
                exact hall j
              · intro hsub j
                exact hsub ((hidx_range (idx j)).mp ⟨j, rfl⟩)
            by_cases hII0 : I = I0
            · subst hII0
              simp only [hdk, and_self, ↓reduceIte]
              have hsum : ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                  (if ∀ j : Fin (D' + 1), idx j ∈ J then diffFin (D' + 1) u (R k) (x + ∑ i ∈ J, h i) else 0) =
                  polyPolar (D' + 1) (R k) u := by
                have honly : ∀ J ∈ I.powerset,
                    (-1 : ZMod p) ^ (I.card - J.card) *
                      (if ∀ j : Fin (D' + 1), idx j ∈ J then diffFin (D' + 1) u (R k) (x + ∑ i ∈ J, h i) else 0) =
                    if J = I then polyPolar (D' + 1) (R k) u else 0 := by
                  intro J hJ
                  simp only [hJ_cond J hJ]
                  have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
                  by_cases hEq : J = I
                  · subst hEq
                    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
                    exact diffFin_eq_polyPolar (hdk ▸ (hreg.1 k).2.2) u _
                  · have hnot : ¬ I ⊆ J := fun hIJ => hEq (Finset.Subset.antisymm hJI hIJ)
                    simp only [hnot, hEq, ↓reduceIte, mul_zero]
                rw [Finset.sum_congr rfl honly]
                simp [Finset.mem_powerset]
              rw [hsum]
            · simp only [hII0, and_false, ↓reduceIte]
              have hzero : ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                  (if ∀ j : Fin (D' + 1), idx j ∈ J then diffFin (D' + 1) u (R k) (x + ∑ i ∈ J, h i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun J hJ => ?_
                simp only [hJ_cond J hJ]
                have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
                have hnot : ¬ I0 ⊆ J := by
                  intro hI0J
                  exact hII0 (Finset.eq_of_subset_of_card_le (le_trans hI0J hJI) hcard_le).symm
                simp only [hnot, ↓reduceIte, mul_zero]
              rw [hzero, mul_zero]
          · simp only [hdk, false_and, ↓reduceIte]
            have hRk_D1 : IsPolyDeg D' (R k) := isPolyDeg_mono (by omega) (hreg.1 k).2.2
            have hzero : ∀ y : V, diffFin (D' + 1) u (R k) y = 0 := fun y => hRk_D1 u y
            have hsum0 : ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                (if ∀ j : Fin (D' + 1), idx j ∈ J then diffFin (D' + 1) u (R k) (x + ∑ i ∈ J, h i) else 0) = 0 := by
              refine Finset.sum_eq_zero fun J _ => by simp [hzero]
            rw [hsum0, mul_zero]
      rw [Finset.sum_congr rfl fun I _ => hterm_I I]
      by_cases hdk : deg k = D' + 1
      · simp [hdk]
      · simp [hdk]
    rw [Finset.sum_congr rfl fun k _ => hterm_k k]
    simp only [polyPolar, Rcomb, diffFin_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hdk
    · rw [diffFin_smul]
    · simp [diffFin_zero_fn]
  have hrhs_eq :
      ((Fintype.card (∀ _ : Fin (D' + 1), V) : ℂ)⁻¹ *
        ∑ u : ∀ _ : Fin (D' + 1), V,
          (Fintype.card (Fin (d + 1) → V) : ℂ)⁻¹ *
            ∑ h : Fin (d + 1) → V,
              eChar (diffFin (D' + 1) (fun j => ι j (u j))
                (fun g => ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I g (R k) x) h)).re =
      polyBias (D' + 1) Rcomb := by
    simp_rw [hdiff_phase]
    have hG_ne : (Fintype.card (Fin (d + 1) → V) : ℂ) ≠ 0 := by
      have : Nonempty (Fin (d + 1) → V) := ⟨fun _ => 0⟩
      exact_mod_cast Fintype.card_ne_zero
    have hconst : ∀ u : Fin (D' + 1) → V,
        (Fintype.card (Fin (d + 1) → V) : ℂ)⁻¹ *
          ∑ _h : Fin (d + 1) → V, eChar (polyPolar (D' + 1) Rcomb u) =
        eChar (polyPolar (D' + 1) Rcomb u) := by
      intro u
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul]
    simp_rw [hconst]
    simp [polyBias, formBias]
  rw [hrhs_eq] at hweyl
  have hbias_lt : polyBias (D' + 1) Rcomb < ε :=
    hreg.2 (D' + 1) (by omega) (by omega) (fun k => lam k I0) ⟨k0, hk0_deg, hk0_ne⟩
  have hnorm_le1 : ‖(Fintype.card (Fin (d + 1) → V) : ℂ)⁻¹ *
      ∑ h : Fin (d + 1) → V,
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I h (R k) x)‖ ≤ 1 := by
    have hG : (0 : ℝ) < (Fintype.card (Fin (d + 1) → V) : ℝ) := by
      have : Nonempty (Fin (d + 1) → V) := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Fintype.card (Fin (d + 1) → V) : ℝ)⁻¹ * ‖∑ h : Fin (d + 1) → V, _‖
        ≤ (Fintype.card (Fin (d + 1) → V) : ℝ)⁻¹ * ∑ _h : Fin (d + 1) → V, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => (norm_eChar _).le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hG.ne']
  have hpow_le : ‖(Fintype.card (Fin (d + 1) → V) : ℂ)⁻¹ *
      ∑ h : Fin (d + 1) → V,
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I h (R k) x)‖ ^ (2 ^ d) ≤
      ‖(Fintype.card (Fin (d + 1) → V) : ℂ)⁻¹ *
      ∑ h : Fin (d + 1) → V,
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I h (R k) x)‖ ^ (2 ^ (D' + 1)) := by
    refine pow_le_pow_of_le_one (norm_nonneg _) hnorm_le1 ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_le_of_lt (le_trans hpow_le hweyl) hbias_lt

/-- **Variant B (over `(y, h)`, including `I = ∅`)**: For an `ε`-regular factor `(R, deg)`, every
nontrivial character sum over `(y, h) : V × (Fin (d + 1) → V)` of `(subsetDiff I h (R k) y)`
(`|I| ≤ deg k`) has norm `< ε^(1/2^d)`. -/
lemma regular_deriv_char_sum_joint {p d r : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V]
    (R : Fin r → V → ZMod p) (deg : Fin r → ℕ) (ε : ℝ) (_hε : 0 < ε) (_hε1 : ε ≤ 1)
    (hreg : IsRegularFactor d R deg ε)
    (lam : Fin r → Finset (Fin (d + 1)) → ZMod p)
    (hsupp : ∀ k I, lam k I ≠ 0 → I.card ≤ deg k)
    (hne : ∃ k I, lam k I ≠ 0) :
    ‖(Fintype.card (V × (Fin (d + 1) → V)) : ℂ)⁻¹ *
      ∑ yh : V × (Fin (d + 1) → V),
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I yh.2 (R k) yh.1)‖ ^ (2 ^ d) < ε := by
  let active := (Finset.univ : Finset (Fin r × Finset (Fin (d + 1)))).filter fun p => lam p.1 p.2 ≠ 0
  have hact_ne : active.Nonempty := by
    obtain ⟨k, I, hne'⟩ := hne
    exact ⟨(k, I), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
  obtain ⟨⟨kD, ID⟩, hkD_mem, hD_max⟩ := active.exists_max_image (fun p => deg p.1) hact_ne
  have hD_bounds0 : 1 ≤ deg kD ∧ deg kD < d := ⟨(hreg.1 kD).1, (hreg.1 kD).2.1⟩
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg kD ≠ 0)
  have hD_max' : ∀ q ∈ active, deg q.1 ≤ D' + 1 := fun q hq => by
    have h := hD_max q hq; dsimp only at h; omega
  let activeD := active.filter fun p => deg p.1 = D' + 1
  have hactD_ne : activeD.Nonempty := ⟨(kD, ID), Finset.mem_filter.mpr ⟨hkD_mem, hD'⟩⟩
  obtain ⟨⟨k0, I0⟩, hk0_mem, hI0_max⟩ := activeD.exists_max_image (fun p => p.2.card) hactD_ne
  have hk0_act : (k0, I0) ∈ active := (Finset.mem_filter.mp hk0_mem).1
  have hk0_deg : deg k0 = D' + 1 := (Finset.mem_filter.mp hk0_mem).2
  have hk0_ne : lam k0 I0 ≠ 0 := (Finset.mem_filter.mp hk0_act).2
  have hI0_le : I0.card ≤ D' + 1 := by
    have := hsupp k0 I0 hk0_ne; rwa [hk0_deg] at this
  let eI0 : Fin I0.card ≃ I0 := (Fintype.equivFinOfCardEq (Fintype.card_coe I0)).symm
  let idx : Fin (D' + 1) → Option (Fin (d + 1)) := fun j =>
    if hj : j.1 < I0.card then some (eI0 ⟨j.1, hj⟩).1 else none
  have hidx_range : ∀ i : Fin (d + 1), (∃ j : Fin (D' + 1), idx j = some i) ↔ i ∈ I0 := by
    intro i
    constructor
    · rintro ⟨j, hj⟩
      simp only [idx] at hj
      split_ifs at hj with hlt
      cases hj; exact (eI0 ⟨j.1, hlt⟩).2
    · intro hi
      let j0 : Fin I0.card := eI0.symm ⟨i, hi⟩
      refine ⟨⟨j0.1, lt_of_lt_of_le j0.2 hI0_le⟩, ?_⟩
      simp [idx, j0.2, j0]
  let ι : Fin (D' + 1) → V →+ V × (Fin (d + 1) → V) := fun j =>
    match idx j with
    | none => AddMonoidHom.inl V (Fin (d + 1) → V)
    | some i => (AddMonoidHom.inr V (Fin (d + 1) → V)).comp (AddMonoidHom.single (fun _ => V) i)
  have hweyl := weyl_iterated D' ι
    (fun yh => ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I yh.2 (R k) yh.1)
  let Rcomb : V → ZMod p := fun y => ∑ k : Fin r, if deg k = D' + 1 then lam k I0 * R k y else 0
  have hdiff_phase : ∀ (u : Fin (D' + 1) → V) (yh : V × (Fin (d + 1) → V)),
      diffFin (D' + 1) (fun j => ι j (u j))
        (fun p => ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I p.2 (R k) p.1) yh =
      polyPolar (D' + 1) Rcomb u := by
    intro u yh
    have hι : (fun j : Fin (D' + 1) => ι j (u j)) =
        fun j => match idx j with | none => (u j, 0) | some i => (0, Pi.single i (u j)) := by
      ext j
      · simp only [ι]; cases idx j <;> rfl
      · simp only [ι]; cases idx j <;> rfl
    rw [hι, diffFin_sum]; dsimp only
    have hterm_k : ∀ k : Fin r,
        diffFin (D' + 1) (fun j => match idx j with | none => (u j, 0) | some i => (0, Pi.single i (u j)))
          (fun p => ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I p.2 (R k) p.1) yh =
        if deg k = D' + 1 then lam k I0 * polyPolar (D' + 1) (R k) u else 0 := by
      intro k
      rw [diffFin_sum]; dsimp only
      have hterm_I : ∀ I : Finset (Fin (d + 1)),
          diffFin (D' + 1) (fun j => match idx j with | none => (u j, 0) | some i => (0, Pi.single i (u j)))
            (fun p => lam k I * subsetDiff I p.2 (R k) p.1) yh =
          if deg k = D' + 1 ∧ I = I0 then lam k I0 * polyPolar (D' + 1) (R k) u else 0 := by
        intro I
        rw [diffFin_smul]; dsimp only
        by_cases hlam : lam k I = 0
        · rw [hlam, zero_mul]
          split_ifs with hc
          · rw [hc.2] at hlam; rw [hlam, zero_mul]
          · rfl
        · have hmem : (k, I) ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩
          have hdeg_le : deg k ≤ D' + 1 := hD_max' (k, I) hmem
          have hexp : diffFin (D' + 1)
              (fun j => match idx j with | none => (u j, 0) | some i => (0, Pi.single i (u j)))
              (fun p => subsetDiff I p.2 (R k) p.1) yh =
              ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                if ∀ j : Fin (D' + 1), ∀ i : Fin (d + 1), idx j = some i → i ∈ J then
                  diffFin (D' + 1) u (R k) (yh.1 + ∑ i ∈ J, yh.2 i) else 0 := by
            simp only [subsetDiff]
            rw [diffFin_sum]; dsimp only
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [diffFin_smul]; dsimp only
            congr 1
            convert diffFin_mixed_eval J (R k) (D' + 1) idx u yh
            rename_i j
            cases idx j with
            | none => rfl
            | some i =>
              refine Prod.ext rfl ?_
              ext m
              by_cases hm : m = i <;> simp [Pi.single, hm]
          rw [hexp]
          by_cases hdk : deg k = D' + 1
          · have hmemD : (k, I) ∈ activeD := Finset.mem_filter.mpr ⟨hmem, hdk⟩
            have hcard_le : I.card ≤ I0.card := hI0_max (k, I) hmemD
            have hJ_cond : ∀ J ∈ I.powerset,
                (∀ j : Fin (D' + 1), ∀ i : Fin (d + 1), idx j = some i → i ∈ J) ↔ I0 ⊆ J := by
              intro J _
              constructor
              · intro hall i hi
                obtain ⟨j, hj⟩ := (hidx_range i).mpr hi
                exact hall j i hj
              · intro hsub j i hj
                exact hsub ((hidx_range i).mp ⟨j, hj⟩)
            by_cases hII0 : I = I0
            · subst hII0
              simp only [hdk, and_self, ↓reduceIte]
              have hsum : ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                  (if ∀ j : Fin (D' + 1), ∀ i : Fin (d + 1), idx j = some i → i ∈ J then
                    diffFin (D' + 1) u (R k) (yh.1 + ∑ i ∈ J, yh.2 i) else 0) =
                  polyPolar (D' + 1) (R k) u := by
                have honly : ∀ J ∈ I.powerset,
                    (-1 : ZMod p) ^ (I.card - J.card) *
                      (if ∀ j : Fin (D' + 1), ∀ i : Fin (d + 1), idx j = some i → i ∈ J then
                        diffFin (D' + 1) u (R k) (yh.1 + ∑ i ∈ J, yh.2 i) else 0) =
                    if J = I then polyPolar (D' + 1) (R k) u else 0 := by
                  intro J hJ
                  simp only [hJ_cond J hJ]
                  have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
                  by_cases hEq : J = I
                  · subst hEq
                    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
                    exact diffFin_eq_polyPolar (hdk ▸ (hreg.1 k).2.2) u _
                  · have hnot : ¬ I ⊆ J := fun hIJ => hEq (Finset.Subset.antisymm hJI hIJ)
                    simp only [hnot, hEq, ↓reduceIte, mul_zero]
                rw [Finset.sum_congr rfl honly]
                simp [Finset.mem_powerset]
              rw [hsum]
            · simp only [hII0, and_false, ↓reduceIte]
              have hzero : ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                  (if ∀ j : Fin (D' + 1), ∀ i : Fin (d + 1), idx j = some i → i ∈ J then
                    diffFin (D' + 1) u (R k) (yh.1 + ∑ i ∈ J, yh.2 i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun J hJ => ?_
                simp only [hJ_cond J hJ]
                have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
                have hnot : ¬ I0 ⊆ J := by
                  intro hI0J
                  exact hII0 (Finset.eq_of_subset_of_card_le (le_trans hI0J hJI) hcard_le).symm
                simp only [hnot, ↓reduceIte, mul_zero]
              rw [hzero, mul_zero]
          · simp only [hdk, false_and, ↓reduceIte]
            have hRk_D1 : IsPolyDeg D' (R k) := isPolyDeg_mono (by omega) (hreg.1 k).2.2
            have hzero : ∀ y : V, diffFin (D' + 1) u (R k) y = 0 := fun y => hRk_D1 u y
            have hsum0 : ∑ J ∈ I.powerset, (-1 : ZMod p) ^ (I.card - J.card) *
                (if ∀ j : Fin (D' + 1), ∀ i : Fin (d + 1), idx j = some i → i ∈ J then
                  diffFin (D' + 1) u (R k) (yh.1 + ∑ i ∈ J, yh.2 i) else 0) = 0 := by
              refine Finset.sum_eq_zero fun J _ => by simp [hzero]
            rw [hsum0, mul_zero]
      rw [Finset.sum_congr rfl fun I _ => hterm_I I]
      by_cases hdk : deg k = D' + 1
      · simp [hdk]
      · simp [hdk]
    rw [Finset.sum_congr rfl fun k _ => hterm_k k]
    simp only [polyPolar, Rcomb, diffFin_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hdk
    · rw [diffFin_smul]
    · simp [diffFin_zero_fn]
  have hrhs_eq :
      ((Fintype.card (∀ _ : Fin (D' + 1), V) : ℂ)⁻¹ *
        ∑ u : ∀ _ : Fin (D' + 1), V,
          (Fintype.card (V × (Fin (d + 1) → V)) : ℂ)⁻¹ *
            ∑ yh : V × (Fin (d + 1) → V),
              eChar (diffFin (D' + 1) (fun j => ι j (u j))
                (fun p => ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I p.2 (R k) p.1) yh)).re =
      polyBias (D' + 1) Rcomb := by
    simp_rw [hdiff_phase]
    have hG_ne : (Fintype.card (V × (Fin (d + 1) → V)) : ℂ) ≠ 0 := by
      have : Nonempty (V × (Fin (d + 1) → V)) := ⟨(0, fun _ => 0)⟩
      exact_mod_cast Fintype.card_ne_zero
    have hconst : ∀ u : Fin (D' + 1) → V,
        (Fintype.card (V × (Fin (d + 1) → V)) : ℂ)⁻¹ *
          ∑ _yh : V × (Fin (d + 1) → V), eChar (polyPolar (D' + 1) Rcomb u) =
        eChar (polyPolar (D' + 1) Rcomb u) := by
      intro u
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul]
    simp_rw [hconst]
    simp [polyBias, formBias]
  rw [hrhs_eq] at hweyl
  have hbias_lt : polyBias (D' + 1) Rcomb < ε :=
    hreg.2 (D' + 1) (by omega) (by omega) (fun k => lam k I0) ⟨k0, hk0_deg, hk0_ne⟩
  have hnorm_le1 : ‖(Fintype.card (V × (Fin (d + 1) → V)) : ℂ)⁻¹ *
      ∑ yh : V × (Fin (d + 1) → V),
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I yh.2 (R k) yh.1)‖ ≤ 1 := by
    have hG : (0 : ℝ) < (Fintype.card (V × (Fin (d + 1) → V)) : ℝ) := by
      have : Nonempty (V × (Fin (d + 1) → V)) := ⟨(0, fun _ => 0)⟩; exact_mod_cast Fintype.card_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Fintype.card (V × (Fin (d + 1) → V)) : ℝ)⁻¹ * ‖∑ yh : V × (Fin (d + 1) → V), _‖
        ≤ (Fintype.card (V × (Fin (d + 1) → V)) : ℝ)⁻¹ * ∑ _yh : V × (Fin (d + 1) → V), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => (norm_eChar _).le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hG.ne']
  have hpow_le : ‖(Fintype.card (V × (Fin (d + 1) → V)) : ℂ)⁻¹ *
      ∑ yh : V × (Fin (d + 1) → V),
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I yh.2 (R k) yh.1)‖ ^ (2 ^ d) ≤
      ‖(Fintype.card (V × (Fin (d + 1) → V)) : ℂ)⁻¹ *
      ∑ yh : V × (Fin (d + 1) → V),
        eChar (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lam k I * subsetDiff I yh.2 (R k) yh.1)‖ ^ (2 ^ (D' + 1)) := by
    refine pow_le_pow_of_le_one (norm_nonneg _) hnorm_le1 ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_le_of_lt (le_trans hpow_le hweyl) hbias_lt

/-- **Surjectivity of derivative coordinates for regular factors**:
if `ε ≤ (1 / (p^(r * 2^(d+1)) + 1))^(2^d)`, then `(y, h) ↦ (subsetDiff I h (R k) y)_{|I| ≤ deg k}`
surjects onto all valid tuples. -/
lemma regular_factor_deriv_surj {p d r : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V]
    (R : Fin r → V → ZMod p) (deg : Fin r → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hε_small : ε ≤ (1 / ((p : ℝ) ^ (r * 2 ^ (d + 1)) + 1)) ^ (2 ^ d))
    (hreg : IsRegularFactor d R deg ε)
    (z : {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.card ≤ deg p_kI.1} → ZMod p) :
    ∃ yh : V × (Fin (d + 1) → V),
      ∀ idx : {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.card ≤ deg p_kI.1},
        subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 = z idx := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hε1 : ε ≤ 1 := by
    have h1 : (1 : ℝ) / ((p : ℝ) ^ (r * 2 ^ (d + 1)) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [pow_nonneg hp_pos.le (r * 2 ^ (d + 1))]
    exact le_trans hε_small (pow_le_one₀ (by positivity) h1)
  let Idx := {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.card ≤ deg p_kI.1}
  have hIdx_card : Fintype.card Idx ≤ r * 2 ^ (d + 1) := by
    calc Fintype.card Idx ≤ Fintype.card (Fin r × Finset (Fin (d + 1))) := Fintype.card_subtype_le _
      _ = r * 2 ^ (d + 1) := by simp
  let G := V × (Fin (d + 1) → V)
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨(0, fun _ => 0)⟩; exact_mod_cast Fintype.card_pos
  have hf : ((Fintype.card G : ℂ)⁻¹ *
      ∑ yh : G, if (∀ idx : Idx, subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 = z idx) then (1 : ℂ) else 0) =
      ((p : ℂ) ^ Fintype.card Idx)⁻¹ *
        ∑ lam : Idx → ZMod p, eChar (-(∑ idx : Idx, lam idx * z idx)) *
          ((Fintype.card G : ℂ)⁻¹ *
            ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1)) := by
    have hind : ∀ yh : G,
        (if (∀ idx : Idx, subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 = z idx) then (1 : ℂ) else 0) =
        ((p : ℂ) ^ Fintype.card Idx)⁻¹ *
          ∑ lam : Idx → ZMod p, eChar (∑ idx : Idx, lam idx * (subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx)) := by
      intro yh
      have hprod : ∑ lam : Idx → ZMod p,
          eChar (∑ idx : Idx, lam idx * (subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx)) =
          ∏ idx : Idx, ∑ c : ZMod p, eChar ((subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx) * c) := by
        have h1 : ∀ lam : Idx → ZMod p,
            eChar (∑ idx : Idx, lam idx * (subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx)) =
            ∏ idx : Idx, eChar ((subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx) * lam idx) := by
          intro lam; rw [eChar_sum]
          refine Finset.prod_congr rfl fun idx _ => by rw [mul_comm]
        simp_rw [h1]
        exact (Fintype.prod_sum (fun idx c => eChar ((subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx) * c))).symm
      rw [hprod]
      simp_rw [sum_eChar_zmod]
      by_cases hall : ∀ idx : Idx, subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 = z idx
      · simp only [iff_true_intro hall, ↓reduceIte]
        have hsub : ∀ idx : Idx, subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx = 0 :=
          fun idx => sub_eq_zero.mpr (hall idx)
        have hprod1 : (∏ idx : Idx, if subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx = 0 then (p : ℂ) else 0) =
            (p : ℂ) ^ Fintype.card Idx := by
          have h1 : ∀ idx : Idx, (if subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx = 0 then (p : ℂ) else 0) = (p : ℂ) :=
            fun idx => by rw [hsub idx]; simp
          simp [h1]
        rw [hprod1]
        have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
        rw [inv_mul_cancel₀ (pow_ne_zero _ hp_ne)]
      · simp only [iff_false_intro hall, ↓reduceIte]
        push Not at hall
        obtain ⟨idx0, hidx0⟩ := hall
        have h0 : ∏ idx : Idx, (if subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx = 0 then (p : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ idx0) (by simp only [sub_ne_zero.mpr hidx0, ↓reduceIte])
        rw [h0, mul_zero]
    simp_rw [hind, ← Finset.mul_sum]
    rw [mul_left_comm]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hsplit : ∀ yh : G,
        eChar (∑ idx : Idx, lam idx * (subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 - z idx)) =
        eChar (-(∑ idx : Idx, lam idx * z idx)) *
          eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1) := by
      intro yh
      rw [← eChar_add]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    simp_rw [hsplit, ← Finset.mul_sum]
    ring
  have hlam_lt : ∀ lam : Idx → ZMod p, lam ≠ 0 →
      ‖(Fintype.card G : ℂ)⁻¹ *
        ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1)‖ <
      ((p : ℝ) ^ Fintype.card Idx)⁻¹ := by
    intro lam hlam
    let lamFull : Fin r → Finset (Fin (d + 1)) → ZMod p := fun k I =>
      if h : I.card ≤ deg k then lam ⟨(k, I), h⟩ else 0
    have hsum_eq : ∀ yh : G,
        ∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 =
        ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lamFull k I * subsetDiff I yh.2 (R k) yh.1 := by
      intro yh
      have hprod_sum : (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lamFull k I * subsetDiff I yh.2 (R k) yh.1) =
          ∑ p_kI : Fin r × Finset (Fin (d + 1)), lamFull p_kI.1 p_kI.2 * subsetDiff p_kI.2 yh.2 (R p_kI.1) yh.1 :=
        (Fintype.sum_prod_type (fun p_kI : Fin r × Finset (Fin (d + 1)) =>
          lamFull p_kI.1 p_kI.2 * subsetDiff p_kI.2 yh.2 (R p_kI.1) yh.1)).symm
      rw [hprod_sum]
      have h1 : ∑ p_kI : Fin r × Finset (Fin (d + 1)),
          lamFull p_kI.1 p_kI.2 * subsetDiff p_kI.2 yh.2 (R p_kI.1) yh.1 =
          ∑ p_kI ∈ Finset.univ.filter (fun q : Fin r × Finset (Fin (d + 1)) => q.2.card ≤ deg q.1),
            lamFull p_kI.1 p_kI.2 * subsetDiff p_kI.2 yh.2 (R p_kI.1) yh.1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q.2.card ≤ deg q.1 <;> simp [lamFull, hq]
      rw [h1]
      refine Finset.sum_nbij (fun idx : Idx => idx.1) (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2⟩, Finset.mem_univ _, rfl⟩)
        (fun idx _ => by simp [lamFull, idx.2])
    simp_rw [hsum_eq]
    have hsupp : ∀ k I, lamFull k I ≠ 0 → I.card ≤ deg k := by
      intro k I hne; by_contra hgt; simp [lamFull, hgt] at hne
    have hne : ∃ k I, lamFull k I ≠ 0 := by
      obtain ⟨idx, hidx⟩ : ∃ idx : Idx, lam idx ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam (funext hall)
      exact ⟨idx.1.1, idx.1.2, by simp [lamFull, idx.2, hidx]⟩
    have hpow_lt := regular_deriv_char_sum_joint R deg ε hε hε1 hreg lamFull hsupp hne
    have hε_bound : ε < (((p : ℝ) ^ Fintype.card Idx)⁻¹) ^ (2 ^ d) := by
      have hlt : 1 / ((p : ℝ) ^ (r * 2 ^ (d + 1)) + 1) < ((p : ℝ) ^ Fintype.card Idx)⁻¹ := by
        rw [one_div]
        refine inv_strictAnti₀ (pow_pos hp_pos _) ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
        have hpow := pow_le_pow_right₀ hp1 hIdx_card
        linarith
      exact lt_of_le_of_lt hε_small (pow_lt_pow_left₀ hlt (by positivity) (by positivity))
    have hcomb := lt_trans hpow_lt hε_bound
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge (2 ^ d)
    linarith
  by_contra hnone; push Not at hnone
  have hlhs0 : ((Fintype.card G : ℂ)⁻¹ *
      ∑ yh : G, if (∀ idx : Idx, subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 = z idx) then (1 : ℂ) else 0) = 0 := by
    have : ∀ yh : G, ¬ ∀ idx : Idx, subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1 = z idx := by
      intro yh hall; obtain ⟨idx, hne⟩ := hnone yh; exact hne (hall idx)
    simp [this]
  rw [hlhs0] at hf
  have hp_ne : ((p : ℂ) ^ Fintype.card Idx)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have hsum0 : ∑ lam : Idx → ZMod p, eChar (-(∑ idx : Idx, lam idx * z idx)) *
      ((Fintype.card G : ℂ)⁻¹ *
        ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1)) = 0 :=
    (mul_eq_zero.mp hf.symm).resolve_left hp_ne
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Idx → ZMod p))] at hsum0
  have h0_term : eChar (-(∑ idx : Idx, (0 : Idx → ZMod p) idx * z idx)) *
      ((Fintype.card G : ℂ)⁻¹ *
        ∑ yh : G, eChar (∑ idx : Idx, (0 : Idx → ZMod p) idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1)) = 1 := by
    have hG_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG_pos.ne'
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, eChar_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hG_ne]
  rw [h0_term] at hsum0
  have hnorm1 : (1 : ℝ) ≤ ‖∑ lam ∈ Finset.univ.erase (0 : Idx → ZMod p),
      eChar (-(∑ idx : Idx, lam idx * z idx)) *
      ((Fintype.card G : ℂ)⁻¹ *
        ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1))‖ := by
    have heq : ∑ lam ∈ Finset.univ.erase (0 : Idx → ZMod p),
        eChar (-(∑ idx : Idx, lam idx * z idx)) *
        ((Fintype.card G : ℂ)⁻¹ *
          ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1)) = -1 :=
      eq_neg_of_add_eq_zero_right hsum0
    rw [heq, norm_neg, norm_one]
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ Fintype.card Idx := pow_pos hp_pos _
  have hnorm_lt1 : ‖∑ lam ∈ Finset.univ.erase (0 : Idx → ZMod p),
      eChar (-(∑ idx : Idx, lam idx * z idx)) *
      ((Fintype.card G : ℂ)⁻¹ *
        ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1))‖ < 1 := by
    calc _ ≤ ∑ lam ∈ Finset.univ.erase (0 : Idx → ZMod p),
            ‖eChar (-(∑ idx : Idx, lam idx * z idx)) *
              ((Fintype.card G : ℂ)⁻¹ *
                ∑ yh : G, eChar (∑ idx : Idx, lam idx * subsetDiff idx.1.2 yh.2 (R idx.1.1) yh.1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _lam ∈ Finset.univ.erase (0 : Idx → ZMod p), ((p : ℝ) ^ Fintype.card Idx)⁻¹ := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [norm_mul, norm_eChar, one_mul]
          exact (hlam_lt lam (Finset.ne_of_mem_erase hlam)).le
      _ = ((Finset.univ.erase (0 : Idx → ZMod p)).card : ℝ) * ((p : ℝ) ^ Fintype.card Idx)⁻¹ := by simp
      _ < ((p : ℝ) ^ Fintype.card Idx) * ((p : ℝ) ^ Fintype.card Idx)⁻¹ := by
          refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hp_pow_pos)
          have hcard : (Finset.univ.erase (0 : Idx → ZMod p)).card < Fintype.card (Idx → ZMod p) :=
            Finset.card_erase_lt_of_mem (Finset.mem_univ 0)
          have hpow : Fintype.card (Idx → ZMod p) = p ^ Fintype.card Idx := by simp [ZMod.card]
          rw [hpow] at hcard
          exact_mod_cast hcard
      _ = 1 := mul_inv_cancel₀ hp_pow_pos.ne'
  linarith

/-! ### Part 3: Lagrange interpolation, non-vanishing, greedy partition, and multinomial helper -/

/-- Every function `F : (Fin r → ZMod p) → ZMod p` is represented by an `MvPolynomial` with
individual variable degrees `< p`. -/
lemma mvPoly_lagrange_repr {p r : ℕ} [Fact p.Prime] (F : (Fin r → ZMod p) → ZMod p) :
    ∃ P : MvPolynomial (Fin r) (ZMod p),
      (∀ k : Fin r, P.degreeOf k < p) ∧
      ∀ z : Fin r → ZMod p, MvPolynomial.eval z P = F z := by
  let P : MvPolynomial (Fin r) (ZMod p) :=
    ∑ a : Fin r → ZMod p,
      MvPolynomial.C (F a) * ∏ k : Fin r, (1 - (MvPolynomial.X k - MvPolynomial.C (a k)) ^ (p - 1))
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine ⟨P, fun k => ?_, fun z => ?_⟩
  · have hle : P.degreeOf k ≤ p - 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun s hs => ?_
      have hsupp_sum := MvPolynomial.support_sum (s := Finset.univ)
        (f := fun a : Fin r → ZMod p =>
          MvPolynomial.C (F a) * ∏ j : Fin r, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)))
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (hsupp_sum hs)
      have hterm_deg : (MvPolynomial.C (F a) *
          ∏ j : Fin r, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1))).degreeOf k ≤ p - 1 := by
        calc _ ≤ (MvPolynomial.C (F a)).degreeOf k +
                (∏ j : Fin r, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1))).degreeOf k :=
              MvPolynomial.degreeOf_mul_le _ _ _
          _ ≤ ∑ j : Fin r, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)).degreeOf k := by
              rw [MvPolynomial.degreeOf_C, zero_add]
              exact MvPolynomial.degreeOf_prod_le k Finset.univ
                (fun j : Fin r => (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1) :
                  MvPolynomial (Fin r) (ZMod p)))
          _ ≤ ∑ j : Fin r, (if j = k then p - 1 else 0) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hsub : (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)).degreeOf k ≤
                  max ((1 : MvPolynomial (Fin r) (ZMod p)).degreeOf k)
                    (((MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)).degreeOf k) :=
                MvPolynomial.degreeOf_sub_le _ _ _
              have h1 : (1 : MvPolynomial (Fin r) (ZMod p)).degreeOf k = 0 := MvPolynomial.degreeOf_C 1 k
              have hpow : ((MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1)).degreeOf k ≤
                  (p - 1) * (MvPolynomial.X j - MvPolynomial.C (a j)).degreeOf k :=
                MvPolynomial.degreeOf_pow_le _ _ _
              have hlin : (MvPolynomial.X j - MvPolynomial.C (a j)).degreeOf k ≤
                  if j = k then 1 else 0 := by
                have h2 := MvPolynomial.degreeOf_sub_le k (MvPolynomial.X j) (MvPolynomial.C (a j))
                rw [MvPolynomial.degreeOf_C, Nat.max_zero] at h2
                by_cases hjk : j = k
                · subst hjk; simp only [↓reduceIte]; exact le_trans h2 (by simp)
                · simp only [hjk, ↓reduceIte]
                  have hX : (MvPolynomial.X j : MvPolynomial (Fin r) (ZMod p)).degreeOf k = 0 :=
                    MvPolynomial.degreeOf_X_of_ne (Ne.symm hjk)
                  rw [hX] at h2; exact h2
              by_cases hjk : j = k
              · subst hjk
                simp only [↓reduceIte] at hlin ⊢
                rw [h1, zero_max] at hsub
                exact le_trans hsub (le_trans hpow (by nlinarith))
              · simp only [hjk, ↓reduceIte] at hlin ⊢
                rw [h1, zero_max] at hsub
                have h0 : (MvPolynomial.X j - MvPolynomial.C (a j)).degreeOf k = 0 := Nat.eq_zero_of_le_zero hlin
                rw [h0, mul_zero] at hpow
                exact le_trans hsub hpow
          _ = p - 1 := by simp
      have hle_s : s k ≤ (MvPolynomial.C (F a) *
          ∏ j : Fin r, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1))).degreeOf k :=
        MvPolynomial.le_degreeOf_of_mem_support k ha
      exact le_trans hle_s hterm_deg
    omega
  · simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_sub, map_one, map_pow,
      MvPolynomial.eval_X]
    have hprod : ∀ a : Fin r → ZMod p,
        (∏ k : Fin r, (1 - (z k - a k) ^ (p - 1))) = if a = z then 1 else 0 := by
      intro a
      by_cases haz : a = z
      · subst haz
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun k _ => ?_
        have hp2 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
        simp [zero_pow hp2]
      · simp only [haz, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k : Fin r, a k ≠ z k := by
          by_contra hall; push Not at hall; exact haz (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have hne : z k - a k ≠ 0 := sub_ne_zero.mpr hk.symm
        rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
    simp_rw [hprod]
    simp

/-- Multivariate non-vanishing over `ZMod p`: if every variable has degree `< p` and `eval t G = 0`
for all `t`, then `G = 0`. -/
lemma mvPoly_eq_zero_of_eval_eq_zero {p : ℕ} [Fact p.Prime] :
    ∀ (M : ℕ) (G : MvPolynomial (Fin M) (ZMod p)),
      (∀ i : Fin M, G.degreeOf i < p) →
      (∀ t : Fin M → ZMod p, MvPolynomial.eval t G = 0) →
      G = 0
  | 0, G, _, heval => by
    have hconst : G = MvPolynomial.C (G.coeff 0) := by
      ext s
      have hs0 : s = 0 := by ext i; exact Fin.elim0 i
      subst hs0
      simp
    have h0 : G.coeff 0 = 0 := by
      have := heval Fin.elim0
      rw [hconst, MvPolynomial.eval_C] at this
      exact this
    rw [hconst, h0, map_zero]
  | M + 1, G, hdeg, heval => by
    let e := MvPolynomial.finSuccEquiv (ZMod p) M
    let q : Polynomial (MvPolynomial (Fin M) (ZMod p)) := e G
    have he_C : ∀ c : ZMod p, e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
      simp [e, MvPolynomial.finSuccEquiv_apply]
    have he_X0 : e (MvPolynomial.X 0) = Polynomial.X := by
      simp [e, MvPolynomial.finSuccEquiv_apply]
    have he_Xsucc : ∀ j : Fin M, e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) := fun j => by
      simp [e, MvPolynomial.finSuccEquiv_apply]
    have hcoeff_finSucc : ∀ (P : MvPolynomial (Fin (M + 1)) (ZMod p)) (n : ℕ) (s : Fin M →₀ ℕ),
        ((e P).coeff n).coeff s = P.coeff (Finsupp.cons n s) := by
      intro P
      induction P using MvPolynomial.induction_on' with
      | monomial d c =>
        intro n s
        have hmon : e (MvPolynomial.monomial d c) =
            Polynomial.monomial (d 0) (MvPolynomial.monomial (Finsupp.tail d) c) := by
          rw [MvPolynomial.monomial_eq, map_mul, he_C]
          have hprod : e (d.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin (M + 1)) (ZMod p)) ^ k) =
              Polynomial.X ^ (d 0) * Polynomial.C ((Finsupp.tail d).prod fun j k => (MvPolynomial.X j : MvPolynomial (Fin M) (ZMod p)) ^ k) := by
            rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Finsupp.prod_of_support_subset (Finsupp.tail d) (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_succ, map_mul, map_pow, he_X0, map_prod]
            congr 1
            have h2 : (∏ x : Fin M, e ((MvPolynomial.X x.succ : MvPolynomial (Fin (M + 1)) (ZMod p)) ^ d x.succ)) =
                ∏ x : Fin M, Polynomial.C ((MvPolynomial.X x : MvPolynomial (Fin M) (ZMod p)) ^ d x.succ) :=
              Finset.prod_congr rfl fun x _ => by rw [map_pow, he_Xsucc, map_pow]
            rw [h2, ← map_prod]
            congr 1
          rw [hprod, ← mul_assoc, mul_comm (Polynomial.C (MvPolynomial.C c)), mul_assoc, ← map_mul,
            ← MvPolynomial.monomial_eq, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmon, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases hn : d 0 = n
        · subst hn
          have hiff : Finsupp.tail d = s ↔ d = Finsupp.cons (d 0) s := by
            constructor
            · intro h; ext i; refine Fin.cases ?_ (fun j => ?_) i
              · simp
              · simp [← h]
            · intro h; ext j; rw [h]; simp
          rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
          by_cases hEq : Finsupp.tail d = s
          · have hcons := hiff.mp hEq
            simp only [iff_true_intro hEq, iff_true_intro hcons, ↓reduceIte]
          · have hne : d ≠ Finsupp.cons (d 0) s := mt hiff.mpr hEq
            simp only [iff_false_intro hEq, iff_false_intro hne, ↓reduceIte]
        · have hne : d ≠ Finsupp.cons n s := fun h => hn (by rw [h]; simp)
          simp [hn, hne]
      | add P1 P2 ih1 ih2 =>
        intro n s
        simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih1, ih2]
    have hq_deg : q.natDegree < p := by
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.natDegree_zero]; exact (Fact.out : p.Prime).pos
      · by_contra hge; push Not at hge
        have hlead : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
        obtain ⟨s, hs⟩ : ∃ s : Fin M →₀ ℕ, (q.coeff q.natDegree).coeff s ≠ 0 := by
          by_contra hall; push Not at hall
          exact hlead (MvPolynomial.ext _ 0 fun s => by rw [hall s]; simp)
        have hmem : Finsupp.cons q.natDegree s ∈ G.support := by
          rw [MvPolynomial.mem_support_iff, ← hcoeff_finSucc G q.natDegree s]; exact hs
        have hle := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin (M + 1)) hmem
        simp only [Finsupp.cons_zero] at hle
        have := hdeg 0
        omega
    have hcoeff_eval : ∀ (n : ℕ) (u : Fin M → ZMod p), MvPolynomial.eval u (q.coeff n) = 0 := by
      intro n u
      let qu : Polynomial (ZMod p) := q.map (MvPolynomial.eval u)
      have hqu_zero : qu = 0 := by
        by_contra hne
        have hroots : ∀ a : ZMod p, a ∈ qu.roots := fun a => by
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map]
          have h2 : Polynomial.eval₂ (MvPolynomial.eval u) a (e G) =
              MvPolynomial.eval (Fin.cons a u) G := by
            have hind : ∀ P : MvPolynomial (Fin (M + 1)) (ZMod p),
                Polynomial.eval₂ (MvPolynomial.eval u) a (e P) = MvPolynomial.eval (Fin.cons a u) P := by
              intro P
              induction P using MvPolynomial.induction_on with
              | C c => rw [he_C, Polynomial.eval₂_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
              | add P1 P2 ih1 ih2 => rw [map_add, Polynomial.eval₂_add, map_add, ih1, ih2]
              | mul_X P i ih =>
                rw [map_mul, Polynomial.eval₂_mul, map_mul, ih]
                congr 1
                refine Fin.cases ?_ (fun j => ?_) i
                · rw [he_X0, Polynomial.eval₂_X, MvPolynomial.eval_X, Fin.cons_zero]
                · rw [he_Xsucc, Polynomial.eval₂_C, MvPolynomial.eval_X, MvPolynomial.eval_X, Fin.cons_succ]
            exact hind G
          rw [h2, heval (Fin.cons a u)]
        have hcard : Fintype.card (ZMod p) ≤ qu.roots.card := by
          calc Fintype.card (ZMod p) = (Finset.univ : Finset (ZMod p)).card := rfl
            _ ≤ qu.roots.toFinset.card := Finset.card_le_card fun a _ => Multiset.mem_toFinset.mpr (hroots a)
            _ ≤ qu.roots.card := Multiset.toFinset_card_le qu.roots
        have hle_deg : qu.roots.card ≤ qu.natDegree := Polynomial.card_roots' qu
        have hdeg_le : qu.natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
        rw [ZMod.card] at hcard
        omega
      have h := congrArg (fun poly => poly.coeff n) hqu_zero
      simpa [qu] using h
    have hcoeff_deg : ∀ (n : ℕ) (j : Fin M), (q.coeff n).degreeOf j < p := by
      intro n j
      have hle : (q.coeff n).degreeOf j ≤ G.degreeOf j.succ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun s hs => ?_
        have hc : G.coeff (Finsupp.cons n s) = (q.coeff n).coeff s := (hcoeff_finSucc G n s).symm
        have hmem : Finsupp.cons n s ∈ G.support := by
          rw [MvPolynomial.mem_support_iff, hc]
          exact MvPolynomial.mem_support_iff.mp hs
        have hle' := MvPolynomial.le_degreeOf_of_mem_support j.succ hmem
        simpa using hle'
      exact lt_of_le_of_lt hle (hdeg j.succ)
    have hq_zero : q = 0 := by
      ext1
      refine Finsupp.ext fun n => ?_
      rw [Polynomial.coeff_zero]
      exact mvPoly_eq_zero_of_eval_eq_zero M (q.coeff n) (hcoeff_deg n) (hcoeff_eval n)
    exact e.injective (by simp [q, hq_zero])

/-- Greedy partition of `Fin (d + 1)` into disjoint non-empty blocks assigned to variables `k ∈ Fin r`. -/
lemma exists_greedy_block_partition {d r : ℕ}
    (deg : Fin r → ℕ) (hdeg : ∀ k, 1 ≤ deg k)
    (α : Fin r → ℕ) (hsum : d + 1 ≤ ∑ k : Fin r, α k * deg k) :
    ∃ (m : ℕ) (B : Fin m → Finset (Fin (d + 1))) (var : Fin m → Fin r),
      (∀ u, (B u).Nonempty ∧ (B u).card ≤ deg (var u)) ∧
      (∀ u1 u2, u1 ≠ u2 → Disjoint (B u1) (B u2)) ∧
      (Finset.univ.biUnion B = Finset.univ) ∧
      (∀ k : Fin r, (Finset.univ.filter fun u : Fin m => var u = k).card ≤ α k) := by
  have hgen : ∀ (N : ℕ) (S : Finset (Fin (d + 1))) (α' : Fin r → ℕ),
      S.card = N → N ≤ ∑ k : Fin r, α' k * deg k →
      ∃ (m : ℕ) (B : Fin m → Finset (Fin (d + 1))) (var : Fin m → Fin r),
        (∀ u, (B u).Nonempty ∧ (B u).card ≤ deg (var u)) ∧
        (∀ u1 u2, u1 ≠ u2 → Disjoint (B u1) (B u2)) ∧
        (Finset.univ.biUnion B = S) ∧
        (∀ k : Fin r, (Finset.univ.filter fun u : Fin m => var u = k).card ≤ α' k) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro S α' hcard hle
      by_cases hN0 : N = 0
      · subst hN0
        have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hS0
        exact ⟨0, Fin.elim0, Fin.elim0, fun u => Fin.elim0 u, fun u => Fin.elim0 u, by simp, fun k => by simp⟩
      · obtain ⟨k0, hk0⟩ : ∃ k0 : Fin r, 1 ≤ α' k0 := by
          by_contra hall; push Not at hall
          have h0 : ∑ k : Fin r, α' k * deg k = 0 :=
            Finset.sum_eq_zero fun k _ => by
              have := hall k
              have hk : α' k = 0 := by omega
              rw [hk, zero_mul]
          omega
        let c := min N (deg k0)
        have hc_pos : 1 ≤ c := Nat.le_min.mpr ⟨by omega, hdeg k0⟩
        have hc_leS : c ≤ S.card := by rw [hcard]; exact min_le_left _ _
        obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq hc_leS
        let S' := S \ B0
        let α'' : Fin r → ℕ := Function.update α' k0 (α' k0 - 1)
        have hS'_card : S'.card = N - c := by
          rw [Finset.card_sdiff_of_subset hB0_sub, hcard, hB0_card]
        have hS'_lt : N - c < N := by omega
        have hsum_new : N - c ≤ ∑ k : Fin r, α'' k * deg k := by
          have hsum_eq : ∑ k : Fin r, α' k * deg k =
              (∑ k : Fin r, α'' k * deg k) + deg k0 := by
            rw [← Finset.add_sum_erase Finset.univ (fun k => α' k * deg k) (Finset.mem_univ k0),
                ← Finset.add_sum_erase Finset.univ (fun k => α'' k * deg k) (Finset.mem_univ k0)]
            have hrest : ∑ k ∈ Finset.univ.erase k0, α' k * deg k =
                ∑ k ∈ Finset.univ.erase k0, α'' k * deg k :=
              Finset.sum_congr rfl fun k hk => by simp [α'', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            rw [hrest]
            have hself : α'' k0 = α' k0 - 1 := Function.update_self k0 _ α'
            rw [hself]
            have hmul : α' k0 * deg k0 = (α' k0 - 1) * deg k0 + deg k0 := by
              have h1 : α' k0 = (α' k0 - 1) + 1 := by omega
              conv_lhs => rw [h1]
              ring
            rw [hmul]; ring
          by_cases hmin : N ≤ deg k0
          · have : c = N := min_eq_left hmin
            omega
          · have : c = deg k0 := min_eq_right (le_of_not_ge hmin)
            omega
        obtain ⟨m', B', var', hB'_prop, hB'_disj, hB'_union, hB'_cnt⟩ :=
          ih (N - c) hS'_lt S' α'' hS'_card hsum_new
        let Bnew : Fin (m' + 1) → Finset (Fin (d + 1)) := Fin.cons (α := fun _ => Finset (Fin (d + 1))) B0 B'
        let varNew : Fin (m' + 1) → Fin r := Fin.cons (α := fun _ => Fin r) k0 var'
        refine ⟨m' + 1, Bnew, varNew, ?_, ?_, ?_, ?_⟩
        · intro u
          refine Fin.cases ?_ (fun j => hB'_prop j) u
          simp only [Bnew, varNew, Fin.cons_zero]
          exact ⟨Finset.card_pos.mp (by omega), by rw [hB0_card]; exact min_le_right _ _⟩
        · intro u1 u2
          refine Fin.cases ?_ (fun j1 => ?_) u1
          · refine Fin.cases (fun h => absurd rfl h) (fun j2 _ => ?_) u2
            simp only [Bnew, Fin.cons_zero, Fin.cons_succ]
            have hsub : B' j2 ⊆ S' := by
              rw [← hB'_union]; exact Finset.subset_biUnion_of_mem B' (Finset.mem_univ j2)
            exact Disjoint.mono_right hsub disjoint_sdiff_self_right
          · refine Fin.cases (fun _ => ?_) (fun j2 hne' => ?_) u2
            · simp only [Bnew, Fin.cons_zero, Fin.cons_succ]
              have hsub : B' j1 ⊆ S' := by
                rw [← hB'_union]; exact Finset.subset_biUnion_of_mem B' (Finset.mem_univ j1)
              exact Disjoint.mono_left hsub disjoint_sdiff_self_left
            · simp only [Bnew, Fin.cons_succ]
              exact hB'_disj j1 j2 (fun heq => hne' (by rw [heq]))
        · ext x
          simp only [Bnew, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
            Fin.cons_zero, Fin.cons_succ]
          constructor
          · rintro (hx0 | ⟨j, hxj⟩)
            · exact hB0_sub hx0
            · have : x ∈ S' := by
                rw [← hB'_union]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
              exact Finset.sdiff_subset this
          · intro hxS
            by_cases hx0 : x ∈ B0
            · exact Or.inl hx0
            · right
              have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hx0⟩
              rw [← hB'_union] at hxS'
              obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxS'
              exact ⟨j, hxj⟩
        · intro k
          have hcard_split : (Finset.univ.filter fun u : Fin (m' + 1) => varNew u = k).card =
              (if k0 = k then 1 else 0) +
              (Finset.univ.filter fun j : Fin m' => var' j = k).card := by
            let emb : Fin m' ↪ Fin (m' + 1) := ⟨Fin.succ, Fin.succ_injective m'⟩
            have hpart : (Finset.univ.filter fun u : Fin (m' + 1) => varNew u = k) =
                (if k0 = k then ({0} : Finset (Fin (m' + 1))) else ∅) ∪
                (Finset.univ.filter fun j : Fin m' => var' j = k).map emb := by
              ext u
              refine Fin.cases ?_ (fun j => ?_) u
              · by_cases h : k0 = k <;> simp [varNew, h, emb, Fin.succ_ne_zero]
              · by_cases h : k0 = k <;> simp [varNew, h, emb, Fin.succ_ne_zero]
            have hdisj : Disjoint (if k0 = k then ({0} : Finset (Fin (m' + 1))) else ∅)
                ((Finset.univ.filter fun j : Fin m' => var' j = k).map emb) := by
              by_cases h : k0 = k <;> simp [h, emb, Fin.succ_ne_zero]
            rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
            by_cases h : k0 = k <;> simp [h]
          rw [hcard_split]
          have hle' := hB'_cnt k
          by_cases hk : k = k0
          · subst hk; simp only [α'', Function.update_self] at hle'
            simp only [↓reduceIte]; omega
          · have hk' : k0 ≠ k := Ne.symm hk
            simp only [α'', Function.update_of_ne hk] at hle'
            simp only [hk', ↓reduceIte, zero_add]; exact hle'
  exact hgen (d + 1) Finset.univ α (by simp) hsum

lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

lemma eval_aeval_mvPoly {σ τ R : Type*} [CommSemiring R]
    (t : τ → R) (g : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval t (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun k => MvPolynomial.eval t (g k)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P1 P2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  | mul_X P k ih => rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]

/-- Falling factorial multinomial coefficient: coefficient of `X i0 ^ (n - |U|) * ∏_{j ∈ U} X j`
in `(X i0 + ∑_{j ∈ U} X j)^n` equals `n.descFactorial |U|`. -/
lemma multinomial_descFactorial_coeff {p : ℕ} {ι : Type*} [DecidableEq ι]
    (i0 : ι) (U : Finset ι) (hi0 : i0 ∉ U) (n : ℕ) (hn : U.card ≤ n) :
    let f : ι →₀ ℕ := Finsupp.single i0 (n - U.card) + ∑ j ∈ U, Finsupp.single j 1
    ((MvPolynomial.X i0 + ∑ j ∈ U, (MvPolynomial.X j : MvPolynomial ι (ZMod p))) ^ n).coeff f =
      (n.descFactorial U.card : ZMod p) := by
  induction U using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty, add_zero, Finset.card_empty, Nat.sub_zero,
      Nat.descFactorial_zero, Nat.cast_one]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  | insert a U ha ih =>
    have ha_ne : a ≠ i0 := fun h => hi0 (h ▸ Finset.mem_insert_self a U)
    have hi0U : i0 ∉ U := fun h => hi0 (Finset.mem_insert_of_mem h)
    have hcard : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem ha
    have hsum_ins : MvPolynomial.X i0 + ∑ j ∈ insert a U, (MvPolynomial.X j : MvPolynomial ι (ZMod p)) =
        MvPolynomial.X a + (MvPolynomial.X i0 + ∑ j ∈ U, MvPolynomial.X j) := by
      rw [Finset.sum_insert ha]; ring
    let R : MvPolynomial ι (ZMod p) := MvPolynomial.X i0 + ∑ j ∈ U, MvPolynomial.X j
    have hR_no_a : ∀ s ∈ R.support, s a = 0 := by
      intro s hs
      have hdeg : R.degreeOf a = 0 := by
        have h1 := MvPolynomial.degreeOf_add_le a (MvPolynomial.X i0) (∑ j ∈ U, (MvPolynomial.X j : MvPolynomial ι (ZMod p)))
        have hX : (MvPolynomial.X i0 : MvPolynomial ι (ZMod p)).degreeOf a = 0 :=
          MvPolynomial.degreeOf_X_of_ne ha_ne
        have hU : (∑ j ∈ U, (MvPolynomial.X j : MvPolynomial ι (ZMod p))).degreeOf a = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_eq_zero.mpr fun s' hs' => by
            obtain ⟨j, hj, hsj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs')
            have hja : j ≠ a := fun h => ha (h ▸ hj)
            have hle := MvPolynomial.le_degreeOf_of_mem_support a hsj
            rw [MvPolynomial.degreeOf_X_of_ne hja.symm] at hle; omega
        rw [hX, hU, max_self] at h1; exact Nat.eq_zero_of_le_zero h1
      have hle := MvPolynomial.le_degreeOf_of_mem_support a hs
      omega
    have hRpow_no_a : ∀ (k : ℕ) (s : ι →₀ ℕ), s ∈ (R ^ k).support → s a = 0 := by
      intro k
      induction k with
      | zero =>
        intro s hs
        rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hs
        by_contra hne
        apply hs
        have hs0 : (0 : ι →₀ ℕ) ≠ s := fun h => hne (by rw [← h]; simp)
        simp [hs0]
      | succ k ihk =>
        intro s hs
        rw [pow_succ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
        have ⟨⟨s1, s2⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
        have h1 : s1 a = 0 := ihk s1 (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0]))
        have h2 : s2 a = 0 := hR_no_a s2 (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0]))
        rw [← hmem, Finsupp.add_apply, h1, h2, add_zero]
    dsimp only
    rw [hsum_ins, add_pow, MvPolynomial.coeff_sum]
    let f : ι →₀ ℕ := Finsupp.single i0 (n - (insert a U).card) + ∑ j ∈ insert a U, Finsupp.single j 1
    let f' : ι →₀ ℕ := Finsupp.single i0 ((n - 1) - U.card) + ∑ j ∈ U, Finsupp.single j 1
    have hf_eq : f = Finsupp.single a 1 + f' := by
      simp only [f, f', hcard, Finset.sum_insert ha]
      have hsub : n - (U.card + 1) = n - 1 - U.card := by omega
      rw [hsub]; abel
    have hfa : f a = 1 := by
      have h1 : f' a = 0 := by
        simp only [f', Finsupp.add_apply, Finsupp.single_eq_of_ne ha_ne, zero_add,
          finsupp_finset_sum_apply]
        exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne (fun h => ha (h ▸ hj))
      rw [hf_eq, Finsupp.add_apply, Finsupp.single_eq_same, h1, add_zero]
    have hterm_t : ∀ t ∈ Finset.range (n + 1),
        ((MvPolynomial.X a : MvPolynomial ι (ZMod p)) ^ t * R ^ (n - t) * (n.choose t : MvPolynomial ι (ZMod p))).coeff f =
        if t = 1 then (n : ZMod p) * (R ^ (n - 1)).coeff f' else 0 := by
      intro t _
      have hchoose : (n.choose t : MvPolynomial ι (ZMod p)) = MvPolynomial.C (n.choose t : ZMod p) := by
        simp
      rw [hchoose, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
      by_cases ht1 : t = 1
      · subst ht1
        simp only [↓reduceIte, Nat.choose_one_right]
        have hle : Finsupp.single a 1 ≤ f := by rw [hf_eq]; exact le_self_add
        simp only [hle, ↓reduceIte]
        have hsub : f - Finsupp.single a 1 = f' := by rw [hf_eq]; exact add_tsub_cancel_left _ _
        rw [hsub, one_mul]
      · simp only [ht1, ↓reduceIte]
        by_cases hle : Finsupp.single a t ≤ f
        · simp only [hle, ↓reduceIte]
          have hcoeff0 : (R ^ (n - t)).coeff (f - Finsupp.single a t) = 0 := by
            by_contra hne
            have h0 := hRpow_no_a (n - t) (f - Finsupp.single a t) (MvPolynomial.mem_support_iff.mpr hne)
            have hle_a : t ≤ 1 := by
              have := hle a; simp [hfa] at this; exact this
            have ht0 : t = 0 := by omega
            subst ht0
            simp [hfa] at h0
          rw [hcoeff0, mul_zero, mul_zero]
        · simp only [hle, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm_t]
    have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by rw [hcard] at hn; omega)
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 1]
    simp only [h1mem, ↓reduceIte]
    have hih := ih hi0U (n - 1) (by rw [hcard] at hn; omega)
    rw [hih, hcard]
    have hdesc : ∀ k : ℕ, 1 ≤ n → n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hn1
        rw [Nat.descFactorial_succ, ihk hn1, Nat.descFactorial_succ]
        have hsub : n - 1 - k = n - (k + 1) := by omega
        rw [hsub]; ring
    rw [hdesc U.card (by rw [hcard] at hn; omega), Nat.cast_mul]

end
end Conjectures.BenGreen.U4Lower
