import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB03

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse

theorem resStage1_tail_zero {k u x : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hx : c1NumChunks k * Kchunk k ≤ x) :
    resStageFn k 1 u x = 0 := by
  have h132 : 132 * 2 ^ (19 - k) ≤ c1NumChunks k * Kchunk k := by
    unfold Kchunk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold resStageFn
  simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul]
  exact congrArg (Int.ofNat) (count_hi_zero (fun a => (hSupp a).2) (by omega))

private theorem zipWith_map_map_pairs {α β γ : Type*} (g : α → β) (f1 : α → α → γ) (f2 : β → β → γ)
    (hf : ∀ a b, f2 (g a) (g b) = f1 a b) (xs ys : List α) :
    List.zipWith f2 (xs.map g) (ys.map g) = List.zipWith f1 xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [List.zipWith_cons_cons, hf, ih ys]

private theorem map_zipWith_pairs {α β γ : Type*} (h : γ → γ) (f : α → α → γ) (xs ys : List α)
    (f2 : α → α → γ) (hf : ∀ a b, h (f a b) = f2 a b) :
    (List.zipWith f xs ys).map h = List.zipWith f2 xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [List.zipWith_cons_cons, hf, ih ys]

private theorem zipWith_pair_comm {α β : Type*} (g : α → β)
    (combA : List α × List α → List α × List α → List α × List α)
    (combB : List β × List β → List β × List β → List β × List β)
    (hcomb : ∀ a b, combB (a.1.map g, a.2.map g) (b.1.map g, b.2.map g) =
      ((combA a b).1.map g, (combA a b).2.map g))
    (xs ys : List (List α × List α)) :
    List.zipWith combB (xs.map (fun pn => (pn.1.map g, pn.2.map g)))
      (ys.map (fun pn => (pn.1.map g, pn.2.map g))) =
      (List.zipWith combA xs ys).map (fun pn => (pn.1.map g, pn.2.map g)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [List.zipWith_cons_cons, hcomb, ih ys]

private theorem take_map_ce {α β : Type*} (g : α → β) :
    ∀ n (xs : List α), (xs.map g).take n = (xs.take n).map g
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by simp only [List.map_cons, List.take_succ_cons, take_map_ce g n xs]

private theorem drop_map_ce {α β : Type*} (g : α → β) :
    ∀ n (xs : List α), (xs.map g).drop n = (xs.drop n).map g
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by simp only [List.map_cons, List.drop_succ_cons, drop_map_ce g n xs]

private theorem zipWith_single_comm {α β : Type*} (g : α → β)
    (combA : α → α → List α × List α)
    (combB : β → β → List β × List β)
    (hcomb : ∀ a b, combB (g a) (g b) = ((combA a b).1.map g, (combA a b).2.map g))
    (xs ys : List α) :
    List.zipWith combB (xs.map g) (ys.map g) =
      (List.zipWith combA xs ys).map (fun pn => (pn.1.map g, pn.2.map g)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [List.zipWith_cons_cons, hcomb, ih ys]

private theorem c2SignLists_map {α β : Type*} (k σ : ℕ) (g : α → β) (xs : List α) :
    c2SignLists k σ (xs.map g) =
      (c2SignLists k σ xs).map (fun pn => (pn.1.map g, pn.2.map g)) := by
  unfold c2SignLists
  dsimp only
  rw [take_map_ce, drop_map_ce]
  split_ifs <;> exact zipWith_single_comm g _ _ (fun a b => rfl) _ _

private theorem fwdCycSign_map {α β : Type*} (t : ℕ) (g : α → β) :
    ∀ m (xs : List (List α × List α)),
      fwdCycSign t m (xs.map (fun pn => (pn.1.map g, pn.2.map g))) =
        (fwdCycSign t m xs).map (fun pn => (pn.1.map g, pn.2.map g))
  | 0, xs => rfl
  | m + 1, xs => by
    unfold fwdCycSign
    dsimp only
    rw [take_map_ce, drop_map_ce]
    split_ifs
    · exact zipWith_pair_comm g (fun a b => (a.1 ++ b.2, a.2 ++ b.1))
        (fun a b => (a.1 ++ b.2, a.2 ++ b.1))
        (fun a b => by simp [List.map_append]) _ _
    · rw [zipWith_pair_comm g (fun a b => (a.1 ++ b.1, a.2 ++ b.2))
        (fun a b => (a.1 ++ b.1, a.2 ++ b.2))
        (fun a b => by simp [List.map_append])]
      exact fwdCycSign_map t g m _

private theorem fwdSignLists_map {α β : Type*} (k σ t : ℕ) (g : α → β) (xs : List α) :
    fwdSignLists k σ t (xs.map g) =
      (fwdSignLists k σ t xs).map (fun pn => (pn.1.map g, pn.2.map g)) := by
  unfold fwdSignLists
  rw [c2SignLists_map, fwdCycSign_map]

private theorem sum_map_int_cast {α : Type*} (xs : List α) (fn : α → ℕ) :
    (xs.map (fun u => (fn u : ℤ))).sum = ((xs.map fn).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]

private theorem list_sum_le_mul_ce {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * B) B]
    exact Nat.add_le_add (hf x List.mem_cons_self) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem fwdCycSign_spec (t B : ℕ) (v : ℕ → ℕ → ℤ) :
    ∀ m (xs : List (List ℕ × List ℕ)) (fv : ℕ → ℕ → ℤ) (L : ℕ),
      t ≤ m → xs.length = 2 ^ m →
      (∀ u < 2 ^ m, ∀ w ∈ (xs.getD u ([], [])).1, w < B) →
      (∀ u < 2 ^ m, ∀ w ∈ (xs.getD u ([], [])).2, w < B) →
      (∀ u < 2 ^ m, (xs.getD u ([], [])).1.length + (xs.getD u ([], [])).2.length ≤ L) →
      (∀ u < 2 ^ m, ∀ i, ((xs.getD u ([], [])).1.map (fun w => v w i)).sum -
        ((xs.getD u ([], [])).2.map (fun w => v w i)).sum = fv u i) →
      (fwdCycSign t m xs).length = coordDim t ∧
      ∀ u < coordDim t,
        (∀ w ∈ ((fwdCycSign t m xs).getD u ([], [])).1, w < B) ∧
        (∀ w ∈ ((fwdCycSign t m xs).getD u ([], [])).2, w < B) ∧
        ((fwdCycSign t m xs).getD u ([], [])).1.length +
          ((fwdCycSign t m xs).getD u ([], [])).2.length ≤ 2 ^ m * L ∧
        ∀ i, (((fwdCycSign t m xs).getD u ([], [])).1.map (fun w => v w i)).sum -
          (((fwdCycSign t m xs).getD u ([], [])).2.map (fun w => v w i)).sum = fwdCyc t m fv u i := by
  intro m
  induction m with
  | zero =>
    intro xs fv L htm hxlen hP hN hL hval
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [fwdCycSign, fwdCyc, coordDim, pow_zero, Nat.one_mul] at *
    exact ⟨hxlen, fun u hu => ⟨hP u hu, hN u hu, hL u hu, hval u hu⟩⟩
  | succ m ih =>
    intro xs fv L htm hxlen hP hN hL hval
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    have hlo_len : (xs.take (2 ^ m)).length = 2 ^ m := by rw [List.length_take, hxlen]; omega
    have hhi_len : (xs.drop (2 ^ m)).length = 2 ^ m := by rw [List.length_drop, hxlen]; omega
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    unfold fwdCycSign fwdCyc
    dsimp only
    rw [Nat.one_shiftLeft]
    by_cases htm_eq : t = m + 1
    · subst htm_eq
      rw [if_pos rfl, if_pos rfl, coordDim]
      have hzip_len : (List.zipWith (fun a b : List ℕ × List ℕ => (a.1 ++ b.2, a.2 ++ b.1))
          (xs.take (2 ^ m)) (xs.drop (2 ^ m))).length = 2 ^ m := by
        rw [List.length_zipWith, hlo_len, hhi_len, min_self]
      refine ⟨hzip_len, fun u hu => ?_⟩
      have hu1 : u < (xs.take (2 ^ m)).length := by omega
      have hu2 : u < (xs.drop (2 ^ m)).length := by omega
      have huLo : u < 2 ^ (m + 1) := by omega
      have huHi : 2 ^ m + u < 2 ^ (m + 1) := by omega
      have hget : (List.zipWith (fun a b : List ℕ × List ℕ => (a.1 ++ b.2, a.2 ++ b.1))
            (xs.take (2 ^ m)) (xs.drop (2 ^ m))).getD u ([], []) =
          ((xs.getD u ([], [])).1 ++ (xs.getD (2 ^ m + u) ([], [])).2,
           (xs.getD u ([], [])).2 ++ (xs.getD (2 ^ m + u) ([], [])).1) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hu1,
          List.getElem?_eq_getElem hu2, Option.getD_some,
          List.getElem_take, List.getElem_drop,
          List.getElem?_eq_getElem (hxlen ▸ huLo), List.getElem?_eq_getElem (hxlen ▸ huHi)]
      rw [hget]
      refine ⟨fun w hw => ?_, fun w hw => ?_, ?_, fun i => ?_⟩
      · rcases List.mem_append.mp hw with hw1 | hw2
        · exact hP u huLo w hw1
        · exact hN (2 ^ m + u) huHi w hw2
      · rcases List.mem_append.mp hw with hw1 | hw2
        · exact hN u huLo w hw1
        · exact hP (2 ^ m + u) huHi w hw2
      · simp only [List.length_append]
        have h1 := hL u huLo; have h2 := hL (2 ^ m + u) huHi
        have hpow_le : 2 * L ≤ 2 ^ (m + 1) * L := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 h1m)
        omega
      · simp only [List.map_append, List.sum_append]
        have h1 := hval u huLo i; have h2 := hval (2 ^ m + u) huHi i
        linarith
    · rw [if_neg htm_eq, if_neg htm_eq]
      let xs' := List.zipWith (fun a b : List ℕ × List ℕ => (a.1 ++ b.1, a.2 ++ b.2))
        (xs.take (2 ^ m)) (xs.drop (2 ^ m))
      have hxs'_len : xs'.length = 2 ^ m := by
        dsimp [xs']; rw [List.length_zipWith, hlo_len, hhi_len, min_self]
      have hget' : ∀ u < 2 ^ m, xs'.getD u ([], []) =
          ((xs.getD u ([], [])).1 ++ (xs.getD (2 ^ m + u) ([], [])).1,
           (xs.getD u ([], [])).2 ++ (xs.getD (2 ^ m + u) ([], [])).2) := fun u hu => by
        have hu1 : u < (xs.take (2 ^ m)).length := by omega
        have hu2 : u < (xs.drop (2 ^ m)).length := by omega
        have huLo : u < 2 ^ (m + 1) := by omega
        have huHi : 2 ^ m + u < 2 ^ (m + 1) := by omega
        simp only [xs', List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hu1,
          List.getElem?_eq_getElem hu2, Option.getD_some,
          List.getElem_take, List.getElem_drop,
          List.getElem?_eq_getElem (hxlen ▸ huLo), List.getElem?_eq_getElem (hxlen ▸ huHi)]
      have hres := ih xs' (fun u i => fv u i + fv (2 ^ m + u) i) (2 * L) (by omega) hxs'_len
        (fun u hu w hw => by
          rw [hget' u hu] at hw
          rcases List.mem_append.mp hw with hw1 | hw2
          · exact hP u (by omega) w hw1
          · exact hP (2 ^ m + u) (by omega) w hw2)
        (fun u hu w hw => by
          rw [hget' u hu] at hw
          rcases List.mem_append.mp hw with hw1 | hw2
          · exact hN u (by omega) w hw1
          · exact hN (2 ^ m + u) (by omega) w hw2)
        (fun u hu => by
          rw [hget' u hu]
          simp only [List.length_append]
          have h1 := hL u (by omega); have h2 := hL (2 ^ m + u) (by omega)
          omega)
        (fun u hu i => by
          rw [hget' u hu]
          simp only [List.map_append, List.sum_append]
          have h1 := hval u (by omega) i; have h2 := hval (2 ^ m + u) (by omega) i
          linarith)
      refine ⟨hres.1, fun u hu => ?_⟩
      obtain ⟨hp, hn, hl, hv⟩ := hres.2 u hu
      refine ⟨hp, hn, hl.trans (le_of_eq (by ring)), hv⟩

private theorem fwdSignLists_spec {k σ t : ℕ} (ht : t ≤ k) (v : ℕ → ℕ → ℤ) :
    let idx := List.range (2 * 2 ^ k)
    (fwdSignLists k σ t idx).length = coordDim t ∧
    ∀ u < coordDim t,
      let pn := (fwdSignLists k σ t idx).getD u ([], [])
      (∀ w ∈ pn.1, w < 2 * 2 ^ k) ∧
      (∀ w ∈ pn.2, w < 2 * 2 ^ k) ∧
      pn.1.length + pn.2.length ≤ 2 * 2 ^ k ∧
      ∀ i, (pn.1.map (fun w => v w i)).sum - (pn.2.map (fun w => v w i)).sum = fwdBlock k σ t v u i := by
  intro idx
  let init := c2SignLists k σ idx
  have hlo_len : (idx.take (2 ^ k)).length = 2 ^ k := by simp [idx]
  have hhi_len : (idx.drop (2 ^ k)).length = 2 ^ k := by simp [idx]; omega
  have hinit_len : init.length = 2 ^ k := by
    dsimp [init, c2SignLists]
    rw [Nat.one_shiftLeft]
    split_ifs <;> simp [hlo_len, hhi_len]
  have hinit_get : ∀ u < 2 ^ k, init.getD u ([], []) =
      if σ = 0 then ([u, 2 ^ k + u], []) else ([u], [2 ^ k + u]) := fun u hu => by
    have hu1 : u < (idx.take (2 ^ k)).length := by omega
    have hu2 : u < (idx.drop (2 ^ k)).length := by omega
    dsimp [init, c2SignLists]
    rw [Nat.one_shiftLeft]
    split_ifs with hσ
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hu1,
        List.getElem?_eq_getElem hu2, Option.getD_some,
        List.getElem_take, List.getElem_drop, idx, List.getElem_range]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hu1,
        List.getElem?_eq_getElem hu2, Option.getD_some,
        List.getElem_take, List.getElem_drop, idx, List.getElem_range]
  have hres := fwdCycSign_spec t (2 * 2 ^ k) v k init (c2Branch k σ v) 2 ht hinit_len
    (fun u hu w hw => by
      rw [hinit_get u hu] at hw
      split_ifs at hw <;> simp at hw <;> omega)
    (fun u hu w hw => by
      rw [hinit_get u hu] at hw
      split_ifs at hw <;> simp at hw <;> omega)
    (fun u hu => by rw [hinit_get u hu]; split_ifs <;> simp)
    (fun u hu i => by
      rw [hinit_get u hu]
      unfold c2Branch
      split_ifs <;> simp <;> ring)
  simpa only [fwdSignLists, init, fwdBlock, mul_comm (2 ^ k) 2] using hres

private theorem evalSignedPair44_eq {k c : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k)
    (pn : List ℕ × List ℕ) (hpLen : pn.1.length ≤ 32) (hnLen : pn.2.length ≤ 32)
    (fn : ℕ → ℕ → ℕ)
    (hfnP : ∀ u ∈ pn.1, ∀ i < c1ChunkTiles k c * 2 ^ (19 - k), fn u i ≤ 30)
    (hfnN : ∀ u ∈ pn.2, ∀ i < c1ChunkTiles k c * 2 ^ (19 - k), fn u i ≤ 30) :
    evalSignedPair44 k c
        (pn.1.map (fun u => packed 8 (c1ChunkTiles k c * 2 ^ (19 - k)) (fn u)),
         pn.2.map (fun u => packed 8 (c1ChunkTiles k c * 2 ^ (19 - k)) (fn u))) =
      encZ 44 (Kchunk k) (fun i => if i < c1ChunkTiles k c * 2 ^ (19 - k) then
        ((pn.1.map (fun u => fn u i)).sum : ℤ) - ((pn.2.map (fun u => fn u i)).sum : ℤ) else 0) := by
  let Kt := c1ChunkTiles k c * 2 ^ (19 - k)
  let K := Kchunk k
  have hK_eq : c1ChunkBlks k * 2 ^ (19 - k) = K := rfl
  have hKt_le : Kt ≤ K := Nat.mul_le_mul_right _ (by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [c1ChunkTiles, c1NumChunks, c1ChunkBlks]; split_ifs <;> omega)
  have hK28 : K < 2 ^ 28 := by
    dsimp [K, Kchunk]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hKt28 : Kt < 2 ^ 28 := lt_of_le_of_lt hKt_le hK28
  unfold evalSignedPair44
  dsimp only
  simp only [List.length_map]
  by_cases hfast : pn.1.length ≤ 4 ∧ pn.2.length ≤ 4
  · have hcond : (pn.1.length ≤ 4 && pn.2.length ≤ 4) = true := by simp [hfast.1, hfast.2]
    rw [if_pos hcond]
    have hp120 : ∀ i < Kt, (pn.1.map (fun u => fn u i)).sum ≤ 120 := fun i hi =>
      (list_sum_le_mul_ce pn.1 (fun u => fn u i) 30 fun u hu => hfnP u hu i hi).trans (by omega)
    have hn120 : ∀ i < Kt, (pn.2.map (fun u => fn u i)).sum ≤ 120 := fun i hi =>
      (list_sum_le_mul_ce pn.2 (fun u => fn u i) 30 fun u hu => hfnN u hu i hi).trans (by omega)
    have h0 : packed 8 Kt (fun _ => 0) = 0 := by simp [packed, word]
    have hp8 : (pn.1.map (fun u => packed 8 Kt (fn u))).foldl (· + ·) 0 =
        packed 8 Kt (fun i => (pn.1.map (fun u => fn u i)).sum) := by
      conv_lhs => arg 2; rw [← h0]
      rw [foldl_add_packed (by decide) pn.1 fn (fun _ => 0) fun i hi => by
        have := hp120 i hi; omega]
      exact pack_congr 8 Kt fun i _ => Nat.zero_add _
    have hn8 : (pn.2.map (fun u => packed 8 Kt (fn u))).foldl (· + ·) 0 =
        packed 8 Kt (fun i => (pn.2.map (fun u => fn u i)).sum) := by
      conv_lhs => arg 2; rw [← h0]
      rw [foldl_add_packed (by decide) pn.2 fn (fun _ => 0) fun i hi => by
        have := hn120 i hi; omega]
      exact pack_congr 8 Kt fun i _ => Nat.zero_add _
    let fZ : ℕ → ℤ := fun i => ((pn.1.map (fun u => fn u i)).sum : ℤ) - ((pn.2.map (fun u => fn u i)).sum : ℤ)
    have hfIn : InBounds 8 Kt fZ := fun i hi => by
      have hp := hp120 i hi; have hn := hn120 i hi
      dsimp only [fZ]
      change -(2 ^ (8 - 1) : ℤ) ≤ _ ∧ _ < (2 ^ (8 - 1) : ℤ)
      omega
    have hz8 : (pn.1.map (fun u => packed 8 Kt (fn u))).foldl (· + ·) 0 + biasFast 8 Kt -
        (pn.2.map (fun u => packed 8 Kt (fn u))).foldl (· + ·) 0 = encZ 8 Kt fZ := by
      rw [hp8, hn8, biasFast_eq (by decide) hKt28, bias_eq 8 Kt (by decide), pack_add,
        pack_sub 8 Kt _ _ fun i hi => by have := hn120 i hi; omega, encZ]
      refine pack_congr 8 Kt fun i hi => ?_
      have hn := hn120 i hi
      have hnn : (0 : ℤ) ≤ fZ i + (2 ^ (8 - 1) : ℤ) := by dsimp [fZ]; omega
      zify [show (pn.2.map (fun u => fn u i)).sum ≤ (pn.1.map (fun u => fn u i)).sum + 2 ^ (8 - 1) by omega]
      rw [Int.toNat_of_nonneg hnn]
      dsimp [fZ]; norm_num; ring
    rw [hz8, repackZ8to44Fast_eq hk hc hfIn, hK_eq]
  · have hcond : ¬ ((pn.1.length ≤ 4 && pn.2.length ≤ 4) = true) := by simp [hfast]
    rw [if_neg hcond]
    have hp960 : ∀ i < Kt, (pn.1.map (fun u => fn u i)).sum ≤ 960 := fun i hi =>
      (list_sum_le_mul_ce pn.1 (fun u => fn u i) 30 fun u hu => hfnP u hu i hi).trans (by omega)
    have hn960 : ∀ i < Kt, (pn.2.map (fun u => fn u i)).sum ≤ 960 := fun i hi =>
      (list_sum_le_mul_ce pn.2 (fun u => fn u i) 30 fun u hu => hfnN u hu i hi).trans (by omega)
    have hp44 := sum8Groups_expandC1Fast_eq (w1 := 44) hk hc (by decide) pn.1 fn hfnP
      (fun i hi => (hp960 i hi).trans_lt (by norm_num))
    have hn44 := sum8Groups_expandC1Fast_eq (w1 := 44) hk hc (by decide) pn.2 fn hfnN
      (fun i hi => (hn960 i hi).trans_lt (by norm_num))
    rw [map_range_getD_eq_map 0, map_range_getD_eq_map 0]
    change ((sum8Groups (pn.1.map (fun u => packed 8 Kt (fn u)))).map (expandC1Fast k c 44)).foldl (· + ·) 0 +
        biasFast 44 K -
        ((sum8Groups (pn.2.map (fun u => packed 8 Kt (fn u)))).map (expandC1Fast k c 44)).foldl (· + ·) 0 = _
    rw [hp44, hn44, hK_eq, biasFast_eq (by decide) hK28, bias_eq 44 K (by decide), pack_add,
      pack_sub 44 K _ _ fun i _ => by
        split_ifs with hi
        · have := hn960 i hi; omega
        · omega, encZ]
    refine pack_congr 44 K fun i _ => ?_
    split_ifs with hi
    · have hn := hn960 i hi
      have hnn : (0 : ℤ) ≤ ((pn.1.map (fun u => fn u i)).sum : ℤ) - ((pn.2.map (fun u => fn u i)).sum : ℤ) + (2 ^ (44 - 1) : ℤ) := by
        omega
      rw [← Int.ofNat_inj, Nat.cast_sub (by omega), Nat.cast_add, Int.toNat_of_nonneg hnn]
      norm_num; ring
    · norm_num

private theorem truncBlk_L1_le {k σ t p : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p) (hp7 : p ≤ 7) (ht : t ≤ k)
    (u_lt : ∀ m, ∑ u ∈ range (coordDim t), |fwdBlock k σ t (resStageFn k p) u m| ≤ (stageFn k p m : ℤ))
    (lim m : ℕ) :
    ∑ u ∈ range (coordDim t), |truncFnZ lim (fwdBlock k σ t (resStageFn k p) u) m| ≤
      (truncFn lim (stageFn k p) m : ℤ) := by
  by_cases hm : m < lim
  · simp only [truncFnZ, truncFn, hm, ↓reduceIte]
    exact u_lt m
  · simp [truncFnZ, truncFn, hm]

private theorem stage_L1_bound {k σ t p : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p) (hp7 : p ≤ 7) (ht : t ≤ k) (m : ℕ) :
    ∑ u ∈ range (coordDim t), |fwdBlock k σ t (resStageFn k p) u m| ≤ (stageFn k p m : ℤ) := by
  have hL1 : L1Bounded 1 (2 * 2 ^ k) (fun u _ => resStageFn k p u m) (fun _ => (stageFn k p m : ℤ)) :=
    fun _ _ => (sum_resStageFn hk hp hp7 m).le
  have hfw := fwdBlock_L1_le (k := k) (σ := σ) (t := t) ht hL1 0 (by decide)
  have hev : ∀ u, fwdBlock k σ t (fun v _ => resStageFn k p v m) u 0 = fwdBlock k σ t (resStageFn k p) u m := by
    intro u
    unfold fwdBlock c2Branch
    exact fwdCyc_col_const t k (fun w n => if σ = 0 then resStageFn k p w n + resStageFn k p (2 ^ k + w) n
      else resStageFn k p w n - resStageFn k p (2 ^ k + w) n) m u 0
  simpa only [hev] using hfw

theorem mkB1ChunkPos_enc {k σ t c : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {row : List ℕ} (hc : c < c1NumChunks k)
    (hrow_len : row.length = 2 * 2 ^ k)
    (hrow_fit : ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hrow_get : ∀ u < 2 * 2 ^ k, row.getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) :
    (∀ u < coordDim t, ∀ r < Kchunk k,
      |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
    EncList 44 (Kchunk k) (coordDim t) (mkB1ChunkPos k σ t c row)
      (fun u i => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + i)) := by
  let Kt := c1ChunkTiles k c * 2 ^ (19 - k)
  let K := Kchunk k
  let idx := List.range (2 * 2 ^ k)
  let fn : ℕ → ℕ → ℕ := fun u i =>
    count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1 ((oddResidues k).getD u 0) (jBase k + c * K + i)
  have hrow_map : row = idx.map (fun u => packed 8 Kt (fn u)) := by
    refine List.ext_getElem (by simp [idx, hrow_len]) fun u hu1 hu2 => ?_
    have hu : u < 2 * 2 ^ k := hrow_len ▸ hu1
    have hL : row.getD u 0 = row[u] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1]
    have hR : (idx.map (fun u => packed 8 Kt (fn u))).getD u 0 = (idx.map (fun u => packed 8 Kt (fn u)))[u] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu2]
    rw [← hL, ← hR, hrow_get u hu]
    simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some]
    rfl
  have hk_tail_eq : ∀ i < K, Kt ≤ i → 132 * 2 ^ (19 - k) ≤ c * K + i := by
    intro i hiK hi
    have h132 : ∀ k ≤ 4, ∀ c < c1NumChunks k,
        c + 1 < c1NumChunks k ∧ c1ChunkTiles k c = c1ChunkBlks k ∨
        c * c1ChunkBlks k + c1ChunkTiles k c = 132 := by decide
    rcases h132 k hk c hc with ⟨_, hbl⟩ | hsum
    · dsimp only [Kt] at hi; rw [hbl] at hi
      exact absurd (show i < K from hiK) (by simpa [K, Kchunk] using hi)
    · calc 132 * 2 ^ (19 - k)
          = (c * c1ChunkBlks k + c1ChunkTiles k c) * 2 ^ (19 - k) := by rw [hsum]
        _ = c * K + Kt := by unfold K Kt Kchunk; ring
        _ ≤ c * K + i := Nat.add_le_add_left hi _
  have hS15 : ∀ i < K, (stageFn k 1 (c * K + i) : ℤ) < 2 ^ 15 := by
    intro i hiK
    have hst : stageFn k 1 (c * K + i) = ∑ u ∈ range (2 * 2 ^ k), fn u i := by
      simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul, fn]
      rw [← Nat.add_assoc, ← sum_oddResidues_count hk]
    have hlt_nat : stageFn k 1 (c * K + i) < 2 ^ 15 := by
      rw [hst]
      by_cases hi : i < Kt
      · calc (∑ u ∈ range (2 * 2 ^ k), fn u i)
            < ∑ _u ∈ range (2 * 2 ^ k), 2 ^ 8 := by
              refine Finset.sum_lt_sum (fun u hu => (hrow_fit u (mem_range.mp hu) i hi).le) ?_
              exact ⟨0, mem_range.mpr (by positivity), hrow_fit 0 (by positivity) i hi⟩
          _ = (2 * 2 ^ k) * 2 ^ 8 := by simp
          _ ≤ 32 * 2 ^ 8 := Nat.mul_le_mul_right _ (by
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)
          _ < 2 ^ 15 := by norm_num
      · have hge := hk_tail_eq i hiK (by omega)
        have hz : ∀ u ∈ range (2 * 2 ^ k), fn u i = 0 := fun u _ => count_hi_zero (fun a => (hSupp a).2) (by omega)
        rw [Finset.sum_eq_zero hz]; decide
    exact_mod_cast hlt_nat
  have hlt43 : ∀ u < coordDim t, ∀ r < K,
      |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * K + r)| < (2 ^ 43 : ℤ) := by
    intro u hu r hr
    have hlt_lim : c * K + r < limS k 1 := by simp only [limS, ↓reduceIte]; exact mul_add_lt_mul hc hr
    have htr : truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * K + r) =
        fwdBlock k σ t (resStageFn k 1) u (c * K + r) := by
      simp only [truncFnZ, if_pos hlt_lim]
    rw [htr]
    have h1 := Finset.single_le_sum (fun u' _ => abs_nonneg (fwdBlock k σ t (resStageFn k 1) u' (c * K + r))) (mem_range.mpr hu)
    have h2 := stage_L1_bound (p := 1) hk (by decide) (by decide) ht (c * K + r) (σ := σ)
    exact (h1.trans h2).trans_lt ((hS15 r hr).trans (by norm_num))
  refine ⟨hlt43, ?_⟩
  have hf_spec := fwdSignLists_spec (k := k) (σ := σ) ht (resStageFn k 1)
  have h2k_le : 2 * 2 ^ k ≤ 32 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold mkB1ChunkPos
  dsimp only
  rw [map_range_getD_eq_map ([], []), hrow_map, fwdSignLists_map, List.map_map]
  refine ⟨by rw [List.length_map, hf_spec.1], fun u hu => ?_⟩
  have hIn : InBounds 44 K (fun i => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * K + i)) := fun i hi =>
    abs_lt.mp (hlt43 u hu i hi) |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  refine ⟨hIn, ?_⟩
  have hul : u < (fwdSignLists k σ t idx).length := hf_spec.1.symm ▸ hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hul, Option.map_some, Option.getD_some]
  set pn := (fwdSignLists k σ t idx)[u]'hul
  have hpn_get : (fwdSignLists k σ t idx).getD u ([], []) = pn := by
    simp [pn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hul]
  have hspec := hf_spec.2 u hu
  rw [hpn_get] at hspec
  obtain ⟨hp_mem, hn_mem, hpn_len, hpn_val⟩ := hspec
  have heval := evalSignedPair44_eq hk hc pn (by omega) (by omega) fn
    (fun w hw _ _ => oddRes_count_le_30 hk (hp_mem w hw))
    (fun w hw _ _ => oddRes_count_le_30 hk (hn_mem w hw))
  change evalSignedPair44 k c (pn.1.map (fun w => packed 8 Kt (fn w)), pn.2.map (fun w => packed 8 Kt (fn w))) = _
  rw [heval, encZ, encZ]
  refine pack_congr 44 K fun i hi => ?_
  have hres_fn : ∀ w, w < 2 * 2 ^ k → resStageFn k 1 w (c * K + i) = if i < Kt then (fn w i : ℤ) else 0 := by
    intro w _
    have hcp := c1_pad_res_eq hk hc hSupp hi (u := w)
    rw [← hcp]
    unfold resStageFn
    simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul, Nat.add_assoc, fn]
    split_ifs <;> rfl
  have hlt_lim_i : c * K + i < limS k 1 := by simp only [limS, ↓reduceIte]; exact mul_add_lt_mul hc hi
  have htr : truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * K + i) =
      fwdBlock k σ t (resStageFn k 1) u (c * K + i) := by
    simp only [truncFnZ, if_pos hlt_lim_i]
  dsimp only
  dsimp only [K] at htr hpn_val hres_fn
  rw [htr, ← hpn_val (c * Kchunk k + i)]
  by_cases hi_kt : i < Kt
  · rw [if_pos hi_kt]
    have hp_cast : (pn.1.map (fun w => resStageFn k 1 w (c * K + i))).sum = ((pn.1.map (fun w => fn w i)).sum : ℤ) := by
      rw [← sum_map_int_cast pn.1 (fun w => fn w i)]
      exact congrArg List.sum (List.map_congr_left fun w hw => by rw [hres_fn w (hp_mem w hw), if_pos hi_kt])
    have hn_cast : (pn.2.map (fun w => resStageFn k 1 w (c * K + i))).sum = ((pn.2.map (fun w => fn w i)).sum : ℤ) := by
      rw [← sum_map_int_cast pn.2 (fun w => fn w i)]
      exact congrArg List.sum (List.map_congr_left fun w hw => by rw [hres_fn w (hn_mem w hw), if_pos hi_kt])
    rw [hp_cast, hn_cast]
  · rw [if_neg hi_kt]
    have hp_z : (pn.1.map (fun w => resStageFn k 1 w (c * K + i))).sum = 0 := by
      have hcongr : pn.1.map (fun w => resStageFn k 1 w (c * K + i)) = pn.1.map (fun _ => (0 : ℤ)) :=
        List.map_congr_left fun w hw => by rw [hres_fn w (hp_mem w hw), if_neg hi_kt]
      rw [hcongr, List.sum_map_zero]
    have hn_z : (pn.2.map (fun w => resStageFn k 1 w (c * K + i))).sum = 0 := by
      have hcongr : pn.2.map (fun w => resStageFn k 1 w (c * K + i)) = pn.2.map (fun _ => (0 : ℤ)) :=
        List.map_congr_left fun w hw => by rw [hres_fn w (hn_mem w hw), if_neg hi_kt]
      rw [hcongr, List.sum_map_zero]
    rw [hp_z, hn_z, sub_zero]

theorem fwdSignLists_len {k σ t : ℕ} (ht : t ≤ k)
    {row : List ℕ} (hrow_len : row.length = 2 * 2 ^ k) :
    (fwdSignLists k σ t row).length = coordDim t := by
  have hrow : row = (List.range (2 * 2 ^ k)).map (fun i => row.getD i 0) := by
    apply List.ext_getElem (by simp [hrow_len])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [hrow, fwdSignLists_map, List.length_map]
  exact (fwdSignLists_spec (σ := σ) ht (fun _ _ => 0)).1

theorem mkB1ChunkPos_eq_of_ch {k σ t c : ℕ} (ht : t ≤ k) {row ys : List ℕ}
    (hrow_len : row.length = 2 * 2 ^ k) (hylen : ys.length = coordDim t)
    (hyget : ∀ u < coordDim t, ys.getD u 0 = mkB1ChunkPosCh k σ t c u row) :
    ys = mkB1ChunkPos k σ t c row := by
  have hplen : (fwdSignLists k σ t row).length = coordDim t := fwdSignLists_len ht hrow_len
  apply List.ext_getElem (by simp [mkB1ChunkPos, hylen, hplen])
  intro u h1 h2
  have hu : u < coordDim t := hylen ▸ h1
  have hy : ys[u]'h1 = ys.getD u 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [hy, hyget u hu]
  unfold mkB1ChunkPos mkB1ChunkPosCh
  simp

theorem mkB1Chunk0_enc {k σ c : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {row : List ℕ} (hc : c < c1NumChunks k)
    (hrow_len : row.length = 2 * 2 ^ k)
    (hrow_fit : ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hrow_get : ∀ u < 2 * 2 ^ k, row.getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) :
    (∀ r < Kchunk k, |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
    mkB1Chunk0 k σ c row =
      encZ 44 (Kchunk k) (fun r => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)) := by
  have henc := mkB1ChunkPos_enc (t := 0) hk (Nat.zero_le k) hSupp hc hrow_len hrow_fit hrow_get (σ := σ)
  have h0 := henc.2.2 0 (by simp [coordDim])
  exact ⟨henc.1 0 (by simp [coordDim]), h0.2⟩

theorem stage_entry_lt28 {k σ t p : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p) (hp7 : p ≤ 7) (ht : t ≤ k)
    (hS : ∀ m < limS k p, stageFn k p m < 2 ^ 28) (u : ℕ) (hu : u < coordDim t) (lim m : ℕ) (hl : lim ≤ limS k p) :
    |truncFnZ lim (fwdBlock k σ t (resStageFn k p) u) m| < (2 ^ 28 : ℤ) := by
  by_cases hm : m < lim
  · simp only [truncFnZ, hm, ↓reduceIte]
    have h1 := Finset.single_le_sum (fun u' _ => abs_nonneg (fwdBlock k σ t (resStageFn k p) u' m))
      (mem_range.mpr hu)
    have h2 := stage_L1_bound hk hp hp7 ht m (σ := σ)
    have h3 : (stageFn k p m : ℤ) < 2 ^ 28 := by exact_mod_cast hS m (hm.trans_le hl)
    exact (h1.trans h2).trans_lt h3
  · simp only [truncFnZ, hm, ↓reduceIte, abs_zero]
    positivity

theorem stage_entry_lt27 {k σ t p : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p) (hp7 : p ≤ 7) (ht : t ≤ k)
    (hS : ∀ m < limS k p, stageFn k p m < 2 ^ 27) (u : ℕ) (hu : u < coordDim t) (lim m : ℕ) (hl : lim ≤ limS k p) :
    |truncFnZ lim (fwdBlock k σ t (resStageFn k p) u) m| < (2 ^ 27 : ℤ) := by
  by_cases hm : m < lim
  · simp only [truncFnZ, hm, ↓reduceIte]
    have h1 := Finset.single_le_sum (fun u' _ => abs_nonneg (fwdBlock k σ t (resStageFn k p) u' m))
      (mem_range.mpr hu)
    have h2 := stage_L1_bound hk hp hp7 ht m (σ := σ)
    have h3 : (stageFn k p m : ℤ) < 2 ^ 27 := by exact_mod_cast hS m (hm.trans_le hl)
    exact (h1.trans h2).trans_lt h3
  · simp only [truncFnZ, hm, ↓reduceIte, abs_zero]
    positivity

theorem repackList_eq {d M nOut : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {xs : List ℕ} {F : ℕ → ℤ} (hlen : xs.length = nOut)
    (hIn : ∀ c < nOut, InBounds 30 M (fun i => F (c * M + i)))
    (hxs : ∀ c < nOut, xs.getD c 0 = encZ 44 M (fun i => F (c * M + i))) :
    (repackList44to30 d M xs).length = nOut ∧
    ∀ c < nOut, (repackList44to30 d M xs).getD c 0 = encZ 30 M (fun i => F (c * M + i)) := by
  refine ⟨by simp [repackList44to30, hlen], fun c hc => ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  rw [repackList44to30, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hcl, Option.map_some, Option.getD_some]
  have hget : xs[c]'hcl = encZ 44 M (fun i => F (c * M + i)) := by
    have h := hxs c hc
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using h
  rw [hget, repackZ44to30_eq hM hM28 (hIn c hc)]

theorem repackVec_eq {d M nOut nR : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {xs : List (List ℕ)} {F : ℕ → ℕ → ℤ} (hlen : xs.length = nOut)
    (hIn : ∀ c < nOut, ∀ u < nR, InBounds 30 M (fun i => F u (c * M + i)))
    (hxs : ∀ c < nOut, EncList 44 M nR (xs.getD c []) (fun u i => F u (c * M + i))) :
    (repackVec44to30 d M xs).length = nOut ∧
    ∀ c < nOut, EncList 30 M nR ((repackVec44to30 d M xs).getD c []) (fun u i => F u (c * M + i)) := by
  refine ⟨by simp [repackVec44to30, hlen], fun c hc => ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  have hrow := hxs c hc
  have hrow_len : (xs[c]'hcl).length = nR := by
    have := hrow.1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using this
  rw [repackVec44to30, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hcl, Option.map_some, Option.getD_some]
  refine ⟨by rw [List.length_map, hrow_len], fun u hu => ⟨hIn c hc u hu, ?_⟩⟩
  have hul : u < (xs[c]'hcl).length := hrow_len.symm ▸ hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hul,
    Option.map_some, Option.getD_some]
  have hget : (xs[c]'hcl)[u]'hul = encZ 44 M (fun i => F u (c * M + i)) := by
    have h := (hrow.2 u hu).2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, List.getElem?_eq_getElem hul,
      Option.getD_some] using h
  rw [hget, repackZ44to30_eq (d := d) (M := M) hM hM28 (hIn c hc u hu)]

theorem expandList_eq {d M nOut : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {xs : List ℕ} {F : ℕ → ℤ} (hlen : xs.length = nOut)
    (hIn : ∀ c < nOut, InBounds 30 M (fun i => F (c * M + i)))
    (hxs : ∀ c < nOut, xs.getD c 0 = encZ 30 M (fun i => F (c * M + i))) :
    (expandList30to44 d M xs).length = nOut ∧
    ∀ c < nOut, (expandList30to44 d M xs).getD c 0 = encZ 44 M (fun i => F (c * M + i)) := by
  refine ⟨by simp [expandList30to44, hlen], fun c hc => ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  rw [expandList30to44, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hcl, Option.map_some, Option.getD_some]
  have hget : xs[c]'hcl = encZ 30 M (fun i => F (c * M + i)) := by
    have h := hxs c hc
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using h
  rw [hget, repackZ30to44_eq hM hM28 (hIn c hc)]

theorem expandVec_eq {d M nOut nR : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    {xs : List (List ℕ)} {F : ℕ → ℕ → ℤ} (hlen : xs.length = nOut)
    (hIn : ∀ c < nOut, ∀ u < nR, InBounds 30 M (fun i => F u (c * M + i)))
    (hxs : ∀ c < nOut, EncList 30 M nR (xs.getD c []) (fun u i => F u (c * M + i))) :
    (expandVec30to44 d M xs).length = nOut ∧
    ∀ c < nOut, EncList 44 M nR ((expandVec30to44 d M xs).getD c []) (fun u i => F u (c * M + i)) := by
  refine ⟨by simp [expandVec30to44, hlen], fun c hc => ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  have hrow := hxs c hc
  have hrow_len : (xs[c]'hcl).length = nR := by
    have := hrow.1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using this
  rw [expandVec30to44, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hcl, Option.map_some, Option.getD_some]
  refine ⟨by rw [List.length_map, hrow_len], fun u hu => ⟨fun i hi => by
      obtain ⟨hl, hu'⟩ := hIn c hc u hu i hi
      change -(2 ^ 29 : ℤ) ≤ _ at hl; change _ < (2 ^ 29 : ℤ) at hu'
      change -(2 ^ 43 : ℤ) ≤ _ ∧ _ < (2 ^ 43 : ℤ)
      exact ⟨by linarith [hl, show (2 : ℤ) ^ 29 ≤ 2 ^ 43 by norm_num],
        by linarith [hu', show (2 : ℤ) ^ 29 ≤ 2 ^ 43 by norm_num]⟩, ?_⟩⟩
  have hul : u < (xs[c]'hcl).length := hrow_len.symm ▸ hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hul,
    Option.map_some, Option.getD_some]
  have hget : (xs[c]'hcl)[u]'hul = encZ 30 M (fun i => F u (c * M + i)) := by
    have h := (hrow.2 u hu).2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, List.getElem?_eq_getElem hul,
      Option.getD_some] using h
  rw [hget, repackZ30to44_eq (d := d) (M := M) hM hM28 (hIn c hc u hu)]

/-! ## Unified Pre-Truncate + Stage Mul/Sq Soundness Lemmas -/

theorem preTruncZ_list_sound {K limOut : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    {xs : List ℕ} {F : ℕ → ℤ}
    (hle_n : nChunks K limOut ≤ xs.length)
    (hF_lt : ∀ m < nChunks K limOut * K, |F m| < (2 ^ 43 : ℤ))
    (hxs_get : ∀ c < xs.length, InBounds 44 K (fun i => F (c * K + i)) ∧
      xs.getD c 0 = encZ 44 K (fun i => F (c * K + i))) :
    (truncChunksZ 44 K limOut xs).length = nChunks K limOut ∧
    (∀ c < nChunks K limOut,
      (∀ r < K, |truncFnZ limOut F (c * K + r)| < (2 ^ 43 : ℤ)) ∧
      (truncChunksZ 44 K limOut xs).getD c 0 = encZ 44 K (fun i => truncFnZ limOut F (c * K + i))) ∧
    (∀ x, nChunks K limOut * K ≤ x → truncFnZ limOut F x = 0) := by
  have hlim_le : limOut ≤ nChunks K limOut * K := by
    have hdiv := Nat.div_add_mod (limOut + K - 1) K
    have hmod := Nat.mod_lt (limOut + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hlen : (truncChunksZ 44 K limOut xs).length = nChunks K limOut := by
    rw [truncChunksZ_len hK, min_eq_right hle_n]
  refine ⟨hlen, fun c hc => ⟨fun r hr => ?_, ?_⟩, fun x hx => ?_⟩
  · dsimp only [truncFnZ]
    split_ifs
    · exact hF_lt _ (mul_add_lt_mul hc hr)
    · norm_num
  · have hc' : c < min xs.length (nChunks K limOut) := by rw [min_eq_right hle_n]; exact hc
    exact truncChunksZ_getD (by decide) hK hK28 hxs_get c hc'
  · simp only [truncFnZ, if_neg (by omega : ¬ (x < limOut))]

theorem preTruncZ_vec_sound {d K limOut : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    {xs : List (List ℕ)} {F : ℕ → ℕ → ℤ}
    (hle_n : nChunks K limOut ≤ xs.length)
    (hxs_get : ∀ c < xs.length, EncList 44 K (2 ^ d) (xs.getD c []) (fun u i => F u (c * K + i))) :
    (truncVecZ 44 K limOut xs).length = nChunks K limOut ∧
    (∀ c < nChunks K limOut,
      EncList 44 K (2 ^ d) ((truncVecZ 44 K limOut xs).getD c [])
        (fun u i => truncFnZ limOut (F u) (c * K + i))) ∧
    (∀ u x, nChunks K limOut * K ≤ x → truncFnZ limOut (F u) x = 0) := by
  have hlim_le : limOut ≤ nChunks K limOut * K := by
    have hdiv := Nat.div_add_mod (limOut + K - 1) K
    have hmod := Nat.mod_lt (limOut + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hlen : (truncVecZ 44 K limOut xs).length = nChunks K limOut := by
    rw [truncVecZ_len, min_eq_right hle_n]
  refine ⟨hlen, fun c hc => ?_, fun u x hx => ?_⟩
  · exact truncVecZ_enc (by decide) hK28 hxs_get c (hlen.symm ▸ hc)
  · simp only [truncFnZ, if_neg (by omega : ¬ (x < limOut))]

theorem fullConvZ_abs_le {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hF : ∀ x, |F x| ≤ (SA x : ℤ)) (hG : ∀ y, |G y| ≤ (SB y : ℤ)) (m : ℕ) :
    |fullConvZ F G m| ≤ (fullConvN SA SB m : ℤ) := by
  unfold fullConvZ fullConvN
  push_cast
  calc |∑ x ∈ range (m + 1), F x * G (m - x)|
      ≤ ∑ x ∈ range (m + 1), |F x * G (m - x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ range (m + 1), |F x| * |G (m - x)| :=
        Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x ∈ range (m + 1), (SA x : ℤ) * (SB (m - x) : ℤ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul (hF x) (hG (m - x)) (abs_nonneg _) (Int.natCast_nonneg _)

private theorem truncFnZ_abs_le {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hF : ∀ x, |F x| ≤ (SA x : ℤ)) (lim x : ℕ) :
    |truncFnZ lim F x| ≤ (truncFn lim SA x : ℤ) := by
  unfold truncFnZ truncFn
  split_ifs
  · exact hF x
  · simp

theorem truncBlk_vec_L1_le {k σ t r : ℕ} (hk : k ≤ 4) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (ht : t ≤ k)
    (lim x : ℕ) :
    ∑ u ∈ range (coordDim t), |truncFnZ lim (fwdBlock k σ t (resStageFn k r) u) x| ≤
      (truncFn lim (stageFn k r) x : ℤ) :=
  truncBlk_L1_le hk hr1 hr7 ht (stage_L1_bound (σ := σ) hk hr1 hr7 ht) lim x

theorem coarsen_truncBlk_L1_le {k σ t r s lim : ℕ} (hk : k ≤ 4) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (ht : t ≤ k)
    (limOut x : ℕ) :
    ∑ u ∈ range (coordDim t), |truncFnZ limOut (coarsenFnZ s (truncFnZ lim (fwdBlock k σ t (resStageFn k r) u))) x| ≤
      (truncFn limOut (coarsenFn s lim (stageFn k r)) x : ℤ) := by
  have h1 : ∀ y, ∑ u ∈ range (coordDim t), |coarsenFnZ s (truncFnZ lim (fwdBlock k σ t (resStageFn k r) u)) y| ≤
      (coarsenFn s lim (stageFn k r) y : ℤ) := fun y => by
    unfold coarsenFnZ coarsenFn
    calc ∑ u ∈ range (coordDim t), |∑ j ∈ range s, truncFnZ lim (fwdBlock k σ t (resStageFn k r) u) (s * y + j)|
        ≤ ∑ u ∈ range (coordDim t), ∑ j ∈ range s, |truncFnZ lim (fwdBlock k σ t (resStageFn k r) u) (s * y + j)| :=
          Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ range s, ∑ u ∈ range (coordDim t), |truncFnZ lim (fwdBlock k σ t (resStageFn k r) u) (s * y + j)| :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ range s, (truncFn lim (stageFn k r) (s * y + j) : ℤ) :=
          Finset.sum_le_sum fun j _ => truncBlk_vec_L1_le hk hr1 hr7 ht lim (s * y + j)
      _ = ((∑ j ∈ range s, truncFn lim (stageFn k r) (s * y + j) : ℕ) : ℤ) :=
          (Nat.cast_sum (range s) (fun j => truncFn lim (stageFn k r) (s * y + j))).symm
  unfold truncFnZ truncFn
  split_ifs
  · exact h1 x
  · simp

private theorem stage_sq1D_gen {k σ p : ℕ} (hk : k ≤ 4) (hp2 : 2 ≤ p) (hp7 : p ≤ 7)
    {K : ℕ} (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28) (hnOut : nOutStage k p = nChunks K (limStage k p))
    {as : List ℕ} {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length, (∀ r < K, |F (i * K + r)| < (2 ^ 43 : ℤ)) ∧ as.getD i 0 = encZ 44 K (fun r => F (i * K + r)))
    (hFA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hConv : ∀ m < limStage k p, fwdBlock k σ 0 (resStageFn k p) 0 m = fullConvZ F F m)
    (hGuard : ∀ m < nOutStage k p * K, fullConvN SA SA m < 2 ^ 41) :
    (truncChunksZ 44 K (limStage k p) (chunkSqZ 44 K (nOutStage k p) as)).length = nOutStage k p ∧
    (∀ c < nOutStage k p,
      (∀ r < K, |truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + r)| < (2 ^ 43 : ℤ)) ∧
      (truncChunksZ 44 K (limStage k p) (chunkSqZ 44 K (nOutStage k p) as)).getD c 0 =
        encZ 44 K (fun i => truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + i))) ∧
    (∀ x, nOutStage k p * K ≤ x → truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) x = 0) := by
  have hGuardZ : ∀ m < nOutStage k p * K, (fullConvN SA SA m : ℤ) < 2 ^ 43 := fun m hm =>
    by exact_mod_cast (hGuard m hm).trans (by norm_num : 2 ^ 41 < 2 ^ 43)
  have hsq := chunkSqZ_eq (W := 44) (nOut := nOutStage k p) (by decide) hK hK28 has hFA hF0 hSA0 hGuardZ
  have hlen_sq : (chunkSqZ 44 K (nOutStage k p) as).length = nOutStage k p := chunkSqZ_len ..
  have hFA_all : ∀ x, |F x| ≤ (SA x : ℤ) := fun x => by
    by_cases hx : x < as.length * K
    · exact hFA x hx
    · rw [hF0 x (Nat.le_of_not_lt hx), abs_zero]; exact Int.natCast_nonneg _
  have hlim_le : limStage k p ≤ nOutStage k p * K := by
    rw [hnOut]
    have hdiv := Nat.div_add_mod (limStage k p + K - 1) K
    have hmod := Nat.mod_lt (limStage k p + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hpt := preTruncZ_list_sound (K := K) (limOut := limStage k p) hK (by omega)
    (xs := chunkSqZ 44 K (nOutStage k p) as) (F := fullConvZ F F)
    (by rw [hlen_sq, ← hnOut])
    (fun m hm => by
      have hm' : m < nOutStage k p * K := hnOut.symm ▸ hm
      exact (fullConvZ_abs_le hFA_all hFA_all m).trans_lt (hGuardZ m hm'))
    (fun c hc => by
      have hc' : c < nOutStage k p := hlen_sq ▸ hc
      refine ⟨fun m hm => ?_, hsq c hc'⟩
      have hm' : c * K + m < nOutStage k p * K := mul_add_lt_mul hc' hm
      have hlt := (fullConvZ_abs_le hFA_all hFA_all (c * K + m)).trans_lt (hGuardZ _ hm')
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩)
  rw [← hnOut] at hpt
  have hcongr : ∀ x, truncFnZ (limStage k p) (fullConvZ F F) x =
      truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) x := fun x => by
    unfold truncFnZ; split_ifs with h
    · exact (hConv x h).symm
    · rfl
  refine ⟨hpt.1, fun c hc => ⟨fun r hr => ?_, ?_⟩, fun x hx => ?_⟩
  · rw [← hcongr]; exact (hpt.2.1 c hc).1 r hr
  · rw [(hpt.2.1 c hc).2]; exact congrArg (encZ 44 K) (funext fun i => hcongr _)
  · rw [← hcongr]; exact hpt.2.2 x hx

theorem stage_mul1D_gen {k σ p K : ℕ} (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    (hnOut : nOutStage k p = nChunks K (limStage k p))
    {as bs : List ℕ} {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length, (∀ r < K, |F (i * K + r)| < (2 ^ 43 : ℤ)) ∧ as.getD i 0 = encZ 44 K (fun r => F (i * K + r)))
    (hbs : ∀ j < bs.length, (∀ s < K, |G (j * K + s)| < (2 ^ 43 : ℤ)) ∧ bs.getD j 0 = encZ 44 K (fun s => G (j * K + s)))
    (hFA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hGB : ∀ y < bs.length * K, |G y| ≤ (SB y : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    (hConv : ∀ m < limStage k p, fwdBlock k σ 0 (resStageFn k p) 0 m = fullConvZ F G m)
    (hGuard : ∀ m < nOutStage k p * K, fullConvN SA SB m < 2 ^ 41) :
    (truncChunksZ 44 K (limStage k p) (chunkMulZ 44 K (nOutStage k p) as bs)).length = nOutStage k p ∧
    (∀ c < nOutStage k p,
      (∀ r < K, |truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + r)| < (2 ^ 43 : ℤ)) ∧
      (truncChunksZ 44 K (limStage k p) (chunkMulZ 44 K (nOutStage k p) as bs)).getD c 0 =
        encZ 44 K (fun i => truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + i))) ∧
    (∀ x, nOutStage k p * K ≤ x → truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) x = 0) := by
  have hGuardZ : ∀ m < nOutStage k p * K, (fullConvN SA SB m : ℤ) < 2 ^ 43 := fun m hm =>
    by exact_mod_cast (hGuard m hm).trans (by norm_num : 2 ^ 41 < 2 ^ 43)
  have hmul := chunkMulZ_eq (W := 44) (nOut := nOutStage k p) (by decide) hK hK28 has hbs hFA hGB hF0 hG0 hSA0 hSB0 hGuardZ
  have hlen_mul : (chunkMulZ 44 K (nOutStage k p) as bs).length = nOutStage k p := chunkMulZ_len ..
  have hFA_all : ∀ x, |F x| ≤ (SA x : ℤ) := fun x => by
    by_cases hx : x < as.length * K
    · exact hFA x hx
    · rw [hF0 x (Nat.le_of_not_lt hx), abs_zero]; exact Int.natCast_nonneg _
  have hGB_all : ∀ y, |G y| ≤ (SB y : ℤ) := fun y => by
    by_cases hy : y < bs.length * K
    · exact hGB y hy
    · rw [hG0 y (Nat.le_of_not_lt hy), abs_zero]; exact Int.natCast_nonneg _
  have hlim_le : limStage k p ≤ nOutStage k p * K := by
    rw [hnOut]
    have hdiv := Nat.div_add_mod (limStage k p + K - 1) K
    have hmod := Nat.mod_lt (limStage k p + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hpt := preTruncZ_list_sound (K := K) (limOut := limStage k p) hK (by omega)
    (xs := chunkMulZ 44 K (nOutStage k p) as bs) (F := fullConvZ F G)
    (by rw [hlen_mul, ← hnOut])
    (fun m hm => by
      have hm' : m < nOutStage k p * K := hnOut.symm ▸ hm
      exact (fullConvZ_abs_le hFA_all hGB_all m).trans_lt (hGuardZ m hm'))
    (fun c hc => by
      have hc' : c < nOutStage k p := hlen_mul ▸ hc
      refine ⟨fun m hm => ?_, hmul c hc'⟩
      have hm' : c * K + m < nOutStage k p * K := mul_add_lt_mul hc' hm
      have hlt := (fullConvZ_abs_le hFA_all hGB_all (c * K + m)).trans_lt (hGuardZ _ hm')
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩)
  rw [← hnOut] at hpt
  have hcongr : ∀ x, truncFnZ (limStage k p) (fullConvZ F G) x =
      truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) x := fun x => by
    unfold truncFnZ; split_ifs with h
    · exact (hConv x h).symm
    · rfl
  refine ⟨hpt.1, fun c hc => ⟨fun r hr => ?_, ?_⟩, fun x hx => ?_⟩
  · rw [← hcongr]; exact (hpt.2.1 c hc).1 r hr
  · rw [(hpt.2.1 c hc).2]; exact congrArg (encZ 44 K) (funext fun i => hcongr _)
  · rw [← hcongr]; exact hpt.2.2 x hx

theorem stage_sqVec_gen {k σ t p d K : ℕ} (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    (hnOut : nOutStage k p = nChunks K (limStage k p))
    {as : List (List ℕ)} {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length, EncList 44 K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ 43)
    (hConv : ∀ u < 2 ^ d, ∀ m < limStage k p, fwdBlock k σ t (resStageFn k p) u m = fullNegConv d F F u m)
    (hGuard : ∀ m < nOutStage k p * K, fullConvN SA SA m < 2 ^ 41) :
    (truncVecZ 44 K (limStage k p) (chunkNegSq 44 K d (nOutStage k p) as)).length = nOutStage k p ∧
    (∀ c < nOutStage k p,
      EncList 44 K (2 ^ d) ((truncVecZ 44 K (limStage k p) (chunkNegSq 44 K d (nOutStage k p) as)).getD c [])
        (fun u i => truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) (c * K + i))) ∧
    (∀ u x, nOutStage k p * K ≤ x → truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) x = 0) := by
  have hGuardZ : ∀ m < nOutStage k p * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ 43 := fun m hm => by
    have h1 : (fullConvN SA SA m : ℤ) < 2 ^ 41 := by exact_mod_cast hGuard m hm
    linarith
  have hsq := chunkNegSq_eq (W := 44) (nOut := nOutStage k p) (by decide) hK hK28 has hFSA hF0 hSA0 hSA hGuardZ
  have hlen_sq : (chunkNegSq 44 K d (nOutStage k p) as).length = nOutStage k p := chunkNegSq_len ..
  have hpt := preTruncZ_vec_sound (d := d) (K := K) (limOut := limStage k p) hK (by omega)
    (xs := chunkNegSq 44 K d (nOutStage k p) as) (F := fullNegConv d F F)
    (by rw [hlen_sq, ← hnOut])
    (fun c hc => hsq c (hlen_sq ▸ hc))
  rw [← hnOut] at hpt
  have hcongr : ∀ u, u < 2 ^ d → ∀ x, truncFnZ (limStage k p) (fullNegConv d F F u) x =
      truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) x := fun u hu x => by
    unfold truncFnZ; split_ifs with h
    · exact (hConv u hu x h).symm
    · rfl
  refine ⟨hpt.1, fun c hc => ?_, fun u x hx => ?_⟩
  · exact EncList_congr (hpt.2.1 c hc) fun u hu i _ => hcongr u hu (c * K + i)
  · have hlim_le : limStage k p ≤ nOutStage k p * K := by
      rw [hnOut]
      have hdiv := Nat.div_add_mod (limStage k p + K - 1) K
      have hmod := Nat.mod_lt (limStage k p + K - 1) hK
      rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
    simp only [truncFnZ, if_neg (by omega : ¬ (x < limStage k p))]

theorem stage_mulVec_gen {k σ t p d K : ℕ} (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    (hnOut : nOutStage k p = nChunks K (limStage k p))
    {as bs : List (List ℕ)} {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length, EncList 44 K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hbs : ∀ j < bs.length, EncList 44 K (2 ^ d) (bs.getD j []) (fun v s => G v (j * K + s)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < bs.length * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → ∀ v < 2 ^ d, G v y = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ 43)
    (hSB : ∀ y < bs.length * K, (SB y : ℤ) < 2 ^ 43)
    (hConv : ∀ u < 2 ^ d, ∀ m < limStage k p, fwdBlock k σ t (resStageFn k p) u m = fullNegConv d F G u m)
    (hGuard : ∀ m < nOutStage k p * K, fullConvN SA SB m < 2 ^ 41) :
    (truncVecZ 44 K (limStage k p) (chunkNegConv 44 K d (nOutStage k p) as bs)).length = nOutStage k p ∧
    (∀ c < nOutStage k p,
      EncList 44 K (2 ^ d) ((truncVecZ 44 K (limStage k p) (chunkNegConv 44 K d (nOutStage k p) as bs)).getD c [])
        (fun u i => truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) (c * K + i))) ∧
    (∀ u x, nOutStage k p * K ≤ x → truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) x = 0) := by
  have hGuardZ : ∀ m < nOutStage k p * K, (3 : ℤ) * (fullConvN SA SB m : ℤ) < 2 ^ 43 := fun m hm => by
    have h1 : (fullConvN SA SB m : ℤ) < 2 ^ 41 := by exact_mod_cast hGuard m hm
    linarith
  have hmul := chunkNegConv_eq (W := 44) (nOut := nOutStage k p) (by decide) hK hK28 has hbs hFSA hGSB hF0 hG0 hSA0 hSB0 hSA hSB hGuardZ
  have hlen_mul : (chunkNegConv 44 K d (nOutStage k p) as bs).length = nOutStage k p := chunkNegConv_len ..
  have hpt := preTruncZ_vec_sound (d := d) (K := K) (limOut := limStage k p) hK (by omega)
    (xs := chunkNegConv 44 K d (nOutStage k p) as bs) (F := fullNegConv d F G)
    (by rw [hlen_mul, ← hnOut])
    (fun c hc => hmul c (hlen_mul ▸ hc))
  rw [← hnOut] at hpt
  have hcongr : ∀ u, u < 2 ^ d → ∀ x, truncFnZ (limStage k p) (fullNegConv d F G u) x =
      truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) x := fun u hu x => by
    unfold truncFnZ; split_ifs with h
    · exact (hConv u hu x h).symm
    · rfl
  refine ⟨hpt.1, fun c hc => ?_, fun u x hx => ?_⟩
  · exact EncList_congr (hpt.2.1 c hc) fun u hu i _ => hcongr u hu (c * K + i)
  · have hlim_le : limStage k p ≤ nOutStage k p * K := by
      rw [hnOut]
      have hdiv := Nat.div_add_mod (limStage k p + K - 1) K
      have hmod := Nat.mod_lt (limStage k p + K - 1) hK
      rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
    simp only [truncFnZ, if_neg (by omega : ¬ (x < limStage k p))]

private theorem fwdBlock_congr_m {k σ t : ℕ} (ht : t ≤ k) {A B : ℕ → ℕ → ℤ} {m : ℕ}
    (h : ∀ v < 2 * 2 ^ k, A v m = B v m) :
    ∀ u < coordDim t, fwdBlock k σ t A u m = fwdBlock k σ t B u m := by
  have hc : ∀ t' d', t' ≤ d' → ∀ (P Q : ℕ → ℕ → ℤ),
      (∀ v < 2 ^ d', P v m = Q v m) → ∀ u < coordDim t', fwdCyc t' d' P u m = fwdCyc t' d' Q u m := by
    intro t' d' htd P Q hPQ
    induction d' generalizing P Q with
    | zero =>
      have h0 : t' = 0 := by omega
      subst h0
      intro u hu; simp only [coordDim] at hu
      exact hPQ u (by simpa using hu)
    | succ r ih =>
      unfold fwdCyc
      by_cases htr : t' = r + 1
      · subst htr; simp only [↓reduceIte, coordDim]
        intro u hu
        rw [hPQ u (by rw [pow_succ']; omega), hPQ (2 ^ r + u) (by rw [pow_succ']; omega)]
      · simp only [htr, ↓reduceIte]
        apply ih (by omega)
        intro v hv
        rw [hPQ v (by rw [pow_succ']; omega), hPQ (2 ^ r + v) (by rw [pow_succ']; omega)]
  unfold fwdBlock
  apply hc t k ht
  intro v hv
  unfold c2Branch
  by_cases hs : σ = 0
  · simp only [hs, ↓reduceIte, h v (by omega), h (2 ^ k + v) (by omega)]
  · simp only [hs, ↓reduceIte, h v (by omega), h (2 ^ k + v) (by omega)]

private theorem fwdBlock_truncFnZ_fn (k σ t lim : ℕ) (F : ℕ → ℕ → ℤ) (u : ℕ) :
    fwdBlock k σ t (fun v => truncFnZ lim (F v)) u = truncFnZ lim (fwdBlock k σ t F u) :=
  funext fun m => fwdBlock_truncFnZ k σ t lim F u m

private theorem fwdBlock_coarsenFnZ_fn (k σ t s : ℕ) (F : ℕ → ℕ → ℤ) (u : ℕ) :
    fwdBlock k σ t (fun v => coarsenFnZ s (F v)) u = coarsenFnZ s (fwdBlock k σ t F u) :=
  funext fun m => fwdBlock_coarsenFnZ k σ t s F u m

theorem runBlock_conv_pair {k σ t p r1 r2 : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hp : 2 ≤ p ∧ p ≤ 4) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (hprod : p = r1 + r2)
    (hT1 : ∀ w x, x < limStage k p → truncFnZ (limS k r1) (resStageFn k r1 w) x = resStageFn k r1 w x)
    (hT2 : ∀ w x, x < limStage k p → truncFnZ (limS k r2) (resStageFn k r2 w) x = resStageFn k r2 w x) :
    ∀ u < coordDim t, ∀ m < limStage k p,
      fwdBlock k σ t (resStageFn k p) u m =
        (if t = 0 then
          fullConvZ (fun x => truncFnZ (limStage k p) (truncFnZ (limS k r1) (fwdBlock k σ 0 (resStageFn k r1) 0)) x)
            (fun y => truncFnZ (limStage k p) (truncFnZ (limS k r2) (fwdBlock k σ 0 (resStageFn k r2) 0)) y) m
        else
          fullNegConv (t - 1)
            (fun u1 x => truncFnZ (limStage k p) (truncFnZ (limS k r1) (fwdBlock k σ t (resStageFn k r1) u1)) x)
            (fun u2 y => truncFnZ (limStage k p) (truncFnZ (limS k r2) (fwdBlock k σ t (resStageFn k r2) u2)) y) u m) := by
  have hSupp0 : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) := fun a => (hSupp a).1
  subst hprod
  have hres : ∀ v < 2 * 2 ^ k, ∀ m < limStage k (r1 + r2),
      resStageFn k (r1 + r2) v m =
        fullGroupConv k
          (fun w x => truncFnZ (limStage k (r1 + r2)) (truncFnZ (limS k r1) (resStageFn k r1 w)) x)
          (fun w y => truncFnZ (limStage k (r1 + r2)) (truncFnZ (limS k r2) (resStageFn k r2 w)) y) v m := by
    intro v hv m hm
    rw [resStage_add_conv hk hSupp0 hr1 hr2 (by omega) hv m]
    unfold fullGroupConv groupMulZ
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_le : x < limStage k (r1 + r2) := by have := mem_range.mp hx; omega
    have hmx_le : m - x < limStage k (r1 + r2) := by omega
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
    have h1 : truncFnZ (limStage k (r1 + r2)) (truncFnZ (limS k r1) (resStageFn k r1 u1)) x = resStageFn k r1 u1 x := by
      rw [truncFnZ, if_pos hx_le, hT1 u1 x hx_le]
    have h2 : truncFnZ (limStage k (r1 + r2)) (truncFnZ (limS k r2) (resStageFn k r2 u2)) (m - x) = resStageFn k r2 u2 (m - x) := by
      rw [truncFnZ, if_pos hmx_le, hT2 u2 (m - x) hmx_le]
    simp only [groupMulZ, h1, h2]
  intro u hu m hm
  rw [fwdBlock_congr_m ht (fun v hv => hres v hv m hm) u hu]
  split_ifs with ht0
  · subst ht0
    have hu0 : u = 0 := by simpa [coordDim] using hu
    subst hu0
    rw [(fwdBlock_fullGroupConv k σ 0 ht _ _ 0 m).1 rfl rfl]
    unfold fullConvZ
    refine Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) ?_ ?_
    · dsimp only; rw [fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn]
    · dsimp only; rw [fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hdm : u < 2 ^ (t - 1) := by
      cases t with
      | zero => exact absurd rfl ht0
      | succ t' => simpa [coordDim] using hu
    rw [(fwdBlock_fullGroupConv k σ t ht _ _ u m).2 ht1 hdm]
    unfold fullNegConv negMulZ
    refine Finset.sum_congr rfl fun x _ => congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · dsimp only
        rw [fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn]
      · rfl

theorem resStage_trunc_ge {k p q : ℕ} (hq : q ≤ limS k p) :
    ∀ w x, x < q → truncFnZ (limS k p) (resStageFn k p w) x = resStageFn k p w x := fun w x hx => by
  simp [truncFnZ, if_pos (hx.trans_le hq)]

theorem resStage1_trunc_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k)) :
    ∀ w x, truncFnZ (limS k 1) (resStageFn k 1 w) x = resStageFn k 1 w x := fun w x => by
  unfold truncFnZ
  split_ifs with h
  · rfl
  · exact (resStage1_tail_zero hk hSupp (by simpa [limS] using Nat.le_of_not_lt h)).symm

theorem runBlock_conv_coarsen {k σ t r s : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hr : 1 ≤ r) (hr4 : r ≤ 4) (hs_pos : 0 < s) (hs_dvd : s ∣ jBase k)
    (hs_eq : stageStride (4 + r) = s)
    (h4 : limStage k (4 + r) * s ≤ limStage k 4)
    (hR : limStage k (4 + r) * s ≤ limS k r) :
    ∀ u < coordDim t, ∀ m < limStage k (4 + r),
      fwdBlock k σ t (resStageFn k (4 + r)) u m =
        (if t = 0 then
          fullConvZ
            (fun x => truncFnZ (limStage k (4 + r)) (coarsenFnZ s (truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 4) 0))) x)
            (fun y => truncFnZ (limStage k (4 + r)) (coarsenFnZ s (truncFnZ (limS k r) (fwdBlock k σ 0 (resStageFn k r) 0))) y) m
        else
          fullNegConv (t - 1)
            (fun u1 x => truncFnZ (limStage k (4 + r)) (coarsenFnZ s (truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 4) u1))) x)
            (fun u2 y => truncFnZ (limStage k (4 + r)) (coarsenFnZ s (truncFnZ (limS k r) (fwdBlock k σ t (resStageFn k r) u2))) y) u m) := by
  have hSupp1 : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) := fun a => (hSupp a).1
  have hres : ∀ v < 2 * 2 ^ k, ∀ m < limStage k (4 + r),
      resStageFn k (4 + r) v m =
        fullGroupConv k
          (fun w x => truncFnZ (limStage k (4 + r)) (coarsenFnZ s (truncFnZ (limStage k 4) (resStageFn k 4 w))) x)
          (fun w y => truncFnZ (limStage k (4 + r)) (coarsenFnZ s (truncFnZ (limS k r) (resStageFn k r w))) y) v m := by
    intro v hv m hm
    rw [resPairStage_conv_eq (r := r) (s := s) hk hSupp1 hr hr4 hs_pos hs_dvd
      (limStage k 4) (limS k r) (limStage k (4 + r)) h4 hR hs_eq hv m hm]
    unfold fullGroupConv groupMulZ
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_le : x < limStage k (4 + r) := by have := mem_range.mp hx; omega
    have hmx_le : m - x < limStage k (4 + r) := by omega
    refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
    split_ifs
    · dsimp only [truncFnZ]
      rw [if_pos hx_le, if_pos hmx_le]
    · rfl
  intro u hu m hm
  rw [fwdBlock_congr_m ht (fun v hv => hres v hv m hm) u hu]
  split_ifs with ht0
  · subst ht0
    have hu0 : u = 0 := by simpa [coordDim] using hu
    subst hu0
    rw [(fwdBlock_fullGroupConv k σ 0 ht _ _ 0 m).1 rfl rfl]
    unfold fullConvZ
    refine Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) ?_ ?_ <;>
    · dsimp only; rw [fwdBlock_truncFnZ_fn, fwdBlock_coarsenFnZ_fn, fwdBlock_truncFnZ_fn]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hdm : u < 2 ^ (t - 1) := by
      cases t with
      | zero => exact absurd rfl ht0
      | succ t' => simpa [coordDim] using hu
    rw [(fwdBlock_fullGroupConv k σ t ht _ _ u m).2 ht1 hdm]
    unfold fullNegConv negMulZ
    refine Finset.sum_congr rfl fun x _ => congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · dsimp only
        rw [fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn,
          fwdBlock_coarsenFnZ_fn, fwdBlock_coarsenFnZ_fn,
          fwdBlock_truncFnZ_fn, fwdBlock_truncFnZ_fn]
      · rfl

theorem coord_K_dvd64 : ∀ k ≤ 4, 64 ∣ Kchunk k := by decide
theorem coord_jB_dvd256 : ∀ k ≤ 4, 256 ∣ jBase k := by decide

theorem truncBlk_lt43 {k p : ℕ} (hS : ∀ m < limS k p, stageFn k p m < 2 ^ 28)
    (lim m : ℕ) (hl : lim ≤ limS k p) :
    (truncFn lim (stageFn k p) m : ℤ) < 2 ^ 43 := by
  by_cases hm : m < lim
  · simp only [truncFn, hm, ↓reduceIte]
    exact_mod_cast (hS m (hm.trans_le hl)).trans (by norm_num : 2 ^ 28 < 2 ^ 43)
  · simp only [truncFn, hm, ↓reduceIte]; positivity

theorem coarsen_truncBlk_lt43 {k p s : ℕ} (hs : s ≤ 64)
    (hS : ∀ m < limS k p, stageFn k p m < 2 ^ 28)
    (lim1 lim2 m : ℕ) (hl1 : lim1 ≤ limS k p) :
    (truncFn lim2 (coarsenFn s lim1 (stageFn k p)) m : ℤ) < 2 ^ 43 := by
  by_cases hm : m < lim2
  · simp only [truncFn, hm, ↓reduceIte]
    have hsum : coarsenFn s lim1 (stageFn k p) m ≤ s * 2 ^ 28 := by
      unfold coarsenFn
      calc ∑ u ∈ range s, truncFn lim1 (stageFn k p) (s * m + u)
          ≤ ∑ _u ∈ range s, 2 ^ 28 := Finset.sum_le_sum fun u _ => by
            unfold truncFn; split_ifs with h
            · exact (hS _ (h.trans_le hl1)).le
            · positivity
        _ = s * 2 ^ 28 := by simp
    exact_mod_cast hsum.trans_lt (by nlinarith : s * 2 ^ 28 < 2 ^ 43)
  · simp only [truncFn, hm, ↓reduceIte]; positivity

theorem nOut_le_rawGuard : ∀ k ≤ 4, ∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ),
    nOutStage k p * KStage k p ≤ rawGuardLim k p := by decide

theorem mkB1_0_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, (c1.getD c []).getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) :
    BlockStage0 k σ 1 (mkB1_0 k σ c1) := by
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  refine ⟨by simp [mkB1_0, nOutStage], fun c hc => ?_⟩
  have hc' : c < c1NumChunks k := by simpa [nOutStage] using hc
  unfold mkB1_0
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc',
    Option.map_some, Option.getD_some, hK1_eq]
  exact (mkB1Chunk0_enc hk hSupp hc' (hc1_row c hc') (hc1_fit c hc') (hc1_get c hc')).2

theorem stage2_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 : List ℕ} (hb1 : BlockStage0 k σ 1 b1) :
    BlockStage0 k σ 2 (runStage2_0 k b1) := by
  unfold runStage2_0 bindB
  dsimp only
  have c2d := coord_params_ok k hk 2 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  rw [hK2_eq] at c2d
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_enc : ∀ c < c1NumChunks k,
      (∀ r < Kchunk k, |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b1.getD c 0 = encZ 44 (Kchunk k) (fun r => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)) :=
    fun c hc =>
      ⟨fun r _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) _ le_rfl).trans (by norm_num),
       by simpa only [hK1_eq] using hb1.2 c (by simpa only [nOutStage, ↓reduceIte] using hc)⟩
  have hb1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) x = 0 :=
    fun x hx => by simp [truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hb1_SA : ∀ x < c1NumChunks k * Kchunk k,
      |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) x| ≤ (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) := by
    intro x _
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (limS k 1) x
    simpa only [hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hSA1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hconv2 : ∀ m < limStage k 2, fwdBlock k σ 0 (resStageFn k 2) 0 m =
      fullConvZ (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0))
        (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 2) (r1 := 1) (r2 := 1) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (fun w x _ => resStage1_trunc_eq hk hSupp w x) (fun w x _ => resStage1_trunc_eq hk hSupp w x) 0 (by simp [coordDim]) m hm
    simp only [↓reduceIte] at h
    rw [h]; unfold fullConvZ
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_lt : x < limStage k 2 := by have := mem_range.mp hx; omega
    have hmx_lt : m - x < limStage k 2 := by omega
    simp only [truncFnZ, if_pos hx_lt, if_pos hmx_lt]
  have hb2_step := stage_sq1D_gen (σ := σ) (p := 2) hk (by decide) (by decide)
    c2d.2.2.2.1 c2d.2.2.1 (c2d.2.2.2.2.2 (by decide))
    (hb1_len ▸ hb1_enc) (fun x hx => hb1_SA x (hb1_len ▸ hx)) (hb1_len ▸ hb1_0) (fun x hx => hSA1_0 x (hb1_len ▸ hx))
    hconv2 (fun m hm => by
      have h := hb.raw_guard_lt 2 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK2_eq] using hm) (hraw_le 2 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb2_step.1, fun c hc => by rw [hK2_eq]; exact (hb2_step.2.1 c hc).2⟩

theorem stage3_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b2 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1) (hb2 : BlockStage0 k σ 2 b2) :
    BlockStage0 k σ 3 (runStage3_0 k b1 b2) := by
  unfold runStage3_0 bindB
  dsimp only
  have c3d := coord_params_ok k hk 3 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  rw [hK3_eq] at c3d
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4, nOutStage k 3 ≤ nOutStage k 2 ∧ limStage k 3 ≤ limStage k 2 := by decide
  obtain ⟨hn32, hl32⟩ := hn_le k hk
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_enc : ∀ c < c1NumChunks k,
      (∀ r < Kchunk k, |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b1.getD c 0 = encZ 44 (Kchunk k) (fun r => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)) :=
    fun c hc =>
      ⟨fun r _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) _ le_rfl).trans (by norm_num),
       by simpa only [hK1_eq] using hb1.2 c (by simpa only [nOutStage, ↓reduceIte] using hc)⟩
  have hb1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) x = 0 :=
    fun x hx => by simp [truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hb1_SA : ∀ x < c1NumChunks k * Kchunk k,
      |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) x| ≤ (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) := fun x _ => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (limS k 1) x
    simpa only [hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hSA1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_enc : ∀ c < nOutStage k 2,
      (∀ r < Kchunk k, |truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b2.getD c 0 = encZ 44 (Kchunk k) (fun i => truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + i)) := fun c hc =>
    ⟨fun r _ => by
      have h := stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) (c * Kchunk k + r) le_rfl (σ := σ)
      simpa only [limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h.trans (by norm_num),
     by simpa only [hK2_eq, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using hb2.2 c hc⟩
  have hb2_3_pt := preTruncZ_list_sound c3d.2.2.2.1 (by omega)
    (hle_n := by rw [← c3d.2.2.2.2.2 (by decide), hb2_len]; exact hn32)
    (hF_lt := fun m _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) m le_rfl).trans (by norm_num))
    (fun c hc => by
      have hc' : c < nOutStage k 2 := hb2_len ▸ hc
      have hsub := hb2_enc c hc'
      exact ⟨fun r hr => abs_lt.mp (hsub.1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩, hsub.2⟩)
  rw [← c3d.2.2.2.2.2 (by decide)] at hb2_3_pt
  have hb2_3_SA : ∀ x < nOutStage k 3 * Kchunk k,
      |truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x| ≤
        (truncFn (limStage k 3) (stageFn k 2) x : ℤ) := fun x _ => by
    have htr : truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x =
        truncFnZ (limStage k 3) (fwdBlock k σ 0 (resStageFn k 2) 0) x := by
      unfold truncFnZ
      by_cases h1 : x < limStage k 3
      · simp [h1, h1.trans_le hl32]
      · simp [h1]
    rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (limStage k 3) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hSA2_3_0 : ∀ x, nOutStage k 3 * Kchunk k ≤ x → truncFn (limStage k 3) (stageFn k 2) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c3d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 3))]
  have hconv3 : ∀ m < limStage k 3, fwdBlock k σ 0 (resStageFn k 3) 0 m =
      fullConvZ
        (fun x => truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x)
        (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 3) (r1 := 2) (r2 := 1) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl32) (fun w x _ => resStage1_trunc_eq hk hSupp w x) 0 (by simp [coordDim]) m hm
    simp only [↓reduceIte] at h
    rw [h]
    unfold fullConvZ; refine Finset.sum_congr rfl fun x hx => congrArg₂ (· * ·) rfl ?_
    have hmx : m - x < limStage k 3 := by omega
    simp [truncFnZ, hmx]
  have hb3_step := stage_mul1D_gen (σ := σ) (p := 3)
    c3d.2.2.2.1 c3d.2.2.1 (c3d.2.2.2.2.2 (by decide))
    (hb2_3_pt.1 ▸ hb2_3_pt.2.1) (hb1_len ▸ hb1_enc) (hb2_3_pt.1 ▸ hb2_3_SA) (fun x hx => hb1_SA x (hb1_len ▸ hx))
    (hb2_3_pt.1 ▸ hb2_3_pt.2.2) (hb1_len ▸ hb1_0) (hb2_3_pt.1 ▸ hSA2_3_0) (fun x hx => hSA1_0 x (hb1_len ▸ hx))
    hconv3 (fun m hm => by
      have h := hb.raw_guard_lt 3 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK3_eq] using hm) (hraw_le 3 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb3_step.1, fun c hc => by rw [hK3_eq]; exact (hb3_step.2.1 c hc).2⟩

theorem stage4_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 : List ℕ}
    (hb2 : BlockStage0 k σ 2 b2) :
    BlockStage0 k σ 4 (runStage4_0 k b2) := by
  unfold runStage4_0 bindB
  dsimp only
  have c4d := coord_params_ok k hk 4 (by decide)
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  rw [hK4_eq] at c4d
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4, nOutStage k 4 ≤ nOutStage k 2 ∧ limStage k 4 ≤ limStage k 2 := by decide
  obtain ⟨hn42, hl42⟩ := hn_le k hk
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_enc : ∀ c < nOutStage k 2,
      (∀ r < Kchunk k, |truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b2.getD c 0 = encZ 44 (Kchunk k) (fun i => truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + i)) := fun c hc =>
    ⟨fun r _ => by
      have h := stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) (c * Kchunk k + r) le_rfl (σ := σ)
      simpa only [limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h.trans (by norm_num),
     by simpa only [hK2_eq, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using hb2.2 c hc⟩
  have hb2_4_pt := preTruncZ_list_sound c4d.2.2.2.1 (by omega)
    (hle_n := by rw [← c4d.2.2.2.2.2 (by decide), hb2_len]; exact hn42)
    (hF_lt := fun m _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) m le_rfl).trans (by norm_num))
    (fun c hc => by
      have hc' : c < nOutStage k 2 := hb2_len ▸ hc
      have hsub := hb2_enc c hc'
      exact ⟨fun r hr => abs_lt.mp (hsub.1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩, hsub.2⟩)
  rw [← c4d.2.2.2.2.2 (by decide)] at hb2_4_pt
  have hb2_4_SA : ∀ x < nOutStage k 4 * Kchunk k,
      |truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x| ≤
        (truncFn (limStage k 4) (stageFn k 2) x : ℤ) := fun x _ => by
    have htr : truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x =
        truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 2) 0) x := by
      unfold truncFnZ
      by_cases h1 : x < limStage k 4
      · simp [h1, h1.trans_le hl42]
      · simp [h1]
    rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (limStage k 4) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hSA2_4_0 : ∀ x, nOutStage k 4 * Kchunk k ≤ x → truncFn (limStage k 4) (stageFn k 2) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c4d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 4))]
  have hconv4 : ∀ m < limStage k 4, fwdBlock k σ 0 (resStageFn k 4) 0 m =
      fullConvZ
        (fun x => truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x)
        (fun y => truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) y) m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 4) (r1 := 2) (r2 := 2) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl42) (resStage_trunc_ge hl42) 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS, show (2 : ℕ) ≠ 1 by decide] using h
  have hb4_step := stage_sq1D_gen (σ := σ) (p := 4) hk (by decide) (by decide)
    c4d.2.2.2.1 c4d.2.2.1 (c4d.2.2.2.2.2 (by decide))
    (hb2_4_pt.1 ▸ hb2_4_pt.2.1) (hb2_4_pt.1 ▸ hb2_4_SA) (hb2_4_pt.1 ▸ hb2_4_pt.2.2) (hb2_4_pt.1 ▸ hSA2_4_0)
    hconv4 (fun m hm => by
      have h := hb.raw_guard_lt 4 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK4_eq] using hm) (hraw_le 4 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb4_step.1, fun c hc => by rw [hK4_eq]; exact (hb4_step.2.1 c hc).2⟩

theorem stage567_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b2 b3 b4 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1) (hb2 : BlockStage0 k σ 2 b2)
    (hb3 : BlockStage0 k σ 3 b3) (hb4 : BlockStage0 k σ 4 b4) :
    BlockStage0 k σ 5 (runStages567_0 k b1 b2 b3 b4).1 ∧
    BlockStage0 k σ 6 (runStages567_0 k b1 b2 b3 b4).2.1 ∧
    BlockStage0 k σ 7 (runStages567_0 k b1 b2 b3 b4).2.2 := by
  unfold runStages567_0 bindB
  dsimp only
  have c1d := coord_params_ok k hk 1 (by decide)
  have c5d := coord_params_ok k hk 5 (by decide)
  have c6d := coord_params_ok k hk 6 (by decide)
  have c7d := coord_params_ok k hk 7 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK5_eq : KStage k 5 = Kchunk k / 4 := by simp [KStage, stageStride]
  have hK6_eq : KStage k 6 = Kchunk k / 16 := by simp [KStage, stageStride]
  have hK7_eq : KStage k 7 = Kchunk k / 64 := by simp [KStage, stageStride]
  rw [hK1_eq] at c1d; rw [hK5_eq] at c5d; rw [hK6_eq] at c6d; rw [hK7_eq] at c7d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have hK4_mul : 4 * (Kchunk k / 4) = Kchunk k := by omega
  have hK4_16 : 4 * (Kchunk k / 16) = Kchunk k / 4 := by omega
  have hK4_64 : 4 * (Kchunk k / 64) = Kchunk k / 16 := by omega
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hlimS3 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 5 ≤ nOutStage k 4 ∧
      nOutStage k 5 ≤ c1NumChunks k ∧
      nOutStage k 6 ≤ nOutStage k 5 ∧
      nOutStage k 6 ≤ nOutStage k 2 ∧
      nOutStage k 7 ≤ nOutStage k 6 ∧
      nOutStage k 7 ≤ nOutStage k 3 ∧
      limStage k 5 * 4 ≤ limStage k 4 ∧
      limStage k 5 * 4 ≤ c1NumChunks k * Kchunk k ∧
      4 * limStage k 6 ≤ limStage k 5 ∧
      limStage k 6 * 16 ≤ limStage k 4 ∧
      limStage k 6 * 16 ≤ limStage k 2 ∧
      4 * limStage k 7 ≤ limStage k 6 ∧
      limStage k 7 * 64 ≤ limStage k 4 ∧
      limStage k 7 * 64 ≤ limStage k 3 := by decide
  obtain ⟨hn54, hn51, hn65, hn62, hn76, hn73,
    hl54, hl51, hl65, hl64, hl62, hl76, hl74, hl73⟩ := hn_le k hk
  let F1 := truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)
  let F2 := truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)
  let F3 := truncFnZ (limStage k 3) (fwdBlock k σ 0 (resStageFn k 3) 0)
  let F4 := truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 4) 0)
  have hF1_le : ∀ x, |F1 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) x le_rfl).le
  have hF2_le : ∀ x, |F2 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) x le_rfl).le
  have hF3_le : ∀ x, |F3 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS3 0 (by simp [coordDim]) (limS k 3) x le_rfl).le
  have hF4_le : ∀ x, |F4 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS4 0 (by simp [coordDim]) (limS k 4) x le_rfl).le
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_xs : ∀ c < b1.length, b1.getD c 0 = encZ 44 (2 ^ 2 * (Kchunk k / 4)) (fun j => F1 (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb1.2 c (hb1.1 ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega, ← hK1_eq]
    exact h
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_xs : ∀ c < b2.length, b2.getD c 0 = encZ 44 (2 ^ 4 * (Kchunk k / 16)) (fun j => F2 (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb2.2 c (hb2_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK2_eq, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb3_len : b3.length = nOutStage k 3 := hb3.1
  have hb3_xs : ∀ c < b3.length, b3.getD c 0 = encZ 44 (2 ^ 6 * (Kchunk k / 64)) (fun j => F3 (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb3.2 c (hb3_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK3_eq, limS, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 2 * (Kchunk k / 4)) (fun j => F4 (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega]
    simpa only [hK4_eq, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_xs16 : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 4 * (Kchunk k / 16)) (fun j => F4 (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK4_eq, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_xs64 : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 6 * (Kchunk k / 64)) (fun j => F4 (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK4_eq, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_4_tr := coarsenTruncListZ_sound (r := 2) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb4_len]; exact hn54)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF4_le x) hb4_xs
  have hb4_16_tr := coarsenTruncListZ_sound (r := 4) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 (by omega)
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb4_len]; exact hn65.trans hn54)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF4_le x) hb4_xs16
  have hb4_64_tr := coarsenTruncListZ_sound (r := 6) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 (by omega)
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb4_len]; exact hn76.trans (hn65.trans hn54))
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF4_le x) hb4_xs64
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hb4_4_tr
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hb4_16_tr
  rw [show (2 ^ 6 : ℕ) = 64 from rfl] at hb4_64_tr
  have hb1_4_tr := coarsenTruncListZ_sound (r := 2) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb1_len]; exact hn51)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF1_le x) hb1_xs
  have hb2_16_tr := coarsenTruncListZ_sound (r := 4) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 (by omega)
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb2_len]; exact hn62)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF2_le x) hb2_xs
  have hb3_64_tr := coarsenTruncListZ_sound (r := 6) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 (by omega)
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb3_len]; exact hn73)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF3_le x) hb3_xs
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hb1_4_tr
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hb2_16_tr
  rw [show (2 ^ 6 : ℕ) = 64 from rfl] at hb3_64_tr
  rw [← c5d.2.2.2.2.2 (by decide)] at hb4_4_tr hb1_4_tr
  rw [← c6d.2.2.2.2.2 (by decide)] at hb4_16_tr hb2_16_tr
  rw [← c7d.2.2.2.2.2 (by decide)] at hb4_64_tr hb3_64_tr
  -- Stage 5
  have hL5_SA : ∀ x < nOutStage k 5 * (Kchunk k / 4),
      |truncFnZ (limStage k 5) (coarsenFnZ 4 F4) x| ≤
        (truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht0 (lim := limStage k 4) (s := 4) (limStage k 5) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hR5_SA : ∀ y < nOutStage k 5 * (Kchunk k / 4),
      |truncFnZ (limStage k 5) (coarsenFnZ 4 F1) y| ≤
        (truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1)) y : ℤ) := fun y _ => by
    dsimp only [F1]
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (lim := limS k 1) (s := 4) (limStage k 5) y
    simpa only [hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hSA5L_0 : ∀ x, nOutStage k 5 * (Kchunk k / 4) ≤ x → truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c5d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 5))]
  have hSA5R_0 : ∀ y, nOutStage k 5 * (Kchunk k / 4) ≤ y → truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c5d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 5))]
  have hconv5 : ∀ m < limStage k 5, fwdBlock k σ 0 (resStageFn k 5) 0 m =
      fullConvZ (truncFnZ (limStage k 5) (coarsenFnZ 4 F4)) (truncFnZ (limStage k 5) (coarsenFnZ 4 F1)) m := by
    intro m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := 0) (r := 1) (s := 4) hk ht0 hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 256) hdvd256) rfl hl54 hl51 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte] using h
  have hb5_step := stage_mul1D_gen (σ := σ) (p := 5)
    c5d.2.2.2.1 c5d.2.2.1 (c5d.2.2.2.2.2 (by decide))
    (hb4_4_tr.1 ▸ hb4_4_tr.2.1) (hb1_4_tr.1 ▸ hb1_4_tr.2.1)
    (hb4_4_tr.1 ▸ hL5_SA) (hb1_4_tr.1 ▸ hR5_SA)
    (hb4_4_tr.1 ▸ hb4_4_tr.2.2) (hb1_4_tr.1 ▸ hb1_4_tr.2.2)
    (hb4_4_tr.1 ▸ hSA5L_0) (hb1_4_tr.1 ▸ hSA5R_0)
    hconv5 (fun m hm => by
      have h := hb.raw_guard_lt 5 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK5_eq] using hm) (hraw_le 5 (by decide)))
      simpa only [stageRawFn] using h)
  -- Stage 6
  have hL6_SA : ∀ x < nOutStage k 6 * (Kchunk k / 16),
      |truncFnZ (limStage k 6) (coarsenFnZ 16 F4) x| ≤
        (truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht0 (lim := limStage k 4) (s := 16) (limStage k 6) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hR6_SA : ∀ y < nOutStage k 6 * (Kchunk k / 16),
      |truncFnZ (limStage k 6) (coarsenFnZ 16 F2) y| ≤
        (truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2)) y : ℤ) := fun y _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (lim := limStage k 2) (s := 16) (limStage k 6) y
    simpa only [hdim0, range_one, sum_singleton] using this
  have hSA6L_0 : ∀ x, nOutStage k 6 * (Kchunk k / 16) ≤ x → truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c6d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 6))]
  have hSA6R_0 : ∀ y, nOutStage k 6 * (Kchunk k / 16) ≤ y → truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c6d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 6))]
  have hconv6 : ∀ m < limStage k 6, fwdBlock k σ 0 (resStageFn k 6) 0 m =
      fullConvZ (truncFnZ (limStage k 6) (coarsenFnZ 16 F4)) (truncFnZ (limStage k 6) (coarsenFnZ 16 F2)) m := by
    intro m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := 0) (r := 2) (s := 16) hk ht0 hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 16 ∣ 256) hdvd256) rfl hl64 hl62 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS, show (2 : ℕ) ≠ 1 by decide] using h
  have hb6_step := stage_mul1D_gen (σ := σ) (p := 6)
    c6d.2.2.2.1 c6d.2.2.1 (c6d.2.2.2.2.2 (by decide))
    (hb4_16_tr.1 ▸ hb4_16_tr.2.1) (hb2_16_tr.1 ▸ hb2_16_tr.2.1)
    (hb4_16_tr.1 ▸ hL6_SA) (hb2_16_tr.1 ▸ hR6_SA)
    (hb4_16_tr.1 ▸ hb4_16_tr.2.2) (hb2_16_tr.1 ▸ hb2_16_tr.2.2)
    (hb4_16_tr.1 ▸ hSA6L_0) (hb2_16_tr.1 ▸ hSA6R_0)
    hconv6 (fun m hm => by
      have h := hb.raw_guard_lt 6 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK6_eq] using hm) (hraw_le 6 (by decide)))
      simpa only [stageRawFn] using h)
  -- Stage 7
  have hL7_SA : ∀ x < nOutStage k 7 * (Kchunk k / 64),
      |truncFnZ (limStage k 7) (coarsenFnZ 64 F4) x| ≤
        (truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht0 (lim := limStage k 4) (s := 64) (limStage k 7) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hR7_SA : ∀ y < nOutStage k 7 * (Kchunk k / 64),
      |truncFnZ (limStage k 7) (coarsenFnZ 64 F3) y| ≤
        (truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3)) y : ℤ) := fun y _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 3) hk (by decide) (by decide) ht0 (lim := limStage k 3) (s := 64) (limStage k 7) y
    simpa only [hdim0, range_one, sum_singleton] using this
  have hSA7L_0 : ∀ x, nOutStage k 7 * (Kchunk k / 64) ≤ x → truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c7d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 7))]
  have hSA7R_0 : ∀ y, nOutStage k 7 * (Kchunk k / 64) ≤ y → truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c7d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 7))]
  have hconv7 : ∀ m < limStage k 7, fwdBlock k σ 0 (resStageFn k 7) 0 m =
      fullConvZ (truncFnZ (limStage k 7) (coarsenFnZ 64 F4)) (truncFnZ (limStage k 7) (coarsenFnZ 64 F3)) m := by
    intro m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := 0) (r := 3) (s := 64) hk ht0 hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 64 ∣ 256) hdvd256) rfl hl74 hl73 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS, show (3 : ℕ) ≠ 1 by decide] using h
  have hb7_step := stage_mul1D_gen (σ := σ) (p := 7)
    c7d.2.2.2.1 c7d.2.2.1 (c7d.2.2.2.2.2 (by decide))
    (hb4_64_tr.1 ▸ hb4_64_tr.2.1) (hb3_64_tr.1 ▸ hb3_64_tr.2.1)
    (hb4_64_tr.1 ▸ hL7_SA) (hb3_64_tr.1 ▸ hR7_SA)
    (hb4_64_tr.1 ▸ hb4_64_tr.2.2) (hb3_64_tr.1 ▸ hb3_64_tr.2.2)
    (hb4_64_tr.1 ▸ hSA7L_0) (hb3_64_tr.1 ▸ hSA7R_0)
    hconv7 (fun m hm => by
      have h := hb.raw_guard_lt 7 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK7_eq] using hm) (hraw_le 7 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨⟨hb5_step.1, fun c hc => by rw [hK5_eq]; exact (hb5_step.2.1 c hc).2⟩,
         ⟨hb6_step.1, fun c hc => by rw [hK6_eq]; exact (hb6_step.2.1 c hc).2⟩,
         ⟨hb7_step.1, fun c hc => by rw [hK7_eq]; exact (hb7_step.2.1 c hc).2⟩⟩

theorem runBlock0_from_b1_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {b1 : List ℕ} (hb1_len : b1.length = c1NumChunks k)
    (hb1_enc : ∀ c < c1NumChunks k,
      (∀ r < Kchunk k, |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b1.getD c 0 = encZ 44 (Kchunk k) (fun r => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (c * Kchunk k + r)))
    (hb : ScalarBounds k) :
    BlockSound0 k σ (runBlock0_from_b1 k b1) := by
  have hb1 : BlockStage0 k σ 1 b1 := ⟨by simpa only [nOutStage, ↓reduceIte] using hb1_len, fun c hc => by
    simp only [KStage, stageStride, Nat.div_one]
    exact (hb1_enc c (by simpa only [nOutStage, ↓reduceIte] using hc)).2⟩
  unfold runBlock0_from_b1
  refine bindB_apply _ _ (BlockSound0 k σ) fun b2 hb2_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b3 hb3_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b4 hb4_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b567 hb567_eq => ?_
  have hb2 := hb2_eq ▸ stage2_1D_sound hk hSupp hb hb1
  have hb3 := hb3_eq ▸ stage3_1D_sound hk hSupp hb hb1 hb2
  have hb4 := hb4_eq ▸ stage4_1D_sound hk hSupp hb hb2
  have hb567 := stage567_1D_sound hk hSupp hb hb1 hb2 hb3 hb4
  rw [← hb567_eq] at hb567
  exact ⟨hb1, hb2, hb3, hb4, hb567.1, hb567.2.1, hb567.2.2⟩

theorem runBlock0_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, (c1.getD c []).getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hb : ScalarBounds k) :
    BlockSound0 k σ (runBlock0 k σ c1) := by
  unfold runBlock0 runBlock0_44
  refine bindB_apply _ _ (BlockSound0 k σ) fun b1 hb1_eq => ?_
  have hb1 := hb1_eq ▸ mkB1_0_sound (σ := σ) hk hSupp hc1_row hc1_fit hc1_get
  unfold runBlock0_from_b1
  refine bindB_apply _ _ (BlockSound0 k σ) fun b2 hb2_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b3 hb3_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b4 hb4_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b567 hb567_eq => ?_
  have hb2 := hb2_eq ▸ stage2_1D_sound hk hSupp hb hb1
  have hb3 := hb3_eq ▸ stage3_1D_sound hk hSupp hb hb1 hb2
  have hb4 := hb4_eq ▸ stage4_1D_sound hk hSupp hb hb2
  have hb567 := stage567_1D_sound hk hSupp hb hb1 hb2 hb3 hb4
  rw [← hb567_eq] at hb567
  exact ⟨hb1, hb2, hb3, hb4, hb567.1, hb567.2.1, hb567.2.2⟩

theorem mkB1_pos_sound {k σ t : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, (c1.getD c []).getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) :
    BlockStagePos k σ t 1 (mkB1_pos k σ t c1) := by
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  refine ⟨by simp [mkB1_pos, nOutStage], fun c hc => ?_⟩
  have hc' : c < c1NumChunks k := by simpa [nOutStage] using hc
  unfold mkB1_pos
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc',
    Option.map_some, Option.getD_some, hK1_eq]
  exact (mkB1ChunkPos_enc hk ht hSupp hc' (hc1_row c hc') (hc1_fit c hc') (hc1_get c hc')).2

theorem stage2Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 : List (List ℕ)} (hb1 : BlockStagePos k σ t 1 b1) :
    BlockStagePos k σ t 2 (runStage2_pos k t b1) := by
  unfold runStage2_pos bindB
  dsimp only
  have c2d := coord_params_ok k hk 2 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  rw [hK2_eq] at c2d
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_enc : ∀ c < c1NumChunks k, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b1.getD c [])
      (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + r)) := fun c hc => by
    have h := hb1.2 c (by simpa only [nOutStage, ↓reduceIte] using hc); rwa [hK1_eq, hdim] at h
  have hb1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1),
      truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x = 0 :=
    fun x hx u _ => by simp [truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hb1_SA : ∀ x < c1NumChunks k * Kchunk k,
      ∑ u ∈ range (2 ^ (t - 1)), |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x| ≤
        (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) := fun x _ => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht (limS k 1) x
    simpa only [hdim, limS, ↓reduceIte] using this
  have hSA1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hconv2 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 2, fwdBlock k σ t (resStageFn k 2) u m =
      fullNegConv (t - 1)
        (fun u1 => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u1))
        (fun u2 => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u2)) u m := by
    intro u hu m hm
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 2) (r1 := 1) (r2 := 1) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (fun w x _ => resStage1_trunc_eq hk hSupp w x) (fun w x _ => resStage1_trunc_eq hk hSupp w x) u (hdim ▸ hu) m hm
    simp only [if_neg ht0] at h
    rw [h]; unfold fullNegConv negMulZ
    refine Finset.sum_congr rfl fun x hx => congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · have hx_lt : x < limStage k 2 := by have := mem_range.mp hx; omega
        have hmx_lt : m - x < limStage k 2 := by omega
        simp [truncFnZ, hx_lt, hmx_lt]
      · rfl
  have hb2_step := stage_sqVec_gen (σ := σ) (t := t) (p := 2) (d := t - 1)
    c2d.2.2.2.1 c2d.2.2.1 (c2d.2.2.2.2.2 (by decide))
    (hb1_len ▸ hb1_enc) (fun x hx => hb1_SA x (hb1_len ▸ hx)) (hb1_len ▸ hb1_0) (fun x hx => hSA1_0 x (hb1_len ▸ hx))
    (fun _ _ => truncBlk_lt43 hlimS1 (c1NumChunks k * Kchunk k) _ (by simp [limS]))
    hconv2 (fun m hm => by
      have h := hb.raw_guard_lt 2 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK2_eq] using hm) (hraw_le 2 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb2_step.1, fun c hc => by rw [hK2_eq, hdim]; exact hb2_step.2.1 c hc⟩


end Ap2PowCoordEngine
end
