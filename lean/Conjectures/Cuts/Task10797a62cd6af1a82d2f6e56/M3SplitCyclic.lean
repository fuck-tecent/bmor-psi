import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic1

section
namespace Bmor10797aConv
section Bridge
open Finset

private lemma nat_land_eq_and (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
private lemma ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]
private lemma dite_pos {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]
private lemma testBit_false_of_le {x S b : ℕ} (hx : x < 2 ^ S) (hb : S ≤ b) : x.testBit b = false := by
  by_contra h
  have ht : x.testBit b = true := by cases hx : x.testBit b <;> simp_all
  have hlt : b < S := by
    have hp : 2 ^ S ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
    have hbd : x < 2 ^ b := lt_of_lt_of_le hx hp
    have hdiv : x / 2 ^ b = 0 := Nat.div_eq_of_lt hbd
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at ht
  omega

theorem runStep_sound (dims : List ℕ) (hv : ValidDims dims) (h S wOut lenOut : ℕ)
    (hh : 0 < h) (hwS : wOut * lenOut ≤ S) (_hposS : 0 < S) (vL vR : List ℕ)
    (hvL : vL.length = 2 * dims.prod * h) (hvR : vR.length = 2 * dims.prod * h)
    (hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h, convCoeff vL vR dims h z b k < 2 ^ S) :
    ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h,
    (runStep dims h S wOut lenOut vL vR).getD ((2 * linIdx dims z + b) * h + k) 0 =
      convCoeff vL vR dims h z b k % 2 ^ (wOut * lenOut) := by
  intro z hz b hb k hk
  have hvF := ValidDims_append_two hv
  have hnl : vL.length / h = 2 * dims.prod := by rw [hvL, Nat.mul_div_cancel _ hh]
  have hsL : HasShape (dims ++ [2]) (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vL)) :=
    buildSTree_shape S hvF (by simp [takeChunks_length, List.prod_append, mul_comm])
  have hsR : HasShape (dims ++ [2]) (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vR)) :=
    buildSTree_shape S hvF (by simp [takeChunks_length, List.prod_append, mul_comm])
  have hsP := mulT_shape hsL hsR
  have hnn_aux : ∀ ds t, HasShape ds t → (∀ idx, idx.length = ds.length → 0 ≤ coeff t idx) → ∀ idx, 0 ≤ coeff t idx := by
    intro ds t hsh hle idx
    by_cases hl : idx.length = ds.length
    · exact hle idx hl
    · clear hle; revert idx hl
      induction hsh with
      | leaf => intro idx hi; cases idx with | nil => simp at hi | cons _ _ => simp [coeff]
      | n2 _ _ i0 i1 =>
        intro idx hi; cases idx with | nil => simp [coeff] | cons i rest =>
        simp only [coeff]; split_ifs <;> [exact i0 _ (by simpa using hi); exact i1 _ (by simpa using hi)]
      | n3 _ _ _ i0 i1 i2 =>
        intro idx hi; cases idx with | nil => simp [coeff] | cons i rest =>
        simp only [coeff]; split_ifs <;> [exact i0 _ (by simpa using hi); exact i1 _ (by simpa using hi); exact i2 _ (by simpa using hi)]
      | n4 _ _ _ _ i0 i1 i2 i3 =>
        intro idx hi; cases idx with | nil => simp [coeff] | cons i rest =>
        simp only [coeff]; split_ifs <;>
          [exact i0 _ (by simpa using hi); exact i1 _ (by simpa using hi); exact i2 _ (by simpa using hi); exact i3 _ (by simpa using hi)]
  have hnnP : ∀ idx, idx.length = dims.length + 1 → 0 ≤ coeff (mulT (dims ++ [2]) _ _) idx := fun idx _ => by
    rw [mulT_sound hsL hsR idx]
    apply cycConv_nonneg
    · exact hnn_aux _ _ hsL fun x hx => by
        rw [buildSTree_coeff S hvF (by simp [takeChunks_length, List.prod_append, mul_comm]) hx]; exact Int.natCast_nonneg _
    · exact hnn_aux _ _ hsR fun y hy => by
        rw [buildSTree_coeff S hvF (by simp [takeChunks_length, List.prod_append, mul_comm]) hy]; exact Int.natCast_nonneg _
  have h1 : 2 ^ (wOut * lenOut) - 1 < 2 ^ S := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hwS
    have hp1 := Nat.two_pow_pos (wOut * lenOut)
    omega
  unfold runStep
  simp only [forceT_eq, forceN_eq, forceListN_eq, nat_div_eq, nat_sub_eq, nat_shl_eq, nat_mul_eq, hnl,
    Nat.shiftLeft_eq, one_mul]
  have hl_lt : 2 * linIdx dims z + b < (unwrapLeaves (h * S) (2 ^ (h * S) - 1)
      (mulT (dims ++ [2]) (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vL))
        (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vR)))).length := by
    rw [unwrapLeaves_length _ _ hv hsP]
    have hzlen := (mem_allCoords_iff.mp hz).1
    have hlin := linIdx_lt hv z hzlen
    omega
  rw [unpackCycList_getD S (2 ^ (wOut * lenOut) - 1) h h1 _ hl_lt hk]
  rw [unwrapLeaves_getD (h * S) (2 ^ (h * S) - 1) hv hsP hnnP z b hz hb]
  rw [mulT_prod_coeff_eq S hv h vL vR hvL hvR z b hz hb]
  rw [mulT_prod_coeff_eq S hv h vL vR hvL hvR z (1 - b) hz (by omega)]
  have hdeg0 : (qPoly dims h vL vR z b).natDegree < 2 * h := qPoly_natDegree_lt dims h hh vL vR z b
  have hdeg1 : (qPoly dims h vL vR z (1 - b)).natDegree < 2 * h := qPoly_natDegree_lt dims h hh vL vR z (1 - b)
  have hev0 : (qPoly dims h vL vR z b).eval (2 ^ S) = word (2 ^ S) (2 * h) (qPoly dims h vL vR z b).coeff := by
    simpa [word, pow_mul] using Polynomial.eval_eq_sum_range' hdeg0 (2 ^ S)
  have hev1 : (qPoly dims h vL vR z (1 - b)).eval (2 ^ S) = word (2 ^ S) (2 * h) (qPoly dims h vL vR z (1 - b)).coeff := by
    simpa [word, pow_mul] using Polynomial.eval_eq_sum_range' hdeg1 (2 ^ S)
  have hsmall0 : ∀ i < 2 * h, (qPoly dims h vL vR z b).coeff i < 2 ^ S := by
    intro i hi
    by_cases hih : i < h
    · have hc := qPoly_coeff_sum_eq dims h vL vR z b i hb hih
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hc.symm ▸ hBound z hz b hb i hih)
    · have hc := qPoly_coeff_sum_eq dims h vL vR z (1 - b) (i - h) (by omega) (by omega)
      have h1b : 1 - (1 - b) = b := by omega
      rw [h1b, show h + (i - h) = i by omega] at hc
      exact lt_of_le_of_lt (Nat.le_add_left _ _) (hc.symm ▸ hBound z hz (1 - b) (by omega) (i - h) (by omega))
  have hsmall1 : ∀ i < 2 * h, (qPoly dims h vL vR z (1 - b)).coeff i < 2 ^ S := by
    intro i hi
    by_cases hih : i < h
    · have hc := qPoly_coeff_sum_eq dims h vL vR z (1 - b) i (by omega) hih
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hc.symm ▸ hBound z hz (1 - b) (by omega) i hih)
    · have hc := qPoly_coeff_sum_eq dims h vL vR z b (i - h) hb (by omega)
      rw [show h + (i - h) = i by omega] at hc
      exact lt_of_le_of_lt (Nat.le_add_left _ _) (hc.symm ▸ hBound z hz b hb (i - h) (by omega))
  have hm0 := (word_mod_div (2 ^ S) h (2 * h) _ (Nat.two_pow_pos S) hsmall0 (by omega)).1
  have hm1 := (word_mod_div (2 ^ S) h (2 * h) _ (Nat.two_pow_pos S) hsmall1 (by omega)).2
  rw [← pow_mul] at hm0 hm1
  have hland : (word (2 ^ S) (2 * h) (qPoly dims h vL vR z b).coeff &&& (2 ^ (h * S) - 1)) =
      word (2 ^ S) h (qPoly dims h vL vR z b).coeff := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm h S]; exact hm0
  have hrsh : (word (2 ^ S) (2 * h) (qPoly dims h vL vR z (1 - b)).coeff >>> (h * S)) =
      word (2 ^ S) h (fun j => (qPoly dims h vL vR z (1 - b)).coeff (h + j)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm h S, hm1, show 2 * h - h = h by omega]
  rw [hev0, hev1, hland, hrsh, word_add]
  have hword_eq : word (2 ^ S) h (fun j => (qPoly dims h vL vR z b).coeff j + (qPoly dims h vL vR z (1 - b)).coeff (h + j)) =
      word (2 ^ S) h (convCoeff vL vR dims h z b) :=
    word_congr (2 ^ S) h _ _ (fun j hj => qPoly_coeff_sum_eq dims h vL vR z b j hb hj)
  rw [hword_eq]
  have hconv_lt : ∀ j < h, convCoeff vL vR dims h z b j < 2 ^ S := hBound z hz b hb
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hd := (word_mod_div (2 ^ S) k h (convCoeff vL vR dims h z b) (Nat.two_pow_pos S) hconv_lt hk.le).2
  rw [← pow_mul] at hd
  rw [hd]
  have hrem : h - k = 1 + (h - (k + 1)) := by omega
  have hsp := word_split (2 ^ S) 1 (h - (k + 1)) (fun j => convCoeff vL vR dims h z b (k + j))
  rw [← hrem] at hsp
  rw [hsp]
  simp only [pow_one, word, Finset.sum_range_one, Nat.add_zero, pow_zero, Nat.mul_one]
  rcases Nat.pow_dvd_pow 2 hwS with ⟨k2, hk2⟩
  rw [hk2, mul_assoc, Nat.add_mul_mod_self_left]


theorem runStepSq_eq_runStep (dims : List ℕ) (hv : ValidDims dims) (h S wOut lenOut : ℕ)
    (hh : 0 < h) (vL : List ℕ) (hvL : vL.length = 2 * dims.prod * h) :
    runStepSq dims h S wOut lenOut vL = runStep dims h S wOut lenOut vL vL := by
  have hvF := ValidDims_append_two hv
  have hnl : vL.length / h = 2 * dims.prod := by rw [hvL, Nat.mul_div_cancel _ hh]
  have hsL : HasShape (dims ++ [2]) (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vL)) :=
    buildSTree_shape S hvF (by simp [takeChunks_length, List.prod_append, mul_comm])
  unfold runStepSq runStep
  simp only [forceT_eq, forceN_eq, forceListN_eq, nat_div_eq, nat_sub_eq, nat_shl_eq, nat_mul_eq, hnl, sqT_eq_mulT hsL]


theorem runStepSq_sound (dims : List ℕ) (hv : ValidDims dims) (h S wOut lenOut : ℕ)
    (hh : 0 < h) (hwS : wOut * lenOut ≤ S) (_hposS : 0 < S) (vL : List ℕ)
    (hvL : vL.length = 2 * dims.prod * h)
    (hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h, convCoeff vL vL dims h z b k < 2 ^ S) :
    ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h,
    (runStepSq dims h S wOut lenOut vL).getD ((2 * linIdx dims z + b) * h + k) 0 =
      convCoeff vL vL dims h z b k % 2 ^ (wOut * lenOut) := by
  rw [runStepSq_eq_runStep dims hv h S wOut lenOut hh vL hvL]
  exact runStep_sound dims hv h S wOut lenOut hh hwS _hposS vL vL hvL hvL hBound


-- 6. Generic (Z/qZ)^x group-isomorphism Dirichlet convolution
def coordPowMod (q : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 1 % q
  | _, [] => 1 % q
  | g :: gs, e :: es => (g ^ e * coordPowMod q gs es) % q


private lemma pow_mod_of_pow_mod_eq_one {q g d e : ℕ} (hq : 1 < q) (hgd : g ^ d % q = 1) :
    g ^ e % q = g ^ (e % d) % q := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · conv_lhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hgd, one_pow, Nat.mod_eq_of_lt hq, one_mul, Nat.mod_mod]


theorem coordPowMod_lt (q : ℕ) (hq : 0 < q) : ∀ gs x, coordPowMod q gs x < q
  | [], _ => Nat.mod_lt _ hq
  | _ :: _, [] => Nat.mod_lt _ hq
  | _ :: _, _ :: _ => Nat.mod_lt _ hq


theorem coordPowMod_cycAdd (q : ℕ) (hq : 1 < q) :
    ∀ ds gs x y, x.length = ds.length → y.length = ds.length →
    (∀ t < ds.length, (gs.getD t 0) ^ (ds.getD t 0) % q = 1) →
    (coordPowMod q gs x * coordPowMod q gs y) % q = coordPowMod q gs (cycAdd ds x y)
  | [], gs, x, y, hx, hy, _ => by
    cases x with
    | cons _ _ => simp at hx
    | nil =>
      cases y with
      | cons _ _ => simp at hy
      | nil =>
        cases gs <;> simp [coordPowMod, cycAdd, Nat.mod_eq_of_lt hq]
  | d :: ds, gs, x, y, hx, hy, hord => by
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons b bs =>
        cases gs with
        | nil => simp [coordPowMod, Nat.mod_eq_of_lt hq]
        | cons g gs =>
          have ih := coordPowMod_cycAdd q hq ds gs as bs (by simpa using hx) (by simpa using hy)
            (fun t ht => hord (t + 1) (by simpa using ht))
          have h0 := hord 0 (by simp)
          simp only [List.getD_cons_zero] at h0
          simp only [cycAdd, coordPowMod]
          calc
            ((g ^ a * coordPowMod q gs as) % q * ((g ^ b * coordPowMod q gs bs) % q)) % q
              = ((g ^ a * coordPowMod q gs as) * (g ^ b * coordPowMod q gs bs)) % q := by rw [← Nat.mul_mod]
            _ = (g ^ (a + b) * (coordPowMod q gs as * coordPowMod q gs bs)) % q := by
              congr 1; rw [pow_add]; ring
            _ = ((g ^ (a + b) % q) * ((coordPowMod q gs as * coordPowMod q gs bs) % q)) % q := Nat.mul_mod _ _ _
            _ = ((g ^ ((a + b) % d) % q) * coordPowMod q gs (cycAdd ds as bs)) % q := by
              rw [pow_mod_of_pow_mod_eq_one hq h0, ih]
            _ = ((g ^ ((a + b) % d) % q) * (coordPowMod q gs (cycAdd ds as bs) % q)) % q := by
              have hlt : coordPowMod q gs (cycAdd ds as bs) < q := coordPowMod_lt q (Nat.zero_lt_one.trans hq) gs _
              rw [Nat.mod_eq_of_lt hlt]
            _ = (g ^ ((a + b) % d) * coordPowMod q gs (cycAdd ds as bs)) % q := (Nat.mul_mod _ _ _).symm


private lemma coprime_mod_left_iff (a q : ℕ) : (a % q).Coprime q ↔ a.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]


theorem coordPowMod_coprime (q : ℕ) (hq : 0 < q) :
    ∀ (ds gs x : List ℕ), (∀ t < ds.length, (gs.getD t 0).Coprime q) → x.length = ds.length →
    (coordPowMod q gs x).Coprime q
  | [], gs, x, _, hx => by
    cases x with
    | nil => cases gs <;> (simp only [coordPowMod]; exact (coprime_mod_left_iff 1 q).mpr (Nat.coprime_one_left q))
    | cons _ _ => simp at hx
  | d :: ds, gs, x, hc, hx => by
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases gs with
      | nil => simp only [coordPowMod]; exact (coprime_mod_left_iff 1 q).mpr (Nat.coprime_one_left q)
      | cons g gs =>
        have h0 : g.Coprime q := hc 0 (by simp)
        have ih := coordPowMod_coprime q hq ds gs as (fun t ht => hc (t + 1) (by simpa using ht)) (by simpa using hx)
        simp only [coordPowMod]
        exact (coprime_mod_left_iff _ _).mpr ((h0.pow_left a).mul_left ih)


def unitElem (q : ℕ) (dims : List ℕ) (h : ℕ) (genVals : List ℕ) (i : ℕ) : ℕ :=
  coordPowMod q genVals ((allCoords (dims ++ [2 * h])).getD i [])


def checkUnitTable (q : ℕ) (dims : List ℕ) (h : ℕ) (genVals : List ℕ) : Bool :=
  let dList := dims ++ [2 * h]
  decide (2 ≤ q) &&
  decide (genVals.length = dList.length) &&
  ((List.range dList.length).all fun t =>
    decide ((genVals.getD t 0).Coprime q) && decide ((genVals.getD t 0 ^ dList.getD t 0) % q = 1)) &&
  decide (dList.prod = q.totient) &&
  decide (((allCoords dList).map (coordPowMod q genVals)).Nodup)


def unitsFinset (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => a.Coprime q)


private lemma sum_range_mul_eq (A B : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (A * B), f i = ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, f (a * B + b) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]


private lemma allCoords_append_getD {ds : List ℕ} (hv : ∀ d ∈ ds, 0 < d) {M : ℕ} (hM : 0 < M)
    {idx : ℕ} (hidx : idx < ds.prod * M) :
    (allCoords (ds ++ [M])).getD idx [] = (allCoords ds).getD (idx / M) [] ++ [idx % M] := by
  have hpos : ∀ d ∈ ds ++ [M], 0 < d := fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · exact hv d hd
    · simp only [List.mem_singleton] at hd; subst hd; exact hM
  have hl : idx / M < ds.prod := (Nat.div_lt_iff_lt_mul hM).mpr hidx
  have hm : idx % M < M := Nat.mod_lt idx hM
  have hmem := allCoords_getD_mem hl
  obtain ⟨hlen, hbd⟩ := mem_allCoords_iff.mp hmem
  have hlen' : ((allCoords ds)[idx / M]?.getD []).length = ds.length := by
    simpa [List.getD_eq_getElem?_getD] using hlen
  have hmem_app : ((allCoords ds).getD (idx / M) [] ++ [idx % M]) ∈ allCoords (ds ++ [M]) := by
    refine mem_allCoords_iff.mpr ⟨by simp [List.getD_eq_getElem?_getD, hlen'], fun t ht => ?_⟩
    by_cases ht1 : t < ds.length
    · have h1 : ((allCoords ds)[idx / M]?.getD [])[t]?.getD 0 < ds[t]?.getD 0 := by
        simpa [List.getD_eq_getElem?_getD] using hbd t ht1
      have ht1' : t < ((allCoords ds)[idx / M]?.getD []).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ht1', List.getElem?_append_left ht1]
      exact h1
    · have hte : t = ds.length := by simp at ht; omega
      subst hte
      have hle1 : ((allCoords ds)[idx / M]?.getD []).length ≤ ds.length := hlen'.le
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle1, List.getElem?_append_right le_rfl,
        hlen', Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hm]
  have hlin := linIdx_append_nat hmem hm
  rw [linIdx_allCoords_getD hv hl, Nat.mul_comm M, Nat.div_add_mod'] at hlin
  have heq := allCoords_getD_linIdx hpos hmem_app
  rw [hlin] at heq
  exact heq


private lemma cycAdd_append_single (ds : List ℕ) (x y : List ℕ) (hx : x.length = ds.length) (hy : y.length = ds.length)
    (M a b : ℕ) :
    cycAdd (ds ++ [M]) (x ++ [a]) (y ++ [b]) = cycAdd ds x y ++ [(a + b) % M] := by
  induction ds generalizing x y with
  | nil =>
    cases x <;> cases y <;> simp_all [cycAdd]
  | cons d ds ih =>
    cases x with
    | nil => simp at hx
    | cons u us =>
      cases y with
      | nil => simp at hy
      | cons v vs =>
        simp [cycAdd, ih us vs (by simpa using hx) (by simpa using hy)]


private lemma convCoeff_eq_coord_sum (vL vR : List ℕ) (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (hh : 0 < h)
    {z : List ℕ} (hz : z ∈ allCoords dims) {b k : ℕ} (_hb : b < 2) (_hk : k < h) :
    convCoeff vL vR dims h z b k =
      ∑ i ∈ Finset.range (2 * dims.prod * h), ∑ j ∈ Finset.range (2 * dims.prod * h),
        if cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD i []) ((allCoords (dims ++ [2 * h])).getD j []) =
            z ++ [b * h + k] then
          vL.getD i 0 * vR.getD j 0
        else 0 := by
  have hdims := ValidDims_pos hv
  have hzlen := (mem_allCoords_iff.mp hz).1
  have h2h : 0 < 2 * h := by omega
  have hprod : 2 * dims.prod * h = dims.prod * (2 * h) := by ring
  rw [hprod]
  conv_rhs =>
    rw [sum_range_mul_eq dims.prod (2 * h)]
    arg 2; ext lx
    rw [sum_range_mul_eq 2 h]
  unfold convCoeff
  rw [list_sum_eq_finset_sum_getD [] (allCoords dims), allCoords_length]
  apply Finset.sum_congr rfl; intro lx hlx
  have hlx' := Finset.mem_range.mp hlx
  rw [list_sum_eq_finset_sum_getD [] (allCoords dims), allCoords_length]
  have hreord : (∑ b0 ∈ range 2, ∑ r ∈ range h, ∑ i ∈ range (dims.prod * (2 * h)),
      if cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD (lx * (2 * h) + (b0 * h + r)) [])
          ((allCoords (dims ++ [2 * h])).getD i []) = z ++ [b * h + k] then
        vL.getD (lx * (2 * h) + (b0 * h + r)) 0 * vR.getD i 0
      else 0) =
      ∑ ly ∈ range dims.prod, ∑ b0 ∈ range 2, ∑ b1 ∈ range 2, ∑ r ∈ range h, ∑ s ∈ range h,
      if cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD (lx * (2 * h) + (b0 * h + r)) [])
          ((allCoords (dims ++ [2 * h])).getD (ly * (2 * h) + (b1 * h + s)) []) = z ++ [b * h + k] then
        vL.getD (lx * (2 * h) + (b0 * h + r)) 0 * vR.getD (ly * (2 * h) + (b1 * h + s)) 0
      else 0 := by
    conv_lhs =>
      arg 2; ext b0; arg 2; ext r
      rw [sum_range_mul_eq dims.prod (2 * h)]
      arg 2; ext ly
      rw [sum_range_mul_eq 2 h]
    conv_lhs =>
      arg 2; ext b0
      rw [Finset.sum_comm]
      arg 2; ext ly
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hreord]
  apply Finset.sum_congr rfl; intro ly hly
  have hly' := Finset.mem_range.mp hly
  have hxmem := allCoords_getD_mem hlx'
  have hymem := allCoords_getD_mem hly'
  have hxlen := (mem_allCoords_iff.mp hxmem).1
  have hylen := (mem_allCoords_iff.mp hymem).1
  have hlinx := linIdx_allCoords_getD hdims hlx'
  have hliny := linIdx_allCoords_getD hdims hly'
  by_cases hxy : cycAdd dims ((allCoords dims).getD lx []) ((allCoords dims).getD ly []) = z
  · rw [ite_pos hxy]
    apply Finset.sum_congr rfl; intro b0 hb0
    apply Finset.sum_congr rfl; intro b1 hb1
    apply Finset.sum_congr rfl; intro r hr
    apply Finset.sum_congr rfl; intro s hs
    have hb0' := Finset.mem_range.mp hb0
    have hb1' := Finset.mem_range.mp hb1
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    have hbd1 : b0 * h + r < 2 * h := by nlinarith only [hb0', hr']
    have hbd2 : b1 * h + s < 2 * h := by nlinarith only [hb1', hs']
    have hidx1 : lx * (2 * h) + (b0 * h + r) < dims.prod * (2 * h) := by
      have : lx + 1 ≤ dims.prod := hlx'
      calc lx * (2 * h) + (b0 * h + r) < lx * (2 * h) + 2 * h := by omega
        _ = (lx + 1) * (2 * h) := by ring
        _ ≤ dims.prod * (2 * h) := Nat.mul_le_mul_right _ this
    have hidx2 : ly * (2 * h) + (b1 * h + s) < dims.prod * (2 * h) := by
      have : ly + 1 ≤ dims.prod := hly'
      calc ly * (2 * h) + (b1 * h + s) < ly * (2 * h) + 2 * h := by omega
        _ = (ly + 1) * (2 * h) := by ring
        _ ≤ dims.prod * (2 * h) := Nat.mul_le_mul_right _ this
    rw [allCoords_append_getD hdims h2h hidx1, allCoords_append_getD hdims h2h hidx2]
    have hd1 : (lx * (2 * h) + (b0 * h + r)) / (2 * h) = lx := by
      rw [add_comm (lx * (2 * h)), Nat.add_mul_div_right _ _ h2h, Nat.div_eq_of_lt hbd1, zero_add]
    have hm1 : (lx * (2 * h) + (b0 * h + r)) % (2 * h) = b0 * h + r := by
      rw [Nat.mul_comm lx, Nat.mul_add_mod, Nat.mod_eq_of_lt hbd1]
    have hd2 : (ly * (2 * h) + (b1 * h + s)) / (2 * h) = ly := by
      rw [add_comm (ly * (2 * h)), Nat.add_mul_div_right _ _ h2h, Nat.div_eq_of_lt hbd2, zero_add]
    have hm2 : (ly * (2 * h) + (b1 * h + s)) % (2 * h) = b1 * h + s := by
      rw [Nat.mul_comm ly, Nat.mul_add_mod, Nat.mod_eq_of_lt hbd2]
    rw [hd1, hm1, hd2, hm2, cycAdd_append_single dims _ _ hxlen hylen (2 * h), hxy]
    have happ : (z ++ [(b0 * h + r + (b1 * h + s)) % (2 * h)] = z ++ [b * h + k]) ↔
        (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k := by simp
    rw [hlinx, hliny]
    have heq1 : lx * (2 * h) + (b0 * h + r) = (2 * lx + b0) * h + r := by ring
    have heq2 : ly * (2 * h) + (b1 * h + s) = (2 * ly + b1) * h + s := by ring
    simp [happ, heq1, heq2]
  · rw [ite_neg hxy]
    symm
    apply Finset.sum_eq_zero; intro b0 hb0
    apply Finset.sum_eq_zero; intro b1 hb1
    apply Finset.sum_eq_zero; intro r hr
    apply Finset.sum_eq_zero; intro s hs
    have hb0' := Finset.mem_range.mp hb0
    have hb1' := Finset.mem_range.mp hb1
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    have hbd1 : b0 * h + r < 2 * h := by nlinarith only [hb0', hr']
    have hbd2 : b1 * h + s < 2 * h := by nlinarith only [hb1', hs']
    have hidx1 : lx * (2 * h) + (b0 * h + r) < dims.prod * (2 * h) := by
      have : lx + 1 ≤ dims.prod := hlx'
      calc lx * (2 * h) + (b0 * h + r) < lx * (2 * h) + 2 * h := by omega
        _ = (lx + 1) * (2 * h) := by ring
        _ ≤ dims.prod * (2 * h) := Nat.mul_le_mul_right _ this
    have hidx2 : ly * (2 * h) + (b1 * h + s) < dims.prod * (2 * h) := by
      have : ly + 1 ≤ dims.prod := hly'
      calc ly * (2 * h) + (b1 * h + s) < ly * (2 * h) + 2 * h := by omega
        _ = (ly + 1) * (2 * h) := by ring
        _ ≤ dims.prod * (2 * h) := Nat.mul_le_mul_right _ this
    rw [allCoords_append_getD hdims h2h hidx1, allCoords_append_getD hdims h2h hidx2]
    have hd1 : (lx * (2 * h) + (b0 * h + r)) / (2 * h) = lx := by
      rw [add_comm (lx * (2 * h)), Nat.add_mul_div_right _ _ h2h, Nat.div_eq_of_lt hbd1, zero_add]
    have hd2 : (ly * (2 * h) + (b1 * h + s)) / (2 * h) = ly := by
      rw [add_comm (ly * (2 * h)), Nat.add_mul_div_right _ _ h2h, Nat.div_eq_of_lt hbd2, zero_add]
    rw [hd1, hd2, cycAdd_append_single dims _ _ hxlen hylen (2 * h)]
    have hne : ∀ m, cycAdd dims ((allCoords dims).getD lx []) ((allCoords dims).getD ly []) ++ [m] ≠ z ++ [b * h + k] := by
      intro m hc
      have hcy : (cycAdd dims ((allCoords dims).getD lx []) ((allCoords dims).getD ly [])).length = dims.length := by
        have hm := cycAdd_mem_allCoords hdims hxmem hymem
        exact (mem_allCoords_iff.mp hm).1
      have htake := congrArg (List.take dims.length) hc
      rw [List.take_left' hcy, List.take_left' hzlen] at htake
      exact hxy htake
    rw [ite_neg (hne _)]


private lemma checkUnitTable_props (q : ℕ) (dims : List ℕ) (h : ℕ) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true) :
    2 ≤ q ∧
    genVals.length = (dims ++ [2 * h]).length ∧
    (∀ t < (dims ++ [2 * h]).length, (genVals.getD t 0).Coprime q ∧ ((genVals.getD t 0 ^ (dims ++ [2 * h]).getD t 0) % q = 1)) ∧
    (dims ++ [2 * h]).prod = q.totient ∧
    ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals)).Nodup := by
  unfold checkUnitTable at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hq, hlen⟩, hgens⟩, htot⟩, hnodup⟩
  exact ⟨hq, hlen, hgens, htot, hnodup⟩


theorem unitElem_bij (q : ℕ) (dims : List ℕ) (_hv : ValidDims dims) (h : ℕ) (_hh : 0 < h) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true) :
    (∀ i < 2 * dims.prod * h, unitElem q dims h genVals i ∈ unitsFinset q) ∧
    (∀ i < 2 * dims.prod * h, ∀ j < 2 * dims.prod * h, unitElem q dims h genVals i = unitElem q dims h genVals j → i = j) ∧
    (∀ a ∈ unitsFinset q, ∃ i < 2 * dims.prod * h, unitElem q dims h genVals i = a) := by
  obtain ⟨hq, _, hgens, htot, hnodup⟩ := checkUnitTable_props q dims h genVals hchk
  have hprod : (dims ++ [2 * h]).prod = 2 * dims.prod * h := by
    rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one]; ring
  have hq0 : 0 < q := by omega
  have hmem : ∀ i < 2 * dims.prod * h, unitElem q dims h genVals i ∈ unitsFinset q := by
    intro i hi
    have hi' : i < (dims ++ [2 * h]).prod := by rw [hprod]; exact hi
    have hcm := allCoords_getD_mem hi'
    have hclen := (mem_allCoords_iff.mp hcm).1
    have hcp := coordPowMod_coprime q hq0 (dims ++ [2 * h]) genVals _ (fun t ht => (hgens t ht).1) hclen
    have hlt := coordPowMod_lt q hq0 genVals ((allCoords (dims ++ [2 * h])).getD i [])
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcp⟩
  have hinj : ∀ i < 2 * dims.prod * h, ∀ j < 2 * dims.prod * h, unitElem q dims h genVals i = unitElem q dims h genVals j → i = j := by
    intro i hi j hj heq
    have hi' : i < (allCoords (dims ++ [2 * h])).length := by rw [allCoords_length, hprod]; exact hi
    have hj' : j < (allCoords (dims ++ [2 * h])).length := by rw [allCoords_length, hprod]; exact hj
    have hi'' : i < ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals)).length := by simpa using hi'
    have hj'' : j < ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals)).length := by simpa using hj'
    have heq' : ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals))[i]'hi'' =
        ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals))[j]'hj'' := by
      simp only [List.getElem_map]
      simpa [unitElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] using heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq'
  have hsurj : ∀ a ∈ unitsFinset q, ∃ i < 2 * dims.prod * h, unitElem q dims h genVals i = a := by
    let s : Finset ℕ := (Finset.range (2 * dims.prod * h)).image (unitElem q dims h genVals)
    have hsub : s ⊆ unitsFinset q := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      exact hmem i (Finset.mem_range.mp hi)
    have hcard : s.card = (unitsFinset q).card := by
      rw [Finset.card_image_of_injOn (fun i hi j hj heq => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq),
        Finset.card_range, ← hprod, htot, Nat.totient_eq_card_coprime, unitsFinset]
      congr 1; ext a; simp [Nat.coprime_comm]
    have heq_set : s = unitsFinset q := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro a ha
    rw [← heq_set] at ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  exact ⟨hmem, hinj, hsurj⟩


private lemma list_getElem_eq_getD {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l[i]'hi = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]


theorem dirichletConv_runStep (q : ℕ) (dims : List ℕ) (hv : ValidDims dims) (h S wOut lenOut : ℕ)
    (hh : 0 < h) (hwS : wOut * lenOut ≤ S) (_hposS : 0 < S) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true)
    (vL vR : List ℕ) (hvL : vL.length = 2 * dims.prod * h) (hvR : vR.length = 2 * dims.prod * h)
    (hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h, convCoeff vL vR dims h z b k < 2 ^ S)
    {idx : ℕ} (hidx : idx < 2 * dims.prod * h) :
    (runStep dims h S wOut lenOut vL vR).getD idx 0 =
      (∑ i ∈ Finset.range (2 * dims.prod * h), ∑ j ∈ Finset.range (2 * dims.prod * h),
        if (unitElem q dims h genVals i * unitElem q dims h genVals j) % q =
            unitElem q dims h genVals idx % q then
          vL.getD i 0 * vR.getD j 0
        else 0) % 2 ^ (wOut * lenOut) := by
  obtain ⟨hq, _, hgens, _, hnodup⟩ := checkUnitTable_props q dims h genVals hchk
  have h1q : 1 < q := by omega
  have h0q : 0 < q := by omega
  have hdims := ValidDims_pos hv
  have hpos : ∀ d ∈ dims ++ [2 * h], 0 < d := fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · exact hdims d hd
    · simp only [List.mem_singleton] at hd; subst hd; omega
  have hprod : (dims ++ [2 * h]).prod = 2 * dims.prod * h := by
    rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one]; ring
  have hq0 : idx / (2 * h) < dims.prod := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * h)).mpr (by rw [show dims.prod * (2 * h) = 2 * dims.prod * h by ring]; exact hidx)
  have hm0 : idx % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
  let z := (allCoords dims).getD (idx / (2 * h)) []
  let b := (idx % (2 * h)) / h
  let k := (idx % (2 * h)) % h
  have hz : z ∈ allCoords dims := allCoords_getD_mem hq0
  have hb : b < 2 := (Nat.div_lt_iff_lt_mul hh).mpr hm0
  have hk : k < h := Nat.mod_lt _ hh
  have hidx_eq : idx = (2 * linIdx dims z + b) * h + k := by
    rw [linIdx_allCoords_getD hdims hq0]
    have h1 : b * h + k = idx % (2 * h) := Nat.div_add_mod' (idx % (2 * h)) h
    rw [show (2 * (idx / (2 * h)) + b) * h + k = (idx / (2 * h)) * (2 * h) + (b * h + k) by ring, h1]
    exact (Nat.div_add_mod' idx (2 * h)).symm
  conv_lhs => rw [hidx_eq]
  rw [runStep_sound dims hv h S wOut lenOut hh hwS _hposS vL vR hvL hvR hBound z hz b hb k hk]
  rw [convCoeff_eq_coord_sum vL vR dims hv h hh hz hb hk]
  apply congrArg (· % 2 ^ (wOut * lenOut))
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hpi : i < (dims ++ [2 * h]).prod := by rw [hprod]; exact hi'
  have hpj : j < (dims ++ [2 * h]).prod := by rw [hprod]; exact hj'
  have hpidx : idx < (dims ++ [2 * h]).prod := by rw [hprod]; exact hidx
  have hci := allCoords_getD_mem hpi
  have hcj := allCoords_getD_mem hpj
  have hcidx := allCoords_getD_mem hpidx
  have hcadd := cycAdd_mem_allCoords hpos hci hcj
  have hpow := coordPowMod_cycAdd q h1q (dims ++ [2 * h]) genVals _ _
    (mem_allCoords_iff.mp hci).1 (mem_allCoords_iff.mp hcj).1 (fun t ht => (hgens t ht).2)
  have htarget : (allCoords (dims ++ [2 * h])).getD idx [] = z ++ [b * h + k] := by
    have ha := allCoords_append_getD hdims (by omega : 0 < 2 * h) (by rw [show dims.prod * (2 * h) = 2 * dims.prod * h by ring]; exact hidx)
    have h1 : b * h + k = idx % (2 * h) := Nat.div_add_mod' _ _
    simpa [z, h1] using ha
  have hiff : cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD i []) ((allCoords (dims ++ [2 * h])).getD j []) =
      z ++ [b * h + k] ↔
      (unitElem q dims h genVals i * unitElem q dims h genVals j) % q = unitElem q dims h genVals idx % q := by
    rw [← htarget]
    unfold unitElem
    constructor
    · intro hcyc
      rw [hpow, hcyc]
      exact (Nat.mod_eq_of_lt (coordPowMod_lt q h0q _ _)).symm
    · intro hmod
      rw [hpow] at hmod
      have hlt2 := coordPowMod_lt q h0q genVals ((allCoords (dims ++ [2 * h])).getD idx [])
      rw [Nat.mod_eq_of_lt hlt2] at hmod
      have l1 := linIdx_lt_of_mem_allCoords hpos hcadd
      have l2 := linIdx_lt_of_mem_allCoords hpos hcidx
      have g1 := allCoords_getD_linIdx hpos hcadd
      have g2 := allCoords_getD_linIdx hpos hcidx
      have hl1 : linIdx (dims ++ [2 * h]) (cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD i []) ((allCoords (dims ++ [2 * h])).getD j [])) <
          (allCoords (dims ++ [2 * h])).length := by rw [allCoords_length]; exact l1
      have hl2 : linIdx (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD idx []) <
          (allCoords (dims ++ [2 * h])).length := by rw [allCoords_length]; exact l2
      have hl1' : linIdx (dims ++ [2 * h]) (cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD i []) ((allCoords (dims ++ [2 * h])).getD j [])) <
          ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals)).length := by simpa using hl1
      have hl2' : linIdx (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD idx []) <
          ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals)).length := by simpa using hl2
      have heq' : ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals))[linIdx (dims ++ [2 * h]) (cycAdd (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD i []) ((allCoords (dims ++ [2 * h])).getD j []))]'hl1' =
          ((allCoords (dims ++ [2 * h])).map (coordPowMod q genVals))[linIdx (dims ++ [2 * h]) ((allCoords (dims ++ [2 * h])).getD idx [])]'hl2' := by
        simp only [List.getElem_map]
        have he1 := (list_getElem_eq_getD _ _ [] hl1).trans g1
        have he2 := (list_getElem_eq_getD _ _ [] hl2).trans g2
        rw [he1, he2]
        exact hmod
      have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq'
      rw [← g1, ← g2, hinj]
  simp only [hiff]


theorem dirichletConv_runStepSq (q : ℕ) (dims : List ℕ) (hv : ValidDims dims) (h S wOut lenOut : ℕ)
    (hh : 0 < h) (hwS : wOut * lenOut ≤ S) (_hposS : 0 < S) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true)
    (vL : List ℕ) (hvL : vL.length = 2 * dims.prod * h)
    (hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h, convCoeff vL vL dims h z b k < 2 ^ S)
    {idx : ℕ} (hidx : idx < 2 * dims.prod * h) :
    (runStepSq dims h S wOut lenOut vL).getD idx 0 =
      (∑ i ∈ Finset.range (2 * dims.prod * h), ∑ j ∈ Finset.range (2 * dims.prod * h),
        if (unitElem q dims h genVals i * unitElem q dims h genVals j) % q =
            unitElem q dims h genVals idx % q then
          vL.getD i 0 * vL.getD j 0
        else 0) % 2 ^ (wOut * lenOut) := by
  rw [runStepSq_eq_runStep dims hv h S wOut lenOut hh vL hvL]
  exact dirichletConv_runStep q dims hv h S wOut lenOut hh hwS _hposS genVals hchk vL vL hvL hvL hBound hidx


theorem dirichletConv_packedWord (q : ℕ) (dims : List ℕ) (hv : ValidDims dims) (h S wOut len1 len2 lenOut : ℕ)
    (hh : 0 < h) (hwS : wOut * lenOut ≤ S) (_hposS : 0 < S) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true)
    (fL fR : ℕ → Polynomial ℕ) (_hfL_mod : ∀ a b, a % q = b % q → fL a = fL b) (_hfR_mod : ∀ a b, a % q = b % q → fR a = fR b)
    (vL vR : List ℕ) (hvL : vL.length = 2 * dims.prod * h) (hvR : vR.length = 2 * dims.prod * h)
    (hvL_eq : ∀ i < 2 * dims.prod * h, vL.getD i 0 = packedWord wOut len1 (fL (unitElem q dims h genVals i)))
    (hvR_eq : ∀ j < 2 * dims.prod * h, vR.getD j 0 = packedWord wOut len2 (fR (unitElem q dims h genVals j)))
    (hpL : ∀ a ∈ unitsFinset q, lenOut ≤ len1 ∨ (fL a).natDegree < len1)
    (hpR : ∀ b ∈ unitsFinset q, lenOut ≤ len2 ∨ (fR b).natDegree < len2)
    (hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h, convCoeff vL vR dims h z b k < 2 ^ S)
    {idx : ℕ} (hidx : idx < 2 * dims.prod * h)
    (hcoeff_lt : ∀ j < lenOut, (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
      if (a * b) % q = unitElem q dims h genVals idx % q then fL a * fR b else 0).coeff j < 2 ^ wOut) :
    (runStep dims h S wOut lenOut vL vR).getD idx 0 =
      packedWord wOut lenOut (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
        if (a * b) % q = unitElem q dims h genVals idx % q then fL a * fR b else 0) := by
  obtain ⟨hmem, hinj, hsurj⟩ := unitElem_bij q dims hv h hh genVals hchk
  rw [dirichletConv_runStep q dims hv h S wOut lenOut hh hwS _hposS genVals hchk vL vR hvL hvR hBound hidx]
  let target := unitElem q dims h genVals idx % q
  have hsum_v : (∑ i ∈ Finset.range (2 * dims.prod * h), ∑ j ∈ Finset.range (2 * dims.prod * h),
      if (unitElem q dims h genVals i * unitElem q dims h genVals j) % q = target then vL.getD i 0 * vR.getD j 0 else 0) =
      ∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
        if (a * b) % q = target then packedWord wOut len1 (fL a) * packedWord wOut len2 (fR b) else 0 := by
    have hinner : ∀ i ∈ Finset.range (2 * dims.prod * h),
        (∑ j ∈ Finset.range (2 * dims.prod * h),
          if (unitElem q dims h genVals i * unitElem q dims h genVals j) % q = target then vL.getD i 0 * vR.getD j 0 else 0) =
        ∑ b ∈ unitsFinset q,
          if (unitElem q dims h genVals i * b) % q = target then
            packedWord wOut len1 (fL (unitElem q dims h genVals i)) * packedWord wOut len2 (fR b)
          else 0 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      refine Finset.sum_nbij' (unitElem q dims h genVals) (fun b => if hb : b ∈ unitsFinset q then Classical.choose (hsurj b hb) else 0)
        (fun j hj => hmem j (Finset.mem_range.mp hj))
        (fun b hb => Finset.mem_range.mpr (by rw [dite_pos hb]; exact (Classical.choose_spec (hsurj b hb)).1))
        (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          have hb := hmem j hj'
          rw [dite_pos hb]
          exact hinj _ (Classical.choose_spec (hsurj _ hb)).1 _ hj' (Classical.choose_spec (hsurj _ hb)).2)
        (fun b hb => by rw [dite_pos hb]; exact (Classical.choose_spec (hsurj b hb)).2)
        (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          rw [hvL_eq i hi', hvR_eq j hj'])
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_nbij' (unitElem q dims h genVals) (fun a => if ha : a ∈ unitsFinset q then Classical.choose (hsurj a ha) else 0)
      (fun i hi => hmem i (Finset.mem_range.mp hi))
      (fun a ha => Finset.mem_range.mpr (by rw [dite_pos ha]; exact (Classical.choose_spec (hsurj a ha)).1))
      (fun i hi => by
        have hi' := Finset.mem_range.mp hi
        have ha := hmem i hi'
        rw [dite_pos ha]
        exact hinj _ (Classical.choose_spec (hsurj _ ha)).1 _ hi' (Classical.choose_spec (hsurj _ ha)).2)
      (fun a ha => by rw [dite_pos ha]; exact (Classical.choose_spec (hsurj a ha)).2)
      (fun _ _ => rfl)
  rw [hsum_v]
  let Psum := ∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
    if (a * b) % q = target then fL a * fR b else 0
  have hmod : (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
      if (a * b) % q = target then packedWord wOut len1 (fL a) * packedWord wOut len2 (fR b) else 0) ≡
      Psum.eval (2 ^ wOut) [MOD (2 ^ wOut) ^ lenOut] := by
    simp only [Psum, Polynomial.eval_finsetSum]
    refine Nat.ModEq.sum fun a ha => Nat.ModEq.sum fun b hb => ?_
    by_cases he : (a * b) % q = target
    · rw [ite_pos he, ite_pos he, Polynomial.eval_mul]
      exact ((eval_enough (w := wOut) (hpL a ha)).mul (eval_enough (w := wOut) (hpR b hb))).symm
    · rw [ite_neg he, ite_neg he, Polynomial.eval_zero]
  change (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
      if (a * b) % q = target then packedWord wOut len1 (fL a) * packedWord wOut len2 (fR b) else 0) % (2 ^ (wOut * lenOut)) =
    packedWord wOut lenOut Psum
  rw [pow_mul]
  have hmod2 : (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
      if (a * b) % q = target then packedWord wOut len1 (fL a) * packedWord wOut len2 (fR b) else 0) % (2 ^ wOut) ^ lenOut =
      packedWord wOut lenOut Psum % (2 ^ wOut) ^ lenOut :=
    hmod.trans (eval_prefix wOut lenOut Psum)
  exact hmod2.trans (Nat.mod_eq_of_lt (word_bound (2 ^ wOut) lenOut _ (Nat.two_pow_pos wOut) hcoeff_lt))


-- 7. Stage 2 -> Stage 3 SWAR word helpers (fastOnes, allLe, bitMul, doubleStride, foldPQ)
def fastOnesAux (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0
    else if n == 1 then 1
    else
      let k := n / 2
      forceN (fastOnesAux w fuel k) fun half =>
      let evenPart := half + (half <<< (w * k))
      if n % 2 == 0 then evenPart
      else evenPart + (1 <<< (w * (2 * k)))


def fastOnes (w n : ℕ) : ℕ := fastOnesAux w (Nat.log2 n + 2) n


theorem fastOnesAux_eq (w : ℕ) : ∀ fuel n, n ≤ 2 ^ fuel → fastOnesAux w (fuel + 1) n = word (2 ^ w) n (fun _ => 1)
  | 0, n, hn => by
    have h1 : n ≤ 1 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [fastOnesAux, word]
  | fuel + 1, n, hn => by
    unfold fastOnesAux
    split_ifs with h0 h1 hmod
    · have := beq_iff_eq.mp h0; subst this; simp [word]
    · have := beq_iff_eq.mp h1; subst this; simp [word]
    · rw [forceN_eq]
      have hk : n / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      rw [fastOnesAux_eq w fuel (n / 2) hk]
      have h2k : n / 2 + n / 2 = n := by have := beq_iff_eq.mp hmod; omega
      rw [Nat.shiftLeft_eq]
      have hsp := word_split (2 ^ w) (n / 2) (n / 2) (fun _ => 1)
      rw [h2k, ← pow_mul] at hsp
      rw [hsp]; ring
    · rw [forceN_eq]
      have hk : n / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      rw [fastOnesAux_eq w fuel (n / 2) hk]
      have hmod1 : n % 2 ≠ 0 := fun hm => hmod (beq_iff_eq.mpr hm)
      have h2k1 : n / 2 + n / 2 + 1 = n := by omega
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
      have hsp1 := word_split (2 ^ w) (n / 2 + n / 2) 1 (fun _ => 1)
      have hsp2 := word_split (2 ^ w) (n / 2) (n / 2) (fun _ => 1)
      rw [h2k1, hsp2, show word (2 ^ w) 1 (fun _ => 1) = 1 by simp [word], mul_one, ← pow_mul, ← pow_mul] at hsp1
      rw [show w * (2 * (n / 2)) = w * (n / 2 + n / 2) by ring, hsp1]
      ring


theorem fastOnes_eq (w n : ℕ) : fastOnes w n = word (2 ^ w) n (fun _ => 1) := by
  unfold fastOnes
  apply fastOnesAux_eq
  exact (lt_two_pow_log2_succ n).le


def allLe (w n A B : ℕ) : Bool :=
  let H := fastOnes w n * (2 ^ (w - 1))
  ((H + B - A) &&& H) == H


private lemma nat_one_and_eq_mod_two (x : ℕ) : 1 &&& x = x % 2 := by
  rw [Nat.and_comm, Nat.and_one_is_mod]


theorem allLe_of_true (w n A B : ℕ) (hw : 1 ≤ w)
    (hA : A < 2 ^ (w * n)) (hB : B < 2 ^ (w * n))
    (hAlanes : ∀ i < n, lane w i A < 2 ^ (w - 1))
    (hBlanes : ∀ i < n, lane w i B < 2 ^ (w - 1))
    (hok : allLe w n A B = true) :
    ∀ i < n, lane w i A ≤ lane w i B := by
  have hb : 0 < 2 ^ w := Nat.two_pow_pos w
  have hwpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hw, Nat.pow_succ']
  have hAeq : A = word (2 ^ w) n (fun i => lane w i A) := (word_eq_of_lt w n A hA).symm
  have hBeq : B = word (2 ^ w) n (fun i => lane w i B) := (word_eq_of_lt w n B hB).symm
  have hHeq : fastOnes w n * 2 ^ (w - 1) = word (2 ^ w) n (fun _ => 2 ^ (w - 1)) := by
    rw [fastOnes_eq]
    simp only [word, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl; intro _ _; ring
  have hadd : fastOnes w n * 2 ^ (w - 1) + B = word (2 ^ w) n (fun i => 2 ^ (w - 1) + lane w i B) := by
    conv_lhs => rw [hHeq, hBeq]
    exact word_add _ _ _ _
  have hle_lane : ∀ i < n, lane w i A ≤ 2 ^ (w - 1) + lane w i B := fun i hi => by
    exact (hAlanes i hi).le.trans (Nat.le_add_right _ _)
  have hsub : fastOnes w n * 2 ^ (w - 1) + B - A = word (2 ^ w) n (fun i => 2 ^ (w - 1) + lane w i B - lane w i A) := by
    conv_lhs => rw [hadd, hAeq]
    exact word_sub _ _ _ _ hle_lane
  have hcap : ∀ i < n, 2 ^ (w - 1) + lane w i B - lane w i A < 2 ^ w := fun i hi => by
    have := hBlanes i hi
    omega
  unfold allLe at hok
  dsimp only at hok
  rw [beq_iff_eq] at hok
  intro i hi
  have hbit := congrArg (fun z : ℕ => z.testBit (w * i + (w - 1))) hok
  simp only [Nat.testBit_and] at hbit
  have hbit_word : ∀ (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ w) →
      (word (2 ^ w) n f).testBit (w * i + (w - 1)) = (f i).testBit (w - 1) := by
    intro f hf
    have ht1 : (word (2 ^ w) n f) / 2 ^ (w * i) = word (2 ^ w) (n - i) (fun j => f (i + j)) := by
      have hd := (word_mod_div (2 ^ w) i n f hb hf hi.le).2
      rw [← pow_mul] at hd; exact hd
    have hw_sp : word (2 ^ w) (n - i) (fun j => f (i + j)) =
        f i + 2 ^ w * word (2 ^ w) (n - (i + 1)) (fun j => f (i + 1 + j)) := by
      have hm : n - i = 1 + (n - (i + 1)) := by omega
      conv_lhs => rw [hm, word_split]
      simp [word, pow_one, add_assoc]
    have hlt_fi := hf i hi
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, ht1, hw_sp,
      nat_one_and_eq_mod_two]
    have hdiv_w : (f i + 2 ^ w * word (2 ^ w) (n - (i + 1)) (fun j => f (i + 1 + j))) / 2 ^ (w - 1) =
        f i / 2 ^ (w - 1) + 2 * word (2 ^ w) (n - (i + 1)) (fun j => f (i + 1 + j)) := by
      rw [h2w, mul_comm 2 (2 ^ (w - 1)), mul_assoc (2 ^ (w - 1)), Nat.add_mul_div_left _ _ hwpos]
    rw [hdiv_w, Nat.add_mul_mod_self_left]
  have hH_bit : (fastOnes w n * 2 ^ (w - 1)).testBit (w * i + (w - 1)) = true := by
    rw [hHeq, hbit_word _ (fun _ _ => by omega)]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_self hwpos]
  rw [hH_bit, hsub, hbit_word _ hcap] at hbit
  simp only [Bool.and_true] at hbit
  by_contra hgt
  have hlt : 2 ^ (w - 1) + lane w i B - lane w i A < 2 ^ (w - 1) := by omega
  have hzero : (2 ^ (w - 1) + lane w i B - lane w i A) / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt hlt
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hzero] at hbit


-- Stride-doubling and general O(log n) SWAR widen (wIn -> wOut)
def repeatStride : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, step, v => forceN v fun v => repeatStride d (2 * step) (v + (v <<< step))


theorem repeatStride_eq (d step v : ℕ) :
    repeatStride d step v = v * ∑ j ∈ Finset.range (2 ^ d), 2 ^ (j * step) := by
  induction d generalizing step v with
  | zero => simp [repeatStride]
  | succ d ih =>
    rw [repeatStride, forceN_eq, ih (2 * step) (v + (v <<< step)), Nat.shiftLeft_eq]
    have hv : v + v * 2 ^ step = v * (1 + 2 ^ step) := by ring
    rw [hv, mul_assoc]
    congr 1
    rw [Nat.pow_succ, sum_range_mul_eq (2 ^ d) 2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero]
    rw [show (j * 2 + 1) * step = j * (2 * step) + step by ring,
      show j * 2 * step = j * (2 * step) by ring, pow_add]
    ring


private lemma word_testBit (W n : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 2 ^ W) (t : ℕ) :
    (word (2 ^ W) n g).testBit t = if t < W * n then (g (t / W)).testBit (t % W) else false := by
  have hb : 0 < 2 ^ W := Nat.two_pow_pos W
  by_cases hW0 : W = 0
  · subst hW0
    have hgz : ∀ i < n, g i = 0 := fun i hi => by simpa using hg i hi
    have hwz : word (2 ^ 0) n g = 0 := by
      rw [word_congr _ _ _ _ hgz]
      simp [word]
    have hwz' : word 1 n g = 0 := by simpa using hwz
    simp [hwz']
  · have hW : 0 < W := Nat.pos_of_ne_zero hW0
    by_cases ht : t < W * n
    · rw [ite_pos ht]
      have hi : t / W < n := (Nat.div_lt_iff_lt_mul hW).mpr (by rw [Nat.mul_comm]; exact ht)
      have htr : t % W < W := Nat.mod_lt t hW
      have hd := (word_mod_div (2 ^ W) (t / W) n g hb hg hi.le).2
      rw [← pow_mul] at hd
      have hsp : word (2 ^ W) (n - t / W) (fun j => g (t / W + j)) =
          g (t / W) + 2 ^ W * word (2 ^ W) (n - (t / W + 1)) (fun j => g (t / W + 1 + j)) := by
        have hm1 : n - t / W = 1 + (n - (t / W + 1)) := by omega
        conv_lhs => rw [hm1, word_split]
        simp [word, pow_one, add_assoc]
      have htb : t = W * (t / W) + t % W := (Nat.div_add_mod t W).symm
      conv_lhs => rw [htb]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, hd, hsp,
        nat_one_and_eq_mod_two]
      have h2W : 2 ^ W = 2 ^ (t % W) * 2 ^ (W - t % W) := by rw [← pow_add, Nat.add_sub_of_le htr.le]
      have hp1 : 0 < 2 ^ (t % W) := Nat.two_pow_pos _
      have hdiv : (g (t / W) + 2 ^ W * word (2 ^ W) (n - (t / W + 1)) (fun j => g (t / W + 1 + j))) / 2 ^ (t % W) =
          g (t / W) / 2 ^ (t % W) + 2 ^ (W - t % W) * word (2 ^ W) (n - (t / W + 1)) (fun j => g (t / W + 1 + j)) := by
        rw [h2W, mul_assoc, Nat.add_mul_div_left _ _ hp1]
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (W - t % W) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨k2, hk2⟩
      rw [hk2, mul_assoc, Nat.add_mul_mod_self_left]
    · rw [ite_neg ht]
      have hbd : word (2 ^ W) n g < 2 ^ t := (word_bound (2 ^ W) n g hb hg).trans_le
        (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt ht))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hbd]


private lemma word_land_mask (W n : ℕ) (f m : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) (hm : ∀ i < n, m i = 0 ∨ m i = 2 ^ W - 1) :
    word (2 ^ W) n f &&& word (2 ^ W) n m = word (2 ^ W) n (fun i => if m i = 0 then 0 else f i) := by
  have hb : 0 < 2 ^ W := Nat.two_pow_pos W
  have hmc : ∀ i < n, m i < 2 ^ W := fun i hi => by rcases hm i hi with h | h <;> omega
  have hcc : ∀ i < n, (if m i = 0 then 0 else f i) < 2 ^ W := fun i hi => by split_ifs <;> [exact hb; exact hf i hi]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_and]
  rw [word_testBit W n f hf t, word_testBit W n m hmc t, word_testBit W n _ hcc t]
  by_cases ht : t < W * n
  · rw [ite_pos ht, ite_pos ht, ite_pos ht]
    have hW : 0 < W := by by_contra h0; simp [show W = 0 by omega] at ht
    rcases hm (t / W) ((Nat.div_lt_iff_lt_mul hW).mpr (by rw [Nat.mul_comm]; exact ht)) with hz | hones
    · simp [hz]
    · have htr : t % W < W := Nat.mod_lt t hW
      have hne0 : 2 ^ W - 1 ≠ 0 := by have := Nat.one_lt_two_pow (Nat.ne_of_gt hW); omega
      simp [hones, hne0, Nat.testBit_two_pow_sub_one, htr]
  · rw [ite_neg ht, ite_neg ht, ite_neg ht]
    simp


def bitSelMask (W k b N : ℕ) : ℕ :=
  let sh := W * 2 ^ b
  let seed := ((1 <<< sh) - 1) <<< sh
  let full := repeatStride (k - 1 - b) (2 * sh) seed
  Nat.land full ((1 <<< (W * N)) - 1)


theorem bitSelMask_eq (W k b N : ℕ) (hb : b < k) (hN : N ≤ 2 ^ k) :
    bitSelMask W k b N = word (2 ^ W) N (fun i => if i.testBit b then 2 ^ W - 1 else 0) := by
  unfold bitSelMask
  dsimp only
  rw [repeatStride_eq]
  simp only [Nat.shiftLeft_eq, one_mul]
  have hseed : (2 ^ (W * 2 ^ b) - 1) * 2 ^ (W * 2 ^ b) =
      word (2 ^ W) (2 ^ (b + 1)) (fun s => if s.testBit b then 2 ^ W - 1 else 0) := by
    rw [Nat.pow_succ', two_mul (2 ^ b), word_split (2 ^ W) (2 ^ b) (2 ^ b)]
    have hw0 : word (2 ^ W) (2 ^ b) (fun s => if s.testBit b then 2 ^ W - 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro s hs
      have hs' := Finset.mem_range.mp hs
      have hbit : s.testBit b = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hs']
      simp [hbit]
    have hw1 : word (2 ^ W) (2 ^ b) (fun s => if (2 ^ b + s).testBit b then 2 ^ W - 1 else 0) =
        2 ^ (W * 2 ^ b) - 1 := by
      have hc : word (2 ^ W) (2 ^ b) (fun _ => 2 ^ W - 1) = 2 ^ (W * 2 ^ b) - 1 := by
        have hsum : word (2 ^ W) (2 ^ b) (fun _ => 2 ^ W - 1) + 1 = 2 ^ (W * 2 ^ b) := by
          rw [pow_mul]
          induction (2 ^ b) with
          | zero => simp [word]
          | succ m ih =>
            simp only [word, Finset.sum_range_succ, pow_succ'] at ih ⊢
            have hp := Nat.two_pow_pos W
            have h1 : (2 ^ W - 1) * (2 ^ W) ^ m + (2 ^ W) ^ m = 2 ^ W * (2 ^ W) ^ m := by
              cases hpw : 2 ^ W with
              | zero => simp [hpw] at hp
              | succ k => simp [Nat.succ_mul]
            linarith only [ih, h1]
        omega
      rw [← hc]
      apply word_congr; intro s hs
      have hbit : (2 ^ b + s).testBit b = true := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_left, Nat.div_eq_of_lt hs]
      simp [hbit]
    rw [hw0, hw1, zero_add, ← pow_mul, mul_comm]
  rw [hseed]
  have hfull : (word (2 ^ W) (2 ^ (b + 1)) fun s => if s.testBit b then 2 ^ W - 1 else 0) *
      ∑ j ∈ Finset.range (2 ^ (k - 1 - b)), 2 ^ (j * (2 * (W * 2 ^ b))) =
      word (2 ^ W) (2 ^ k) (fun i => if i.testBit b then 2 ^ W - 1 else 0) := by
    have hk : 2 ^ k = 2 ^ (k - 1 - b) * 2 ^ (b + 1) := by
      rw [← pow_add, show k - 1 - b + (b + 1) = k by omega]
    rw [hk]
    clear hk
    induction (2 ^ (k - 1 - b)) with
    | zero => simp [word]
    | succ c ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul,
        word_split (2 ^ W) (c * 2 ^ (b + 1)) (2 ^ (b + 1))]
      congr 1
      rw [← pow_mul, show W * (c * 2 ^ (b + 1)) = c * (2 * (W * 2 ^ b)) by rw [Nat.pow_succ']; ring]
      rw [mul_comm _ (2 ^ _)]
      congr 1
      apply word_congr; intro s hs
      have hadd : (c * 2 ^ (b + 1) + s).testBit b = s.testBit b := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, nat_one_and_eq_mod_two, Nat.pow_succ']
        rw [show c * (2 * 2 ^ b) + s = s + (2 * c) * 2 ^ b by ring,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
            Nat.add_mul_mod_self_left]
      simp [hadd]
  rw [hfull]
  have hN_split : word (2 ^ W) (2 ^ k) (fun i => if i.testBit b then 2 ^ W - 1 else 0) =
      word (2 ^ W) N (fun i => if i.testBit b then 2 ^ W - 1 else 0) +
      2 ^ (W * N) * word (2 ^ W) (2 ^ k - N) (fun j => if (N + j).testBit b then 2 ^ W - 1 else 0) := by
    have heq : N + (2 ^ k - N) = 2 ^ k := Nat.add_sub_of_le hN
    conv_lhs => rw [← heq]
    simpa [pow_mul] using word_split (2 ^ W) N (2 ^ k - N) (fun i => if i.testBit b then 2 ^ W - 1 else 0)
  rw [nat_land_eq_and, Nat.and_two_pow_sub_one_eq_mod, hN_split, Nat.mul_comm (2 ^ (W * N)), Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  rw [pow_mul]
  exact word_bound (2 ^ W) N _ (Nat.two_pow_pos W) (fun _ _ => by have := Nat.two_pow_pos W; split_ifs <;> omega)


def bitMulAux (W k N z : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc =>
    let term := (Nat.land z (bitSelMask W k b N)) <<< b
    forceN (acc + term) fun acc' =>
    bitMulAux W k N z b acc'


def bitMul (W k N z : ℕ) : ℕ := bitMulAux W k N z k 0


private lemma sum_testBit_range (k i : ℕ) (hi : i < 2 ^ k) :
    (∑ b ∈ Finset.range k, if i.testBit b then 2 ^ b else 0) = i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst this; simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hlt : i / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hi; omega
    have hsub : (∑ b ∈ Finset.range k, if i.testBit (b + 1) then 2 ^ (b + 1) else 0) =
        2 * ∑ b ∈ Finset.range k, if (i / 2).testBit b then 2 ^ b else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      have htb : i.testBit (b + 1) = (i / 2).testBit b := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [htb, Nat.pow_succ']
      split_ifs <;> ring
    have h0 : (if i.testBit 0 then 2 ^ 0 else 0) = i % 2 := by
      simp [Nat.testBit]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
    rw [hsub, ih (i / 2) hlt, h0]
    omega


theorem bitMul_eq (W k N z : ℕ) (f : ℕ → ℕ) (hN : N ≤ 2 ^ k)
    (hf : ∀ i < N, f i < 2 ^ W) (hz : z = word (2 ^ W) N f) :
    bitMul W k N z = word (2 ^ W) N (fun i => i * f i) := by
  have hinv : ∀ m ≤ k,
      bitMulAux W k N z m (word (2 ^ W) N (fun i => (∑ b ∈ Finset.Ico m k, if i.testBit b then 2 ^ b else 0) * f i)) =
        word (2 ^ W) N (fun i => i * f i) := by
    intro m hm
    induction m with
    | zero =>
      simp only [bitMulAux, Nat.Ico_zero_eq_range]
      apply word_congr; intro i hi
      rw [sum_testBit_range k i (hi.trans_le hN)]
    | succ m ih =>
      unfold bitMulAux
      rw [forceN_eq]
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hmask : Nat.land z (bitSelMask W k m N) =
          word (2 ^ W) N (fun i => if i.testBit m then f i else 0) := by
        rw [hz, bitSelMask_eq W k m N hm_lt hN, nat_land_eq_and, word_land_mask W N f _ hf]
        · apply word_congr; intro i hi
          have hfi := hf i hi
          by_cases ht : i.testBit m <;> by_cases hW : 2 ^ W - 1 = 0 <;> simp [ht, hW]; omega
        · intro i _; by_cases ht : i.testBit m <;> simp [ht]
      have hshift : (Nat.land z (bitSelMask W k m N)) <<< m =
          word (2 ^ W) N (fun i => (if i.testBit m then 2 ^ m else 0) * f i) := by
        rw [hmask, Nat.shiftLeft_eq, word, word, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> ring
      rw [hshift, word_add]
      have hcomb : word (2 ^ W) N (fun i =>
            (∑ b ∈ Finset.Ico (m + 1) k, if i.testBit b then 2 ^ b else 0) * f i +
            (if i.testBit m then 2 ^ m else 0) * f i) =
          word (2 ^ W) N (fun i => (∑ b ∈ Finset.Ico m k, if i.testBit b then 2 ^ b else 0) * f i) := by
        apply word_congr; intro i _
        rw [← add_mul, add_comm]
        congr 1
        exact (Finset.sum_eq_sum_Ico_succ_bot hm_lt (fun b => if i.testBit b then 2 ^ b else 0)).symm
      rw [hcomb]
      exact ih (Nat.le_of_succ_le hm)
  unfold bitMul
  have hzero : (0 : ℕ) = word (2 ^ W) N (fun i => (∑ b ∈ Finset.Ico k k, if i.testBit b then 2 ^ b else 0) * f i) := by
    simp [word]
  rw [hzero]
  exact hinv k le_rfl


def widenStep (wIn wOut k m z : ℕ) : ℕ :=
  let bIn := wIn * 2 ^ m
  let pStep := 2 * (wOut * 2 ^ m)
  let cnt := k - 1 - m
  forceN (repeatStride cnt pStep ((1 <<< bIn) - 1)) fun m0 =>
  forceN z fun z =>
  Nat.land z m0 + ((Nat.land z (m0 <<< bIn)) <<< ((wOut - wIn) * 2 ^ m))


def widenLoop (wIn wOut k : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | m + 1, z => widenLoop wIn wOut k m (widenStep wIn wOut k m z)


def widenWord (wIn wOut k z : ℕ) : ℕ := widenLoop wIn wOut k k z


def posAtWiden (wIn wOut m j : ℕ) : ℕ :=
  wIn * (j % 2 ^ m) + wOut * (j / 2 ^ m) * 2 ^ m


theorem widenWord_eq (wIn wOut k z : ℕ) (f : ℕ → ℕ) (hw : wIn ≤ wOut)
    (hf : ∀ j < 2 ^ k, f j < 2 ^ wIn) (hz : z = word (2 ^ wIn) (2 ^ k) f) :
    widenWord wIn wOut k z = word (2 ^ wOut) (2 ^ k) f := by
  have hinv : ∀ m ≤ k,
      widenLoop wIn wOut k m (∑ j ∈ Finset.range (2 ^ k), f j * 2 ^ (posAtWiden wIn wOut m j)) =
        word (2 ^ wOut) (2 ^ k) f := by
    intro m hm
    induction m with
    | zero =>
      simp only [widenLoop, word]
      apply Finset.sum_congr rfl; intro j _
      simp only [posAtWiden, pow_zero, Nat.mod_one, Nat.div_one, mul_zero, zero_add, mul_one, ← pow_mul]
    | succ m ih =>
      rw [widenLoop]
      have hmle : m ≤ k := Nat.le_of_succ_le hm
      have hstep : widenStep wIn wOut k m (∑ j ∈ Finset.range (2 ^ k), f j * 2 ^ (posAtWiden wIn wOut (m + 1) j)) =
          ∑ j ∈ Finset.range (2 ^ k), f j * 2 ^ (posAtWiden wIn wOut m j) := by
        let B := wIn * 2 ^ m
        let Bout := wOut * 2 ^ m
        let P := 2 * Bout
        let C := 2 ^ (k - 1 - m)
        have hBP : 2 * B ≤ P := by simp only [B, Bout, P]; nlinarith [Nat.two_pow_pos m]
        have hk : 2 ^ k = C * (2 * 2 ^ m) := by
          rw [← Nat.pow_succ', ← pow_add, show k - 1 - m + (m + 1) = k by omega]
        let L : ℕ → ℕ := fun r => ∑ s ∈ Finset.range (2 ^ m), f (r * 2 ^ (m + 1) + s) * 2 ^ (wIn * s)
        let H : ℕ → ℕ := fun r => ∑ s ∈ Finset.range (2 ^ m), f (r * 2 ^ (m + 1) + 2 ^ m + s) * 2 ^ (wIn * s)
        have hL_lt : ∀ r < C, L r < 2 ^ B := fun r hr => by
          simpa [L, word, B, pow_mul] using word_bound (2 ^ wIn) (2 ^ m) (fun s => f (r * 2 ^ (m + 1) + s))
            (Nat.two_pow_pos wIn) (fun s hs => hf _ (by
              have hle := Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.succ_le_of_lt hr)
              rw [Nat.pow_succ'] at hle ⊢
              rw [← hk, Nat.succ_mul] at hle
              omega))
        have hH_lt : ∀ r < C, H r < 2 ^ B := fun r hr => by
          simpa [H, word, B, pow_mul] using word_bound (2 ^ wIn) (2 ^ m) (fun s => f (r * 2 ^ (m + 1) + 2 ^ m + s))
            (Nat.two_pow_pos wIn) (fun s hs => hf _ (by
              have hle := Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.succ_le_of_lt hr)
              rw [Nat.pow_succ'] at hle ⊢
              rw [← hk, Nat.succ_mul] at hle
              omega))
        have hz_word : (∑ j ∈ Finset.range (2 ^ k), f j * 2 ^ (posAtWiden wIn wOut (m + 1) j)) =
            word (2 ^ P) C (fun r => L r + H r * 2 ^ B) := by
          rw [hk, show C * (2 * 2 ^ m) = C * 2 ^ (m + 1) by rw [Nat.pow_succ']]
          rw [sum_range_mul_eq C (2 ^ (m + 1))]
          simp only [word]
          apply Finset.sum_congr rfl; intro r _
          rw [Nat.pow_succ', sum_range_mul_eq 2 (2 ^ m), Finset.sum_range_succ, Finset.sum_range_one]
          simp only [zero_mul, zero_add, one_mul, L, H]
          rw [add_mul]
          simp only [Finset.sum_mul]
          congr 1
          · apply Finset.sum_congr rfl; intro s hs
            have hs' := Finset.mem_range.mp hs
            have h2m : 2 ^ m ≤ 2 * 2 ^ m := by omega
            have h2s1 : s < 2 * 2 ^ m := lt_of_lt_of_le hs' h2m
            have h2s2 : s < 2 ^ (m + 1) := by rw [Nat.pow_succ']; exact h2s1
            have hd : (r * (2 * 2 ^ m) + s) / 2 ^ (m + 1) = r := by
              rw [Nat.pow_succ', add_comm (r * (2 * 2 ^ m)), Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt h2s1, zero_add]
            have hmd : (r * (2 * 2 ^ m) + s) % 2 ^ (m + 1) = s := by
              rw [Nat.pow_succ', Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt h2s1]
            simp only [posAtWiden]
            rw [hd, hmd]
            simp only [Nat.pow_succ']
            rw [show wIn * s + wOut * r * (2 * 2 ^ m) = wIn * s + P * r by simp [P, Bout]; ring, pow_add, pow_mul]
            ring
          · apply Finset.sum_congr rfl; intro s hs
            have hs' := Finset.mem_range.mp hs
            have h2s1 : 2 ^ m + s < 2 * 2 ^ m := by omega
            have hd : (r * (2 * 2 ^ m) + (2 ^ m + s)) / 2 ^ (m + 1) = r := by
              rw [Nat.pow_succ', add_comm (r * (2 * 2 ^ m)), Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt h2s1, zero_add]
            have hmd : (r * (2 * 2 ^ m) + (2 ^ m + s)) % 2 ^ (m + 1) = 2 ^ m + s := by
              rw [Nat.pow_succ', Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt h2s1]
            simp only [posAtWiden]
            rw [hd, hmd]
            simp only [Nat.pow_succ']
            rw [show wIn * (2 ^ m + s) + wOut * r * (2 * 2 ^ m) = wIn * s + B + P * r by simp [B, P, Bout]; ring,
              pow_add, pow_add, pow_mul]
            ring
        have hdst_word : (∑ j ∈ Finset.range (2 ^ k), f j * 2 ^ (posAtWiden wIn wOut m j)) =
            word (2 ^ P) C (fun r => L r + H r * 2 ^ Bout) := by
          rw [hk, show C * (2 * 2 ^ m) = C * 2 ^ (m + 1) by rw [Nat.pow_succ']]
          rw [sum_range_mul_eq C (2 ^ (m + 1))]
          simp only [word]
          apply Finset.sum_congr rfl; intro r _
          rw [Nat.pow_succ', sum_range_mul_eq 2 (2 ^ m), Finset.sum_range_succ, Finset.sum_range_one]
          simp only [zero_mul, zero_add, one_mul, L, H]
          rw [add_mul]
          simp only [Finset.sum_mul]
          congr 1
          · apply Finset.sum_congr rfl; intro s hs
            have hs' := Finset.mem_range.mp hs
            have hd : (r * (2 * 2 ^ m) + s) / 2 ^ m = 2 * r := by
              rw [show r * (2 * 2 ^ m) + s = s + (2 * r) * 2 ^ m by ring,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hs', zero_add]
            have hmd : (r * (2 * 2 ^ m) + s) % 2 ^ m = s := by
              rw [show r * (2 * 2 ^ m) + s = (2 * r) * 2 ^ m + s by ring,
                Nat.mul_comm (2 * r), Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
            simp only [posAtWiden, hd, hmd, ← pow_mul]
            rw [show wIn * s + wOut * (2 * r) * 2 ^ m = wIn * s + P * r by simp [P, Bout]; ring, pow_add, pow_mul]
            ring
          · apply Finset.sum_congr rfl; intro s hs
            have hs' := Finset.mem_range.mp hs
            have hd : (r * (2 * 2 ^ m) + (2 ^ m + s)) / 2 ^ m = 2 * r + 1 := by
              rw [show r * (2 * 2 ^ m) + (2 ^ m + s) = s + (2 * r + 1) * 2 ^ m by ring,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hs', zero_add]
            have hmd : (r * (2 * 2 ^ m) + (2 ^ m + s)) % 2 ^ m = s := by
              rw [show r * (2 * 2 ^ m) + (2 ^ m + s) = (2 * r + 1) * 2 ^ m + s by ring,
                Nat.mul_comm (2 * r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
            simp only [posAtWiden, hd, hmd, ← pow_mul]
            rw [show wIn * s + wOut * (2 * r + 1) * 2 ^ m = wIn * s + Bout + P * r by simp [P, Bout]; ring,
              pow_add, pow_add, pow_mul]
            ring
        unfold widenStep
        rw [forceN_eq, forceN_eq]
        rw [nat_land_eq_and, nat_land_eq_and]
        rw [show wIn * 2 ^ m = B from rfl, show 2 * (wOut * 2 ^ m) = P from rfl]
        rw [hz_word, hdst_word, repeatStride_eq]
        have hm0 : ((1 <<< B) - 1) * ∑ j ∈ Finset.range C, 2 ^ (j * P) =
            word (2 ^ P) C (fun _ => 2 ^ B - 1) := by
          simp only [Nat.shiftLeft_eq, one_mul, word, ← pow_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [mul_comm j P]
        have hm1 : (word (2 ^ P) C fun _ => 2 ^ B - 1) <<< B =
            word (2 ^ P) C (fun _ => (2 ^ B - 1) * 2 ^ B) := by
          simp only [Nat.shiftLeft_eq, word, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hm0, hm1]
        have hLH_lt : ∀ r < C, L r + H r * 2 ^ B < 2 ^ P := fun r hr => by
          have h1 := hL_lt r hr
          have h2 := hH_lt r hr
          have hpow : 2 ^ (2 * B) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hBP
          rw [two_mul, pow_add] at hpow
          nlinarith
        have hM0_lt : (2 ^ B - 1) < 2 ^ P := by
          have hp := Nat.two_pow_pos B
          have : 2 ^ B ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hM1_lt : (2 ^ B - 1) * 2 ^ B < 2 ^ P := by
          have hpow : 2 ^ (2 * B) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hBP
          rw [two_mul, pow_add] at hpow
          have hp := Nat.two_pow_pos B
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hp) hpow
        have hL_ltP : ∀ r < C, L r < 2 ^ P := fun r hr =>
          (hL_lt r hr).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hHB_ltP : ∀ r < C, H r * 2 ^ B < 2 ^ P := fun r hr => by
          have h2 := hH_lt r hr
          have hpow : 2 ^ (2 * B) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hBP
          rw [two_mul, pow_add] at hpow
          nlinarith
        have hpair_bit : ∀ r < C, ∀ u < P,
            (L r + H r * 2 ^ B).testBit u =
              if u < B then (L r).testBit u else if u < 2 * B then (H r).testBit (u - B) else false := by
          intro r hr u hu
          have hword2 : L r + H r * 2 ^ B = word (2 ^ B) 2 (fun idx => if idx = 0 then L r else H r) := by
            simp [word, Finset.sum_range_succ]
          rw [hword2, word_testBit B 2 _ (fun idx hi => by split_ifs <;> [exact hL_lt r hr; exact hH_lt r hr]) u]
          by_cases huB : u < B
          · rw [ite_pos huB, ite_pos (by omega : u < B * 2), Nat.div_eq_of_lt huB, Nat.mod_eq_of_lt huB]; simp
          · rw [ite_neg huB]
            by_cases hu2B : u < 2 * B
            · have hBpos : 0 < B := by omega
              have hdiv1 : u / B = 1 := by
                apply Nat.div_eq_of_lt_le <;> omega
              have hmod1 : u % B = u - B := by
                have := Nat.div_add_mod u B; rw [hdiv1] at this; omega
              rw [ite_pos hu2B, ite_pos (by omega : u < B * 2), hdiv1, hmod1]; simp
            · rw [ite_neg hu2B, ite_neg (by omega : ¬ u < B * 2)]
        have hland0 : word (2 ^ P) C (fun r => L r + H r * 2 ^ B) &&& word (2 ^ P) C (fun _ => 2 ^ B - 1) =
            word (2 ^ P) C L := by
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_and]
          rw [word_testBit P C _ hLH_lt t, word_testBit P C _ (fun _ _ => hM0_lt) t, word_testBit P C L hL_ltP t]
          by_cases ht : t < P * C
          · rw [ite_pos ht, ite_pos ht, ite_pos ht]
            have hPpos : 0 < P := by by_contra h0; simp [show P = 0 by omega] at ht
            have hr : t / P < C := (Nat.div_lt_iff_lt_mul hPpos).mpr (by rw [Nat.mul_comm]; exact ht)
            have hu : t % P < P := Nat.mod_lt t hPpos
            rw [hpair_bit (t / P) hr (t % P) hu]
            by_cases huB : t % P < B
            · simp [huB, Nat.testBit_two_pow_sub_one]
            · have hlr : (L (t / P)).testBit (t % P) = false := testBit_false_of_le (hL_lt _ hr) (by omega)
              simp [huB, Nat.testBit_two_pow_sub_one, hlr]
          · rw [ite_neg ht, ite_neg ht, ite_neg ht]
            simp
        have hland1 : word (2 ^ P) C (fun r => L r + H r * 2 ^ B) &&& word (2 ^ P) C (fun _ => (2 ^ B - 1) * 2 ^ B) =
            word (2 ^ P) C (fun r => H r * 2 ^ B) := by
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_and]
          rw [word_testBit P C _ hLH_lt t, word_testBit P C _ (fun _ _ => hM1_lt) t, word_testBit P C _ hHB_ltP t]
          by_cases ht : t < P * C
          · rw [ite_pos ht, ite_pos ht, ite_pos ht]
            have hPpos : 0 < P := by by_contra h0; simp [show P = 0 by omega] at ht
            have hr : t / P < C := (Nat.div_lt_iff_lt_mul hPpos).mpr (by rw [Nat.mul_comm]; exact ht)
            have hu : t % P < P := Nat.mod_lt t hPpos
            rw [hpair_bit (t / P) hr (t % P) hu]
            have hsh_m : ((2 ^ B - 1) * 2 ^ B).testBit (t % P) =
                if B ≤ t % P then (2 ^ B - 1).testBit (t % P - B) else false := by
              rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              by_cases hle : B ≤ t % P <;> simp [hle]
            have hsh_h : (H (t / P) * 2 ^ B).testBit (t % P) =
                if B ≤ t % P then (H (t / P)).testBit (t % P - B) else false := by
              rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              by_cases hle : B ≤ t % P <;> simp [hle]
            rw [hsh_m, hsh_h]
            by_cases huB : t % P < B
            · have hle : ¬ B ≤ t % P := by omega
              simp [huB, hle]
            · have hle : B ≤ t % P := by omega
              by_cases hu2B : t % P < 2 * B
              · simp [huB, hle, hu2B, Nat.testBit_two_pow_sub_one, show t % P - B < B by omega]
              · have hhr : (H (t / P)).testBit (t % P - B) = false := testBit_false_of_le (hH_lt _ hr) (by omega)
                simp [huB, hle, hu2B, Nat.testBit_two_pow_sub_one, show ¬ t % P - B < B by omega, hhr]
          · rw [ite_neg ht, ite_neg ht, ite_neg ht]
            simp
        rw [hland0, hland1]
        have hsh_H : (word (2 ^ P) C (fun r => H r * 2 ^ B)) <<< ((wOut - wIn) * 2 ^ m) =
            word (2 ^ P) C (fun r => H r * 2 ^ Bout) := by
          simp only [Nat.shiftLeft_eq, word, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _
          have hBout : B + (wOut - wIn) * 2 ^ m = Bout := by
            simp only [B, Bout]; rw [← Nat.add_mul, Nat.add_sub_of_le hw]
          rw [mul_assoc (H r * 2 ^ B), mul_comm ((2 ^ P) ^ r), ← mul_assoc, mul_assoc (H r), ← pow_add, hBout]
        rw [hsh_H, word_add]
      rw [hstep]
      exact ih hmle
  have hinit : (∑ j ∈ Finset.range (2 ^ k), f j * 2 ^ posAtWiden wIn wOut k j) = z := by
    rw [hz, word]
    apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [posAtWiden, Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt hj', mul_zero, zero_mul, add_zero, pow_mul]
  rw [← hinit]
  exact hinv k le_rfl


def doubleStride (w k z : ℕ) : ℕ := widenWord w (2 * w) k z


theorem doubleStride_eq (w k z : ℕ) (f : ℕ → ℕ) (hf : ∀ j < 2 ^ k, f j < 2 ^ w)
    (hz : z = word (2 ^ w) (2 ^ k) f) :
    doubleStride w k z = word (2 ^ (2 * w)) (2 ^ k) f :=
  widenWord_eq w (2 * w) k z f (by omega) hf hz


def foldPQStep (W2 m p q : ℕ) : ℕ × ℕ :=
  let s := 2 ^ m
  let sh := W2 * s
  let mask := (1 <<< sh) - 1
  let pLo := Nat.land p mask
  let pHi := p >>> sh
  let qLo := Nat.land q mask
  let qHi := q >>> sh
  (pLo + pHi, qLo + qHi + s * pHi)


def foldPQLoop (W2 : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, q => (p, q)
  | m + 1, p, q =>
    let pq := foldPQStep W2 m p q
    forceN pq.1 fun p' =>
    forceN pq.2 fun q' =>
    foldPQLoop W2 m p' q'


def foldPQ (w k z : ℕ) : ℕ × ℕ :=
  forceN (doubleStride w k z) fun p0 =>
  foldPQLoop (2 * w) k p0 0


theorem foldPQLoop_eq (W2 k : ℕ) (f : ℕ → ℕ)
    (hP_cap : ∑ j ∈ Finset.range (2 ^ k), f j < 2 ^ W2)
    (hQ_cap : ∑ j ∈ Finset.range (2 ^ k), j * f j < 2 ^ W2) :
    ∀ m ≤ k,
    let p_m := word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - m)), f (q * 2 ^ m + r))
    let q_m := word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - m)), (q * 2 ^ m) * f (q * 2 ^ m + r))
    foldPQLoop W2 m p_m q_m = (∑ j ∈ Finset.range (2 ^ k), f j, ∑ j ∈ Finset.range (2 ^ k), j * f j) := by
  intro m hm
  induction m with
  | zero =>
    simp only [foldPQLoop, Nat.sub_zero, pow_zero, mul_one, word, Finset.range_one, Finset.sum_singleton,
      Nat.add_zero]
  | succ m ih =>
    unfold foldPQLoop
    dsimp only
    rw [forceN_eq, forceN_eq]
    have hmle : m ≤ k := Nat.le_of_succ_le hm
    have hP_lane : ∀ r < 2 ^ (m + 1), (∑ q ∈ Finset.range (2 ^ (k - (m + 1))), f (q * 2 ^ (m + 1) + r)) < 2 ^ W2 := by
      intro r hr
      refine lt_of_le_of_lt ?_ hP_cap
      have hk : 2 ^ k = 2 ^ (k - (m + 1)) * 2 ^ (m + 1) := by rw [← pow_add, Nat.sub_add_cancel hm]
      rw [hk, sum_range_mul_eq]
      rw [Finset.sum_comm]
      exact Finset.single_le_sum (f := fun r' => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), f (q * 2 ^ (m + 1) + r'))
        (fun x _ => Finset.sum_nonneg fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    have hQ_lane : ∀ r < 2 ^ (m + 1), (∑ q ∈ Finset.range (2 ^ (k - (m + 1))), (q * 2 ^ (m + 1)) * f (q * 2 ^ (m + 1) + r)) < 2 ^ W2 := by
      intro r hr
      refine lt_of_le_of_lt ?_ hQ_cap
      have hk : 2 ^ k = 2 ^ (k - (m + 1)) * 2 ^ (m + 1) := by rw [← pow_add, Nat.sub_add_cancel hm]
      rw [hk, sum_range_mul_eq]
      rw [Finset.sum_comm]
      calc (∑ q ∈ Finset.range (2 ^ (k - (m + 1))), (q * 2 ^ (m + 1)) * f (q * 2 ^ (m + 1) + r))
        _ ≤ ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), (q * 2 ^ (m + 1) + r) * f (q * 2 ^ (m + 1) + r) := by
            apply Finset.sum_le_sum; intro q _
            exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ ≤ ∑ r' ∈ Finset.range (2 ^ (m + 1)), ∑ q ∈ Finset.range (2 ^ (k - (m + 1))),
              (q * 2 ^ (m + 1) + r') * f (q * 2 ^ (m + 1) + r') :=
            Finset.single_le_sum
              (f := fun r' => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), (q * 2 ^ (m + 1) + r') * f (q * 2 ^ (m + 1) + r'))
              (fun x _ => Finset.sum_nonneg fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    have hb := Nat.two_pow_pos W2
    have hm1 : 2 ^ m ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have hm2 : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [Nat.pow_succ]; omega
    let Pfun := fun r => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), f (q * 2 ^ (m + 1) + r)
    let Qfun := fun r => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), (q * 2 ^ (m + 1)) * f (q * 2 ^ (m + 1) + r)
    have hp_sp := word_mod_div (2 ^ W2) (2 ^ m) (2 ^ (m + 1)) Pfun hb hP_lane hm1
    have hq_sp := word_mod_div (2 ^ W2) (2 ^ m) (2 ^ (m + 1)) Qfun hb hQ_lane hm1
    rw [← pow_mul, hm2] at hp_sp hq_sp
    have hp_land : Nat.land (word (2 ^ W2) (2 ^ (m + 1)) Pfun) ((1 <<< (W2 * 2 ^ m)) - 1) =
        word (2 ^ W2) (2 ^ m) (fun r => Pfun r) := by
      simp only [nat_land_eq_and, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact hp_sp.1
    have hp_rsh : (word (2 ^ W2) (2 ^ (m + 1)) Pfun) >>> (W2 * 2 ^ m) =
        word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), f (q * 2 ^ (m + 1) + (2 ^ m + r))) := by
      rw [Nat.shiftRight_eq_div_pow]; exact hp_sp.2
    have hq_land : Nat.land (word (2 ^ W2) (2 ^ (m + 1)) Qfun) ((1 <<< (W2 * 2 ^ m)) - 1) =
        word (2 ^ W2) (2 ^ m) (fun r => Qfun r) := by
      simp only [nat_land_eq_and, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact hq_sp.1
    have hq_rsh : (word (2 ^ W2) (2 ^ (m + 1)) Qfun) >>> (W2 * 2 ^ m) =
        word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), (q * 2 ^ (m + 1)) * f (q * 2 ^ (m + 1) + (2 ^ m + r))) := by
      rw [Nat.shiftRight_eq_div_pow]; exact hq_sp.2
    have hnext_p : (foldPQStep W2 m (word (2 ^ W2) (2 ^ (m + 1)) Pfun) (word (2 ^ W2) (2 ^ (m + 1)) Qfun)).1 =
        word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - m)), f (q * 2 ^ m + r)) := by
      simp only [foldPQStep, hp_land, hp_rsh, word_add]
      apply word_congr; intro r _
      dsimp only [Pfun]
      rw [show k - m = (k - (m + 1)) + 1 by omega, Nat.pow_succ 2 (k - (m + 1)), sum_range_mul_eq (2 ^ (k - (m + 1))) 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _
      rw [show q * 2 ^ (m + 1) = q * 2 * 2 ^ m by rw [Nat.pow_succ]; ring,
        show (q * 2 + 1) * 2 ^ m + r = q * 2 * 2 ^ m + (2 ^ m + r) by ring]
    have hnext_q : (foldPQStep W2 m (word (2 ^ W2) (2 ^ (m + 1)) Pfun) (word (2 ^ W2) (2 ^ (m + 1)) Qfun)).2 =
        word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - m)), (q * 2 ^ m) * f (q * 2 ^ m + r)) := by
      simp only [foldPQStep, hq_land, hq_rsh, hp_rsh, word_add]
      have hsc : 2 ^ m * word (2 ^ W2) (2 ^ m) (fun r => ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), f (q * 2 ^ (m + 1) + (2 ^ m + r))) =
          word (2 ^ W2) (2 ^ m) (fun r => 2 ^ m * ∑ q ∈ Finset.range (2 ^ (k - (m + 1))), f (q * 2 ^ (m + 1) + (2 ^ m + r))) := by
        unfold word
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsc, word_add]
      apply word_congr; intro r _
      dsimp only [Qfun]
      rw [show k - m = (k - (m + 1)) + 1 by omega, Nat.pow_succ 2 (k - (m + 1)), sum_range_mul_eq (2 ^ (k - (m + 1))) 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _
      rw [show q * 2 ^ (m + 1) = q * 2 * 2 ^ m by rw [Nat.pow_succ]; ring,
        show (q * 2 + 1) * 2 ^ m + r = q * 2 * 2 ^ m + (2 ^ m + r) by ring]
      ring
    rw [hnext_p, hnext_q]
    exact ih hmle


theorem foldPQ_eq (w k z : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j < 2 ^ k, f j < 2 ^ w)
    (hP_cap : ∑ j ∈ Finset.range (2 ^ k), f j < 2 ^ (2 * w))
    (hQ_cap : ∑ j ∈ Finset.range (2 ^ k), j * f j < 2 ^ (2 * w))
    (hz : z = word (2 ^ w) (2 ^ k) f) :
    foldPQ w k z = (∑ j ∈ Finset.range (2 ^ k), f j, ∑ j ∈ Finset.range (2 ^ k), j * f j) := by
  unfold foldPQ
  rw [forceN_eq, doubleStride_eq w k z f hf hz]
  have hp_eq : word (2 ^ (2 * w)) (2 ^ k) f =
      word (2 ^ (2 * w)) (2 ^ k) (fun r => ∑ q ∈ Finset.range (2 ^ (k - k)), f (q * 2 ^ k + r)) := by
    simp
  have hq_eq : (0 : ℕ) =
      word (2 ^ (2 * w)) (2 ^ k) (fun r => ∑ q ∈ Finset.range (2 ^ (k - k)), (q * 2 ^ k) * f (q * 2 ^ k + r)) := by
    simp [word]
  rw [hp_eq, hq_eq]
  exact foldPQLoop_eq (2 * w) k f hP_cap hQ_cap k le_rfl


def collapsePairs (w M z : ℕ) : ℕ × ℕ :=
  let mask := fastOnes (2 * w) M * (2 ^ w - 1)
  let ev := Nat.land z mask
  let od := Nat.land (z >>> w) mask
  (ev + od, od)


theorem collapsePairs_eq (w M z : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i < 2 * M, g i < 2 ^ w) (hz : z = word (2 ^ w) (2 * M) g) :
    collapsePairs w M z =
      (word (2 ^ (2 * w)) M (fun i => g (2 * i) + g (2 * i + 1)),
       word (2 ^ (2 * w)) M (fun i => g (2 * i + 1))) := by
  unfold collapsePairs
  dsimp only
  have hmask : fastOnes (2 * w) M * (2 ^ w - 1) = word (2 ^ (2 * w)) M (fun _ => 2 ^ w - 1) := by
    rw [fastOnes_eq]
    simp only [word, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl; intro _ _; ring
  have hpair_word : word (2 ^ w) (2 * M) g =
      word (2 ^ (2 * w)) M (fun i => g (2 * i) + 2 ^ w * g (2 * i + 1)) := by
    simp only [word]
    rw [mul_comm 2 M, sum_range_mul_eq M 2]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero, pow_succ, ← pow_mul, ← pow_mul,
      show i * 2 = 2 * i by ring, show w * (2 * i) = 2 * w * i by ring]
    ring
  have hev_lt : ∀ i < M, g (2 * i) + 2 ^ w * g (2 * i + 1) < 2 ^ (2 * w) := fun i hi => by
    have h1 := hg (2 * i) (by omega)
    have h2 := hg (2 * i + 1) (by omega)
    rw [two_mul w, pow_add]; nlinarith
  have hm_lt : ∀ i < M, 2 ^ w - 1 < 2 ^ (2 * w) := fun _ _ => by
    have hp := Nat.two_pow_pos w
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hev_g_lt : ∀ i < M, g (2 * i) < 2 ^ (2 * w) := fun i hi =>
    (hg (2 * i) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hod_g_lt : ∀ i < M, g (2 * i + 1) < 2 ^ (2 * w) := fun i hi =>
    (hg (2 * i + 1) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hev : Nat.land z (fastOnes (2 * w) M * (2 ^ w - 1)) =
      word (2 ^ (2 * w)) M (fun i => g (2 * i)) := by
    rw [hz, hpair_word, hmask, nat_land_eq_and]
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_and]
    rw [word_testBit (2 * w) M _ hev_lt t, word_testBit (2 * w) M _ hm_lt t, word_testBit (2 * w) M _ hev_g_lt t]
    by_cases ht : t < 2 * w * M
    · rw [ite_pos ht, ite_pos ht, ite_pos ht]
      have hwpos : 0 < w := by by_contra h0; simp [show w = 0 by omega] at ht
      have hr : t / (2 * w) < M := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * w)).mpr (by rw [Nat.mul_comm]; exact ht)
      have hu : t % (2 * w) < 2 * w := Nat.mod_lt t (by omega)
      have hpair_bit : (g (2 * (t / (2 * w))) + 2 ^ w * g (2 * (t / (2 * w)) + 1)).testBit (t % (2 * w)) =
          if t % (2 * w) < w then (g (2 * (t / (2 * w)))).testBit (t % (2 * w))
          else (g (2 * (t / (2 * w)) + 1)).testBit (t % (2 * w) - w) := by
        have hw2 : g (2 * (t / (2 * w))) + 2 ^ w * g (2 * (t / (2 * w)) + 1) =
            word (2 ^ w) 2 (fun idx => if idx = 0 then g (2 * (t / (2 * w))) else g (2 * (t / (2 * w)) + 1)) := by
          simp [word, Finset.sum_range_succ]; ring
        rw [hw2, word_testBit w 2 _ (fun idx _ => by split_ifs <;> exact hg _ (by omega)) (t % (2 * w))]
        by_cases huw : t % (2 * w) < w
        · rw [ite_pos huw, ite_pos (by omega : t % (2 * w) < w * 2), Nat.div_eq_of_lt huw, Nat.mod_eq_of_lt huw]; simp
        · have hdiv1 : (t % (2 * w)) / w = 1 := by apply Nat.div_eq_of_lt_le <;> omega
          have hmod1 : (t % (2 * w)) % w = t % (2 * w) - w := by
            have := Nat.div_add_mod (t % (2 * w)) w; rw [hdiv1] at this; omega
          rw [ite_neg huw, ite_pos (by omega : t % (2 * w) < w * 2), hdiv1, hmod1]; simp
      rw [hpair_bit]
      by_cases huw : t % (2 * w) < w
      · simp [huw, Nat.testBit_two_pow_sub_one]
      · have hgr : (g (2 * (t / (2 * w)))).testBit (t % (2 * w)) = false :=
          testBit_false_of_le (hg _ (by omega)) (by omega)
        simp [huw, Nat.testBit_two_pow_sub_one, hgr]
    · rw [ite_neg ht, ite_neg ht, ite_neg ht]
      simp
  have hod : Nat.land (z >>> w) (fastOnes (2 * w) M * (2 ^ w - 1)) =
      word (2 ^ (2 * w)) M (fun i => g (2 * i + 1)) := by
    rw [hz, hmask, Nat.shiftRight_eq_div_pow, nat_land_eq_and]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [word]
    · have hdiv : word (2 ^ w) (2 * M) g / 2 ^ w =
          word (2 ^ w) (2 * M - 1) (fun j => g (1 + j)) := by
        have := (word_mod_div (2 ^ w) 1 (2 * M) g (Nat.two_pow_pos w) hg (by omega)).2
        simpa using this
      have hdiv_pair : word (2 ^ w) (2 * M - 1) (fun j => g (1 + j)) =
          word (2 ^ (2 * w)) M (fun i => g (2 * i + 1) + 2 ^ w * (if i + 1 < M then g (2 * i + 2) else 0)) := by
        have hM1 : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
        rw [hM1, word_split (2 ^ w) (2 * (M - 1)) 1]
        have hM_split : M = (M - 1) + 1 := by omega
        conv_rhs => rw [hM_split]
        rw [word_split (2 ^ (2 * w)) (M - 1) 1]
        congr 1
        · simp only [word]
          rw [mul_comm 2 (M - 1), sum_range_mul_eq (M - 1) 2]
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero, ite_pos (by omega), pow_succ,
            ← pow_mul, ← pow_mul, show 1 + i * 2 = 2 * i + 1 by ring,
            show 1 + (i * 2 + 1) = 2 * i + 2 by ring, show w * (i * 2) = 2 * w * i by ring]
          ring
        · simp only [word, Finset.sum_range_one, add_zero, pow_zero, mul_one]
          rw [ite_neg (by omega), mul_zero, add_zero, show 1 + 2 * (M - 1) = 2 * (M - 1) + 1 by ring,
            ← pow_mul, ← pow_mul, show w * (2 * (M - 1)) = 2 * w * (M - 1) by ring, mul_comm]
      rw [hdiv, hdiv_pair]
      have hrodd_lt : ∀ i < M, g (2 * i + 1) + 2 ^ w * (if i + 1 < M then g (2 * i + 2) else 0) < 2 ^ (2 * w) := fun i hi => by
        have h1 := hg (2 * i + 1) (by omega)
        have h2 : (if i + 1 < M then g (2 * i + 2) else 0) < 2 ^ w := by
          by_cases h : i + 1 < M
          · simpa [h] using hg (2 * i + 2) (by omega)
          · simp [h, Nat.two_pow_pos w]
        rw [two_mul w, pow_add]; nlinarith
      apply Nat.eq_of_testBit_eq; intro t
      simp only [Nat.testBit_and]
      rw [word_testBit (2 * w) M _ hrodd_lt t, word_testBit (2 * w) M _ hm_lt t, word_testBit (2 * w) M _ hod_g_lt t]
      by_cases ht : t < 2 * w * M
      · rw [ite_pos ht, ite_pos ht, ite_pos ht]
        have hwpos : 0 < w := by by_contra h0; simp [show w = 0 by omega] at ht
        have hr : t / (2 * w) < M := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * w)).mpr (by rw [Nat.mul_comm]; exact ht)
        have hu : t % (2 * w) < 2 * w := Nat.mod_lt t (by omega)
        let hi2 := if t / (2 * w) + 1 < M then g (2 * (t / (2 * w)) + 2) else 0
        have hhi2 : hi2 < 2 ^ w := by
          dsimp [hi2]
          by_cases h : t / (2 * w) + 1 < M
          · simpa [h] using hg (2 * (t / (2 * w)) + 2) (by omega)
          · simp [h, Nat.two_pow_pos w]
        have hpair_bit : (g (2 * (t / (2 * w)) + 1) + 2 ^ w * hi2).testBit (t % (2 * w)) =
            if t % (2 * w) < w then (g (2 * (t / (2 * w)) + 1)).testBit (t % (2 * w))
            else hi2.testBit (t % (2 * w) - w) := by
          have hw2 : g (2 * (t / (2 * w)) + 1) + 2 ^ w * hi2 =
              word (2 ^ w) 2 (fun idx => if idx = 0 then g (2 * (t / (2 * w)) + 1) else hi2) := by
            simp [word, Finset.sum_range_succ]; ring
          rw [hw2, word_testBit w 2 _ (fun idx _ => by split_ifs <;> [exact hg _ (by omega); exact hhi2]) (t % (2 * w))]
          by_cases huw : t % (2 * w) < w
          · rw [ite_pos huw, ite_pos (by omega : t % (2 * w) < w * 2), Nat.div_eq_of_lt huw, Nat.mod_eq_of_lt huw]; simp
          · have hdiv1 : (t % (2 * w)) / w = 1 := by apply Nat.div_eq_of_lt_le <;> omega
            have hmod1 : (t % (2 * w)) % w = t % (2 * w) - w := by
              have := Nat.div_add_mod (t % (2 * w)) w; rw [hdiv1] at this; omega
            rw [ite_neg huw, ite_pos (by omega : t % (2 * w) < w * 2), hdiv1, hmod1]; simp
        dsimp only [hi2] at hpair_bit
        rw [hpair_bit]
        by_cases huw : t % (2 * w) < w
        · simp [huw, Nat.testBit_two_pow_sub_one]
        · have hgr : (g (2 * (t / (2 * w)) + 1)).testBit (t % (2 * w)) = false :=
            testBit_false_of_le (hg _ (by omega)) (by omega)
          simp [huw, Nat.testBit_two_pow_sub_one, hgr]
      · rw [ite_neg ht, ite_neg ht, ite_neg ht]
        simp
  rw [hev, hod, word_add]


def prefixSum (W n z : ℕ) : ℕ :=
  Nat.land (z * fastOnes W n) ((1 <<< (W * n)) - 1)


theorem prefixSum_eq (W n z : ℕ) (d : ℕ → ℕ)
    (hcap : ∀ i < n, (∑ j ∈ Finset.range (i + 1), d j) < 2 ^ W)
    (hz : z = word (2 ^ W) n d) :
    prefixSum W n z = word (2 ^ W) n (fun i => ∑ j ∈ Finset.range (i + 1), d j) := by
  unfold prefixSum
  rw [hz, fastOnes_eq, nat_land_eq_and, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  let p : Polynomial ℕ := ∑ i ∈ Finset.range n, Polynomial.C (d i) * Polynomial.X ^ i
  let q : Polynomial ℕ := ∑ i ∈ Finset.range n, Polynomial.X ^ i
  have hp_coeff : ∀ i, p.coeff i = if i < n then d i else 0 := by
    intro i; simp [p]
  have hq_coeff : ∀ i, q.coeff i = if i < n then 1 else 0 := by
    intro i; simp [q]
  have hp_w : word (2 ^ W) n d = packedWord W n p := by
    apply word_congr; intro i hi; simp [hp_coeff i, hi]
  have hq_w : word (2 ^ W) n (fun _ => 1) = packedWord W n q := by
    apply word_congr; intro i hi; simp [hq_coeff i, hi]
  have hpq_coeff : ∀ i < n, (p * q).coeff i = ∑ j ∈ Finset.range (i + 1), d j := by
    intro i hi
    rw [Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b) i]
    apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [hp_coeff j, hq_coeff (i - j), show j < n by omega, show i - j < n by omega]
  have hmul := multiply (p := p) (r := q) (w := W) (n := n) (left := n) (right := n)
    (Or.inl le_rfl) (Or.inl le_rfl) (fun i hi => by rw [hpq_coeff i hi]; exact hcap i hi)
  rw [hp_w, hq_w]
  calc (packedWord W n p * packedWord W n q) % 2 ^ (W * n)
    _ = ((packedWord W n p * packedWord W n q) % (2 ^ W) ^ n) := by rw [pow_mul]
    _ = packedWord W n (p * q) := hmul
    _ = word (2 ^ W) n (fun i => ∑ j ∈ Finset.range (i + 1), d j) :=
        word_congr _ _ _ _ (fun i hi => hpq_coeff i hi)


theorem extractByte27_eq (N l : ℕ) (c0 c1 c2 : ℕ → ℕ) (hl : l < 3)
    (hc0 : ∀ j < N, c0 j < 256) (hc1 : ∀ j < N, c1 j < 256) (hc2 : ∀ j < N, c2 j < 256) :
    Nat.land ((word (2 ^ 27) N (fun j => c0 j + 2 ^ 8 * c1 j + 2 ^ 16 * c2 j)) >>> (8 * l))
        (fastOnes 27 N * 255) =
      word (2 ^ 27) N (fun j => match l with | 0 => c0 j | 1 => c1 j | _ => c2 j) := by
  let rfn : ℕ → ℕ := fun j => match l with | 0 => c0 j | 1 => c1 j | _ => c2 j
  change Nat.land ((word (2 ^ 27) N (fun j => c0 j + 2 ^ 8 * c1 j + 2 ^ 16 * c2 j)) >>> (8 * l))
      (fastOnes 27 N * 255) = word (2 ^ 27) N rfn
  have hpack_lt : ∀ j < N, c0 j + 2 ^ 8 * c1 j + 2 ^ 16 * c2 j < 2 ^ 27 := fun j hj => by
    have := hc0 j hj; have := hc1 j hj; have := hc2 j hj; omega
  have hres_lt : ∀ j < N, rfn j < 2 ^ 27 := fun j hj => by
    dsimp [rfn]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
      [have := hc0 j hj; have := hc1 j hj; have := hc2 j hj] <;> simp only <;> omega
  have hmask_lt : ∀ _j < N, (255 : ℕ) < 2 ^ 27 := fun _ _ => by decide
  have hmask_eq : fastOnes 27 N * 255 = word (2 ^ 27) N (fun _ => 255) := by
    rw [fastOnes_eq]; simp only [word, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl; intro _ _; ring
  rw [nat_land_eq_and, hmask_eq]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  rw [word_testBit 27 N _ hpack_lt (8 * l + t), word_testBit 27 N _ hmask_lt t, word_testBit 27 N _ hres_lt t]
  by_cases ht : t < 27 * N
  · rw [ite_pos ht, ite_pos ht]
    have hj : t / 27 < N := (Nat.div_lt_iff_lt_mul (by decide : 0 < 27)).mpr (by rw [Nat.mul_comm]; exact ht)
    have hb : t % 27 < 27 := Nat.mod_lt t (by decide)
    by_cases hb8 : t % 27 < 8
    · have ht_lt : 8 * l + t < 27 * N := by omega
      have hdiv_eq : (8 * l + t) / 27 = t / 27 := by
        have hdm := Nat.div_add_mod t 27
        rw [show 8 * l + t = (8 * l + t % 27) + 27 * (t / 27) by omega,
          Nat.add_mul_div_left _ _ (by decide : 0 < 27), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod_eq : (8 * l + t) % 27 = 8 * l + t % 27 := by
        have hdm := Nat.div_add_mod t 27
        rw [show 8 * l + t = 27 * (t / 27) + (8 * l + t % 27) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hpack_word : c0 (t / 27) + 2 ^ 8 * c1 (t / 27) + 2 ^ 16 * c2 (t / 27) =
          word (2 ^ 8) 3 (fun idx => match idx with | 0 => c0 (t / 27) | 1 => c1 (t / 27) | _ => c2 (t / 27)) := by
        simp [word, Finset.sum_range_succ]; ring
      have hbytes : ∀ idx < 3, (match idx with | 0 => c0 (t / 27) | 1 => c1 (t / 27) | _ => c2 (t / 27)) < 2 ^ 8 := fun idx hi => by
        rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl <;>
          [have := hc0 _ hj; have := hc1 _ hj; have := hc2 _ hj] <;> simp only <;> omega
      have hm_true : (255 : ℕ).testBit (t % 27) = true := by
        rw [show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]
        simp [hb8]
      rw [ite_pos ht_lt, hdiv_eq, hmod_eq, hm_true, Bool.and_true, hpack_word,
        word_testBit 8 3 _ hbytes (8 * l + t % 27), ite_pos (by omega : 8 * l + t % 27 < 8 * 3)]
      have hdiv8 : (8 * l + t % 27) / 8 = l := by
        rw [add_comm (8 * l), Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hb8, zero_add]
      have hmod8 : (8 * l + t % 27) % 8 = t % 27 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb8]
      rw [hdiv8, hmod8]
      dsimp [rfn]
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl
    · have hm_false : (255 : ℕ).testBit (t % 27) = false := by
        rw [show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]
        simp [hb8]
      have hlt256 : rfn (t / 27) < 2 ^ 8 := by
        dsimp [rfn]
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
          [have := hc0 _ hj; have := hc1 _ hj; have := hc2 _ hj] <;> simp only <;> omega
      have hr_false : (rfn (t / 27)).testBit (t % 27) = false := testBit_false_of_le hlt256 (by omega)
      rw [hm_false, Bool.and_false, hr_false]
  · rw [ite_neg ht, Bool.and_false, ite_neg ht]

end Bridge
end Bmor10797aConv
end
