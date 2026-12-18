import Conjectures.ArxivProblems.BayesSecurity.SearchArithmetic

/- Adapted for Goldbach from Open Math Agents PR 35515 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace BayesSearch

open Turing Computability ComplexityTheory StateTransition BitstringEncoding
open Arxiv.BayesGames

namespace OMA.Helpers

/- ### Exact Rational Dot Product & LP Feasibility Checker (`checkLP`) -/

def ratToTriple (q : ℚ) : (ℕ × ℕ) × ℕ :=
  ((q.num.toNat, (-q.num).toNat), q.den)

theorem isPolyTime_ratToTriple : IsPolyTime ratToTriple :=
  isPolyTime_ofSameEncode ratToTriple (fun _ => rfl)

def fracVal (f : (ℕ × ℕ) × ℕ) : ℚ :=
  (((f.1.1 : ℤ) - (f.1.2 : ℤ)) : ℚ) / (f.2 : ℚ)

theorem fracVal_ratToTriple (q : ℚ) : fracVal (ratToTriple q) = q := by
  simp only [fracVal, ratToTriple]
  have hnum : ((q.num.toNat : ℤ) - ((-q.num).toNat : ℤ)) = q.num := by omega
  have hnum_q : (((q.num.toNat : ℤ) - ((-q.num).toNat : ℤ)) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast hnum
  rw [hnum_q]
  exact Rat.num_div_den q

def rawWeight (q : ℚ) : ℕ :=
  q.num.toNat + (-q.num).toNat + q.den

theorem rawWeight_pos (q : ℚ) : 1 ≤ rawWeight q := by
  have := q.den_pos; dsimp only [rawWeight]; omega

theorem rawWeight_lt_pow (q : ℚ) : rawWeight q < 2 ^ (bitEncode q).length := by
  have hlen : (bitEncode q).length =
      4 * (bitEncode q.num.toNat).length + 2 * (bitEncode (-q.num).toNat).length +
        (bitEncode q.den).length + 3 := by
    change (delimit (delimit (encodeNat q.num.toNat) ++ encodeNat (-q.num).toNat) ++
      encodeNat q.den).length = _
    rw [List.length_append, length_delimit, List.length_append, length_delimit]
    change 2 * (2 * (bitEncode q.num.toNat).length + 1 + (bitEncode (-q.num).toNat).length) + 1 +
      (bitEncode q.den).length = _
    omega
  have hp := lt_two_pow_bitEncode_nat q.num.toNat
  have hn := lt_two_pow_bitEncode_nat (-q.num).toNat
  have hd := lt_two_pow_bitEncode_nat q.den
  have hm1 : 2 ^ (bitEncode q.num.toNat).length ≤
      2 ^ (4 * (bitEncode q.num.toNat).length + 2 * (bitEncode (-q.num).toNat).length +
        (bitEncode q.den).length + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hm2 : 2 ^ (bitEncode (-q.num).toNat).length ≤
      2 ^ (4 * (bitEncode q.num.toNat).length + 2 * (bitEncode (-q.num).toNat).length +
        (bitEncode q.den).length + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hm3 : 2 ^ (bitEncode q.den).length ≤
      2 ^ (4 * (bitEncode q.num.toNat).length + 2 * (bitEncode (-q.num).toNat).length +
        (bitEncode q.den).length + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only [rawWeight]
  rw [hlen, show 4 * (bitEncode q.num.toNat).length + 2 * (bitEncode (-q.num).toNat).length +
    (bitEncode q.den).length + 3 =
    (4 * (bitEncode q.num.toNat).length + 2 * (bitEncode (-q.num).toNat).length +
      (bitEncode q.den).length + 1) + 2 by omega, pow_add]
  omega

def prodWt : List ℚ → ℕ
  | [] => 1
  | q :: qs => rawWeight q * prodWt qs

theorem prodWt_pos : ∀ l : List ℚ, 1 ≤ prodWt l
  | [] => le_rfl
  | q :: qs => Nat.mul_pos (rawWeight_pos q) (prodWt_pos qs)

theorem prodWt_lt_pow : ∀ l : List ℚ, prodWt l < 2 ^ ((bitEncode l).length + 1)
  | [] => by simp [prodWt, bitEncode_list_nil]
  | q :: qs => by
    rw [prodWt, bitEncode_list_cons_len]
    have hq := rawWeight_lt_pow q
    have hqs := prodWt_lt_pow qs
    have hmul := Nat.mul_lt_mul'' hq hqs
    rw [← pow_add] at hmul
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) (by omega))

def fracMulAdd (acc : (ℕ × ℕ) × ℕ) (a b : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  let p := a.1.1 * b.1.1 + a.1.2 * b.1.2
  let n := a.1.1 * b.1.2 + a.1.2 * b.1.1
  let d := a.2 * b.2
  ((acc.1.1 * d + p * acc.2, acc.1.2 * d + n * acc.2), acc.2 * d)

theorem fracMulAdd_val (acc : (ℕ × ℕ) × ℕ) (a b : ℚ) (hD : 0 < acc.2) :
    0 < (fracMulAdd acc (ratToTriple a) (ratToTriple b)).2 ∧
    fracVal (fracMulAdd acc (ratToTriple a) (ratToTriple b)) = fracVal acc + a * b := by
  have hd : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have hD' : 0 < acc.2 * (a.den * b.den) := Nat.mul_pos hD hd
  refine ⟨hD', ?_⟩
  conv_rhs => rw [← fracVal_ratToTriple a, ← fracVal_ratToTriple b]
  simp only [fracVal, fracMulAdd, ratToTriple]
  have hDq : (acc.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  have haq : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp a.den_pos)
  have hbq : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp b.den_pos)
  push_cast
  field_simp [hDq, haq, hbq]
  ring

theorem fracMulAdd_bound (acc : (ℕ × ℕ) × ℕ) (a b : ℚ) :
    let r := fracMulAdd acc (ratToTriple a) (ratToTriple b)
    r.1.1 + r.1.2 + r.2 ≤ (acc.1.1 + acc.1.2 + acc.2) * (rawWeight a * rawWeight b) := by
  dsimp only [fracMulAdd, ratToTriple, rawWeight]
  set P := acc.1.1; set N := acc.1.2; set D := acc.2
  set ap := a.num.toNat; set an := (-a.num).toNat; set ad := a.den
  set bp := b.num.toNat; set bn := (-b.num).toNat; set bd := b.den
  set p := ap * bp + an * bn
  set n := ap * bn + an * bp
  set d := ad * bd
  have h1 : p + n + d ≤ (ap + an + ad) * (bp + bn + bd) := by
    dsimp only [p, n, d]; nlinarith
  have h2 : (P * d + p * D) + (N * d + n * D) + D * d ≤ (P + N + D) * (p + n + d) := by
    have hEq : (P + N + D) * (p + n + d) =
        ((P * d + p * D) + (N * d + n * D) + D * d) + (P * p + P * n + N * p + N * n) := by ring
    omega
  exact le_trans h2 (Nat.mul_le_mul_left _ h1)

theorem isPolyTime_fracMulAdd :
    IsPolyTime (fun x : ((ℕ × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) =>
      fracMulAdd x.1 x.2.1 x.2.2) := by
  have hid : IsPolyTime (id : ((ℕ × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) → _) := isPolyTime_id
  have accP := pt_fst (pt_fst (pt_fst hid))
  have accN := pt_snd (pt_fst (pt_fst hid))
  have accD := pt_snd (pt_fst hid)
  have aP := pt_fst (pt_fst (pt_fst (pt_snd hid)))
  have aN := pt_snd (pt_fst (pt_fst (pt_snd hid)))
  have aD := pt_snd (pt_fst (pt_snd hid))
  have bP := pt_fst (pt_fst (pt_snd (pt_snd hid)))
  have bN := pt_snd (pt_fst (pt_snd (pt_snd hid)))
  have bD := pt_snd (pt_snd (pt_snd hid))
  have hp := pt_add (pt_mul aP bP) (pt_mul aN bN)
  have hn := pt_add (pt_mul aP bN) (pt_mul aN bP)
  have hd := pt_mul aD bD
  have hP' := pt_add (pt_mul accP hd) (pt_mul hp accD)
  have hN' := pt_add (pt_mul accN hd) (pt_mul hn accD)
  have hD' := pt_mul accD hd
  exact isPolyTime_pair (isPolyTime_pair hP' hN') hD'

def dotStep (st : List ℚ × (List ℚ × ((ℕ × ℕ) × ℕ))) :
    List ℚ × (List ℚ × ((ℕ × ℕ) × ℕ)) :=
  let ua := listUncons (0 : ℚ) st.1
  let ub := listUncons (0 : ℚ) st.2.1
  if ua.1 && ub.1 then
    (ua.2.2, (ub.2.2, fracMulAdd st.2.2 (ratToTriple ua.2.1) (ratToTriple ub.2.1)))
  else st

def zipDot : List ℚ → List ℚ → ℚ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + zipDot as bs

theorem zipDot_eq_fin_sum : ∀ (n : ℕ) (xs ys : List ℚ),
    xs.length = n → ys.length = n →
    zipDot xs ys = ∑ j : Fin n, xs[j.val]?.getD 0 * ys[j.val]?.getD 0
  | 0, [], [], _, _ => by simp [zipDot]
  | n + 1, a :: as, b :: bs, hxs, hys => by
    rw [zipDot, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
      Fin.val_succ, List.getElem?_cons_succ]
    rw [zipDot_eq_fin_sum n as bs (by simp at hxs; exact hxs) (by simp at hys; exact hys)]
  | 0, _ :: _, _, hxs, _ => by simp at hxs
  | 0, [], _ :: _, _, hys => by simp at hys
  | _ + 1, [], _, hxs, _ => by simp at hxs
  | _ + 1, _ :: _, [], _, hys => by simp at hys

theorem dotStep_spec : ∀ (k : ℕ) (xs ys : List ℚ) (acc : (ℕ × ℕ) × ℕ),
    let st := dotStep^[k] (xs, (ys, acc))
    (bitEncode st.1).length ≤ (bitEncode xs).length ∧
    (bitEncode st.2.1).length ≤ (bitEncode ys).length ∧
    (st.2.2.1.1 + st.2.2.1.2 + st.2.2.2) * (prodWt st.1 * prodWt st.2.1) ≤
      (acc.1.1 + acc.1.2 + acc.2) * (prodWt xs * prodWt ys) ∧
    (0 < acc.2 → xs.length ≤ k →
      0 < st.2.2.2 ∧ fracVal st.2.2 = fracVal acc + zipDot xs ys)
  | 0, xs, ys, acc => by
    dsimp only
    refine ⟨le_rfl, le_rfl, le_rfl, fun hD hlen => ?_⟩
    cases xs with
    | nil => simp [zipDot, hD]
    | cons _ _ => simp at hlen
  | k + 1, xs, ys, acc => by
    dsimp only
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      simp only [dotStep, listUncons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h := dotStep_spec k [] ys acc
      exact ⟨h.1, h.2.1, h.2.2.1, fun hD _ => h.2.2.2 hD (Nat.zero_le _)⟩
    | cons a as =>
      cases ys with
      | nil =>
        simp only [dotStep, listUncons, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h := dotStep_spec k (a :: as) [] acc
        refine ⟨h.1, h.2.1, h.2.2.1, fun hD _ => ?_⟩
        have hnoop : ∀ m, dotStep^[m] (a :: as, ([], acc)) = (a :: as, ([], acc)) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply]
            simpa [dotStep, listUncons] using ihm
        rw [hnoop k]; simp [zipDot, hD]
      | cons b bs =>
        simp only [dotStep, listUncons, Bool.and_self, ↓reduceIte]
        set acc' := fracMulAdd acc (ratToTriple a) (ratToTriple b)
        obtain ⟨h1, h2, h3, h4⟩ := dotStep_spec k as bs acc'
        refine ⟨le_trans h1 (by rw [bitEncode_list_cons_len]; omega),
          le_trans h2 (by rw [bitEncode_list_cons_len]; omega), ?_, fun hD hlen => ?_⟩
        · have hb := fracMulAdd_bound acc a b
          have hprod : prodWt (a :: as) * prodWt (b :: bs) =
              (rawWeight a * rawWeight b) * (prodWt as * prodWt bs) := by
            simp only [prodWt]; ring
          rw [hprod]
          calc _ ≤ (acc'.1.1 + acc'.1.2 + acc'.2) * (prodWt as * prodWt bs) := h3
            _ ≤ ((acc.1.1 + acc.1.2 + acc.2) * (rawWeight a * rawWeight b)) *
                  (prodWt as * prodWt bs) := Nat.mul_le_mul_right _ hb
            _ = (acc.1.1 + acc.1.2 + acc.2) * ((rawWeight a * rawWeight b) *
                  (prodWt as * prodWt bs)) := by ring
        · obtain ⟨hD', hval'⟩ := fracMulAdd_val acc a b hD
          obtain ⟨hDfin, hvalfin⟩ := h4 hD' (by simp at hlen; omega)
          refine ⟨hDfin, ?_⟩
          rw [hvalfin, hval', zipDot]; ring

def checkRow (p : (List ℚ × ℚ) × List ℚ) : Bool :=
  let acc := (dotStep^[(List.replicate (bitEncode p.1.1).length false).length]
    (p.1.1, (p.2, ((0, 0), 1)))).2.2
  let r := ratToTriple p.1.2
  decide (acc.1.1 * r.2 + r.1.2 * acc.2 ≤ r.1.1 * acc.2 + acc.1.2 * r.2)

theorem checkRow_iff (row : List ℚ) (rhs : ℚ) (y : List ℚ) :
    checkRow ((row, rhs), y) = true ↔ zipDot row y ≤ rhs := by
  dsimp only [checkRow]
  rw [List.length_replicate]
  obtain ⟨hD, hval⟩ := (dotStep_spec (bitEncode row).length row y ((0, 0), 1)).2.2.2
    (by omega) (list_len_le_bitEncode row)
  have hval0 : fracVal ((0, 0), 1) = 0 := by simp [fracVal]
  rw [hval0, zero_add] at hval
  set acc := (dotStep^[(bitEncode row).length] (row, (y, ((0, 0), 1)))).2.2
  rw [decide_eq_true_eq]
  conv_rhs => rw [← hval, ← fracVal_ratToTriple rhs]
  simp only [fracVal, ratToTriple]
  have hDq : (0 : ℚ) < (acc.2 : ℚ) := Nat.cast_pos.mpr hD
  have hrq : (0 : ℚ) < (rhs.den : ℚ) := Nat.cast_pos.mpr rhs.den_pos
  rw [div_le_div_iff₀ hDq hrq]
  constructor
  · intro h
    have hq : ((acc.1.1 * rhs.den + (-rhs.num).toNat * acc.2 : ℕ) : ℚ) ≤
        ((rhs.num.toNat * acc.2 + acc.1.2 * rhs.den : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    linarith
  · intro h
    push_cast at h
    have hq : ((acc.1.1 * rhs.den + (-rhs.num).toNat * acc.2 : ℕ) : ℚ) ≤
        ((rhs.num.toNat * acc.2 + acc.1.2 * rhs.den : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq

theorem isPolyTime_checkRow : IsPolyTime checkRow := by
  have hstep : IsPolyTime dotStep := by
    have hid : IsPolyTime (id : List ℚ × (List ℚ × ((ℕ × ℕ) × ℕ)) → _) := isPolyTime_id
    have hua := isPolyTime_seq (pt_fst hid) (isPolyTime_listUncons (0 : ℚ))
    have hub := isPolyTime_seq (pt_fst (pt_snd hid)) (isPolyTime_listUncons (0 : ℚ))
    have hcond := pt_and (pt_fst hua) (pt_fst hub)
    have ha := isPolyTime_seq (pt_fst (pt_snd hua)) isPolyTime_ratToTriple
    have hb := isPolyTime_seq (pt_fst (pt_snd hub)) isPolyTime_ratToTriple
    have hacc' := isPolyTime_seq (isPolyTime_pair (pt_snd (pt_snd hid)) (isPolyTime_pair ha hb))
      isPolyTime_fracMulAdd
    exact isPolyTime_ite hcond
      (isPolyTime_pair (pt_snd (pt_snd hua)) (isPolyTime_pair (pt_snd (pt_snd hub)) hacc'))
      hid
  have hiter : IsPolyTime (fun q : List Bool × (List ℚ × (List ℚ × ((ℕ × ℕ) × ℕ))) =>
      dotStep^[q.1.length] q.2) := by
    refine isPolyTime_iter dotStep hstep (20 * Polynomial.X + 40)
      (fun u ⟨xs, ys, ((P, N), D)⟩ k _ => ?_)
    set st := dotStep^[k] (xs, (ys, ((P, N), D)))
    obtain ⟨h1, h2, h3, _⟩ := dotStep_spec k xs ys ((P, N), D)
    have h1' : (bitEncode st.1).length ≤ (bitEncode xs).length := h1
    have h2' : (bitEncode st.2.1).length ≤ (bitEncode ys).length := h2
    have hp1 : 1 ≤ prodWt st.1 * prodWt st.2.1 := Nat.mul_pos (prodWt_pos _) (prodWt_pos _)
    have hsum_le : st.2.2.1.1 + st.2.2.1.2 + st.2.2.2 ≤
        (P + N + D) * (prodWt xs * prodWt ys) := by
      calc st.2.2.1.1 + st.2.2.1.2 + st.2.2.2
          ≤ (st.2.2.1.1 + st.2.2.1.2 + st.2.2.2) * (prodWt st.1 * prodWt st.2.1) :=
            Nat.le_mul_of_pos_right _ hp1
        _ ≤ (P + N + D) * (prodWt xs * prodWt ys) := h3
    have hPND_lt : P + N + D < 2 ^ ((bitEncode P).length + (bitEncode N).length +
        (bitEncode D).length + 2) := by
      have hp := lt_two_pow_bitEncode_nat P
      have hn := lt_two_pow_bitEncode_nat N
      have hd := lt_two_pow_bitEncode_nat D
      set E := (bitEncode P).length + (bitEncode N).length + (bitEncode D).length
      have e1 : 2 ^ (bitEncode P).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e2 : 2 ^ (bitEncode N).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e3 : 2 ^ (bitEncode D).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_add]; omega
    have hxy_lt : prodWt xs * prodWt ys < 2 ^ ((bitEncode xs).length + (bitEncode ys).length + 2) := by
      have hmul := Nat.mul_lt_mul'' (prodWt_lt_pow xs) (prodWt_lt_pow ys)
      rw [← pow_add] at hmul
      exact lt_of_lt_of_eq hmul (by congr 1; omega)
    set K := (bitEncode P).length + (bitEncode N).length + (bitEncode D).length +
      (bitEncode xs).length + (bitEncode ys).length + 4
    have htot_lt : st.2.2.1.1 + st.2.2.1.2 + st.2.2.2 < 2 ^ K := by
      have hmul := Nat.mul_lt_mul'' hPND_lt hxy_lt
      rw [← pow_add] at hmul
      exact lt_of_le_of_lt hsum_le (lt_of_lt_of_eq hmul (by congr 1; omega))
    have hbP : (bitEncode st.2.2.1.1).length ≤ K := length_encodeNat_le (by omega)
    have hbN : (bitEncode st.2.2.1.2).length ≤ K := length_encodeNat_le (by omega)
    have hbD : (bitEncode st.2.2.2).length ≤ K := length_encodeNat_le (by omega)
    have hL : (bitEncode (u, (xs, (ys, ((P, N), D))))).length =
        2 * (3 * u.length) + 1 + (2 * (bitEncode xs).length + 1 +
          (2 * (bitEncode ys).length + 1 +
            (2 * (2 * (bitEncode P).length + 1 + (bitEncode N).length) + 1 + (bitEncode D).length))) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
        bitEncode_pair_len, bitEncode_listBool_length]
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 +
          (2 * (2 * (bitEncode st.2.2.1.1).length + 1 + (bitEncode st.2.2.1.2).length) + 1 + (bitEncode st.2.2.2).length)) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2,
        bitEncode_pair_len st.2.2.1 st.2.2.2, bitEncode_pair_len st.2.2.1.1 st.2.2.1.2]
    change (bitEncode st).length ≤ _
    rw [hst_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hid : IsPolyTime (id : (List ℚ × ℚ) × List ℚ → _) := isPolyTime_id
  have hprep : IsPolyTime (fun p : (List ℚ × ℚ) × List ℚ =>
      (List.replicate (bitEncode p.1.1).length false, (p.1.1, (p.2, (((0, 0), 1) : (ℕ × ℕ) × ℕ))))) :=
    isPolyTime_pair (isPolyTime_seq (pt_fst (pt_fst hid)) isPolyTime_unaryLen)
      (isPolyTime_pair (pt_fst (pt_fst hid))
        (isPolyTime_pair (pt_snd hid) (isPolyTime_const ((0, 0), 1))))
  have hacc := pt_snd (pt_snd (isPolyTime_seq hprep hiter))
  have hr := isPolyTime_seq (pt_snd (pt_fst hid)) isPolyTime_ratToTriple
  have hlhs := pt_add (pt_mul (pt_fst (pt_fst hacc)) (pt_snd hr))
    (pt_mul (pt_snd (pt_fst hr)) (pt_snd hacc))
  have hrhs := pt_add (pt_mul (pt_fst (pt_fst hr)) (pt_snd hacc))
    (pt_mul (pt_snd (pt_fst hacc)) (pt_snd hr))
  exact pt_le hlhs hrhs

def checkConsStep (st : (ℕ × List ℚ) × (List (List ℚ × ℚ) × Bool)) :
    (ℕ × List ℚ) × (List (List ℚ × ℚ) × Bool) :=
  let u := listUncons (([], (0 : ℚ))) st.2.1
  if u.1 then
    let ok := decide (u.2.1.1.length = st.1.1) && checkRow (u.2.1, st.1.2)
    (st.1, (u.2.2, st.2.2 && ok))
  else st

theorem checkConsStep_spec :
    ∀ (k : ℕ) (n : ℕ) (y : List ℚ) (cons : List (List ℚ × ℚ)) (acc : Bool),
      let st := checkConsStep^[k] ((n, y), (cons, acc))
      st.1 = (n, y) ∧
      (bitEncode st.2.1).length ≤ (bitEncode cons).length ∧
      (cons.length ≤ k →
        (st.2.2 = true ↔ acc = true ∧ ∀ r ∈ cons, r.1.length = n ∧ zipDot r.1 y ≤ r.2))
  | 0, n, y, cons, acc => by
    dsimp only
    refine ⟨rfl, le_rfl, fun h => ?_⟩
    cases cons with
    | nil => simp
    | cons _ _ => simp at h
  | k + 1, n, y, cons, acc => by
    dsimp only
    rw [Function.iterate_succ_apply]
    cases cons with
    | nil =>
      have hst : checkConsStep ((n, y), ([], acc)) = ((n, y), ([], acc)) := rfl
      rw [hst]
      have h := checkConsStep_spec k n y [] acc
      exact ⟨h.1, h.2.1, fun _ => h.2.2 (Nat.zero_le _)⟩
    | cons r rs =>
      have hst : checkConsStep ((n, y), (r :: rs, acc)) =
          ((n, y), (rs, acc && (decide (r.1.length = n) && checkRow (r, y)))) := rfl
      rw [hst]
      have h := checkConsStep_spec k n y rs (acc && (decide (r.1.length = n) && checkRow (r, y)))
      refine ⟨h.1, le_trans h.2.1 (by rw [bitEncode_list_cons_len]; omega), fun hk => ?_⟩
      rw [h.2.2 (by simp at hk; omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hcr : checkRow (r, y) = true ↔ zipDot r.1 y ≤ r.2 := checkRow_iff r.1 r.2 y
      constructor
      · rintro ⟨⟨ha, hrlen, hdot⟩, hall⟩
        refine ⟨ha, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact ⟨hrlen, hcr.mp hdot⟩
        · exact hall x hxs
      · rintro ⟨ha, hall⟩
        have hr0 := hall r (List.mem_cons_self ..)
        exact ⟨⟨ha, hr0.1, hcr.mpr hr0.2⟩, fun x hx => hall x (List.mem_cons_of_mem r hx)⟩

def checkLP (p : (ℕ × List (List ℚ × ℚ)) × List ℚ) : Bool :=
  decide (p.2.length = p.1.1) &&
    (checkConsStep^[(List.replicate (bitEncode p.1.2).length false).length]
      ((p.1.1, p.2), (p.1.2, true))).2.2

theorem checkLP_iff (n : ℕ) (cons : List (List ℚ × ℚ)) (y : List ℚ)
    (hrows : ∀ r ∈ cons, r.1.length = n) :
    checkLP ((n, cons), y) = true ↔
      y.length = n ∧
      ∀ r ∈ cons, (∑ j : Fin n, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2 := by
  dsimp only [checkLP]
  rw [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq,
    (checkConsStep_spec (bitEncode cons).length n y cons true).2.2 (list_len_le_bitEncode cons)]
  simp only [true_and]
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨hy, fun r hr => ?_⟩
    obtain ⟨hrlen, hdot⟩ := hall r hr
    rwa [← zipDot_eq_fin_sum n r.1 y hrlen hy]
  · rintro ⟨hy, hall⟩
    refine ⟨hy, fun r hr => ⟨hrows r hr, ?_⟩⟩
    rw [zipDot_eq_fin_sum n r.1 y (hrows r hr) hy]
    exact hall r hr

theorem isPolyTime_checkLP : IsPolyTime checkLP := by
  have hstep : IsPolyTime checkConsStep := by
    have hid : IsPolyTime (id : (ℕ × List ℚ) × (List (List ℚ × ℚ) × Bool) → _) := isPolyTime_id
    have hu := isPolyTime_seq (pt_fst (pt_snd hid)) (isPolyTime_listUncons (([], (0 : ℚ))))
    have hr := pt_fst (pt_snd hu)
    have hlen_eq := pt_eq (isPolyTime_seq (pt_fst hr) (isPolyTime_listLen (0 : ℚ)))
      (pt_fst (pt_fst hid))
    have hrow_ok := isPolyTime_seq (isPolyTime_pair hr (pt_snd (pt_fst hid))) isPolyTime_checkRow
    have hacc' := pt_and (pt_snd (pt_snd hid)) (pt_and hlen_eq hrow_ok)
    exact isPolyTime_ite (pt_fst hu)
      (isPolyTime_pair (pt_fst hid) (isPolyTime_pair (pt_snd (pt_snd hu)) hacc'))
      hid
  have hiter : IsPolyTime (fun q : List Bool × ((ℕ × List ℚ) × (List (List ℚ × ℚ) × Bool)) =>
      checkConsStep^[q.1.length] q.2) := by
    refine isPolyTime_iter checkConsStep hstep (4 * Polynomial.X + 8)
      (fun u ⟨⟨n, y⟩, ⟨cons, acc⟩⟩ k _ => ?_)
    set st := checkConsStep^[k] ((n, y), (cons, acc))
    obtain ⟨h1, h2, _⟩ := checkConsStep_spec k n y cons acc
    have h1' : st.1 = (n, y) := h1
    have h2' : (bitEncode st.2.1).length ≤ (bitEncode cons).length := h2
    have hL : (bitEncode (u, ((n, y), (cons, acc)))).length =
        2 * (3 * u.length) + 1 + (2 * (bitEncode (n, y)).length + 1 +
          (2 * (bitEncode cons).length + 1 + 1)) := by
      rw [bitEncode_pair_len u ((n, y), (cons, acc)), bitEncode_pair_len (n, y) (cons, acc),
        bitEncode_pair_len cons acc, bitEncode_listBool_length, bitEncode_bool_len]
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + 1) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2, bitEncode_bool_len]
    change (bitEncode st).length ≤ _
    rw [hst_len, h1']
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hid : IsPolyTime (id : (ℕ × List (List ℚ × ℚ)) × List ℚ → _) := isPolyTime_id
  have hylen := pt_eq (isPolyTime_seq (pt_snd hid) (isPolyTime_listLen (0 : ℚ)))
    (pt_fst (pt_fst hid))
  have hprep : IsPolyTime (fun p : (ℕ × List (List ℚ × ℚ)) × List ℚ =>
      (List.replicate (bitEncode p.1.2).length false, ((p.1.1, p.2), (p.1.2, true)))) :=
    isPolyTime_pair (isPolyTime_seq (pt_snd (pt_fst hid)) isPolyTime_unaryLen)
      (isPolyTime_pair (isPolyTime_pair (pt_fst (pt_fst hid)) (pt_snd hid))
        (isPolyTime_pair (pt_snd (pt_fst hid)) (isPolyTime_const true)))
  exact pt_and hylen (pt_snd (pt_snd (isPolyTime_seq hprep hiter)))

/- ## Section 5: Run-Length Weight Table, Quantiles, and Interval Doubling -/

def totalLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => r.1 + totalLen rs

def totalWt : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => r.1 * r.2 + totalWt rs

def maxWt : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => max r.2 (maxWt rs)

def wtAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, z => if z < r.1 then r.2 else wtAt rs (z - r.1)

def cumWt (runs : List (ℕ × ℕ)) (z : ℕ) : ℕ :=
  ∑ u ∈ Finset.range z, wtAt runs u

def wtInterval (runs : List (ℕ × ℕ)) (lo hi : ℕ) : ℕ :=
  ∑ u ∈ Finset.Ico lo hi, wtAt runs u

theorem cumWt_zero (runs : List (ℕ × ℕ)) : cumWt runs 0 = 0 := by
  simp [cumWt]

theorem cumWt_succ (runs : List (ℕ × ℕ)) (z : ℕ) :
    cumWt runs (z + 1) = cumWt runs z + wtAt runs z := by
  simp [cumWt, Finset.sum_range_succ]

theorem cumWt_mono (runs : List (ℕ × ℕ)) {a b : ℕ} (h : a ≤ b) :
    cumWt runs a ≤ cumWt runs b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem cumWt_add_wtInterval (runs : List (ℕ × ℕ)) {lo hi : ℕ} (h : lo ≤ hi) :
    cumWt runs hi = cumWt runs lo + wtInterval runs lo hi := by
  unfold cumWt wtInterval
  rw [← Finset.sum_union]
  · congr 1; ext u
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_range] at hu1
    simp only [Finset.mem_Ico] at hu2; omega

theorem cumWt_cons_le (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    ∀ z ≤ r.1, cumWt (r :: rs) z = z * r.2
  | 0, _ => by simp [cumWt]
  | z + 1, hz => by
    rw [cumWt_succ, cumWt_cons_le r rs z (by omega), wtAt, ite_eq_left (by omega)]
    ring

theorem cumWt_cons_ge (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) (z : ℕ) (hz : r.1 ≤ z) :
    cumWt (r :: rs) z = r.1 * r.2 + cumWt rs (z - r.1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  clear hz
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [cumWt_cons_le r rs r.1 le_rfl, cumWt_zero]
  | succ d ih =>
    rw [show r.1 + (d + 1) = (r.1 + d) + 1 by omega, cumWt_succ, ih, cumWt_succ, wtAt,
      ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_assoc]

theorem cumWt_totalLen : ∀ runs : List (ℕ × ℕ), cumWt runs (totalLen runs) = totalWt runs
  | [] => by simp [totalLen, totalWt, cumWt]
  | r :: rs => by
    rw [totalLen, totalWt, cumWt_cons_ge r rs (r.1 + totalLen rs) (by omega),
      Nat.add_sub_cancel_left, cumWt_totalLen rs]

theorem wtAt_le_totalWt (runs : List (ℕ × ℕ)) (z : ℕ) :
    wtAt runs z ≤ totalWt runs := by
  induction runs generalizing z with
  | nil => simp [wtAt, totalWt]
  | cons r rs ih =>
    simp only [wtAt, totalWt]
    split_ifs with h
    · have h1 : 1 * r.2 ≤ r.1 * r.2 := Nat.mul_le_mul_right r.2 (by omega)
      omega
    · have := ih (z - r.1); omega

theorem totalLen_le_totalWt : ∀ runs : List (ℕ × ℕ),
    (∀ r ∈ runs, 1 ≤ r.2) → totalLen runs ≤ totalWt runs
  | [], _ => le_rfl
  | r :: rs, h => by
    simp only [totalLen, totalWt]
    have hr : 1 ≤ r.2 := h r (List.mem_cons_self ..)
    have hrs := totalLen_le_totalWt rs (fun x hx => h x (List.mem_cons_of_mem r hx))
    have hmul : r.1 ≤ r.1 * r.2 := Nat.le_mul_of_pos_right r.1 hr
    omega

theorem totalLen_lt_pow : ∀ runs : List (ℕ × ℕ),
    totalLen runs < 2 ^ ((bitEncode runs).length + 1)
  | [] => by simp [totalLen, bitEncode_list_nil]
  | (len, wt) :: rs => by
    rw [totalLen, bitEncode_list_cons_len, bitEncode_pair_len]
    have h1 := lt_two_pow_bitEncode_nat len
    have h2 := totalLen_lt_pow rs
    set E := 2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + (bitEncode rs).length + 1
    have hp1 : 2 ^ (bitEncode len).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ ((bitEncode rs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    have hE : 2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + 1 +
        (bitEncode rs).length + 1 = E + 1 := by omega
    rw [hE, pow_succ]; omega

theorem totalWt_lt_pow : ∀ runs : List (ℕ × ℕ),
    totalWt runs < 2 ^ ((bitEncode runs).length + 1)
  | [] => by simp [totalWt, bitEncode_list_nil]
  | (len, wt) :: rs => by
    rw [totalWt, bitEncode_list_cons_len, bitEncode_pair_len]
    have h1 : len * wt < 2 ^ ((bitEncode len).length + (bitEncode wt).length) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' (lt_two_pow_bitEncode_nat len) (lt_two_pow_bitEncode_nat wt)
    have h2 := totalWt_lt_pow rs
    set E := 2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + (bitEncode rs).length + 1
    have hp1 : 2 ^ ((bitEncode len).length + (bitEncode wt).length) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ ((bitEncode rs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    have hE : 2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + 1 +
        (bitEncode rs).length + 1 = E + 1 := by omega
    rw [hE, pow_succ]; dsimp only; omega

theorem maxWt_lt_pow : ∀ runs : List (ℕ × ℕ),
    maxWt runs < 2 ^ ((bitEncode runs).length + 1)
  | [] => by simp [maxWt, bitEncode_list_nil]
  | (len, wt) :: rs => by
    rw [maxWt, bitEncode_list_cons_len, bitEncode_pair_len]
    have h1 := lt_two_pow_bitEncode_nat wt
    have h2 := maxWt_lt_pow rs
    set E := 2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + 1 +
      (bitEncode rs).length + 1
    have hp1 : 2 ^ (bitEncode wt).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ ((bitEncode rs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact max_lt (lt_of_lt_of_le h1 hp1) (lt_of_lt_of_le h2 hp2)

theorem run_le_totalLen : ∀ {r : ℕ × ℕ} {runs : List (ℕ × ℕ)},
    r ∈ runs → r.1 ≤ totalLen runs
  | _, [], h => by cases h
  | r, x :: rs, h => by
    simp only [totalLen]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := run_le_totalLen h'; omega

theorem run_le_maxWt : ∀ {r : ℕ × ℕ} {runs : List (ℕ × ℕ)},
    r ∈ runs → r.2 ≤ maxWt runs
  | _, [], h => by cases h
  | r, x :: rs, h => by
    simp only [maxWt]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (run_le_maxWt h') (le_max_right _ _)

/- ### `IsPolyTime` Total Weight (`totalWt`) -/

def totalWtStep (p : List (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) × ℕ :=
  let u := listUncons (0, 0) p.1
  if u.1 then (u.2.2, p.2 + u.2.1.1 * u.2.1.2) else p

theorem totalWtStep_spec : ∀ (k : ℕ) (runs : List (ℕ × ℕ)) (acc : ℕ),
    let st := totalWtStep^[k] (runs, acc)
    (bitEncode st.1).length ≤ (bitEncode runs).length ∧
    st.2 + totalWt st.1 = acc + totalWt runs ∧
    (runs.length ≤ k → st.2 = acc + totalWt runs)
  | 0, runs, acc => by
    dsimp only
    refine ⟨le_rfl, rfl, fun h => ?_⟩
    cases runs with
    | nil => simp [totalWt]
    | cons _ _ => simp at h
  | k + 1, runs, acc => by
    dsimp only
    rw [Function.iterate_succ_apply]
    cases runs with
    | nil =>
      have hst : totalWtStep ([], acc) = ([], acc) := rfl
      rw [hst]
      have h := totalWtStep_spec k [] acc
      exact ⟨h.1, h.2.1, fun _ => h.2.2 (Nat.zero_le _)⟩
    | cons r rs =>
      have hst : totalWtStep (r :: rs, acc) = (rs, acc + r.1 * r.2) := rfl
      rw [hst]
      have h := totalWtStep_spec k rs (acc + r.1 * r.2)
      refine ⟨le_trans h.1 (by rw [bitEncode_list_cons_len]; omega),
        by simp only [totalWt]; omega, fun hk => ?_⟩
      rw [h.2.2 (by simp at hk; omega), totalWt]; omega

theorem isPolyTime_totalWt : IsPolyTime totalWt := by
  have hstep : IsPolyTime totalWtStep := by
    have hid : IsPolyTime (id : List (ℕ × ℕ) × ℕ → _) := isPolyTime_id
    have hu := isPolyTime_seq (pt_fst hid) (isPolyTime_listUncons (0, 0))
    have hr := pt_fst (pt_snd hu)
    have hadd := pt_add (pt_snd hid) (pt_mul (pt_fst hr) (pt_snd hr))
    exact isPolyTime_ite (pt_fst hu) (isPolyTime_pair (pt_snd (pt_snd hu)) hadd) hid
  have hiter : IsPolyTime (fun q : List Bool × (List (ℕ × ℕ) × ℕ) => totalWtStep^[q.1.length] q.2) := by
    refine isPolyTime_iter totalWtStep hstep (6 * Polynomial.X + 10) (fun u ⟨runs, acc⟩ k _ => ?_)
    set st := totalWtStep^[k] (runs, acc)
    obtain ⟨h1, h2, _⟩ := totalWtStep_spec k runs acc
    have h1' : (bitEncode st.1).length ≤ (bitEncode runs).length := h1
    have h2' : st.2 + totalWt st.1 = acc + totalWt runs := h2
    have hacc_lt : st.2 < 2 ^ ((bitEncode acc).length + (bitEncode runs).length + 2) := by
      have ha := lt_two_pow_bitEncode_nat acc
      have hr := totalWt_lt_pow runs
      set E := (bitEncode acc).length + (bitEncode runs).length + 1
      have hp1 : 2 ^ (bitEncode acc).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : 2 ^ ((bitEncode runs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show (bitEncode acc).length + (bitEncode runs).length + 2 = E + 1 by omega, pow_succ]
      omega
    have hacc_len : (bitEncode st.2).length ≤ (bitEncode acc).length + (bitEncode runs).length + 2 :=
      length_encodeNat_le hacc_lt
    have hL : (bitEncode (u, (runs, acc))).length =
        2 * (3 * u.length) + 1 + (2 * (bitEncode runs).length + 1 + (bitEncode acc).length) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
    have hst_len : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + (bitEncode st.2).length :=
      bitEncode_pair_len st.1 st.2
    change (bitEncode st).length ≤ _
    rw [hst_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hfn : totalWt =
      fun runs => (totalWtStep^[(List.replicate (bitEncode runs).length false).length] (runs, 0)).2 := by
    funext runs
    rw [List.length_replicate,
      (totalWtStep_spec (bitEncode runs).length runs 0).2.2 (list_len_le_bitEncode runs), zero_add]
  rw [hfn]
  have hprep : IsPolyTime (fun runs : List (ℕ × ℕ) =>
      (List.replicate (bitEncode runs).length false, (runs, (0 : ℕ)))) :=
    isPolyTime_pair isPolyTime_unaryLen (isPolyTime_pair isPolyTime_id (isPolyTime_const 0))
  exact pt_snd (isPolyTime_seq hprep hiter)

/- ### Quantile Selection (`findQuantile`, `cellQuantiles`, `tableQuantiles`) -/

abbrev FQState : Type := (ℕ × ℕ) × (List (ℕ × ℕ) × ((ℕ × ℕ) × (Bool × ℕ)))

def fqStep (st : FQState) : FQState :=
  let u := listUncons (0, 0) st.2.1
  if (!st.2.2.2.1) && u.1 then
    let nextCum := st.2.2.1.2 + u.2.1.1 * u.2.1.2
    if decide (st.1.1 * nextCum < st.1.2) then
      (st.1, (u.2.2, ((st.2.2.1.1 + u.2.1.1, nextCum), (false, st.2.2.2.2))))
    else
      let d := ((st.1.2 - st.1.1 * st.2.2.1.2) - 1) / (st.1.1 * u.2.1.2)
      (st.1, (u.2.2, (st.2.2.1, (true, st.2.2.1.1 + d))))
  else st

theorem fqStep_bound : ∀ (k : ℕ) (J T : ℕ) (runs : List (ℕ × ℕ)) (pos prevCum : ℕ)
    (found : Bool) (res : ℕ),
    let st := fqStep^[k] ((J, T), (runs, ((pos, prevCum), (found, res))))
    st.1 = (J, T) ∧
    (bitEncode st.2.1).length ≤ (bitEncode runs).length ∧
    st.2.2.1.1 ≤ pos + totalLen runs ∧
    st.2.2.1.2 ≤ prevCum + totalWt runs ∧
    st.2.2.2.2 ≤ max res (pos + totalLen runs + T)
  | 0, J, T, runs, pos, prevCum, found, res => by
    simp only [Function.iterate_zero_apply]
    exact ⟨trivial, le_rfl, by omega, by omega, le_max_left _ _⟩
  | k + 1, J, T, runs, pos, prevCum, found, res => by
    dsimp only
    rw [Function.iterate_succ_apply]
    cases found with
    | true =>
      have hst : fqStep ((J, T), (runs, ((pos, prevCum), (true, res)))) =
          ((J, T), (runs, ((pos, prevCum), (true, res)))) := rfl
      rw [hst]
      exact fqStep_bound k J T runs pos prevCum true res
    | false =>
      cases runs with
      | nil =>
        have hst : fqStep ((J, T), ([], ((pos, prevCum), (false, res)))) =
            ((J, T), ([], ((pos, prevCum), (false, res)))) := rfl
        rw [hst]
        exact fqStep_bound k J T [] pos prevCum false res
      | cons r rs =>
        have hst : fqStep ((J, T), (r :: rs, ((pos, prevCum), (false, res)))) =
            if decide (J * (prevCum + r.1 * r.2) < T) then
              ((J, T), (rs, ((pos + r.1, prevCum + r.1 * r.2), (false, res))))
            else
              ((J, T), (rs, ((pos, prevCum), (true, pos + ((T - J * prevCum) - 1) / (J * r.2))))) := rfl
        rw [hst]
        by_cases hlt : J * (prevCum + r.1 * r.2) < T
        · rw [ite_eq_left (decide_eq_true hlt)]
          have h := fqStep_bound k J T rs (pos + r.1) (prevCum + r.1 * r.2) false res
          refine ⟨h.1, le_trans h.2.1 (by rw [bitEncode_list_cons_len]; omega),
            by simp only [totalLen]; omega, by simp only [totalWt]; omega, ?_⟩
          simp only [totalLen] at h ⊢
          have hmax : max res (pos + r.1 + totalLen rs + T) = max res (pos + (r.1 + totalLen rs) + T) := by
            congr 1; omega
          rw [← hmax]; exact h.2.2.2.2
        · rw [ite_eq_right (by rw [decide_eq_false hlt]; exact Bool.false_ne_true)]
          set d := (T - J * prevCum - 1) / (J * r.2)
          have hd_le : d ≤ T := le_trans (Nat.div_le_self _ _) (by omega)
          have h := fqStep_bound k J T rs pos prevCum true (pos + d)
          refine ⟨h.1, le_trans h.2.1 (by rw [bitEncode_list_cons_len]; omega),
            by simp only [totalLen]; omega, by simp only [totalWt]; omega, ?_⟩
          have h1 : pos + d ≤ pos + (r.1 + totalLen rs) + T := by omega
          have h2 : pos + totalLen rs + T ≤ pos + (r.1 + totalLen rs) + T := by omega
          have h3 : max (pos + d) (pos + totalLen rs + T) ≤ max res (pos + (r.1 + totalLen rs) + T) :=
            max_le (le_trans h1 (le_max_right _ _)) (le_trans h2 (le_max_right _ _))
          exact le_trans h.2.2.2.2 (by simpa [totalLen] using h3)

theorem fqStep_true_noop : ∀ (k : ℕ) (J T : ℕ) (runs : List (ℕ × ℕ)) (pos prevCum res : ℕ),
    fqStep^[k] ((J, T), (runs, ((pos, prevCum), (true, res)))) =
      ((J, T), (runs, ((pos, prevCum), (true, res))))
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, J, T, runs, pos, prevCum, res => by
    rw [Function.iterate_succ_apply]
    have hst : fqStep ((J, T), (runs, ((pos, prevCum), (true, res)))) =
        ((J, T), (runs, ((pos, prevCum), (true, res)))) := rfl
    rw [hst]
    exact fqStep_true_noop k J T runs pos prevCum res

theorem fqStep_correct : ∀ (k : ℕ) (J T : ℕ) (runs : List (ℕ × ℕ)) (pos prevCum : ℕ),
    runs.length ≤ k →
    1 ≤ J →
    (∀ r ∈ runs, 1 ≤ r.2) →
    J * prevCum < T →
    T ≤ J * (prevCum + totalWt runs) →
    ∃ z < totalLen runs,
      (fqStep^[k] ((J, T), (runs, ((pos, prevCum), (false, 0))))).2.2.2 = (true, pos + z) ∧
      J * (prevCum + cumWt runs z) < T ∧
      T ≤ J * (prevCum + cumWt runs (z + 1))
  | 0, _, _, runs, _, _, hlen, _, _, hlo, hhi => by
    cases runs with
    | nil => simp [totalWt] at hhi; omega
    | cons _ _ => simp at hlen
  | k + 1, J, T, runs, pos, prevCum, hlen, hJ, hwt, hlo, hhi => by
    cases runs with
    | nil => simp [totalWt] at hhi; omega
    | cons r rs =>
      rw [Function.iterate_succ_apply]
      have hst : fqStep ((J, T), (r :: rs, ((pos, prevCum), (false, 0)))) =
          if decide (J * (prevCum + r.1 * r.2) < T) then
            ((J, T), (rs, ((pos + r.1, prevCum + r.1 * r.2), (false, 0))))
          else
            ((J, T), (rs, ((pos, prevCum), (true, pos + ((T - J * prevCum) - 1) / (J * r.2))))) := rfl
      rw [hst]
      by_cases hlt : J * (prevCum + r.1 * r.2) < T
      · rw [ite_eq_left (decide_eq_true hlt)]
        have hhi' : T ≤ J * (prevCum + r.1 * r.2 + totalWt rs) := by
          simp only [totalWt] at hhi; ring_nf at hhi ⊢; exact hhi
        obtain ⟨z', hz', heq, hlo', hhi''⟩ := fqStep_correct k J T rs (pos + r.1)
          (prevCum + r.1 * r.2) (by simp at hlen; omega) hJ
          (fun x hx => hwt x (List.mem_cons_of_mem r hx)) hlt hhi'
        refine ⟨r.1 + z', by simp only [totalLen]; omega, ?_, ?_, ?_⟩
        · rw [heq]; congr 1; omega
        · rw [cumWt_cons_ge r rs (r.1 + z') (by omega), Nat.add_sub_cancel_left]
          simpa [Nat.add_assoc] using hlo'
        · rw [cumWt_cons_ge r rs (r.1 + z' + 1) (by omega),
            show r.1 + z' + 1 - r.1 = z' + 1 by omega]
          simpa [Nat.add_assoc] using hhi''
      · rw [ite_eq_right (by rw [decide_eq_false hlt]; exact Bool.false_ne_true)]
        rw [fqStep_true_noop]
        have hr2 : 1 ≤ r.2 := hwt r (List.mem_cons_self ..)
        have hstep_pos : 0 < J * r.2 := Nat.mul_pos hJ hr2
        have hrem_pos : 1 ≤ T - J * prevCum := by omega
        have hrem_le : T - J * prevCum ≤ r.1 * (J * r.2) := by
          have h1 : T ≤ J * (prevCum + r.1 * r.2) := by omega
          have h2 : J * (prevCum + r.1 * r.2) = J * prevCum + r.1 * (J * r.2) := by ring
          omega
        set d := (T - J * prevCum - 1) / (J * r.2)
        have hd_lt : d < r.1 := by
          apply Nat.div_lt_of_lt_mul
          have hcomm : r.1 * (J * r.2) = (J * r.2) * r.1 := mul_comm _ _
          omega
        have hd_lo : d * (J * r.2) ≤ T - J * prevCum - 1 := Nat.div_mul_le_self _ _
        have hd_hi : T - J * prevCum - 1 < (d + 1) * (J * r.2) := by
          rw [mul_comm (d + 1) (J * r.2)]
          exact Nat.lt_mul_div_succ (T - J * prevCum - 1) hstep_pos
        refine ⟨d, by simp only [totalLen]; omega, rfl, ?_, ?_⟩
        · rw [cumWt_cons_le r rs d (by omega)]
          have : J * (prevCum + d * r.2) = J * prevCum + d * (J * r.2) := by ring
          omega
        · rw [cumWt_cons_le r rs (d + 1) (by omega)]
          have : J * (prevCum + (d + 1) * r.2) = J * prevCum + (d + 1) * (J * r.2) := by ring
          omega

def findQuantile (p : (ℕ × ℕ) × List (ℕ × ℕ)) : ℕ :=
  (fqStep^[(List.replicate (bitEncode p.2).length false).length]
    (p.1, (p.2, ((0, 0), (false, 0))))).2.2.2.2

theorem findQuantile_le (J T : ℕ) (runs : List (ℕ × ℕ)) :
    findQuantile ((J, T), runs) ≤ totalLen runs + T := by
  dsimp only [findQuantile]
  have h := (fqStep_bound (List.replicate (bitEncode runs).length false).length J T runs 0 0 false 0).2.2.2.2
  simpa using h

theorem findQuantile_spec (J r : ℕ) (runs : List (ℕ × ℕ))
    (hJ : 1 ≤ J) (hr1 : 1 ≤ r) (hr2 : r < J)
    (hwt : ∀ x ∈ runs, 1 ≤ x.2) (hlen : 1 ≤ totalLen runs) :
    let M := totalWt runs
    let z := findQuantile ((J, r * M), runs)
    z < totalLen runs ∧ J * cumWt runs z < r * M ∧ r * M ≤ J * cumWt runs (z + 1) := by
  dsimp only [findQuantile]
  rw [List.length_replicate]
  have hM : 1 ≤ totalWt runs := le_trans hlen (totalLen_le_totalWt runs hwt)
  have hlo : J * 0 < r * totalWt runs := by
    simp only [mul_zero]; exact Nat.mul_pos hr1 hM
  have hhi : r * totalWt runs ≤ J * (0 + totalWt runs) := by
    rw [zero_add]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨z, hz, heq, h1, h2⟩ := fqStep_correct (bitEncode runs).length J (r * totalWt runs)
    runs 0 0 (list_len_le_bitEncode runs) hJ hwt hlo hhi
  have hz_eq : (fqStep^[(bitEncode runs).length] ((J, r * totalWt runs), (runs, ((0, 0), (false, 0))))).2.2.2.2 = z := by
    rw [heq]; simp
  rw [hz_eq]
  exact ⟨hz, by simpa using h1, by simpa using h2⟩

theorem isPolyTime_findQuantile : IsPolyTime findQuantile := by
  have hstep : IsPolyTime fqStep := by
    have hid : IsPolyTime (id : FQState → FQState) := isPolyTime_id
    have hJ := pt_fst (pt_fst hid)
    have hT := pt_snd (pt_fst hid)
    have hu := isPolyTime_seq (pt_fst (pt_snd hid)) (isPolyTime_listUncons (0, 0))
    have hrem' := pt_snd (pt_snd hu)
    have hr := pt_fst (pt_snd hu)
    have hr1 := pt_fst hr
    have hr2 := pt_snd hr
    have hpos := pt_fst (pt_fst (pt_snd (pt_snd hid)))
    have hcum := pt_snd (pt_fst (pt_snd (pt_snd hid)))
    have hfound := pt_fst (pt_snd (pt_snd (pt_snd hid)))
    have hres := pt_snd (pt_snd (pt_snd (pt_snd hid)))
    have hcond1 := pt_and (pt_not hfound) (pt_fst hu)
    have hnextCum := pt_add hcum (pt_mul hr1 hr2)
    have hcond2 := pt_lt (pt_mul hJ hnextCum) hT
    have hbrT := isPolyTime_pair (pt_fst hid)
      (isPolyTime_pair hrem' (isPolyTime_pair (isPolyTime_pair (pt_add hpos hr1) hnextCum)
        (isPolyTime_pair (isPolyTime_const false) hres)))
    have hnum := pt_sub (pt_sub hT (pt_mul hJ hcum)) (isPolyTime_const 1)
    have hd := pt_div hnum (pt_mul hJ hr2)
    have hbrF := isPolyTime_pair (pt_fst hid)
      (isPolyTime_pair hrem' (isPolyTime_pair (pt_fst (pt_snd (pt_snd hid)))
        (isPolyTime_pair (isPolyTime_const true) (pt_add hpos hd))))
    exact isPolyTime_ite hcond1 (isPolyTime_ite hcond2 hbrT hbrF) hid
  have hiter : IsPolyTime (fun q : List Bool × FQState => fqStep^[q.1.length] q.2) := by
    refine isPolyTime_iter fqStep hstep (40 * Polynomial.X + 80)
      (fun u ⟨⟨J, T⟩, ⟨runs, ⟨⟨pos, prevCum⟩, ⟨found, res⟩⟩⟩⟩ k _ => ?_)
    set st := fqStep^[k] ((J, T), (runs, ((pos, prevCum), (found, res))))
    obtain ⟨h1, h2, h3, h4, h5⟩ := fqStep_bound k J T runs pos prevCum found res
    have h1' : st.1 = (J, T) := h1
    have h2' : (bitEncode st.2.1).length ≤ (bitEncode runs).length := h2
    have h3' : st.2.2.1.1 ≤ pos + totalLen runs := h3
    have h4' : st.2.2.1.2 ≤ prevCum + totalWt runs := h4
    have h5' : st.2.2.2.2 ≤ max res (pos + totalLen runs + T) := h5
    have hpos_len : (bitEncode st.2.2.1.1).length ≤ (bitEncode pos).length + (bitEncode runs).length + 2 := by
      have hp := lt_two_pow_bitEncode_nat pos
      have hr := totalLen_lt_pow runs
      set E := (bitEncode pos).length + (bitEncode runs).length + 1
      have e1 : 2 ^ (bitEncode pos).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e2 : 2 ^ ((bitEncode runs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      exact length_encodeNat_le (by rw [show (bitEncode pos).length + (bitEncode runs).length + 2 = E + 1 by omega, pow_succ]; omega)
    have hcum_len : (bitEncode st.2.2.1.2).length ≤ (bitEncode prevCum).length + (bitEncode runs).length + 2 := by
      have hc := lt_two_pow_bitEncode_nat prevCum
      have hr := totalWt_lt_pow runs
      set E := (bitEncode prevCum).length + (bitEncode runs).length + 1
      have e1 : 2 ^ (bitEncode prevCum).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e2 : 2 ^ ((bitEncode runs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      exact length_encodeNat_le (by rw [show (bitEncode prevCum).length + (bitEncode runs).length + 2 = E + 1 by omega, pow_succ]; omega)
    have hres_len : (bitEncode st.2.2.2.2).length ≤
        (bitEncode res).length + (bitEncode pos).length + (bitEncode runs).length + (bitEncode T).length + 3 := by
      have hres_lt := lt_two_pow_bitEncode_nat res
      have hpos_lt := lt_two_pow_bitEncode_nat pos
      have hrun_lt := totalLen_lt_pow runs
      have hT_lt := lt_two_pow_bitEncode_nat T
      set E := (bitEncode res).length + (bitEncode pos).length + (bitEncode runs).length + (bitEncode T).length + 1
      have e1 : 2 ^ (bitEncode res).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e2 : 2 ^ (bitEncode pos).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e3 : 2 ^ ((bitEncode runs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e4 : 2 ^ (bitEncode T).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : st.2.2.2.2 < 2 ^ (E + 2) := by
        rw [pow_add]
        have : max res (pos + totalLen runs + T) < 4 * 2 ^ E := max_lt (by omega) (by omega)
        omega
      exact length_encodeNat_le (by simpa [E, Nat.add_assoc] using hlt)
    have hL : (bitEncode (u, ((J, T), (runs, ((pos, prevCum), (found, res)))))).length =
        2 * (3 * u.length) + 1 +
          (2 * (2 * (bitEncode J).length + 1 + (bitEncode T).length) + 1 +
            (2 * (bitEncode runs).length + 1 +
              (2 * (2 * (bitEncode pos).length + 1 + (bitEncode prevCum).length) + 1 +
                (2 * 1 + 1 + (bitEncode res).length)))) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
        bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length,
        bitEncode_bool_len]
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 +
          (2 * (bitEncode st.2.1).length + 1 +
            (2 * (2 * (bitEncode st.2.2.1.1).length + 1 + (bitEncode st.2.2.1.2).length) + 1 +
              (2 * 1 + 1 + (bitEncode st.2.2.2.2).length))) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2,
        bitEncode_pair_len st.2.2.1 st.2.2.2, bitEncode_pair_len st.2.2.1.1 st.2.2.1.2,
        bitEncode_pair_len st.2.2.2.1 st.2.2.2.2, bitEncode_bool_len]
    change (bitEncode st).length ≤ _
    rw [hst_len, h1', bitEncode_pair_len J T]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hprep : IsPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      (List.replicate (bitEncode p.2).length false, (p.1, (p.2, (((0, 0), (false, 0))))))) :=
    isPolyTime_pair (isPolyTime_seq isPolyTime_snd isPolyTime_unaryLen)
      (isPolyTime_pair isPolyTime_fst
        (isPolyTime_pair isPolyTime_snd (isPolyTime_const ((0, 0), (false, 0)))))
  exact pt_snd (pt_snd (pt_snd (pt_snd (isPolyTime_seq hprep hiter))))

abbrev CQState : Type := ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List ℕ)

def cqStep (st : CQState) : CQState :=
  (st.1, (st.2.1 + 1, findQuantile ((st.1.1.1, st.2.1 * st.1.1.2), st.1.2) :: st.2.2))

theorem cqStep_spec : ∀ (k : ℕ) (J M : ℕ) (runs : List (ℕ × ℕ)) (r : ℕ) (acc : List ℕ),
    let st := cqStep^[k] (((J, M), runs), (r, acc))
    st.1 = ((J, M), runs) ∧
    st.2.1 = r + k ∧
    (∀ t < k, findQuantile ((J, (r + t) * M), runs) ∈ st.2.2) ∧
    (bitEncode st.2.2).length ≤ (bitEncode acc).length +
      k * (2 * ((bitEncode runs).length + (bitEncode r).length + k + (bitEncode M).length + 4) + 1)
  | 0, J, M, runs, r, acc => by
    dsimp only
    exact ⟨rfl, by simp, fun _ ht => by omega, by simp⟩
  | k + 1, J, M, runs, r, acc => by
    dsimp only
    rw [Function.iterate_succ_apply]
    set z0 := findQuantile ((J, r * M), runs)
    have hst : cqStep (((J, M), runs), (r, acc)) = (((J, M), runs), (r + 1, z0 :: acc)) := rfl
    rw [hst]
    have h := cqStep_spec k J M runs (r + 1) (z0 :: acc)
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1; have hstep_len := h.2.2.2
    refine ⟨h1, by omega, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        have hpres : ∀ (m : ℕ) (r' : ℕ) (a : List ℕ), z0 ∈ a →
            z0 ∈ (cqStep^[m] (((J, M), runs), (r', a))).2.2 := by
          intro m; induction m with
          | zero => intro _ _ ha; exact ha
          | succ m ihm =>
            intro r' a ha
            rw [Function.iterate_succ_apply]
            exact ihm (r' + 1) _ (List.mem_cons_of_mem _ ha)
        have hp := hpres k (r + 1) (z0 :: acc) (List.mem_cons_self ..)
        simpa only [add_zero] using hp
      | succ t' =>
        have ht' := h3 t' (by omega)
        rwa [show r + 1 + t' = r + (t' + 1) by omega] at ht'
    · have hz0_le : z0 ≤ totalLen runs + r * M := findQuantile_le J (r * M) runs
      have hz0_len : (bitEncode z0).length ≤
          (bitEncode runs).length + (bitEncode r).length + (bitEncode M).length + 2 := by
        have htl := totalLen_lt_pow runs
        have hrm : r * M < 2 ^ ((bitEncode r).length + (bitEncode M).length) := by
          rw [pow_add]; exact Nat.mul_lt_mul'' (lt_two_pow_bitEncode_nat r) (lt_two_pow_bitEncode_nat M)
        set E := (bitEncode runs).length + (bitEncode r).length + (bitEncode M).length + 1
        have e1 : 2 ^ ((bitEncode runs).length + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
        have e2 : 2 ^ ((bitEncode r).length + (bitEncode M).length) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
        exact length_encodeNat_le (by rw [show (bitEncode runs).length + (bitEncode r).length + (bitEncode M).length + 2 = E + 1 by omega, pow_succ]; omega)
      have hr1_len : (bitEncode (r + 1)).length ≤ (bitEncode r).length + 1 := by
        have hr_lt := lt_two_pow_bitEncode_nat r
        exact length_encodeNat_le (by rw [pow_succ]; omega)
      rw [bitEncode_list_cons_len] at hstep_len
      have hmono : k * (2 * ((bitEncode runs).length + (bitEncode (r + 1)).length + k + (bitEncode M).length + 4) + 1) ≤
          k * (2 * ((bitEncode runs).length + (bitEncode r).length + (k + 1) + (bitEncode M).length + 4) + 1) := by
        apply Nat.mul_le_mul_left; omega
      have hone : 2 * (bitEncode z0).length + 1 ≤
          2 * ((bitEncode runs).length + (bitEncode r).length + (k + 1) + (bitEncode M).length + 4) + 1 := by
        omega
      rw [Nat.add_mul, one_mul]
      omega

def cellQuantiles (p : (List Bool × ℕ) × List (ℕ × ℕ)) : List ℕ :=
  (cqStep^[p.1.1.length] (((p.1.2, totalWt p.2), p.2), (1, []))).2.2

theorem cellQuantiles_mem (uJm1 : List Bool) (J : ℕ) (runs : List (ℕ × ℕ))
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ uJm1.length) :
    findQuantile ((J, r * totalWt runs), runs) ∈ cellQuantiles ((uJm1, J), runs) := by
  dsimp only [cellQuantiles]
  have h := (cqStep_spec uJm1.length J (totalWt runs) runs 1 []).2.2.1 (r - 1) (by omega)
  rwa [show 1 + (r - 1) = r by omega] at h

theorem isPolyTime_cellQuantiles : IsPolyTime cellQuantiles := by
  have hstep : IsPolyTime cqStep := by
    have hid : IsPolyTime (id : CQState → CQState) := isPolyTime_id
    have hJ := pt_fst (pt_fst (pt_fst hid))
    have hM := pt_snd (pt_fst (pt_fst hid))
    have hruns := pt_snd (pt_fst hid)
    have hr := pt_fst (pt_snd hid)
    have hacc := pt_snd (pt_snd hid)
    have hz := isPolyTime_seq (isPolyTime_pair (isPolyTime_pair hJ (pt_mul hr hM)) hruns)
      isPolyTime_findQuantile
    exact isPolyTime_pair (pt_fst hid)
      (isPolyTime_pair (pt_add hr (isPolyTime_const 1)) (pt_cons hz hacc))
  have hiter : IsPolyTime (fun q : List Bool × CQState => cqStep^[q.1.length] q.2) := by
    refine isPolyTime_iter cqStep hstep (4 * Polynomial.X * Polynomial.X + 20 * Polynomial.X + 40)
      (fun u ⟨⟨⟨J, M⟩, runs⟩, ⟨r, acc⟩⟩ k hk => ?_)
    set st := cqStep^[k] (((J, M), runs), (r, acc))
    obtain ⟨h1, h2, _, h5⟩ := cqStep_spec k J M runs r acc
    have h1' : st.1 = ((J, M), runs) := h1
    have h2' : st.2.1 = r + k := h2
    have h5' : (bitEncode st.2.2).length ≤ (bitEncode acc).length +
        k * (2 * ((bitEncode runs).length + (bitEncode r).length + k + (bitEncode M).length + 4) + 1) := h5
    have hr_len : (bitEncode st.2.1).length ≤ (bitEncode r).length + k + 1 := by
      rw [h2']
      have h1r := lt_two_pow_bitEncode_nat r
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      set E := (bitEncode r).length + k
      have e1 : 2 ^ (bitEncode r).length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      have e2 : 2 ^ k ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
      exact length_encodeNat_le (by rw [show (bitEncode r).length + k + 1 = E + 1 by omega, pow_succ]; omega)
    set L := (bitEncode (u, (((J, M), runs), (r, acc)))).length
    have hL : L = 2 * (3 * u.length) + 1 +
        (2 * (2 * (2 * (bitEncode J).length + 1 + (bitEncode M).length) + 1 + (bitEncode runs).length) + 1 +
          (2 * (bitEncode r).length + 1 + (bitEncode acc).length)) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
        bitEncode_pair_len, bitEncode_listBool_length]
    have hmul : k * (2 * ((bitEncode runs).length + (bitEncode r).length + k + (bitEncode M).length + 4) + 1) ≤
        L * (2 * L + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2]
    change (bitEncode st).length ≤ _
    rw [hst_len, h1', bitEncode_pair_len (J, M) runs, bitEncode_pair_len J M]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have h4L : 4 * L * L = 4 * (L * L) := by ring
    have hL2 : L * (2 * L + 9) = 2 * (L * L) + 9 * L := by ring
    omega
  have hid : IsPolyTime (id : (List Bool × ℕ) × List (ℕ × ℕ) → _) := isPolyTime_id
  have hprep : IsPolyTime (fun p : (List Bool × ℕ) × List (ℕ × ℕ) =>
      (p.1.1, (((p.1.2, totalWt p.2), p.2), ((1 : ℕ), ([] : List ℕ))))) :=
    isPolyTime_pair (pt_fst (pt_fst hid))
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_pair (pt_snd (pt_fst hid))
          (isPolyTime_seq (pt_snd hid) isPolyTime_totalWt)) (pt_snd hid))
        (isPolyTime_const (1, [])))
  exact pt_snd (pt_snd (isPolyTime_seq hprep hiter))

def rowQuantiles (p : (List Bool × ℕ) × List (List (ℕ × ℕ))) : List (List ℕ) :=
  p.2.map (fun runs => cellQuantiles (p.1, runs))

theorem isPolyTime_rowQuantiles : IsPolyTime rowQuantiles :=
  isPolyTime_listMap ([] : List (ℕ × ℕ)) ([] : List ℕ) cellQuantiles isPolyTime_cellQuantiles

def tableQuantiles (p : (List Bool × ℕ) × List (List (List (ℕ × ℕ)))) :
    List (List (List ℕ)) :=
  p.2.map (fun row => rowQuantiles (p.1, row))

theorem isPolyTime_tableQuantiles : IsPolyTime tableQuantiles :=
  isPolyTime_listMap ([] : List (List (ℕ × ℕ))) ([] : List (List ℕ)) rowQuantiles isPolyTime_rowQuantiles

/- ### Interval Doubling (`doubleRuns`, `updateTable`) -/

def doubleRunsAux : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | (len, wt) :: rs, lo, hi =>
    if hi ≤ lo then (len, wt) :: doubleRunsAux rs 0 0
    else if len ≤ lo then (len, wt) :: doubleRunsAux rs (lo - len) (hi - len)
    else
      let endIn := min len hi
      let p1 := if 0 < lo then [(lo, wt)] else []
      let p2 := [(endIn - lo, 2 * wt)]
      let p3 := if endIn < len then [(len - endIn, wt)] else []
      p1 ++ p2 ++ p3 ++ doubleRunsAux rs 0 (hi - endIn)

theorem doubleRunsAux_noop : ∀ (runs : List (ℕ × ℕ)) (lo hi : ℕ),
    hi ≤ lo → doubleRunsAux runs lo hi = runs
  | [], _, _, _ => rfl
  | (len, wt) :: rs, lo, hi, h => by
    simp only [doubleRunsAux, h, ↓reduceIte]
    rw [doubleRunsAux_noop rs 0 0 le_rfl]

theorem doubleRunsAux_len_zero : ∀ (runs : List (ℕ × ℕ)) (hi : ℕ),
    (doubleRunsAux runs 0 hi).length ≤ runs.length + 1
  | [], _ => by simp [doubleRunsAux]
  | (len, wt) :: rs, hi => by
    by_cases h1 : hi ≤ 0
    · simp only [doubleRunsAux, h1, ↓reduceIte, List.length_cons]
      rw [doubleRunsAux_noop rs 0 0 le_rfl]; omega
    · by_cases h2 : len ≤ 0
      · have hlen0 : len = 0 := by omega
        subst hlen0
        simp only [doubleRunsAux, h1, Nat.le_refl, ↓reduceIte, List.length_cons, Nat.sub_zero]
        have := doubleRunsAux_len_zero rs hi; omega
      · simp only [doubleRunsAux, h1, h2, ↓reduceIte, lt_self_iff_false, Nat.sub_zero]
        by_cases h3 : min len hi < len
        · have hhi : hi - min len hi = 0 := by omega
          simp only [h3, ↓reduceIte, hhi, doubleRunsAux_noop rs 0 0 le_rfl]
          simp
        · simp only [h3, ↓reduceIte, List.nil_append, List.singleton_append, List.length_cons]
          have := doubleRunsAux_len_zero rs (hi - min len hi); omega

theorem doubleRunsAux_len : ∀ (runs : List (ℕ × ℕ)) (lo hi : ℕ),
    (doubleRunsAux runs lo hi).length ≤ runs.length + 2
  | [], _, _ => by simp [doubleRunsAux]
  | (len, wt) :: rs, lo, hi => by
    by_cases h1 : hi ≤ lo
    · simp only [doubleRunsAux, h1, ↓reduceIte, List.length_cons]
      rw [doubleRunsAux_noop rs 0 0 le_rfl]; omega
    · by_cases h2 : len ≤ lo
      · simp only [doubleRunsAux, h1, h2, ↓reduceIte, List.length_cons]
        have := doubleRunsAux_len rs (lo - len) (hi - len); omega
      · simp only [doubleRunsAux, h1, h2, ↓reduceIte]
        by_cases h3 : min len hi < len
        · have hhi : hi - min len hi = 0 := by omega
          rw [hhi, doubleRunsAux_noop rs 0 0 le_rfl]
          split_ifs <;> simp
        · simp only [h3, ↓reduceIte]
          have h0 := doubleRunsAux_len_zero rs (hi - min len hi)
          split_ifs <;> simp <;> omega

theorem totalLen_append (a b : List (ℕ × ℕ)) :
    totalLen (a ++ b) = totalLen a + totalLen b := by
  induction a with
  | nil => simp [totalLen]
  | cons x xs ih => simp [totalLen, ih]; omega

theorem doubleRunsAux_totalLen : ∀ (runs : List (ℕ × ℕ)) (lo hi : ℕ),
    totalLen (doubleRunsAux runs lo hi) = totalLen runs
  | [], _, _ => rfl
  | (len, wt) :: rs, lo, hi => by
    by_cases h1 : hi ≤ lo
    · simp only [doubleRunsAux, h1, ↓reduceIte, totalLen]
      rw [doubleRunsAux_noop rs 0 0 le_rfl]
    · by_cases h2 : len ≤ lo
      · simp only [doubleRunsAux, h1, h2, ↓reduceIte, totalLen]
        rw [doubleRunsAux_totalLen rs (lo - len) (hi - len)]
      · simp only [doubleRunsAux, h1, h2, ↓reduceIte]
        rw [totalLen_append, totalLen_append, totalLen_append, doubleRunsAux_totalLen]
        split_ifs <;> simp [totalLen] <;> omega

theorem doubleRunsAux_pos_wt : ∀ (runs : List (ℕ × ℕ)) (lo hi : ℕ),
    (∀ r ∈ runs, 1 ≤ r.2) → ∀ r ∈ doubleRunsAux runs lo hi, 1 ≤ r.2
  | [], _, _, _, _, hr => by cases hr
  | (len, wt) :: rs, lo, hi, hwt, r, hr => by
    have h1 : 1 ≤ wt := hwt (len, wt) (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, 1 ≤ x.2 := fun x hx => hwt x (List.mem_cons_of_mem _ hx)
    by_cases hc1 : hi ≤ lo
    · simp only [doubleRunsAux, hc1, ↓reduceIte, doubleRunsAux_noop rs 0 0 le_rfl] at hr
      exact hwt r hr
    · by_cases hc2 : len ≤ lo
      · simp only [doubleRunsAux, hc1, hc2, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hr'
        · exact h1
        · exact doubleRunsAux_pos_wt rs (lo - len) (hi - len) hrs r hr'
      · simp only [doubleRunsAux, hc1, hc2, ↓reduceIte, List.mem_append] at hr
        rcases hr with ((hr1 | hr2) | hr3) | hr4
        · split_ifs at hr1
          · simp at hr1; subst hr1; exact h1
          · simp at hr1
        · simp at hr2; subst hr2; omega
        · split_ifs at hr3
          · simp at hr3; subst hr3; exact h1
          · simp at hr3
        · exact doubleRunsAux_pos_wt rs 0 (hi - min len hi) hrs r hr4

theorem maxWt_append (a b : List (ℕ × ℕ)) :
    maxWt (a ++ b) = max (maxWt a) (maxWt b) := by
  induction a with
  | nil => simp [maxWt]
  | cons x xs ih => simp [maxWt, ih, max_assoc]

theorem doubleRunsAux_maxWt : ∀ (runs : List (ℕ × ℕ)) (lo hi : ℕ),
    maxWt (doubleRunsAux runs lo hi) ≤ 2 * maxWt runs
  | [], _, _ => by simp [doubleRunsAux, maxWt]
  | (len, wt) :: rs, lo, hi => by
    by_cases hc1 : hi ≤ lo
    · simp only [doubleRunsAux, hc1, ↓reduceIte, doubleRunsAux_noop rs 0 0 le_rfl]; omega
    · by_cases hc2 : len ≤ lo
      · simp only [doubleRunsAux, hc1, hc2, ↓reduceIte, maxWt]
        have := doubleRunsAux_maxWt rs (lo - len) (hi - len); omega
      · simp only [doubleRunsAux, hc1, hc2, ↓reduceIte, maxWt_append]
        have hrec := doubleRunsAux_maxWt rs 0 (hi - min len hi)
        simp only [maxWt]
        split_ifs <;> simp [maxWt] <;> omega

theorem wtAt_append (a b : List (ℕ × ℕ)) (z : ℕ) :
    wtAt (a ++ b) z = if z < totalLen a then wtAt a z else wtAt b (z - totalLen a) := by
  induction a generalizing z with
  | nil => simp [totalLen]
  | cons r rs ih =>
    simp only [List.cons_append, wtAt, totalLen]
    by_cases h1 : z < r.1
    · simp [h1, show z < r.1 + totalLen rs by omega]
    · simp only [h1, ↓reduceIte, ih (z - r.1)]
      by_cases h2 : z < r.1 + totalLen rs
      · simp [h2, show z - r.1 < totalLen rs by omega]
      · simp [h2, show ¬(z - r.1 < totalLen rs) by omega, Nat.sub_sub]

theorem doubleRunsAux_wtAt : ∀ (runs : List (ℕ × ℕ)) (lo hi z : ℕ),
    wtAt (doubleRunsAux runs lo hi) z =
      if lo ≤ z ∧ z < hi then 2 * wtAt runs z else wtAt runs z
  | [], _, _, _ => by simp [doubleRunsAux, wtAt]
  | (len, wt) :: rs, lo, hi, z => by
    by_cases hc1 : hi ≤ lo
    · simp only [doubleRunsAux, hc1, ↓reduceIte, doubleRunsAux_noop rs 0 0 le_rfl]
      rw [ite_eq_right (by omega)]
    · by_cases hc2 : len ≤ lo
      · simp only [doubleRunsAux, hc1, hc2, ↓reduceIte, wtAt]
        by_cases hz : z < len
        · simp [hz, show ¬(lo ≤ z ∧ z < hi) by omega]
        · simp only [hz, ↓reduceIte, doubleRunsAux_wtAt rs (lo - len) (hi - len) (z - len)]
          by_cases hmem : lo ≤ z ∧ z < hi
          · rw [ite_eq_left (show lo - len ≤ z - len ∧ z - len < hi - len by omega), ite_eq_left hmem]
          · rw [ite_eq_right (show ¬(lo - len ≤ z - len ∧ z - len < hi - len) by omega), ite_eq_right hmem]
      · simp only [doubleRunsAux, hc1, hc2, ↓reduceIte]
        set endIn := min len hi
        set p1 := if 0 < lo then [(lo, wt)] else []
        set p2 := [(endIn - lo, 2 * wt)]
        set p3 := if endIn < len then [(len - endIn, wt)] else []
        have htl1 : totalLen p1 = lo := by
          dsimp only [p1]; split_ifs
          · simp [totalLen]
          · simp [totalLen]; omega
        have htl2 : totalLen p2 = endIn - lo := by simp [p2, totalLen]
        have htl3 : totalLen p3 = len - endIn := by
          dsimp only [p3]; split_ifs
          · simp [totalLen]
          · simp [totalLen]; omega
        have htl123 : totalLen (p1 ++ p2 ++ p3) = len := by
          rw [totalLen_append, totalLen_append, htl1, htl2, htl3]; omega
        rw [wtAt_append, htl123]
        by_cases hz : z < len
        · rw [ite_eq_left hz, wtAt, ite_eq_left hz]
          rw [wtAt_append, wtAt_append, htl1, totalLen_append, htl1, htl2]
          by_cases hz1 : z < lo
          · rw [ite_eq_left (by omega), ite_eq_left hz1, ite_eq_right (by omega)]
            dsimp only [p1]; rw [ite_eq_left (by omega)]; simp [wtAt, hz1]
          · by_cases hz2 : z < endIn
            · rw [ite_eq_left (by omega), ite_eq_right hz1, ite_eq_left (by omega)]
              simp [p2, wtAt, show z - lo < endIn - lo by omega]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              dsimp only [p3]; rw [ite_eq_left (by omega)]
              simp [wtAt, show z - (lo + (endIn - lo)) < len - endIn by omega]
        · rw [ite_eq_right hz, wtAt, ite_eq_right hz, doubleRunsAux_wtAt rs 0 (hi - endIn) (z - len)]
          by_cases hmem : lo ≤ z ∧ z < hi
          · rw [ite_eq_left hmem, ite_eq_left (by omega)]
          · rw [ite_eq_right hmem, ite_eq_right (by omega)]

theorem doubleRunsAux_totalWt (runs : List (ℕ × ℕ)) (lo hi : ℕ)
    (_hlo : lo ≤ hi) (hhi : hi ≤ totalLen runs) :
    totalWt (doubleRunsAux runs lo hi) = totalWt runs + wtInterval runs lo hi := by
  rw [← cumWt_totalLen, doubleRunsAux_totalLen, ← cumWt_totalLen runs]
  unfold cumWt wtInterval
  have hfn : ∀ u ∈ Finset.range (totalLen runs),
      wtAt (doubleRunsAux runs lo hi) u =
        wtAt runs u + if lo ≤ u ∧ u < hi then wtAt runs u else 0 := by
    intro u _
    rw [doubleRunsAux_wtAt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hfn, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

abbrev DRState : Type := List (ℕ × ℕ) × ((ℕ × ℕ) × List (ℕ × ℕ))

def drStep (st : DRState) : DRState :=
  let u := listUncons (0, 0) st.1
  if u.1 then
    let len := u.2.1.1
    let wt := u.2.1.2
    let lo := st.2.1.1
    let hi := st.2.1.2
    let out := st.2.2
    if decide (hi ≤ lo) then
      (u.2.2, ((0, 0), (len, wt) :: out))
    else if decide (len ≤ lo) then
      (u.2.2, ((lo - len, hi - len), (len, wt) :: out))
    else
      let endIn := min len hi
      let out1 := if decide (0 < lo) then (lo, wt) :: out else out
      let out2 := (endIn - lo, 2 * wt) :: out1
      let out3 := if decide (endIn < len) then (len - endIn, wt) :: out2 else out2
      (u.2.2, ((0, hi - endIn), out3))
  else st

theorem drStep_spec : ∀ (k : ℕ) (rem : List (ℕ × ℕ)) (lo hi : ℕ) (out : List (ℕ × ℕ)),
    let st := drStep^[k] (rem, ((lo, hi), out))
    st.2.1.1 ≤ lo ∧
    st.2.1.2 ≤ hi ∧
    (bitEncode st.2.2).length + 10 * (bitEncode st.1).length ≤
      (bitEncode out).length + 10 * (bitEncode rem).length ∧
    (rem.length ≤ k → st.2.2 = (doubleRunsAux rem lo hi).reverse ++ out)
  | 0, rem, lo, hi, out => by
    dsimp only
    refine ⟨le_rfl, le_rfl, le_rfl, fun h => ?_⟩
    cases rem with
    | nil => simp [doubleRunsAux]
    | cons _ _ => simp at h
  | k + 1, rem, lo, hi, out => by
    dsimp only
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil =>
      have hst : drStep ([], ((lo, hi), out)) = ([], ((lo, hi), out)) := rfl
      rw [hst]
      have h := drStep_spec k [] lo hi out
      exact ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2 (Nat.zero_le _)⟩
    | cons r rs =>
      rcases r with ⟨len, wt⟩
      have hst : drStep ((len, wt) :: rs, ((lo, hi), out)) =
          if decide (hi ≤ lo) then (rs, ((0, 0), (len, wt) :: out))
          else if decide (len ≤ lo) then (rs, ((lo - len, hi - len), (len, wt) :: out))
          else
            let endIn := min len hi
            let out1 := if decide (0 < lo) then (lo, wt) :: out else out
            let out2 := (endIn - lo, 2 * wt) :: out1
            let out3 := if decide (endIn < len) then (len - endIn, wt) :: out2 else out2
            (rs, ((0, hi - endIn), out3)) := rfl
      rw [hst]
      by_cases hc1 : hi ≤ lo
      · rw [ite_eq_left (decide_eq_true hc1)]
        have h := drStep_spec k rs 0 0 ((len, wt) :: out)
        refine ⟨by omega, by omega, ?_, fun hk => ?_⟩
        · have h1 := h.2.2.1
          rw [bitEncode_list_cons_len] at h1; rw [bitEncode_list_cons_len]; omega
        · rw [h.2.2.2 (by simp at hk; omega), doubleRunsAux, ite_eq_left hc1,
            List.reverse_cons, List.append_assoc]; rfl
      · rw [ite_eq_right (by rw [decide_eq_false hc1]; exact Bool.false_ne_true)]
        by_cases hc2 : len ≤ lo
        · rw [ite_eq_left (decide_eq_true hc2)]
          have h := drStep_spec k rs (lo - len) (hi - len) ((len, wt) :: out)
          refine ⟨by omega, by omega, ?_, fun hk => ?_⟩
          · have h1 := h.2.2.1
            rw [bitEncode_list_cons_len] at h1; rw [bitEncode_list_cons_len]; omega
          · rw [h.2.2.2 (by simp at hk; omega), doubleRunsAux, ite_eq_right hc1, ite_eq_left hc2,
              List.reverse_cons, List.append_assoc]; rfl
        · rw [ite_eq_right (by rw [decide_eq_false hc2]; exact Bool.false_ne_true)]
          set endIn := min len hi
          set out1 := if decide (0 < lo) then (lo, wt) :: out else out
          set out2 := (endIn - lo, 2 * wt) :: out1
          set out3 := if decide (endIn < len) then (len - endIn, wt) :: out2 else out2
          have h := drStep_spec k rs 0 (hi - endIn) out3
          have hle_enc : ∀ a b : ℕ, a ≤ b → (bitEncode a).length ≤ (bitEncode b).length := by
            intro a b hab
            exact length_encodeNat_le (lt_of_le_of_lt hab (lt_two_pow_bitEncode_nat b))
          have hwt2 : (bitEncode (2 * wt)).length ≤ (bitEncode wt).length + 1 := by
            have hlt := lt_two_pow_bitEncode_nat wt
            exact length_encodeNat_le (by rw [pow_succ]; omega)
          have hl1 : (bitEncode out1).length ≤ (bitEncode out).length +
              (2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + 1) := by
            dsimp only [out1]; split_ifs
            · rw [bitEncode_list_cons_len, bitEncode_pair_len]
              have := hle_enc lo len (by omega); omega
            · omega
          have hl2 : (bitEncode out2).length ≤ (bitEncode out1).length +
              (2 * (2 * (bitEncode len).length + 1 + ((bitEncode wt).length + 1)) + 1) := by
            dsimp only [out2]; rw [bitEncode_list_cons_len, bitEncode_pair_len]
            have := hle_enc (endIn - lo) len (by omega); omega
          have hl3 : (bitEncode out3).length ≤ (bitEncode out2).length +
              (2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + 1) := by
            dsimp only [out3]; split_ifs
            · rw [bitEncode_list_cons_len, bitEncode_pair_len]
              have := hle_enc (len - endIn) len (by omega); omega
            · omega
          change (drStep^[k] (rs, ((0, hi - endIn), out3))).2.1.1 ≤ lo ∧
            (drStep^[k] (rs, ((0, hi - endIn), out3))).2.1.2 ≤ hi ∧
            (bitEncode (drStep^[k] (rs, ((0, hi - endIn), out3))).2.2).length +
              10 * (bitEncode (drStep^[k] (rs, ((0, hi - endIn), out3))).1).length ≤
              (bitEncode out).length + 10 * (bitEncode ((len, wt) :: rs)).length ∧
            (((len, wt) :: rs).length ≤ k + 1 →
              (drStep^[k] (rs, ((0, hi - endIn), out3))).2.2 =
                (doubleRunsAux ((len, wt) :: rs) lo hi).reverse ++ out)
          have h_lo := h.1; have h_hi := h.2.1; have h_len := h.2.2.1; have h_rev := h.2.2.2
          refine ⟨by omega, by omega, ?_, fun hk => ?_⟩
          · have hcons : (bitEncode ((len, wt) :: rs)).length =
                2 * (2 * (bitEncode len).length + 1 + (bitEncode wt).length) + 1 + (bitEncode rs).length := by
              rw [bitEncode_list_cons_len, bitEncode_pair_len]
            omega
          · rw [h_rev (by simp at hk; omega), doubleRunsAux, ite_eq_right hc1, ite_eq_right hc2]
            dsimp only [out3, out2, out1, endIn]
            by_cases hlo0 : 0 < lo <;> by_cases hend : min len hi < len <;>
              simp [hlo0, hend, List.append_assoc]

def doubleRuns (p : List (ℕ × ℕ) × (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((drStep^[(List.replicate (bitEncode p.1).length false).length] (p.1, (p.2, []))).2.2).reverse

theorem doubleRuns_eq (runs : List (ℕ × ℕ)) (b : ℕ × ℕ) :
    doubleRuns (runs, b) = doubleRunsAux runs b.1 b.2 := by
  dsimp only [doubleRuns]
  rw [List.length_replicate,
    (drStep_spec (bitEncode runs).length runs b.1 b.2 []).2.2.2 (list_len_le_bitEncode runs),
    List.append_nil, List.reverse_reverse]

theorem isPolyTime_doubleRuns : IsPolyTime doubleRuns := by
  have hstep : IsPolyTime drStep := by
    have hid : IsPolyTime (id : DRState → DRState) := isPolyTime_id
    have hu := isPolyTime_seq (pt_fst hid) (isPolyTime_listUncons (0, 0))
    have hrem' := pt_snd (pt_snd hu)
    have hr := pt_fst (pt_snd hu)
    have hlen := pt_fst hr
    have hwt := pt_snd hr
    have hlo := pt_fst (pt_fst (pt_snd hid))
    have hhi := pt_snd (pt_fst (pt_snd hid))
    have hout := pt_snd (pt_snd hid)
    have hbr1 := isPolyTime_pair hrem' (isPolyTime_pair (isPolyTime_const (0, 0)) (pt_cons hr hout))
    have hbr2 := isPolyTime_pair hrem'
      (isPolyTime_pair (isPolyTime_pair (pt_sub hlo hlen) (pt_sub hhi hlen)) (pt_cons hr hout))
    have hend := pt_min hlen hhi
    have hout1 := isPolyTime_ite (pt_lt (isPolyTime_const 0) hlo)
      (pt_cons (isPolyTime_pair hlo hwt) hout) hout
    have hout2 := pt_cons (isPolyTime_pair (pt_sub hend hlo) (isPolyTime_seq hwt isPolyTime_natDouble)) hout1
    have hout3 := isPolyTime_ite (pt_lt hend hlen)
      (pt_cons (isPolyTime_pair (pt_sub hlen hend) hwt) hout2) hout2
    have hbr3 := isPolyTime_pair hrem'
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (pt_sub hhi hend)) hout3)
    exact isPolyTime_ite (pt_fst hu)
      (isPolyTime_ite (pt_le hhi hlo) hbr1 (isPolyTime_ite (pt_le hlen hlo) hbr2 hbr3))
      hid
  have hiter : IsPolyTime (fun q : List Bool × DRState => drStep^[q.1.length] q.2) := by
    refine isPolyTime_iter drStep hstep (20 * Polynomial.X + 20)
      (fun u ⟨rem, ⟨⟨lo, hi⟩, out⟩⟩ k _ => ?_)
    set st := drStep^[k] (rem, ((lo, hi), out))
    obtain ⟨h1, h2, h3, _⟩ := drStep_spec k rem lo hi out
    have h1' : st.2.1.1 ≤ lo := h1
    have h2' : st.2.1.2 ≤ hi := h2
    have h3' : (bitEncode st.2.2).length + 10 * (bitEncode st.1).length ≤
        (bitEncode out).length + 10 * (bitEncode rem).length := h3
    have hlo_len : (bitEncode st.2.1.1).length ≤ (bitEncode lo).length :=
      length_encodeNat_le (lt_of_le_of_lt h1' (lt_two_pow_bitEncode_nat lo))
    have hhi_len : (bitEncode st.2.1.2).length ≤ (bitEncode hi).length :=
      length_encodeNat_le (lt_of_le_of_lt h2' (lt_two_pow_bitEncode_nat hi))
    have hL : (bitEncode (u, (rem, ((lo, hi), out)))).length =
        2 * (3 * u.length) + 1 + (2 * (bitEncode rem).length + 1 +
          (2 * (2 * (bitEncode lo).length + 1 + (bitEncode hi).length) + 1 + (bitEncode out).length)) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
        bitEncode_listBool_length]
    have hst_len : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 +
          (2 * (2 * (bitEncode st.2.1.1).length + 1 + (bitEncode st.2.1.2).length) + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2,
        bitEncode_pair_len st.2.1.1 st.2.1.2]
    change (bitEncode st).length ≤ _
    rw [hst_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hid : IsPolyTime (id : List (ℕ × ℕ) × (ℕ × ℕ) → _) := isPolyTime_id
  have hprep : IsPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      (List.replicate (bitEncode p.1).length false, (p.1, (p.2, ([] : List (ℕ × ℕ)))))) :=
    isPolyTime_pair (isPolyTime_seq (pt_fst hid) isPolyTime_unaryLen)
      (isPolyTime_pair (pt_fst hid) (isPolyTime_pair (pt_snd hid) (isPolyTime_const [])))
  have hres : IsPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      ((drStep^[(List.replicate (bitEncode p.1).length false).length] (p.1, (p.2, []))).2.2).reverse) :=
    isPolyTime_seq (pt_snd (pt_snd (isPolyTime_seq hprep hiter))) (isPolyTime_listRev (0, 0))
  exact hres

def updateRow (p : List (List (ℕ × ℕ)) × List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  zipMapD (0, 0) doubleRuns p.1 p.2

theorem isPolyTime_updateRow : IsPolyTime updateRow :=
  isPolyTime_zipMapD ([] : List (ℕ × ℕ)) (0, 0) ([] : List (ℕ × ℕ)) doubleRuns isPolyTime_doubleRuns

def updateTable (p : List (List (List (ℕ × ℕ))) × List (List (ℕ × ℕ))) :
    List (List (List (ℕ × ℕ))) :=
  zipMapD [] updateRow p.1 p.2

theorem isPolyTime_updateTable : IsPolyTime updateTable :=
  isPolyTime_zipMapD ([] : List (List (ℕ × ℕ))) ([] : List (ℕ × ℕ)) ([] : List (List (ℕ × ℕ)))
    updateRow isPolyTime_updateRow

end OMA.Helpers

end BayesSearch
