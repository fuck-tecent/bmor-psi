import Conjectures.ArxivProblems.BayesSecurity.SearchWeights

/- Adapted for Goldbach from Open Math Agents PR 35515 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace BayesSearch

open Turing Computability ComplexityTheory StateTransition BitstringEncoding
open Arxiv.BayesGames

namespace OMA.Helpers

/- ## Section 6: MWU Search Engine, Polynomial-Time Proof, and Elementary Termination -/

section MWUEngine

variable
  (lp : ℕ × List (List ℚ × ℚ) → List ℚ)
  (eta : GameInput → ℚ)
  (patLP : GameInput × List ℚ → ℕ × List (List ℚ × ℚ))
  (decode : GameInput × List ℚ → EquilibriumOutput)
  (grid : GameInput × ℚ → ℕ)
  (sweep : (GameInput × ℚ) × List (List (List ℕ)) → List ℚ × List (List (ℕ × ℕ)))

abbrev MWUCtx : Type := (GameInput × ℚ) × (List Bool × ℕ)
abbrev MWUTable : Type := List (List (List (ℕ × ℕ)))
abbrev MWUState : Type := MWUCtx × (Bool × (EquilibriumOutput × MWUTable))

def tryDecode
    (p : MWUCtx × MWUTable) : EquilibriumOutput :=
  let Q := tableQuantiles (p.1.2, p.2)
  let xB := sweep (p.1.1, Q)
  let L := patLP (p.1.1.1, xB.1)
  let y := lp L
  decode (p.1.1.1, y)

theorem isPolyTime_tryDecode
    (hlp : IsPolyTime lp) (hpat : IsPolyTime patLP)
    (hdec : IsPolyTime decode) (hsweep : IsPolyTime sweep) :
    IsPolyTime (tryDecode lp patLP decode sweep) := by
  have hid : IsPolyTime (id : MWUCtx × MWUTable → _) := isPolyTime_id
  have hQ := isPolyTime_seq (isPolyTime_pair (pt_snd (pt_fst hid)) (pt_snd hid))
    isPolyTime_tableQuantiles
  have hxB := isPolyTime_seq (isPolyTime_pair (pt_fst (pt_fst hid)) hQ) hsweep
  have hL := isPolyTime_seq (isPolyTime_pair (pt_fst (pt_fst (pt_fst hid))) (pt_fst hxB)) hpat
  have hy := isPolyTime_seq hL hlp
  have hres : IsPolyTime (fun p : MWUCtx × MWUTable =>
      decode (p.1.1.1, lp (patLP (p.1.1.1, (sweep (p.1.1, tableQuantiles (p.1.2, p.2))).1)))) :=
    isPolyTime_seq (isPolyTime_pair (pt_fst (pt_fst (pt_fst hid))) hy) hdec
  exact hres

def mwuStep (st : MWUState) : MWUState :=
  if st.2.1 then st
  else
    let Q := tableQuantiles (st.1.2, st.2.2.2)
    let xB := sweep (st.1.1, Q)
    let L := patLP (st.1.1.1, xB.1)
    let y := lp L
    if checkLP (L, y) then
      (st.1, (true, (decode (st.1.1.1, y), st.2.2.2)))
    else
      (st.1, (false, (st.2.2.1, updateTable (st.2.2.2, xB.2))))

theorem isPolyTime_mwuStep
    (hlp : IsPolyTime lp) (hpat : IsPolyTime patLP)
    (hdec : IsPolyTime decode) (hsweep : IsPolyTime sweep) :
    IsPolyTime (mwuStep lp patLP decode sweep) := by
  have hid : IsPolyTime (id : MWUState → MWUState) := isPolyTime_id
  have hctx := pt_fst hid
  have hfound := pt_fst (pt_snd hid)
  have hans := pt_fst (pt_snd (pt_snd hid))
  have htab := pt_snd (pt_snd (pt_snd hid))
  have hQ := isPolyTime_seq (isPolyTime_pair (pt_snd hctx) htab) isPolyTime_tableQuantiles
  have hxB := isPolyTime_seq (isPolyTime_pair (pt_fst hctx) hQ) hsweep
  have hL := isPolyTime_seq (isPolyTime_pair (pt_fst (pt_fst hctx)) (pt_fst hxB)) hpat
  have hy := isPolyTime_seq hL hlp
  have hchk := isPolyTime_seq (isPolyTime_pair hL hy) isPolyTime_checkLP
  have hsol := isPolyTime_seq (isPolyTime_pair (pt_fst (pt_fst hctx)) hy) hdec
  have htab' := isPolyTime_seq (isPolyTime_pair htab (pt_snd hxB)) isPolyTime_updateTable
  have hbrT := isPolyTime_pair hctx (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hsol htab))
  have hbrF := isPolyTime_pair hctx (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hans htab'))
  exact isPolyTime_ite hfound hid (isPolyTime_ite hchk hbrT hbrF)

/- ### Table Evolution & Space Bounds for `isPolyTime_iter (mwuStep ...)` -/

def CellEvolves (t : ℕ) (c0 c : List (ℕ × ℕ)) : Prop :=
  c.length ≤ c0.length + 2 * t ∧ totalLen c = totalLen c0 ∧ maxWt c ≤ 2 ^ t * maxWt c0

def RowEvolves (t : ℕ) (r0 r : List (List (ℕ × ℕ))) : Prop :=
  r.length = r0.length ∧ ∀ j < r0.length, CellEvolves t (r0[j]?.getD []) (r[j]?.getD [])

def TableEvolves (t : ℕ) (t0 tab : MWUTable) : Prop :=
  tab.length = t0.length ∧ ∀ i < t0.length, RowEvolves t (t0[i]?.getD []) (tab[i]?.getD [])

theorem cellEvolves_refl (c0 : List (ℕ × ℕ)) : CellEvolves 0 c0 c0 := by
  exact ⟨by simp, rfl, by simp⟩

theorem cellEvolves_mono {t1 t2 : ℕ} {c0 c : List (ℕ × ℕ)} (h : t1 ≤ t2)
    (hc : CellEvolves t1 c0 c) : CellEvolves t2 c0 c := by
  have hc1 := hc.1
  refine ⟨by omega, hc.2.1, le_trans hc.2.2 ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem cellEvolves_step {t : ℕ} {c0 c : List (ℕ × ℕ)} (hc : CellEvolves t c0 c)
    (b : ℕ × ℕ) : CellEvolves (t + 1) c0 (doubleRuns (c, b)) := by
  have hc1 := hc.1
  rw [doubleRuns_eq]
  refine ⟨le_trans (doubleRunsAux_len c b.1 b.2) (by omega),
    by rw [doubleRunsAux_totalLen, hc.2.1], ?_⟩
  calc maxWt (doubleRunsAux c b.1 b.2)
      ≤ 2 * maxWt c := doubleRunsAux_maxWt c b.1 b.2
    _ ≤ 2 * (2 ^ t * maxWt c0) := Nat.mul_le_mul_left 2 hc.2.2
    _ = 2 ^ (t + 1) * maxWt c0 := by rw [pow_succ]; ring

theorem rowEvolves_refl (r0 : List (List (ℕ × ℕ))) : RowEvolves 0 r0 r0 :=
  ⟨rfl, fun _ _ => cellEvolves_refl _⟩

theorem rowEvolves_mono {t1 t2 : ℕ} {r0 r : List (List (ℕ × ℕ))} (h : t1 ≤ t2)
    (hr : RowEvolves t1 r0 r) : RowEvolves t2 r0 r :=
  ⟨hr.1, fun j hj => cellEvolves_mono h (hr.2 j hj)⟩

theorem rowEvolves_step {t : ℕ} {r0 r : List (List (ℕ × ℕ))} (hr : RowEvolves t r0 r)
    (brow : List (ℕ × ℕ)) : RowEvolves (t + 1) r0 (updateRow (r, brow)) := by
  dsimp only [updateRow]
  refine ⟨by rw [zipMapD_length, hr.1], fun j hj => ?_⟩
  rw [zipMapD_getElem?]
  have hr1 := hr.1
  have hjr : j < r.length := by omega
  have hsome : r[j]? = some r[j] := List.getElem?_eq_getElem hjr
  rw [hsome, Option.map_some, Option.getD_some]
  have hcj := hr.2 j hj
  rw [hsome, Option.getD_some] at hcj
  exact cellEvolves_step hcj (brow[j]?.getD (0, 0))

theorem tableEvolves_refl (t0 : MWUTable) : TableEvolves 0 t0 t0 :=
  ⟨rfl, fun _ _ => rowEvolves_refl _⟩

theorem tableEvolves_mono {t1 t2 : ℕ} {t0 tab : MWUTable} (h : t1 ≤ t2)
    (ht : TableEvolves t1 t0 tab) : TableEvolves t2 t0 tab :=
  ⟨ht.1, fun i hi => rowEvolves_mono h (ht.2 i hi)⟩

theorem tableEvolves_step {t : ℕ} {t0 tab : MWUTable} (ht : TableEvolves t t0 tab)
    (B : List (List (ℕ × ℕ))) : TableEvolves (t + 1) t0 (updateTable (tab, B)) := by
  dsimp only [updateTable]
  refine ⟨by rw [zipMapD_length, ht.1], fun i hi => ?_⟩
  rw [zipMapD_getElem?]
  have ht1 := ht.1
  have hit : i < tab.length := by omega
  have hsome : tab[i]? = some tab[i] := List.getElem?_eq_getElem hit
  rw [hsome, Option.map_some, Option.getD_some]
  have hri := ht.2 i hi
  rw [hsome, Option.getD_some] at hri
  exact rowEvolves_step hri (B[i]?.getD [])

theorem bitEncode_list_bound {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, (bitEncode x).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [bitEncode_list_nil]
  | cons a t ih =>
    rw [bitEncode_list_cons_len, List.length_cons, Nat.add_mul, one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem bitEncode_tableEvolves_bound {t : ℕ} {t0 tab : MWUTable}
    (ht : TableEvolves t t0 tab) :
    let L0 := (bitEncode t0).length
    let Mcell := (L0 + 2 * t) * (6 * L0 + 2 * t + 9)
    let Mrow := L0 * (2 * Mcell + 1)
    (bitEncode tab).length ≤ L0 * (2 * Mrow + 1) := by
  dsimp only
  set L0 := (bitEncode t0).length
  set Mcell := (L0 + 2 * t) * (6 * L0 + 2 * t + 9)
  set Mrow := L0 * (2 * Mcell + 1)
  have htab_len : tab.length ≤ L0 := by rw [ht.1]; exact list_len_le_bitEncode t0
  have hrows : ∀ row ∈ tab, (bitEncode row).length ≤ Mrow := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have ht1 := ht.1
    have hi0 : i < t0.length := by omega
    have hri := ht.2 i hi0
    have hsome_tab : tab[i]? = some tab[i] := List.getElem?_eq_getElem hi
    have hsome_t0 : t0[i]? = some t0[i] := List.getElem?_eq_getElem hi0
    rw [hsome_tab, hsome_t0, Option.getD_some, Option.getD_some] at hri
    have hrow0_le : (bitEncode t0[i]).length ≤ L0 := bitEncode_mem_le (List.getElem_mem hi0)
    have hrow_len : tab[i].length ≤ L0 := by
      rw [hri.1]; exact le_trans (list_len_le_bitEncode _) hrow0_le
    have hcells : ∀ cell ∈ tab[i], (bitEncode cell).length ≤ Mcell := by
      intro cell hcell
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcell
      have hr1 := hri.1
      have hj0 : j < t0[i].length := by omega
      have hcj := hri.2 j hj0
      have hs1 : tab[i][j]? = some tab[i][j] := List.getElem?_eq_getElem hj
      have hs0 : t0[i][j]? = some t0[i][j] := List.getElem?_eq_getElem hj0
      rw [hs1, hs0, Option.getD_some, Option.getD_some] at hcj
      have hc0_le : (bitEncode t0[i][j]).length ≤ L0 :=
        le_trans (bitEncode_mem_le (List.getElem_mem hj0)) hrow0_le
      have hclen : tab[i][j].length ≤ L0 + 2 * t :=
        le_trans hcj.1 (Nat.add_le_add_right (le_trans (list_len_le_bitEncode _) hc0_le) _)
      have hruns : ∀ r ∈ tab[i][j], (bitEncode r).length ≤ 3 * L0 + t + 4 := by
        intro r hr
        have hr1 : r.1 < 2 ^ (L0 + 1) := by
          have h1 : r.1 ≤ totalLen tab[i][j] := run_le_totalLen hr
          rw [hcj.2.1] at h1
          have h2 := totalLen_lt_pow t0[i][j]
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))
        have hr2 : r.2 < 2 ^ (t + L0 + 1) := by
          have h1 : r.2 ≤ maxWt tab[i][j] := run_le_maxWt hr
          have h2 := maxWt_lt_pow t0[i][j]
          have h3 : 2 ^ t * maxWt t0[i][j] < 2 ^ t * 2 ^ (L0 + 1) :=
            Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))
              (by positivity)
          rw [← pow_add] at h3
          exact lt_of_le_of_lt (le_trans h1 hcj.2.2) (by simpa [Nat.add_assoc] using h3)
        have hb1 : (bitEncode r.1).length ≤ L0 + 1 := length_encodeNat_le hr1
        have hb2 : (bitEncode r.2).length ≤ t + L0 + 1 := length_encodeNat_le hr2
        rw [bitEncode_pair_len]; omega
      have hcb := bitEncode_list_bound tab[i][j] (3 * L0 + t + 4) hruns
      calc (bitEncode tab[i][j]).length
          ≤ tab[i][j].length * (2 * (3 * L0 + t + 4) + 1) := hcb
        _ ≤ (L0 + 2 * t) * (6 * L0 + 2 * t + 9) := Nat.mul_le_mul hclen (by omega)
    exact le_trans (bitEncode_list_bound tab[i] Mcell hcells) (Nat.mul_le_mul_right _ hrow_len)
  exact le_trans (bitEncode_list_bound tab Mrow hrows) (Nat.mul_le_mul_right _ htab_len)

theorem mwuStep_of_true {st : MWUState} (h : st.2.1 = true) :
    mwuStep lp patLP decode sweep st = st := by
  simp [mwuStep, h]

theorem mwuStep_of_false {st : MWUState} (h : st.2.1 = false) :
    mwuStep lp patLP decode sweep st =
      let Q := tableQuantiles (st.1.2, st.2.2.2)
      let xB := sweep (st.1.1, Q)
      let L := patLP (st.1.1.1, xB.1)
      let y := lp L
      if checkLP (L, y) then (st.1, (true, (decode (st.1.1.1, y), st.2.2.2)))
      else (st.1, (false, (st.2.2.1, updateTable (st.2.2.2, xB.2)))) := by
  simp [mwuStep, h]

theorem mwuStep_inv : ∀ (k : ℕ) (ctx : MWUCtx) (found : Bool) (ans : EquilibriumOutput)
    (tab0 : MWUTable),
    let st := (mwuStep lp patLP decode sweep)^[k] (ctx, (found, (ans, tab0)))
    st.1 = ctx ∧
    TableEvolves k tab0 st.2.2.2 ∧
    (st.2.2.1 = ans ∨ ∃ tab', TableEvolves k tab0 tab' ∧
      st.2.2.1 = tryDecode lp patLP decode sweep (ctx, tab'))
  | 0, ctx, found, ans, tab0 => by
    dsimp only
    exact ⟨rfl, tableEvolves_refl tab0, Or.inl rfl⟩
  | k + 1, ctx, found, ans, tab0 => by
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (mwuStep lp patLP decode sweep)^[k] (ctx, (found, (ans, tab0)))
    obtain ⟨hctx, htab, hans⟩ := mwuStep_inv k ctx found ans tab0
    change let st' := mwuStep lp patLP decode sweep st; _
    dsimp only
    by_cases hf : st.2.1 = true
    · have hst' : mwuStep lp patLP decode sweep st = st := by
        simp only [mwuStep, hf, ↓reduceIte]
      rw [hst']
      refine ⟨hctx, tableEvolves_mono (by omega) htab, ?_⟩
      rcases hans with h1 | ⟨tab', hte, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨tab', tableEvolves_mono (by omega) hte, h2⟩
    · have hf' : st.2.1 = false := Bool.eq_false_iff.mpr hf
      set Q := tableQuantiles (st.1.2, st.2.2.2)
      set xB := sweep (st.1.1, Q)
      set L := patLP (st.1.1.1, xB.1)
      set y := lp L
      by_cases hchk : checkLP (L, y) = true
      · have hst' : mwuStep lp patLP decode sweep st =
            (st.1, (true, (decode (st.1.1.1, y), st.2.2.2))) := by
          rw [mwuStep_of_false lp patLP decode sweep hf']
          exact ite_eq_left hchk
        rw [hst']
        refine ⟨hctx, tableEvolves_mono (by omega) htab, Or.inr ⟨st.2.2.2, tableEvolves_mono (by omega) htab, ?_⟩⟩
        dsimp only [tryDecode, y, L, xB, Q]
        rw [hctx]
      · have hchk' : checkLP (L, y) = false := Bool.eq_false_iff.mpr hchk
        have hst' : mwuStep lp patLP decode sweep st =
            (st.1, (false, (st.2.2.1, updateTable (st.2.2.2, xB.2)))) := by
          rw [mwuStep_of_false lp patLP decode sweep hf']
          exact ite_eq_right (by rw [hchk']; exact Bool.false_ne_true)
        rw [hst']
        refine ⟨hctx, tableEvolves_step htab xB.2, ?_⟩
        rcases hans with h1 | ⟨tab', hte, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨tab', tableEvolves_mono (by omega) hte, h2⟩

theorem isPolyTime_mwuIter
    (hlp : IsPolyTime lp) (hpat : IsPolyTime patLP)
    (hdec : IsPolyTime decode) (hsweep : IsPolyTime sweep) :
    IsPolyTime (fun p : List Bool × MWUState => (mwuStep lp patLP decode sweep)^[p.1.length] p.2) := by
  have hstep := isPolyTime_mwuStep lp patLP decode sweep hlp hpat hdec hsweep
  obtain ⟨Pdec, hPdec⟩ := isPolyTime_output_bound (isPolyTime_tryDecode lp patLP decode sweep hlp hpat hdec hsweep)
  let Ptab : Polynomial ℕ := 96 * Polynomial.X ^ 4 + 108 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X
  let S : Polynomial ℕ := 10 * Polynomial.X + 20 + 2 * Pdec.comp (2 * Polynomial.X + 1 + Ptab) + Ptab
  refine isPolyTime_iter (mwuStep lp patLP decode sweep) hstep S
    (fun u ⟨ctx, ⟨found, ⟨ans, tab0⟩⟩⟩ k hk => ?_)
  set L := (bitEncode (u, (ctx, (found, (ans, tab0))))).length
  have hL : L = 2 * (3 * u.length) + 1 + (2 * (bitEncode ctx).length + 1 +
      (2 * 1 + 1 + (2 * (bitEncode ans).length + 1 + (bitEncode tab0).length))) := by
    dsimp only [L]
    rw [bitEncode_pair_len u (ctx, (found, (ans, tab0))),
      bitEncode_pair_len ctx (found, (ans, tab0)),
      bitEncode_pair_len found (ans, tab0),
      bitEncode_pair_len ans tab0,
      bitEncode_listBool_length, bitEncode_bool_len]
  have htab_eval : ∀ tab', TableEvolves k tab0 tab' → (bitEncode tab').length ≤ Ptab.eval L := by
    intro tab' hte
    have hb := bitEncode_tableEvolves_bound hte
    dsimp only at hb
    set L0 := (bitEncode tab0).length
    have hL0 : L0 ≤ L := by omega
    have hkL : k ≤ L := by omega
    have hMc : (L0 + 2 * k) * (6 * L0 + 2 * k + 9) ≤ (3 * L) * (8 * L + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hMr : L0 * (2 * ((L0 + 2 * k) * (6 * L0 + 2 * k + 9)) + 1) ≤
        L * (2 * ((3 * L) * (8 * L + 9)) + 1) :=
      Nat.mul_le_mul hL0 (by omega)
    have hMt : L0 * (2 * (L0 * (2 * ((L0 + 2 * k) * (6 * L0 + 2 * k + 9)) + 1)) + 1) ≤
        L * (2 * (L * (2 * ((3 * L) * (8 * L + 9)) + 1)) + 1) :=
      Nat.mul_le_mul hL0 (by omega)
    have hPtab_eq : Ptab.eval L = 96 * L ^ 4 + 108 * L ^ 3 + 2 * L ^ 2 + L := by
      simp [Ptab]
    have hMt_eq : L * (2 * (L * (2 * ((3 * L) * (8 * L + 9)) + 1)) + 1) =
        96 * L ^ 4 + 108 * L ^ 3 + 2 * L ^ 2 + L := by ring
    omega
  set st := (mwuStep lp patLP decode sweep)^[k] (ctx, (found, (ans, tab0)))
  obtain ⟨hctx, htab, hans⟩ := mwuStep_inv lp patLP decode sweep k ctx found ans tab0
  have htab_len : (bitEncode st.2.2.2).length ≤ Ptab.eval L := htab_eval st.2.2.2 htab
  have hans_len : (bitEncode st.2.2.1).length ≤ (bitEncode ans).length +
      Pdec.eval (2 * L + 1 + Ptab.eval L) := by
    rcases hans with h1 | ⟨tab', hte, h2⟩
    · rw [h1]; omega
    · rw [h2]
      have ht' := htab_eval tab' hte
      have harg : (bitEncode (ctx, tab')).length ≤ 2 * L + 1 + Ptab.eval L := by
        rw [bitEncode_pair_len]; omega
      exact le_trans (le_trans (hPdec (ctx, tab')) (poly_mono Pdec harg)) (by omega)
  have hst_len : (bitEncode st).length =
      2 * (bitEncode st.1).length + 1 +
        (2 * 1 + 1 + (2 * (bitEncode st.2.2.1).length + 1 + (bitEncode st.2.2.2).length)) := by
    rw [bitEncode_pair_len st.1 st.2, bitEncode_pair_len st.2.1 st.2.2,
      bitEncode_pair_len st.2.2.1 st.2.2.2, bitEncode_bool_len]
  change (bitEncode st).length ≤ S.eval L
  rw [hst_len, hctx]
  have hS_eq : S.eval L = 10 * L + 20 + 2 * Pdec.eval (2 * L + 1 + Ptab.eval L) + Ptab.eval L := by
    simp [S]
  rw [hS_eq]
  omega

/- ### Full Solver Construction (`mwuSolve`) and `IsPolyTime` Proof -/

def mwuSolve (g : GameInput) : EquilibriumOutput :=
  let eta_g := eta g
  let G_raw := grid (g, eta_g)
  let G := if decide (G_raw = 0) then 1 else G_raw
  let u_k := List.replicate g.2.2.length false
  let u_m := List.replicate g.2.1.length false
  let u_km1 := false :: (u_k ++ u_m)
  let u_J := (u_km1 ++ u_km1) ++ (u_km1 ++ u_km1)
  let u_Jm1 := u_J.tail
  let J := u_J.length
  let u_L := List.replicate (bitEncode G).length false
  let u_R := (unaryMulStep^[u_J.length] (u_L, [])).2
  let initRow := List.replicate u_m.length [(G, 1)]
  let initTable := List.replicate u_k.length initRow
  let initState : MWUState := (((g, eta_g), (u_Jm1, J)), (false, (([], []), initTable)))
  ((mwuStep lp patLP decode sweep)^[u_R.length] initState).2.2.1

theorem isPolyTime_mwuSolve
    (hlp : IsPolyTime lp) (heta : IsPolyTime eta) (hpat : IsPolyTime patLP)
    (hdec : IsPolyTime decode) (hgrid : IsPolyTime grid) (hsweep : IsPolyTime sweep) :
    IsPolyTime (mwuSolve lp eta patLP decode grid sweep) := by
  have hid : IsPolyTime (id : GameInput → GameInput) := isPolyTime_id
  have heta_g : IsPolyTime (fun g : GameInput => eta g) := heta
  have hG_raw : IsPolyTime (fun g : GameInput => grid (g, eta g)) :=
    isPolyTime_seq (isPolyTime_pair hid heta_g) hgrid
  have hG : IsPolyTime (fun g : GameInput => if decide (grid (g, eta g) = 0) then 1 else grid (g, eta g)) :=
    isPolyTime_ite (isPolyTime_seq hG_raw isPolyTime_natIsZero) (isPolyTime_const 1) hG_raw
  have hu_k : IsPolyTime (fun g : GameInput => List.replicate g.2.2.length false) :=
    isPolyTime_seq (pt_snd (pt_snd hid)) (isPolyTime_listToUnary ((0 : ℚ), []))
  have hu_m : IsPolyTime (fun g : GameInput => List.replicate g.2.1.length false) :=
    isPolyTime_seq (pt_fst (pt_snd hid)) (isPolyTime_listToUnary ((0 : ℚ), (0 : ℚ)))
  have hu_km1 : IsPolyTime (fun g : GameInput =>
      false :: (List.replicate g.2.2.length false ++ List.replicate g.2.1.length false)) :=
    isPolyTime_seq (pt_append hu_k hu_m) isPolyTime_unarySucc
  have hu_2 := pt_append hu_km1 hu_km1
  have hu_J := pt_append hu_2 hu_2
  have hu_Jm1 := isPolyTime_seq hu_J (isPolyTime_listTail false)
  have hJ := isPolyTime_seq hu_J (isPolyTime_listLen false)
  have hu_L := isPolyTime_seq hG isPolyTime_unaryLen
  have hu_R := isPolyTime_seq (isPolyTime_pair hu_J hu_L) isPolyTime_uRepeat
  have hcell0 := pt_cons (isPolyTime_pair hG (isPolyTime_const 1)) (isPolyTime_const ([] : List (ℕ × ℕ)))
  have hrow0 := isPolyTime_seq (isPolyTime_pair hu_m hcell0) isPolyTime_listReplicate
  have htab0 := isPolyTime_seq (isPolyTime_pair hu_k hrow0) isPolyTime_listReplicate
  have hinit : IsPolyTime (fun g : GameInput =>
      let eta_g := eta g
      let G := if decide (grid (g, eta_g) = 0) then 1 else grid (g, eta_g)
      let u_k := List.replicate g.2.2.length false
      let u_m := List.replicate g.2.1.length false
      let u_km1 := false :: (u_k ++ u_m)
      let u_J := (u_km1 ++ u_km1) ++ (u_km1 ++ u_km1)
      let u_L := List.replicate (bitEncode G).length false
      let u_R := (unaryMulStep^[u_J.length] (u_L, [])).2
      (u_R, ((((g, eta_g), (u_J.tail, u_J.length)),
        (false, (([], []), List.replicate u_k.length (List.replicate u_m.length [(G, 1)])))) : MWUState))) :=
    isPolyTime_pair hu_R
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hid heta_g) (isPolyTime_pair hu_Jm1 hJ))
        (isPolyTime_pair (isPolyTime_const false)
          (isPolyTime_pair (isPolyTime_const (([] : List ℚ), ([] : List (List ℚ)))) htab0)))
  have hiter := isPolyTime_mwuIter lp patLP decode sweep hlp hpat hdec hsweep
  exact pt_fst (pt_snd (pt_snd (isPolyTime_seq hinit hiter)))

/- ### Elementary Integer Termination Lemmas -/

theorem quantile_avoidance_bound (uJm1 : List Bool) (J : ℕ) (runs : List (ℕ × ℕ))
    (lo hi : ℕ) (hJ : 1 ≤ J) (hu : uJm1.length = J - 1)
    (hwt : ∀ r ∈ runs, 1 ≤ r.2) (hlen : 1 ≤ totalLen runs)
    (hlo : lo ≤ hi) (hhi : hi ≤ totalLen runs)
    (havoid : ∀ z ∈ cellQuantiles ((uJm1, J), runs), ¬(lo ≤ z ∧ z < hi)) :
    J * wtInterval runs lo hi ≤ totalWt runs := by
  set M := totalWt runs
  have hM : 1 ≤ M := le_trans hlen (totalLen_le_totalWt runs hwt)
  set q := (J * cumWt runs lo) / M
  have hq_lo : q * M ≤ J * cumWt runs lo := Nat.div_mul_le_self _ _
  have hq_hi : J * cumWt runs lo < (q + 1) * M := by
    rw [mul_comm (q + 1) M]
    exact Nat.lt_mul_div_succ (J * cumWt runs lo) hM
  have hcum_add := cumWt_add_wtInterval runs hlo
  by_cases hqJ : q + 1 < J
  · set r := q + 1
    have hr1 : 1 ≤ r := Nat.succ_pos q
    have hr2 : r < J := hqJ
    have hr_le : r ≤ uJm1.length := by rw [hu]; omega
    have hrmem : findQuantile ((J, r * M), runs) ∈ cellQuantiles ((uJm1, J), runs) :=
      cellQuantiles_mem uJm1 J runs r hr1 hr_le
    obtain ⟨_, hz_lo, hz_hi⟩ := findQuantile_spec J r runs hJ hr1 hr2 hwt hlen
    set z := findQuantile ((J, r * M), runs)
    have hz_lo' : J * cumWt runs z < r * M := hz_lo
    have hz_hi' : r * M ≤ J * cumWt runs (z + 1) := hz_hi
    have hnot := havoid z hrmem
    have hlo_le_z : lo ≤ z := by
      by_contra hlt
      have h1 : z + 1 ≤ lo := by omega
      have h2 := cumWt_mono runs h1
      have h3 : J * cumWt runs (z + 1) ≤ J * cumWt runs lo := Nat.mul_le_mul_left J h2
      omega
    have hhi_le_z : hi ≤ z := by omega
    have hchi : J * cumWt runs hi ≤ J * cumWt runs z :=
      Nat.mul_le_mul_left J (cumWt_mono runs hhi_le_z)
    have hmul_add : J * cumWt runs hi = J * cumWt runs lo + J * wtInterval runs lo hi := by
      rw [hcum_add]; ring
    have hrM : r * M = q * M + M := by dsimp only [r]; ring
    omega
  · have hJm1 : J - 1 ≤ q := by omega
    have hqM : (J - 1) * M ≤ q * M := Nat.mul_le_mul_right M hJm1
    have hchi_M : cumWt runs hi ≤ M := by
      dsimp only [M]; rw [← cumWt_totalLen runs]; exact cumWt_mono runs hhi
    have hJchi : J * cumWt runs hi ≤ J * M := Nat.mul_le_mul_left J hchi_M
    have hmul_add : J * cumWt runs hi = J * cumWt runs lo + J * wtInterval runs lo hi := by
      rw [hcum_add]; ring
    have hJM : J * M = (J - 1) * M + M := by
      conv_lhs => rw [show J = (J - 1) + 1 by omega, Nat.add_mul, one_mul]
    omega

theorem two_pow_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := two_pow_le_factorial (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem geom_half_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k) + (1 / 2 : ℚ) ^ n * 2 = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : (1 / 2 : ℚ) ^ (n + 1) * 2 = (1 / 2 : ℚ) ^ n := by rw [pow_succ]; ring
    linarith

theorem binom_bound (J : ℕ) (hJ : 1 ≤ J) : (J + 1) ^ J ≤ 3 * J ^ J := by
  have hJq : (0 : ℚ) < (J : ℚ) := Nat.cast_pos.mpr hJ
  have hJpow : (0 : ℚ) < (J : ℚ) ^ J := pow_pos hJq J
  suffices hq : (((J + 1) ^ J : ℕ) : ℚ) / (J : ℚ) ^ J ≤ 3 by
    have hq' : (((J + 1) ^ J : ℕ) : ℚ) ≤ 3 * (J : ℚ) ^ J := (div_le_iff₀ hJpow).mp hq
    exact_mod_cast hq'
  have h1 : (((J + 1) ^ J : ℕ) : ℚ) / (J : ℚ) ^ J = (1 + (1 / (J : ℚ))) ^ J := by
    rw [show (1 : ℚ) + 1 / (J : ℚ) = ((J : ℚ) + 1) / (J : ℚ) by field_simp [ne_of_gt hJq],
      div_pow]
    push_cast; rfl
  rw [h1, add_pow]
  have hterm : ∀ k ∈ Finset.range (J + 1),
      (1 : ℚ) ^ k * (1 / (J : ℚ)) ^ (J - k) * (J.choose k : ℚ) =
        (J.choose (J - k) : ℚ) / (J : ℚ) ^ (J - k) := by
    intro k hk
    have hkJ : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [one_pow, one_mul, one_div, inv_pow, ← div_eq_inv_mul, Nat.choose_symm hkJ]
  rw [Finset.sum_congr rfl hterm]
  -- Reindex `k ↦ J - k` via `Finset.sum_range_reflect`
  have href : (∑ k ∈ Finset.range (J + 1), (J.choose (J - k) : ℚ) / (J : ℚ) ^ (J - k)) =
      ∑ k ∈ Finset.range (J + 1), (J.choose k : ℚ) / (J : ℚ) ^ k := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k => (J.choose k : ℚ) / (J : ℚ) ^ k) (J + 1)
  rw [href, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one]
  have hle_half : ∀ k ∈ Finset.range J,
      (J.choose (k + 1) : ℚ) / (J : ℚ) ^ (k + 1) ≤ (1 / 2 : ℚ) ^ k := by
    intro k _
    have hdesc : (k + 1).factorial * J.choose (k + 1) ≤ J ^ (k + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow J (k + 1)
    have hpow2 : 2 ^ k ≤ (k + 1).factorial := by
      simpa using two_pow_le_factorial (k + 1) (by omega)
    have hmul : 2 ^ k * J.choose (k + 1) ≤ J ^ (k + 1) :=
      le_trans (Nat.mul_le_mul_right _ hpow2) hdesc
    have hmulq : (2 : ℚ) ^ k * (J.choose (k + 1) : ℚ) ≤ (J : ℚ) ^ (k + 1) := by exact_mod_cast hmul
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hJkpos : (0 : ℚ) < (J : ℚ) ^ (k + 1) := pow_pos hJq _
    rw [one_div, inv_pow, div_le_iff₀ hJkpos, inv_mul_eq_div, le_div_iff₀ h2pos]
    linarith
  have hsum_le : (∑ k ∈ Finset.range J, (J.choose (k + 1) : ℚ) / (J : ℚ) ^ (k + 1)) ≤
      ∑ k ∈ Finset.range J, (1 / 2 : ℚ) ^ k :=
    Finset.sum_le_sum hle_half
  have hgeom := geom_half_sum J
  have hnonneg : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ J * 2 := by positivity
  linarith

/- ### Main Correctness & Termination Proof for `mwuSolve` -/

theorem mwuSolve_correct
    (Good : GameInput → EquilibriumOutput → Prop)
    (hlp_spec : ∀ n cons, (∀ r ∈ cons, r.1.length = n) → (n = 0 ∨ cons ≠ []) →
      (∃ y : List ℚ, y.length = n ∧
        ∀ r ∈ cons, (∑ j : Fin n, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2) →
      (lp (n, cons)).length = n ∧
      ∀ r ∈ cons, (∑ j : Fin n, r.1[j.val]?.getD 0 * (lp (n, cons))[j.val]?.getD 0) ≤ r.2)
    (g : GameInput)
    (hG_pos : 1 ≤ grid (g, eta g))
    (hpat_spec : ∀ x, let L := patLP (g, x)
      (∀ r ∈ L.2, r.1.length = L.1) ∧ (L.1 = 0 ∨ L.2 ≠ []) ∧
      ∀ y : List ℚ, y.length = L.1 →
        (∀ r ∈ L.2, (∑ j : Fin L.1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2) →
        Good g (decode (g, y)))
    (W : List (ℕ × ℕ × ℕ))
    (hW_len : W.length ≤ g.numTypes + g.numTargets)
    (hW_bnd : ∀ w ∈ W, w.1 < g.numTypes ∧ w.2.1 < g.numTargets ∧ w.2.2 < grid (g, eta g))
    (hW_spec : ∀ Q, let (x, B) := sweep ((g, eta g), Q); let L := patLP (g, x)
      (∃ y : List ℚ, y.length = L.1 ∧
        ∀ r ∈ L.2, (∑ j : Fin L.1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2) ∨
      ((∀ i < g.numTypes, ∀ j < g.numTargets, let b := (B[i]?.getD [])[j]?.getD (0, 0)
          b.1 ≤ b.2 ∧ b.2 ≤ grid (g, eta g) ∧ ∀ z ∈ (Q[i]?.getD [])[j]?.getD [], ¬(b.1 ≤ z ∧ z < b.2)) ∧
        ∃ w ∈ W, let b := (B[w.1]?.getD [])[w.2.1]?.getD (0, 0); b.1 ≤ w.2.2 ∧ w.2.2 < b.2)) :
    Good g (mwuSolve lp eta patLP decode grid sweep g) := by
  dsimp only [mwuSolve]
  set G := grid (g, eta g)
  have hG_if : (if decide (G = 0) then 1 else G) = G := by
    rw [decide_eq_false (by omega)]; rfl
  simp only [hG_if]
  set k := g.numTypes
  set m := g.numTargets
  have hk_def : g.2.2.length = k := rfl
  have hm_def : g.2.1.length = m := rfl
  set u_k := List.replicate g.2.2.length false
  set u_m := List.replicate g.2.1.length false
  set u_km1 := false :: (u_k ++ u_m)
  set u_J := (u_km1 ++ u_km1) ++ (u_km1 ++ u_km1)
  set u_Jm1 := u_J.tail
  set J := u_J.length
  set u_L := List.replicate (bitEncode G).length false
  set u_R := (unaryMulStep^[u_J.length] (u_L, [])).2
  have hJ_val : J = 4 * (k + m + 1) := by
    dsimp only [J, u_J, u_km1, u_k, u_m]
    simp [hk_def, hm_def]; omega
  have hJ_pos : 1 ≤ J := by omega
  have huJm1_len : u_Jm1.length = J - 1 := by
    dsimp only [u_Jm1, J]; simp
  set L := (bitEncode G).length
  have hL_pos : 1 ≤ L := by
    have hne : bitEncode G ≠ [] := by
      intro h; have := (encodeNat_eq_nil_iff G).mp h; omega
    cases h : bitEncode G with
    | nil => exact absurd h hne
    | cons _ _ => simp [L, h]
  have hG_lt_pow : G < 2 ^ L := lt_two_pow_bitEncode_nat G
  have hR_val : u_R.length = J * L := by
    dsimp only [u_R, u_L]
    have := (unaryMulStep_iter u_J.length (List.replicate L false) []).2
    simp only [List.length_replicate, List.length_nil, add_zero] at this
    exact this
  set R := u_R.length
  set initRow := List.replicate u_m.length [(G, 1)]
  set initTable : MWUTable := List.replicate u_k.length initRow
  set ctx : MWUCtx := ((g, eta g), (u_Jm1, J))
  set initState : MWUState := (ctx, (false, (([], []), initTable)))
  set step := mwuStep lp patLP decode sweep
  -- 1. Soundness invariant: whenever found = true, Good g ans holds
  have hsound : ∀ t, (step^[t] initState).1 = ctx ∧
      ((step^[t] initState).2.1 = true → Good g (step^[t] initState).2.2.1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, fun h => by cases h⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set st := step^[t] initState
      obtain ⟨hctx_t, hgood_t⟩ := ih
      by_cases hf : st.2.1 = true
      · have hst' : step st = st := mwuStep_of_true lp patLP decode sweep hf
        rw [hst']; exact ⟨hctx_t, hgood_t⟩
      · have hf' : st.2.1 = false := Bool.eq_false_iff.mpr hf
        set Q := tableQuantiles (st.1.2, st.2.2.2)
        set xB := sweep (st.1.1, Q)
        set LP := patLP (st.1.1.1, xB.1)
        set y := lp LP
        by_cases hchk : checkLP (LP, y) = true
        · have hst' : step st = (st.1, (true, (decode (st.1.1.1, y), st.2.2.2))) := by
            dsimp only [step]; rw [mwuStep_of_false lp patLP decode sweep hf']
            exact ite_eq_left hchk
          rw [hst']
          refine ⟨hctx_t, fun _ => ?_⟩
          have hg1 : st.1.1.1 = g := by rw [hctx_t]
          rw [hg1]
          have hLP_eq : LP = patLP (g, xB.1) := by dsimp only [LP]; rw [hg1]
          obtain ⟨hrows, _, hdec_good⟩ := hpat_spec xB.1
          rw [hLP_eq] at hchk
          have hy_eq : y = lp (patLP (g, xB.1)) := by dsimp only [y]; rw [hLP_eq]
          rw [hy_eq] at hchk ⊢
          obtain ⟨hy_len, hy_feas⟩ := (checkLP_iff _ _ _ hrows).mp hchk
          exact hdec_good (lp (patLP (g, xB.1))) hy_len hy_feas
        · have hchk' : checkLP (LP, y) = false := Bool.eq_false_iff.mpr hchk
          have hst' : step st = (st.1, (false, (st.2.2.1, updateTable (st.2.2.2, xB.2)))) := by
            dsimp only [step]; rw [mwuStep_of_false lp patLP decode sweep hf']
            exact ite_eq_right (by rw [hchk']; exact Bool.false_ne_true)
          rw [hst']
          exact ⟨hctx_t, fun h => by cases h⟩
  -- It suffices to show `(step^[R] initState).2.1 = true`
  suffices hterm : (step^[R] initState).2.1 = true by
    exact (hsound R).2 hterm
  -- 2. Prove termination by contradiction
  by_contra hnot_found
  have hfound_all : ∀ t ≤ R, (step^[t] initState).2.1 = false := by
    intro t ht
    by_contra ht_true
    have ht_eq : (step^[t] initState).2.1 = true := Bool.eq_true_of_not_eq_false ht_true
    have hsticky : ∀ d, (step^[t + d] initState).2.1 = true := by
      intro d; induction d with
      | zero => simpa using ht_eq
      | succ d ihd =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        have hnoop : step (step^[t + d] initState) = step^[t + d] initState :=
          mwuStep_of_true lp patLP decode sweep ihd
        rw [hnoop]; exact ihd
    have := hsticky (R - t)
    rw [Nat.add_sub_cancel' ht] at this
    exact hnot_found this
  -- Track table shape & cell invariants for all t ≤ R
  have htab_inv : ∀ t ≤ R,
      let tab := (step^[t] initState).2.2.2
      tab.length = k ∧
      ∀ i < k, (tab[i]?.getD []).length = m ∧
        ∀ j < m,
          let c := (tab[i]?.getD [])[j]?.getD []
          totalLen c = G ∧ (∀ r ∈ c, 1 ≤ r.2) := by
    intro t ht
    induction t with
    | zero =>
      simp only [Function.iterate_zero_apply]
      dsimp only [initState, initTable, initRow, u_k, u_m]
      refine ⟨by simp [hk_def], fun i hi => ?_⟩
      have hi' : i < g.2.2.length := hi
      simp only [List.length_replicate, List.getElem?_replicate, ite_eq_left hi', Option.getD_some, hm_def]
      refine ⟨trivial, fun j hj => ?_⟩
      simp only [ite_eq_left hj, Option.getD_some]
      refine ⟨by simp [totalLen], fun r hr => ?_⟩
      simp at hr; subst hr; omega
    | succ t ih =>
      obtain ⟨hlen_t, hrows_t⟩ := ih (by omega)
      have hf_t := hfound_all t (by omega)
      have hf_t1 := hfound_all (t + 1) ht
      rw [Function.iterate_succ_apply'] at hf_t1 ⊢
      set st := step^[t] initState
      set Q := tableQuantiles (st.1.2, st.2.2.2)
      set xB := sweep (st.1.1, Q)
      set LP := patLP (st.1.1.1, xB.1)
      set y := lp LP
      have hchk_f : checkLP (LP, y) = false := by
        by_contra hchk_t
        have hct : checkLP (LP, y) = true := Bool.eq_true_of_not_eq_false hchk_t
        have hst' : step st = (st.1, (true, (decode (st.1.1.1, y), st.2.2.2))) := by
          dsimp only [step]; rw [mwuStep_of_false lp patLP decode sweep hf_t]
          exact ite_eq_left hct
        rw [hst'] at hf_t1; cases hf_t1
      have hst' : step st = (st.1, (false, (st.2.2.1, updateTable (st.2.2.2, xB.2)))) := by
        dsimp only [step]; rw [mwuStep_of_false lp patLP decode sweep hf_t]
        exact ite_eq_right (by rw [hchk_f]; exact Bool.false_ne_true)
      rw [hst']
      dsimp only [updateTable]
      refine ⟨by rw [zipMapD_length, hlen_t], fun i hi => ?_⟩
      rw [zipMapD_getElem?]
      have hi_tab : i < st.2.2.2.length := by omega
      have hsi : st.2.2.2[i]? = some st.2.2.2[i] := List.getElem?_eq_getElem hi_tab
      rw [hsi, Option.map_some, Option.getD_some]
      obtain ⟨hrow_len, hcells⟩ := hrows_t i hi
      rw [hsi, Option.getD_some] at hrow_len hcells
      dsimp only [updateRow]
      refine ⟨by rw [zipMapD_length, hrow_len], fun j hj => ?_⟩
      rw [zipMapD_getElem?]
      have hj_row : j < st.2.2.2[i].length := by omega
      have hsj : st.2.2.2[i][j]? = some st.2.2.2[i][j] := List.getElem?_eq_getElem hj_row
      rw [hsj, Option.map_some, Option.getD_some]
      obtain ⟨hclen, hcwt⟩ := hcells j hj
      rw [hsj, Option.getD_some] at hclen hcwt
      rw [doubleRuns_eq]
      exact ⟨by rw [doubleRunsAux_totalLen, hclen], doubleRunsAux_pos_wt _ _ _ hcwt⟩
  -- For every round t < R, extract the blocker intervals & captured witness
  have hround_blk : ∀ t < R,
      let tab := (step^[t] initState).2.2.2
      let Q := tableQuantiles ((u_Jm1, J), tab)
      let xB := sweep ((g, eta g), Q)
      (step^[t + 1] initState).2.2.2 = updateTable (tab, xB.2) ∧
      (∀ i < k, ∀ j < m,
        let b := (xB.2[i]?.getD [])[j]?.getD (0, 0)
        b.1 ≤ b.2 ∧ b.2 ≤ G ∧
        ∀ z ∈ cellQuantiles ((u_Jm1, J), (tab[i]?.getD [])[j]?.getD []), ¬(b.1 ≤ z ∧ z < b.2)) ∧
      ∃ idx : Fin W.length,
        let w := W[idx]
        let b := (xB.2[w.1]?.getD [])[w.2.1]?.getD (0, 0)
        b.1 ≤ w.2.2 ∧ w.2.2 < b.2 := by
    intro t ht
    have hctx_t := (hsound t).1
    have hf_t := hfound_all t (by omega)
    have hf_t1 := hfound_all (t + 1) (by omega)
    rw [Function.iterate_succ_apply'] at hf_t1 ⊢
    set st := step^[t] initState
    have hQ_eq : tableQuantiles (st.1.2, st.2.2.2) = tableQuantiles ((u_Jm1, J), st.2.2.2) := by
      rw [hctx_t]
    have hxB_eq : sweep (st.1.1, tableQuantiles (st.1.2, st.2.2.2)) =
        sweep ((g, eta g), tableQuantiles ((u_Jm1, J), st.2.2.2)) := by
      rw [hQ_eq, hctx_t]
    set Q := tableQuantiles ((u_Jm1, J), st.2.2.2)
    set xB := sweep ((g, eta g), Q)
    have hLP_eq : patLP (st.1.1.1, (sweep (st.1.1, tableQuantiles (st.1.2, st.2.2.2))).1) =
        patLP (g, xB.1) := by rw [hxB_eq, hctx_t]
    have hchk_f : checkLP (patLP (g, xB.1), lp (patLP (g, xB.1))) = false := by
      by_contra hchk_t
      have hct : checkLP (patLP (g, xB.1), lp (patLP (g, xB.1))) = true := Bool.eq_true_of_not_eq_false hchk_t
      have hst' : step st = (st.1, (true, (decode (st.1.1.1, lp (patLP (g, xB.1))), st.2.2.2))) := by
        dsimp only [step]; rw [mwuStep_of_false lp patLP decode sweep hf_t]
        dsimp only; rw [hLP_eq, ite_eq_left hct]
      rw [hst'] at hf_t1; cases hf_t1
    have hupd : (step st).2.2.2 = updateTable (st.2.2.2, xB.2) := by
      dsimp only [step]; rw [mwuStep_of_false lp patLP decode sweep hf_t]
      dsimp only; rw [hLP_eq, ite_eq_right (by rw [hchk_f]; exact Bool.false_ne_true), hxB_eq]
    -- LP is infeasible
    have hinfeas : ¬ ∃ y : List ℚ, y.length = (patLP (g, xB.1)).1 ∧
        ∀ r ∈ (patLP (g, xB.1)).2,
          (∑ j : Fin (patLP (g, xB.1)).1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2 := by
      intro hfeas
      obtain ⟨hrows, hne, _⟩ := hpat_spec xB.1
      have hlp_ok := hlp_spec (patLP (g, xB.1)).1 (patLP (g, xB.1)).2 hrows hne hfeas
      have hct := (checkLP_iff _ _ _ hrows).mpr hlp_ok
      rw [hct] at hchk_f; cases hchk_f
    -- Extract blocker property from hW_spec Q
    have hspec := hW_spec Q
    rcases hspec with hfeas | ⟨havoid, w, hw_mem, hw_hit⟩
    · exact absurd hfeas hinfeas
    · refine ⟨hupd, ?_, ?_⟩
      · intro i hi j hj
        obtain ⟨hb1, hb2, hbav⟩ := havoid i hi j hj
        refine ⟨hb1, hb2, fun z hz => hbav z ?_⟩
        obtain ⟨htab_len, hrows_t⟩ := htab_inv t (by omega)
        have hi_t : i < st.2.2.2.length := by change i < (step^[t] initState).2.2.2.length; omega
        have hj_t : j < (st.2.2.2[i]?.getD []).length := (hrows_t i hi).1 ▸ hj
        have hsi : st.2.2.2[i]? = some st.2.2.2[i] := List.getElem?_eq_getElem hi_t
        rw [hsi, Option.getD_some] at hj_t hz
        have hsj : st.2.2.2[i][j]? = some st.2.2.2[i][j] := List.getElem?_eq_getElem hj_t
        rw [hsj, Option.getD_some] at hz
        have hQi : Q[i]? = some (rowQuantiles ((u_Jm1, J), st.2.2.2[i])) := by
          dsimp only [Q, tableQuantiles]
          rw [List.getElem?_map, hsi, Option.map_some]
        have hQij : (Q[i]?.getD [])[j]? = some (cellQuantiles ((u_Jm1, J), st.2.2.2[i][j])) := by
          rw [hQi, Option.getD_some]
          dsimp only [rowQuantiles]
          rw [List.getElem?_map, hsj, Option.map_some]
        rw [hQij, Option.getD_some]
        exact hz
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw_mem
        exact ⟨⟨idx, hidx⟩, hw_hit⟩
  -- 3. Pigeonhole over W: pick a witness index hit at least 4 * L times
  have hR_pos : 0 < R := by rw [hR_val]; exact Nat.mul_pos hJ_pos hL_pos
  -- Choose hit witness index for each round t : Fin R
  let hitIdx (t : Fin R) : Fin W.length := Classical.choose (hround_blk t.val t.isLt).2.2
  have hhit_spec (t : Fin R) :
      let tab := (step^[t.val] initState).2.2.2
      let xB := sweep ((g, eta g), tableQuantiles ((u_Jm1, J), tab))
      let w := W[hitIdx t]
      let b := (xB.2[w.1]?.getD [])[w.2.1]?.getD (0, 0)
      b.1 ≤ w.2.2 ∧ w.2.2 < b.2 :=
    Classical.choose_spec (hround_blk t.val t.isLt).2.2
  have hex_heavy : ∃ idx : Fin W.length,
      4 * L ≤ (Finset.univ.filter (fun t : Fin R => hitIdx t = idx)).card := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ idx : Fin W.length,
        (Finset.univ.filter (fun t : Fin R => hitIdx t = idx)).card = R := by
      have h := Finset.card_eq_sum_card_fiberwise (f := hitIdx) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    have hsum_le : ∑ idx : Fin W.length,
        (Finset.univ.filter (fun t : Fin R => hitIdx t = idx)).card ≤ W.length * (4 * L) := by
      calc ∑ idx : Fin W.length, (Finset.univ.filter (fun t : Fin R => hitIdx t = idx)).card
          ≤ ∑ _idx : Fin W.length, 4 * L := Finset.sum_le_sum (fun idx _ => Nat.le_of_lt (hall idx))
        _ = W.length * (4 * L) := by simp
    have hW_lt : W.length * (4 * L) < R := by
      rw [hR_val, hJ_val]
      have : W.length * (4 * L) ≤ (k + m) * (4 * L) := Nat.mul_le_mul_right _ hW_len
      have hstep_pos : 0 < 4 * L := by omega
      nlinarith
    omega
  obtain ⟨idx, hheavy⟩ := hex_heavy
  set w := W[idx]
  obtain ⟨hwi, hwj, hwz⟩ := hW_bnd w (List.getElem_mem idx.isLt)
  -- Track cell c(t) := ((step^[t] initState).2.2.2[w.1]?.getD [])[w.2.1]?.getD []
  let cell (t : ℕ) : List (ℕ × ℕ) := ((step^[t] initState).2.2.2[w.1]?.getD [])[w.2.1]?.getD []
  have hcell_0 : cell 0 = [(G, 1)] := by
    dsimp only [cell, initState, initTable, initRow, u_k, u_m]
    have hi' : w.1 < g.2.2.length := hwi
    have hj' : w.2.1 < g.2.1.length := hwj
    simp [hi', hj']
  have hcell_step : ∀ t < R,
      let xB := sweep ((g, eta g), tableQuantiles ((u_Jm1, J), (step^[t] initState).2.2.2))
      let b := (xB.2[w.1]?.getD [])[w.2.1]?.getD (0, 0)
      cell (t + 1) = doubleRunsAux (cell t) b.1 b.2 := by
    intro t ht
    obtain ⟨hupd, _, _⟩ := hround_blk t ht
    obtain ⟨htab_len, hrows_t⟩ := htab_inv t (by omega)
    dsimp only [cell]
    rw [hupd]
    dsimp only [updateTable]
    rw [zipMapD_getElem?]
    have hi_t : w.1 < (step^[t] initState).2.2.2.length := by omega
    have hsi : (step^[t] initState).2.2.2[w.1]? = some (step^[t] initState).2.2.2[w.1] :=
      List.getElem?_eq_getElem hi_t
    rw [hsi, Option.map_some, Option.getD_some]
    dsimp only [updateRow]
    rw [zipMapD_getElem?]
    have hrow_len := (hrows_t w.1 hwi).1
    rw [hsi, Option.getD_some] at hrow_len
    have hj_t : w.2.1 < (step^[t] initState).2.2.2[w.1].length := by omega
    have hsj : (step^[t] initState).2.2.2[w.1][w.2.1]? =
        some (step^[t] initState).2.2.2[w.1][w.2.1] := List.getElem?_eq_getElem hj_t
    rw [hsj, Option.map_some, Option.getD_some, doubleRuns_eq, Option.getD_some, hsj, Option.getD_some]
  -- 4. Lower bound on wtAt (cell R) w.2.2 via doubling count
  have hwt_lower : ∀ t ≤ R,
      2 ^ ((Finset.univ.filter (fun s : Fin R => s.val < t ∧ hitIdx s = idx)).card) ≤
        wtAt (cell t) w.2.2 := by
    intro t ht
    induction t with
    | zero =>
      have hemp : Finset.univ.filter (fun s : Fin R => s.val < 0 ∧ hitIdx s = idx) = ∅ := by
        ext s; simp
      rw [hemp, Finset.card_empty, pow_zero, hcell_0]
      simp [wtAt, hwz]
    | succ t ih =>
      have iht := ih (by omega)
      have hcs := hcell_step t (by omega)
      set xB := sweep ((g, eta g), tableQuantiles ((u_Jm1, J), (step^[t] initState).2.2.2))
      set b := (xB.2[w.1]?.getD [])[w.2.1]?.getD (0, 0)
      have hwa : wtAt (cell (t + 1)) w.2.2 =
          if b.1 ≤ w.2.2 ∧ w.2.2 < b.2 then 2 * wtAt (cell t) w.2.2 else wtAt (cell t) w.2.2 := by
        rw [hcs, doubleRunsAux_wtAt]
      let tFin : Fin R := ⟨t, by omega⟩
      by_cases hhit : hitIdx tFin = idx
      · have hcard : (Finset.univ.filter (fun s : Fin R => s.val < t + 1 ∧ hitIdx s = idx)).card =
            (Finset.univ.filter (fun s : Fin R => s.val < t ∧ hitIdx s = idx)).card + 1 := by
          have hset : Finset.univ.filter (fun s : Fin R => s.val < t + 1 ∧ hitIdx s = idx) =
              insert tFin (Finset.univ.filter (fun s : Fin R => s.val < t ∧ hitIdx s = idx)) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, tFin]
            constructor
            · rintro ⟨hs1, hs2⟩
              by_cases heq : s.val = t
              · exact Or.inl heq
              · exact Or.inr ⟨by omega, hs2⟩
            · rintro (heq | ⟨hs1, hs2⟩)
              · refine ⟨by omega, ?_⟩
                have hs_eq : s = tFin := Fin.ext heq
                rw [hs_eq]; exact congrArg Fin.val hhit
              · exact ⟨by omega, hs2⟩
          rw [hset, Finset.card_insert_of_notMem]
          simp [tFin]
        have hhit_b : b.1 ≤ w.2.2 ∧ w.2.2 < b.2 := by
          have h := hhit_spec tFin
          have hhit_val : (hitIdx tFin).val = idx.val := congrArg Fin.val hhit
          simpa [w, hhit_val, tFin, xB, b] using h
        rw [hcard, pow_succ', hwa, ite_eq_left hhit_b]
        exact Nat.mul_le_mul_left 2 iht
      · have hset : Finset.univ.filter (fun s : Fin R => s.val < t + 1 ∧ hitIdx s = idx) =
            Finset.univ.filter (fun s : Fin R => s.val < t ∧ hitIdx s = idx) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hs1, hs2⟩
            refine ⟨?_, hs2⟩
            by_contra hge
            have hs_eq : s = tFin := Fin.ext (show s.val = t by omega)
            rw [hs_eq] at hs2
            exact hhit hs2
          · rintro ⟨hs1, hs2⟩; exact ⟨by omega, hs2⟩
        rw [hset, hwa]
        split_ifs <;> omega
  have hwt_R : 16 ^ L ≤ wtAt (cell R) w.2.2 := by
    have h1 := hwt_lower R le_rfl
    have hset : Finset.univ.filter (fun s : Fin R => s.val < R ∧ hitIdx s = idx) =
        Finset.univ.filter (fun s : Fin R => hitIdx s = idx) := by
      ext s; simp
    rw [hset] at h1
    have h16 : 16 ^ L = 2 ^ (4 * L) := by rw [pow_mul]; norm_num
    rw [h16]
    exact le_trans (Nat.pow_le_pow_right (by omega) hheavy) h1
  -- 5. Upper bound on totalWt (cell R) via quantile avoidance + binomial bound
  have hM_upper : ∀ t ≤ R, J ^ t * totalWt (cell t) ≤ (J + 1) ^ t * G := by
    intro t ht
    induction t with
    | zero =>
      simp [hcell_0, totalWt]
    | succ t ih =>
      have iht := ih (by omega)
      have hcs := hcell_step t (by omega)
      obtain ⟨_, havoid, _⟩ := hround_blk t (by omega)
      obtain ⟨hb1, hb2, hbav⟩ := havoid w.1 hwi w.2.1 hwj
      obtain ⟨_, hrows_t⟩ := htab_inv t (by omega)
      obtain ⟨hclen, hcwt⟩ := (hrows_t w.1 hwi).2 w.2.1 hwj
      set xB := sweep ((g, eta g), tableQuantiles ((u_Jm1, J), (step^[t] initState).2.2.2))
      set b := (xB.2[w.1]?.getD [])[w.2.1]?.getD (0, 0)
      have hqa : J * wtInterval (cell t) b.1 b.2 ≤ totalWt (cell t) :=
        quantile_avoidance_bound u_Jm1 J (cell t) b.1 b.2 hJ_pos huJm1_len hcwt
          (by rw [hclen]; exact hG_pos) hb1 (by rw [hclen]; exact hb2) hbav
      have htot_step : totalWt (cell (t + 1)) = totalWt (cell t) + wtInterval (cell t) b.1 b.2 := by
        rw [hcs]; exact doubleRunsAux_totalWt (cell t) b.1 b.2 hb1 (by rw [hclen]; exact hb2)
      have hJ_step : J * totalWt (cell (t + 1)) ≤ (J + 1) * totalWt (cell t) := by
        rw [htot_step, Nat.mul_add, Nat.add_mul, one_mul]; omega
      calc J ^ (t + 1) * totalWt (cell (t + 1))
          = J ^ t * (J * totalWt (cell (t + 1))) := by rw [pow_succ]; ring
        _ ≤ J ^ t * ((J + 1) * totalWt (cell t)) := Nat.mul_le_mul_left _ hJ_step
        _ = (J + 1) * (J ^ t * totalWt (cell t)) := by ring
        _ ≤ (J + 1) * ((J + 1) ^ t * G) := Nat.mul_le_mul_left _ iht
        _ = (J + 1) ^ (t + 1) * G := by rw [pow_succ']; ring
  have hMR_le : totalWt (cell R) ≤ 3 ^ L * G := by
    have h1 := hM_upper R le_rfl
    have hbin := binom_bound J hJ_pos
    have hpow_bin : (J + 1) ^ R ≤ 3 ^ L * J ^ R := by
      rw [hR_val, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hbin L
    have h2 : J ^ R * totalWt (cell R) ≤ J ^ R * (3 ^ L * G) := by
      calc J ^ R * totalWt (cell R)
          ≤ (J + 1) ^ R * G := h1
        _ ≤ (3 ^ L * J ^ R) * G := Nat.mul_le_mul_right G hpow_bin
        _ = J ^ R * (3 ^ L * G) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos hJ_pos R)
  -- 6. Final contradiction: 16^L ≤ wtAt (cell R) w.2.2 ≤ totalWt (cell R) ≤ 3^L * G < 6^L < 16^L
  have hlt1 : 3 ^ L * G < 6 ^ L := by
    have hmul : 3 ^ L * G < 3 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_left hG_lt_pow (by positivity)
    rwa [← mul_pow] at hmul
  have hlt2 : 6 ^ L < 16 ^ L := Nat.pow_lt_pow_left (by omega) (by omega)
  have hle_tot : wtAt (cell R) w.2.2 ≤ totalWt (cell R) := wtAt_le_totalWt (cell R) w.2.2
  omega

end MWUEngine

end OMA.Helpers

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3.H4 := by
  intro Good lp eta patLP decode grid sweep hlp heta hpat hdec hgrid hsweep hlp_spec hgame_spec
  refine ⟨OMA.Helpers.mwuSolve lp eta patLP decode grid sweep,
    OMA.Helpers.isPolyTime_mwuSolve lp eta patLP decode grid sweep hlp heta hpat hdec hgrid hsweep,
    fun g hg => ?_⟩
  obtain ⟨hG_pos, hpat_spec, W, hW_len, hW_bnd, hW_spec⟩ := hgame_spec g hg
  exact OMA.Helpers.mwuSolve_correct lp eta patLP decode grid sweep Good hlp_spec g
    hG_pos hpat_spec W hW_len hW_bnd hW_spec

end BayesSearch
