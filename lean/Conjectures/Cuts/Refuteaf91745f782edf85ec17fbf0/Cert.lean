import Conjectures.Cuts.Refuteaf91745f782edf85ec17fbf0.Found
/- Adapted from Tomasz Tarłowski, atiyah-sutcliffe-counterexamples,
6240556d8c00507a36dcc2083ce8a2d22ca21701, Apache-2.0.
Extracted the planar 63-point proof, split modules, adjusted for Mathlib 4.36. -/
namespace Matematyka.AtiyahSutcliffe

open Complex Real Matrix Polynomial
open Matematyka.MalkounCounterexample
section AxialTwoOffAxisReduction

lemma prod_erase_ite_lt_X {n : ℕ} (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, if j < i then (Polynomial.X : Polynomial ℝ) else 1) =
      Polynomial.X ^ i.1 := by
  have hsplit : (Finset.univ.erase i).filter (· < i) = (Finset.univ : Finset (Fin n)).filter (· < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  calc
    (∏ j ∈ Finset.univ.erase i, if j < i then (Polynomial.X : Polynomial ℝ) else 1)
      = ∏ j ∈ (Finset.univ.erase i).filter (· < i), Polynomial.X := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (· < i)]
        have h1 : ∏ j ∈ (Finset.univ.erase i).filter (· < i),
            (if j < i then (Polynomial.X : Polynomial ℝ) else 1) =
            ∏ _j ∈ (Finset.univ.erase i).filter (· < i), Polynomial.X :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        have h2 : ∏ j ∈ (Finset.univ.erase i).filter (fun j => ¬ j < i),
            (if j < i then (Polynomial.X : Polynomial ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [h1, h2, mul_one]
    _ = ∏ _j ∈ (Finset.univ : Finset (Fin n)).filter (· < i), Polynomial.X := by rw [hsplit]
    _ = Polynomial.X ^ ((Finset.univ : Finset (Fin n)).filter (· < i)).card := Finset.prod_const _
    _ = Polynomial.X ^ i.val := by
        congr 1
        have hbi : (Finset.univ : Finset (Fin n)).filter (· < i) =
            Finset.image (fun k : Fin i.val => ⟨k.1, lt_trans k.2 i.2⟩) Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
          · rintro ⟨k, rfl⟩; exact k.2
        rw [hbi, Finset.card_image_of_injective _ (fun a b h => by ext; simpa using congr_arg Fin.val h),
          Finset.card_fin]

lemma planarSlope_eq_zero_of_x_eq_zero {n : ℕ} (p : Fin n → Fin 3 → ℝ)
    {u v : Fin n} (hu : p u 0 = 0) (hv : p v 0 = 0) :
    planarSlope p u v = 0 := by
  simp [planarSlope, hu, hv]

lemma length_scaleListR (s : ℝ) (ps : List ℝ) : (scaleListR s ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [scaleListR, ih]

lemma length_scaleListIv (S : ℤ) (c : FpIv) (ivs : List FpIv) :
    (scaleListIv S c ivs).length = ivs.length := by
  induction ivs with
  | nil => rfl
  | cons _ _ ih => simp [scaleListIv, ih]

lemma length_addListR (as bs : List ℝ) :
    (addListR as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [addListR]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListR]
    | cons b bs => simp [addListR, ih]

lemma length_addListIv (as bs : List FpIv) :
    (addListIv as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [addListIv]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListIv]
    | cons b bs => simp [addListIv, ih]

lemma length_mulLinListR (a b : ℝ) {ps : List ℝ} (hne : ps ≠ []) :
    (mulLinListR a b ps).length = ps.length + 1 := by
  unfold mulLinListR
  rw [length_addListR, length_scaleListR, List.length_cons, length_scaleListR]
  cases ps with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

lemma length_mulLinListIv (S : ℤ) (f0 f1 : FpIv) {ivs : List FpIv} (hne : ivs ≠ []) :
    (mulLinListIv S f0 f1 ivs).length = ivs.length + 1 := by
  unfold mulLinListIv
  rw [length_addListIv, length_scaleListIv, List.length_cons, length_scaleListIv]
  cases ivs with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

lemma countP_finRange_ne {n : ℕ} (i : Fin n) :
    (List.finRange n).countP (fun j => decide (j ≠ i)) = n - 1 := by
  have h1 : ∀ (l : List (Fin n)),
      l.countP (fun j => decide (j ≠ i)) + l.countP (fun j => decide (j = i)) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      by_cases hxi : x = i
      · have h1 : decide (x ≠ i) = false := decide_eq_false (not_not.mpr hxi)
        have h2 : decide (x = i) = true := decide_eq_true hxi
        rw [List.countP_cons, List.countP_cons, List.length_cons, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have h1 : decide (x ≠ i) = true := decide_eq_true hxi
        have h2 : decide (x = i) = false := decide_eq_false hxi
        rw [List.countP_cons, List.countP_cons, List.length_cons, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
  have htot := h1 (List.finRange n)
  rw [List.length_finRange] at htot
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hcnt : (List.finRange n).countP (fun j => decide (j = i)) = 1 := by
    rw [List.countP_eq_length_filter]
    have hf : (List.finRange n).filter (fun j => decide (j = i)) = [i] := by
      have hndf : ((List.finRange n).filter (fun j => decide (j = i))).Nodup :=
        hnd.filter _
      have hall : ∀ x ∈ (List.finRange n).filter (fun j => decide (j = i)), x = i := by
        intro x hx; simpa using (List.mem_filter.mp hx).2
      have hin : i ∈ (List.finRange n).filter (fun j => decide (j = i)) :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true rfl⟩
      cases hL : (List.finRange n).filter (fun j => decide (j = i)) with
      | nil => simp [hL] at hin
      | cons a as =>
        rw [hL] at hall hndf
        have ha : a = i := hall a (by simp)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b = a := hall b (by simp)
          subst hb
          simp at hndf
    rw [hf]; simp
  omega

lemma length_polyListR {n : ℕ} (c : Fin n → Fin n → ℝ) (i : Fin n) :
    (polyListR c i).length = n := by
  have hfold : ∀ (l : List (Fin n)) (ps : List ℝ), ps ≠ [] →
      (l.foldl (stepPolyR c i) ps).length = ps.length + l.countP (fun j => decide (j ≠ i)) := by
    intro l
    induction l with
    | nil => intro ps _; simp
    | cons j js ih =>
      intro ps hne
      simp only [List.foldl_cons, List.countP_cons]
      by_cases hji : j = i
      · simp [stepPolyR, hji, ih ps hne]
      · have hstep : (stepPolyR c i ps j).length = ps.length + 1 := by
          by_cases hlt : j < i
          · simp only [stepPolyR, hji, hlt, ↓reduceIte]
            exact length_mulLinListR (-(c j i)) 1 hne
          · simp only [stepPolyR, hji, hlt, ↓reduceIte]
            exact length_mulLinListR 1 (c i j) hne
        have hne' : stepPolyR c i ps j ≠ [] := by
          intro hnil
          rw [hnil] at hstep
          simp at hstep
        rw [ih _ hne', hstep]
        simp [hji]; omega
  unfold polyListR
  rw [hfold (List.finRange n) [1] (by simp), countP_finRange_ne i]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp; omega

lemma length_polyListIv {n : ℕ} (S : ℤ) (cIv : Fin n → Fin n → FpIv) (i : Fin n) :
    (polyListIv S cIv i).length = n := by
  have hfold : ∀ (l : List (Fin n)) (ivs : List FpIv), ivs ≠ [] →
      (l.foldl (stepPolyIv S cIv i) ivs).length = ivs.length + l.countP (fun j => decide (j ≠ i)) := by
    intro l
    induction l with
    | nil => intro ivs _; simp
    | cons j js ih =>
      intro ivs hne
      simp only [List.foldl_cons, List.countP_cons]
      by_cases hji : j = i
      · simp [stepPolyIv, hji, ih ivs hne]
      · have hstep : (stepPolyIv S cIv i ivs j).length = ivs.length + 1 := by
          by_cases hlt : j < i
          · simp only [stepPolyIv, hji, hlt, ↓reduceIte]
            exact length_mulLinListIv S (FpIv.neg (cIv j i)) (FpIv.ofInt S 1) hne
          · simp only [stepPolyIv, hji, hlt, ↓reduceIte]
            exact length_mulLinListIv S (FpIv.ofInt S 1) (cIv i j) hne
        have hne' : stepPolyIv S cIv i ivs j ≠ [] := by
          intro hnil
          rw [hnil] at hstep
          simp at hstep
        rw [ih _ hne', hstep]
        simp [hji]; omega
  unfold polyListIv
  rw [hfold (List.finRange n) [FpIv.ofInt S 1] (by simp), countP_finRange_ne i]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp; omega

lemma list_forall2_of_getD {S : ℤ} (ivs : List FpIv) (ps : List ℝ)
    (hlen : ivs.length = ps.length) (hmem : ListFpMem S ivs ps) :
    List.Forall₂ (FpIv.FpMem S) ivs ps := by
  induction ivs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hlen
  | cons iv ivs ih =>
    cases ps with
    | nil => simp at hlen
    | cons r rs =>
      refine List.Forall₂.cons (by simpa using hmem 0) ?_
      refine ih rs (by simp at hlen; exact hlen) fun k => ?_
      have hk := hmem (k + 1)
      simpa [List.getD_cons_succ] using hk

lemma polyListR_eq_ofFn {n : ℕ} (p : Fin n → Fin 3 → ℝ) (i : Fin n) :
    polyListR (planarSlope p) i = List.ofFn (planarMat p i) := by
  refine List.ext_getElem (by rw [length_polyListR, List.length_ofFn]) fun k hk1 hk2 => ?_
  have hkn : k < n := by rwa [length_polyListR] at hk1
  have hc : planarMat p i ⟨k, hkn⟩ = (polyListR (planarSlope p) i).getD k 0 := by
    unfold planarMat
    rw [← evalListR_polyListR_eq_planarPoly, coeff_evalListR]
  rw [List.getElem_ofFn, hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
  rfl

lemma polyListIv_forall2_ofFn {n : ℕ} {S : ℤ} (hS : 0 < S)
    {p : Fin n → Fin 3 → ℝ} {cIv : Fin n → Fin n → FpIv}
    (hc : ∀ i j : Fin n, i < j → FpIv.FpMem S (cIv i j) (planarSlope p i j))
    (i : Fin n) :
    List.Forall₂ (FpIv.FpMem S) (polyListIv S cIv i) (List.ofFn (planarMat p i)) := by
  rw [← polyListR_eq_ofFn p i]
  exact list_forall2_of_getD _ _ (by rw [length_polyListIv, length_polyListR])
    (polyListIv_mem hS hc i)

def elimFrontR : List (ℝ × ℝ) → List ℝ → List ℝ
  | [], cur => cur
  | (c1, c2) :: rest, piv :: p1 :: p2 :: tail =>
      elimFrontR rest ((p1 - piv * c1) :: (p2 - piv * c2) :: tail)
  | _ :: rest, cur => elimFrontR rest cur

def elimFrontIv (S : ℤ) : List (FpIv × FpIv) → List FpIv → List FpIv
  | [], cur => cur
  | (c1, c2) :: rest, piv :: p1 :: p2 :: tail =>
      elimFrontIv S rest
        (FpIv.sub p1 (FpIv.mulFp S piv c1) :: FpIv.sub p2 (FpIv.mulFp S piv c2) :: tail)
  | _ :: rest, cur => elimFrontIv S rest cur

lemma elimFrontIv_forall2 {S : ℤ} (hS : 0 < S)
    {pairsIv : List (FpIv × FpIv)} {pairsR : List (ℝ × ℝ)}
    (hpairs : List.Forall₂ (fun a b => FpIv.FpMem S a.1 b.1 ∧ FpIv.FpMem S a.2 b.2) pairsIv pairsR)
    {ivs : List FpIv} {rs : List ℝ}
    (hrow : List.Forall₂ (FpIv.FpMem S) ivs rs) :
    List.Forall₂ (FpIv.FpMem S) (elimFrontIv S pairsIv ivs) (elimFrontR pairsR rs) := by
  induction hpairs generalizing ivs rs with
  | nil => exact hrow
  | @cons pIv pR restIv restR hp _ ih =>
    rcases pIv with ⟨c1Iv, c2Iv⟩
    rcases pR with ⟨c1R, c2R⟩
    rcases hp with ⟨hc1, hc2⟩
    rcases hrow with _ | ⟨hpiv, _ | ⟨hp1, _ | ⟨hp2, htail⟩⟩⟩
    · exact ih List.Forall₂.nil
    · exact ih (List.Forall₂.cons hpiv List.Forall₂.nil)
    · exact ih (List.Forall₂.cons hpiv (List.Forall₂.cons hp1 List.Forall₂.nil))
    · apply ih
      refine List.Forall₂.cons (FpIv.sub_mem hp1 (FpIv.mulFp_mem hS hpiv hc1)) ?_
      exact List.Forall₂.cons (FpIv.sub_mem hp2 (FpIv.mulFp_mem hS hpiv hc2)) htail

lemma planarPoly_axial_lower {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (i₀ : Fin a) :
    let i : Fin (a + 2 + b) := ⟨i₀.1, by omega⟩
    let idxA : Fin (a + 2 + b) := ⟨a, by omega⟩
    let idxB : Fin (a + 2 + b) := ⟨a + 1, by omega⟩
    planarPoly p i =
      Polynomial.X ^ i₀.1 +
        Polynomial.C (planarSlope p i idxA + planarSlope p i idxB) * Polynomial.X ^ (i₀.1 + 1) +
        Polynomial.C (planarSlope p i idxA * planarSlope p i idxB) * Polynomial.X ^ (i₀.1 + 2) := by
  intro i idxA idxB
  have hpi : p i 0 = 0 := haxL i₀
  have hax_all : ∀ j : Fin (a + 2 + b), j ≠ idxA → j ≠ idxB → p j 0 = 0 := by
    intro j hjA hjB
    have h1 : j.1 ≠ a := fun h => hjA (Fin.ext h)
    have h2 : j.1 ≠ a + 1 := fun h => hjB (Fin.ext h)
    by_cases hlt : j.1 < a
    · exact haxL ⟨j.1, hlt⟩
    · have hge : a + 2 ≤ j.1 := by omega
      have heq : (⟨a + 2 + (j.1 - (a + 2)), by omega⟩ : Fin (a + 2 + b)) = j := by
        ext; dsimp; omega
      simpa [heq] using haxU ⟨j.1 - (a + 2), by omega⟩
  let fac : Fin (a + 2 + b) → Polynomial ℝ := fun j =>
    if j < i then (-Polynomial.C (planarSlope p j i) + Polynomial.X)
    else (1 + Polynomial.C (planarSlope p i j) * Polynomial.X)
  have hA_mem : idxA ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i, idxA]; omega), Finset.mem_univ _⟩
  have hB_mem : idxB ∈ (Finset.univ.erase i).erase idxA :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [idxA, idxB]; omega),
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i, idxB]; omega), Finset.mem_univ _⟩⟩
  have hpeel : (∏ j ∈ Finset.univ.erase i, fac j) =
      fac idxA * fac idxB * ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, fac j := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) fac hA_mem,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase idxA) fac hB_mem]
    ring
  let g : Fin (a + 2 + b) → Polynomial ℝ := fun j => if j < i then Polynomial.X else 1
  have hrem_fac : ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, fac j =
      ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjB : j ≠ idxB := (Finset.mem_erase.mp hj).1
    have hjA : j ≠ idxA := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hpj := hax_all j hjA hjB
    simp [fac, g, planarSlope_eq_zero_of_x_eq_zero p hpi hpj,
      planarSlope_eq_zero_of_x_eq_zero p hpj hpi]
  have hnotA : ¬ idxA < i := not_lt.mpr (Fin.mk_le_mk.mpr (by omega))
  have hnotB : ¬ idxB < i := not_lt.mpr (Fin.mk_le_mk.mpr (by omega))
  have hgA : g idxA = 1 := by simp [g, hnotA]
  have hgB : g idxB = 1 := by simp [g, hnotB]
  have hrem_eq : (∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j) =
      Polynomial.X ^ i₀.1 := by
    calc (∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j)
      _ = g idxB * ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j := by rw [hgB, one_mul]
      _ = ∏ j ∈ (Finset.univ.erase i).erase idxA, g j :=
          Finset.mul_prod_erase _ g hB_mem
      _ = g idxA * ∏ j ∈ (Finset.univ.erase i).erase idxA, g j := by rw [hgA, one_mul]
      _ = ∏ j ∈ Finset.univ.erase i, g j := Finset.mul_prod_erase _ g hA_mem
      _ = Polynomial.X ^ i₀.1 := prod_erase_ite_lt_X i
  change (∏ j ∈ Finset.univ.erase i, fac j) = _
  rw [hpeel, hrem_fac, hrem_eq]
  have hfA : fac idxA = 1 + Polynomial.C (planarSlope p i idxA) * Polynomial.X := by simp [fac, hnotA]
  have hfB : fac idxB = 1 + Polynomial.C (planarSlope p i idxB) * Polynomial.X := by simp [fac, hnotB]
  rw [hfA, hfB]
  simp only [map_add, map_mul]
  ring

lemma planarMat_axial_lower {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (i₀ : Fin a) (col : Fin (a + 2 + b)) :
    let i : Fin (a + 2 + b) := ⟨i₀.1, by omega⟩
    let c1 := planarSlope p i ⟨a, by omega⟩
    let c2 := planarSlope p i ⟨a + 1, by omega⟩
    planarMat p i col =
      if col.1 = i₀.1 then 1
      else if col.1 = i₀.1 + 1 then c1 + c2
      else if col.1 = i₀.1 + 2 then c1 * c2
      else 0 := by
  dsimp only
  unfold planarMat
  rw [planarPoly_axial_lower p haxL haxU i₀]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm (a := col.1)]
  split_ifs <;> first | omega | ring

lemma planarPoly_axial_upper {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (k₀ : Fin b) :
    let i : Fin (a + 2 + b) := ⟨a + 2 + k₀.1, by omega⟩
    let idxA : Fin (a + 2 + b) := ⟨a, by omega⟩
    let idxB : Fin (a + 2 + b) := ⟨a + 1, by omega⟩
    planarPoly p i =
      Polynomial.C (planarSlope p idxA i * planarSlope p idxB i) * Polynomial.X ^ (a + k₀.1) +
        Polynomial.C (-(planarSlope p idxA i + planarSlope p idxB i)) * Polynomial.X ^ (a + k₀.1 + 1) +
        Polynomial.X ^ (a + k₀.1 + 2) := by
  intro i idxA idxB
  have hpi : p i 0 = 0 := haxU k₀
  have hax_all : ∀ j : Fin (a + 2 + b), j ≠ idxA → j ≠ idxB → p j 0 = 0 := by
    intro j hjA hjB
    have h1 : j.1 ≠ a := fun h => hjA (Fin.ext h)
    have h2 : j.1 ≠ a + 1 := fun h => hjB (Fin.ext h)
    by_cases hlt : j.1 < a
    · exact haxL ⟨j.1, hlt⟩
    · have hge : a + 2 ≤ j.1 := by omega
      have heq : (⟨a + 2 + (j.1 - (a + 2)), by omega⟩ : Fin (a + 2 + b)) = j := by
        ext; dsimp; omega
      simpa [heq] using haxU ⟨j.1 - (a + 2), by omega⟩
  let fac : Fin (a + 2 + b) → Polynomial ℝ := fun j =>
    if j < i then (-Polynomial.C (planarSlope p j i) + Polynomial.X)
    else (1 + Polynomial.C (planarSlope p i j) * Polynomial.X)
  have hA_mem : idxA ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i, idxA]; omega), Finset.mem_univ _⟩
  have hB_mem : idxB ∈ (Finset.univ.erase i).erase idxA :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [idxA, idxB]; omega),
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i, idxB]; omega), Finset.mem_univ _⟩⟩
  have hpeel : (∏ j ∈ Finset.univ.erase i, fac j) =
      fac idxA * fac idxB * ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, fac j := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) fac hA_mem,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase idxA) fac hB_mem]
    ring
  let g : Fin (a + 2 + b) → Polynomial ℝ := fun j => if j < i then Polynomial.X else 1
  have hrem_fac : ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, fac j =
      ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjB : j ≠ idxB := (Finset.mem_erase.mp hj).1
    have hjA : j ≠ idxA := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hpj := hax_all j hjA hjB
    simp [fac, g, planarSlope_eq_zero_of_x_eq_zero p hpi hpj,
      planarSlope_eq_zero_of_x_eq_zero p hpj hpi]
  have hAlt : idxA < i := Fin.mk_lt_mk.mpr (by omega)
  have hBlt : idxB < i := Fin.mk_lt_mk.mpr (by omega)
  have hgA : g idxA = Polynomial.X := by simp [g, hAlt]
  have hgB : g idxB = Polynomial.X := by simp [g, hBlt]
  have hrem_mul : (∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j) * (Polynomial.X * Polynomial.X) =
      Polynomial.X ^ (a + k₀.1) * (Polynomial.X * Polynomial.X) := by
    have h1 : (∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j) * (Polynomial.X * Polynomial.X) =
        g idxA * (g idxB * ∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j) := by
      rw [hgA, hgB]; ring
    rw [h1, Finset.mul_prod_erase _ g hB_mem, Finset.mul_prod_erase _ g hA_mem, prod_erase_ite_lt_X i]
    change Polynomial.X ^ (a + 2 + k₀.1) = _
    ring
  have hrem_eq : (∏ j ∈ ((Finset.univ.erase i).erase idxA).erase idxB, g j) =
      Polynomial.X ^ (a + k₀.1) :=
    mul_right_cancel₀ (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero) hrem_mul
  change (∏ j ∈ Finset.univ.erase i, fac j) = _
  rw [hpeel, hrem_fac, hrem_eq]
  have hfA : fac idxA = -Polynomial.C (planarSlope p idxA i) + Polynomial.X := by simp [fac, hAlt]
  have hfB : fac idxB = -Polynomial.C (planarSlope p idxB i) + Polynomial.X := by simp [fac, hBlt]
  rw [hfA, hfB]
  simp only [map_neg, map_add, map_mul]
  ring

lemma planarMat_axial_upper {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (k₀ : Fin b) (col : Fin (a + 2 + b)) :
    let i : Fin (a + 2 + b) := ⟨a + 2 + k₀.1, by omega⟩
    let u0 := planarSlope p ⟨a, by omega⟩ i * planarSlope p ⟨a + 1, by omega⟩ i
    let u1 := -(planarSlope p ⟨a, by omega⟩ i + planarSlope p ⟨a + 1, by omega⟩ i)
    planarMat p i col =
      if col.1 = a + k₀.1 then u0
      else if col.1 = a + k₀.1 + 1 then u1
      else if col.1 = a + k₀.1 + 2 then 1
      else 0 := by
  dsimp only
  unfold planarMat
  rw [planarPoly_axial_upper p haxL haxU k₀]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm (a := col.1)]
  split_ifs <;> first | omega | ring

section RowEliminationDet

noncomputable def takeTailR {a b : ℕ} (t : ℕ) (f : Fin (a + 2 + b) → ℝ) : List ℝ :=
  (List.finRange (a + 2 + b - t)).map fun k => f ⟨t + k.1, by omega⟩

noncomputable def takeRevFromR {a b : ℕ} (m : ℕ) (hm : m ≤ 2 + b)
    (f : Fin (a + 2 + b) → ℝ) : List ℝ :=
  (List.finRange m).map fun q => f ⟨a + m - 1 - q.1, by omega⟩

noncomputable def elimOneLeftR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (j : Fin a) (r : Fin (a + 2 + b) → ℝ) : Fin (a + 2 + b) → ℝ :=
  r + (-r ⟨j.1, by omega⟩) • planarMat p ⟨j.1, by omega⟩

noncomputable def elimLeftLoopR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ) :
    ∀ t : ℕ, t ≤ a → (Fin (a + 2 + b) → ℝ) → (Fin (a + 2 + b) → ℝ)
  | 0, _, r => r
  | t + 1, ht, r => elimOneLeftR p ⟨t, by omega⟩ (elimLeftLoopR p t (by omega) r)

noncomputable def elimOneRightR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (k : Fin b) (r : Fin (a + 2 + b) → ℝ) : Fin (a + 2 + b) → ℝ :=
  r + (-r ⟨a + 2 + k.1, by omega⟩) • planarMat p ⟨a + 2 + k.1, by omega⟩

noncomputable def elimRightPrefixR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ) :
    ∀ s : ℕ, s ≤ b → (Fin (a + 2 + b) → ℝ) → (Fin (a + 2 + b) → ℝ)
  | 0, _, r => r
  | s + 1, hs, r => elimOneRightR p ⟨b - 1 - s, by omega⟩ (elimRightPrefixR p s (by omega) r)

lemma elimOneLeftR_eq {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (j : Fin a) (r : Fin (a + 2 + b) → ℝ) (col : Fin (a + 2 + b)) :
    let idxJ : Fin (a + 2 + b) := ⟨j.1, by omega⟩
    let s1 := planarSlope p idxJ ⟨a, by omega⟩ + planarSlope p idxJ ⟨a + 1, by omega⟩
    let s2 := planarSlope p idxJ ⟨a, by omega⟩ * planarSlope p idxJ ⟨a + 1, by omega⟩
    elimOneLeftR p j r col =
      if col.1 = j.1 then 0
      else if col.1 = j.1 + 1 then r col - r idxJ * s1
      else if col.1 = j.1 + 2 then r col - r idxJ * s2
      else r col := by
  intro idxJ s1 s2
  change r col + (-r idxJ) * planarMat p idxJ col = _
  rw [planarMat_axial_lower p haxL haxU j col]
  split_ifs with h0
  · rw [show col = idxJ from Fin.ext h0]; ring
  · ring
  · ring
  · ring

lemma elimOneRightR_eq {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (k : Fin b) (r : Fin (a + 2 + b) → ℝ) (col : Fin (a + 2 + b)) :
    let idxK : Fin (a + 2 + b) := ⟨a + 2 + k.1, by omega⟩
    let u0 := planarSlope p ⟨a, by omega⟩ idxK * planarSlope p ⟨a + 1, by omega⟩ idxK
    let u1 := -(planarSlope p ⟨a, by omega⟩ idxK + planarSlope p ⟨a + 1, by omega⟩ idxK)
    elimOneRightR p k r col =
      if col.1 = a + k.1 then r col - r idxK * u0
      else if col.1 = a + k.1 + 1 then r col - r idxK * u1
      else if col.1 = a + k.1 + 2 then 0
      else r col := by
  intro idxK u0 u1
  change r col + (-r idxK) * planarMat p idxK col = _
  rw [planarMat_axial_upper p haxL haxU k col]
  split_ifs with h0 h1 h2
  · ring
  · ring
  · rw [show col = idxK from Fin.ext (by dsimp [idxK]; omega)]; ring
  · ring

lemma elimLeftLoopR_zero_lt {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0) :
    ∀ (t : ℕ) (ht : t ≤ a) (r : Fin (a + 2 + b) → ℝ) (j : ℕ) (hj : j < t),
      elimLeftLoopR p t ht r ⟨j, by omega⟩ = 0
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | t + 1, ht, r, j, hj => by
    rw [elimLeftLoopR, elimOneLeftR_eq p haxL haxU ⟨t, by omega⟩]
    by_cases hjt : j = t
    · simp [hjt]
    · have hlt : j < t := by omega
      have hne1 : ¬ j = t + 1 := by omega
      have hne2 : ¬ j = t + 2 := by omega
      simp only [hjt, hne1, hne2, ↓reduceIte]
      exact elimLeftLoopR_zero_lt p haxL haxU t (by omega) r j hlt

lemma elimRightPrefixR_zero_left {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (r : Fin (a + 2 + b) → ℝ) (hr : ∀ j : Fin a, r ⟨j.1, by omega⟩ = 0) :
    ∀ (s : ℕ) (hs : s ≤ b) (j : Fin a),
      elimRightPrefixR p s hs r ⟨j.1, by omega⟩ = 0
  | 0, _, j => hr j
  | s + 1, hs, j => by
    rw [elimRightPrefixR, elimOneRightR_eq p haxL haxU]
    have h0 : ¬ j.1 = a + (b - 1 - s) := by omega
    have h1 : ¬ j.1 = a + (b - 1 - s) + 1 := by omega
    have h2 : ¬ j.1 = a + (b - 1 - s) + 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    exact elimRightPrefixR_zero_left p haxL haxU r hr s (by omega) j

lemma elimRightPrefixR_zero_right {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (r : Fin (a + 2 + b) → ℝ) :
    ∀ (s : ℕ) (hs : s ≤ b) (j : Fin b), b - s ≤ j.1 →
      elimRightPrefixR p s hs r ⟨a + 2 + j.1, by omega⟩ = 0
  | 0, _, j, hj => by omega
  | s + 1, hs, j, hj => by
    rw [elimRightPrefixR, elimOneRightR_eq p haxL haxU]
    by_cases heq : j.1 = b - 1 - s
    · have h2 : a + 2 + j.1 = a + (b - 1 - s) + 2 := by omega
      simp [h2]
    · have hgt : b - s ≤ j.1 := by omega
      have h0 : ¬ a + 2 + j.1 = a + (b - 1 - s) := by omega
      have h1 : ¬ a + 2 + j.1 = a + (b - 1 - s) + 1 := by omega
      have h2 : ¬ a + 2 + j.1 = a + (b - 1 - s) + 2 := by omega
      simp only [h0, h1, h2, ↓reduceIte]
      exact elimRightPrefixR_zero_right p haxL haxU r s (by omega) j hgt

lemma det_updateRow_elimLeftLoopR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (N : Matrix (Fin (a + 2 + b)) (Fin (a + 2 + b)) ℝ)
    (hN_ax : ∀ j : Fin a, N ⟨j.1, by omega⟩ = planarMat p ⟨j.1, by omega⟩)
    {m : Fin (a + 2 + b)} (hm : a ≤ m.1) :
    ∀ (t : ℕ) (ht : t ≤ a), (N.updateRow m (elimLeftLoopR p t ht (N m))).det = N.det
  | 0, _ => by simp [elimLeftLoopR]
  | t + 1, ht => by
    have hprev := det_updateRow_elimLeftLoopR p N hN_ax hm t (by omega)
    let j : Fin a := ⟨t, by omega⟩
    let jdx : Fin (a + 2 + b) := ⟨t, by omega⟩
    have hm_ne : m ≠ jdx := Fin.ne_of_val_ne (by dsimp [jdx]; omega)
    have hrow : (N.updateRow m (elimLeftLoopR p t (by omega) (N m))).updateRow m
        ((N.updateRow m (elimLeftLoopR p t (by omega) (N m))) m +
          (-(elimLeftLoopR p t (by omega) (N m) jdx)) •
            (N.updateRow m (elimLeftLoopR p t (by omega) (N m))) jdx) =
        N.updateRow m (elimLeftLoopR p (t + 1) ht (N m)) := by
      ext row col
      by_cases hr : row = m
      · subst hr
        simp [elimLeftLoopR, elimOneLeftR, Matrix.updateRow_self, Matrix.updateRow_ne hm_ne.symm,
          hN_ax j, j, jdx]
      · simp [Matrix.updateRow_ne hr]
    rw [← hrow, Matrix.det_updateRow_add_smul_self _ hm_ne]
    exact hprev

lemma det_updateRow_elimRightPrefixR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (N : Matrix (Fin (a + 2 + b)) (Fin (a + 2 + b)) ℝ)
    (hN_ax : ∀ k : Fin b, N ⟨a + 2 + k.1, by omega⟩ = planarMat p ⟨a + 2 + k.1, by omega⟩)
    {m : Fin (a + 2 + b)} (hm : m.1 < a + 2) :
    ∀ (s : ℕ) (hs : s ≤ b), (N.updateRow m (elimRightPrefixR p s hs (N m))).det = N.det
  | 0, _ => by simp [elimRightPrefixR]
  | s + 1, hs => by
    have hprev := det_updateRow_elimRightPrefixR p N hN_ax hm s (by omega)
    let k : Fin b := ⟨b - 1 - s, by omega⟩
    let kdx : Fin (a + 2 + b) := ⟨a + 2 + k.1, by omega⟩
    have hm_ne : m ≠ kdx := Fin.ne_of_val_ne (by dsimp [kdx, k]; omega)
    have hrow : (N.updateRow m (elimRightPrefixR p s (by omega) (N m))).updateRow m
        ((N.updateRow m (elimRightPrefixR p s (by omega) (N m))) m +
          (-(elimRightPrefixR p s (by omega) (N m) kdx)) •
            (N.updateRow m (elimRightPrefixR p s (by omega) (N m))) kdx) =
        N.updateRow m (elimRightPrefixR p (s + 1) hs (N m)) := by
      ext row col
      by_cases hr : row = m
      · subst hr
        simp [elimRightPrefixR, elimOneRightR, Matrix.updateRow_self, Matrix.updateRow_ne hm_ne.symm,
          hN_ax k, k, kdx]
      · simp [Matrix.updateRow_ne hr]
    rw [← hrow, Matrix.det_updateRow_add_smul_self _ hm_ne]
    exact hprev

lemma elimFrontR_append (xs ys : List (ℝ × ℝ)) (cur : List ℝ) :
    elimFrontR (xs ++ ys) cur = elimFrontR ys (elimFrontR xs cur) := by
  induction xs generalizing cur with
  | nil => simp [elimFrontR]
  | cons p xs ih =>
    rcases p with ⟨c1, c2⟩
    rcases cur with _ | ⟨piv, _ | ⟨p1, _ | ⟨p2, tail⟩⟩⟩ <;> simp [elimFrontR, ih]

lemma takeTailR_eq_cons_three {a b t : ℕ} (ht : t < a) (f : Fin (a + 2 + b) → ℝ) :
    takeTailR (a := a) (b := b) t f =
      f ⟨t, by omega⟩ :: f ⟨t + 1, by omega⟩ :: f ⟨t + 2, by omega⟩ ::
        takeTailR (a := a) (b := b) (t + 3) f := by
  refine List.ext_getElem (by simp [takeTailR]; omega) fun k hk1 _ => ?_
  rcases k with _ | _ | _ | k
  · simp [takeTailR]
  · simp [takeTailR]
  · simp [takeTailR]
  · simp only [List.getElem_cons_succ, takeTailR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    exact congrArg f (Fin.ext (by dsimp; omega))

lemma takeTailR_elimStep {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (t : ℕ) (ht : t < a) (f : Fin (a + 2 + b) → ℝ) :
    let idxT : Fin (a + 2 + b) := ⟨t, by omega⟩
    let s1 := planarSlope p idxT ⟨a, by omega⟩ + planarSlope p idxT ⟨a + 1, by omega⟩
    let s2 := planarSlope p idxT ⟨a, by omega⟩ * planarSlope p idxT ⟨a + 1, by omega⟩
    elimFrontR [(s1, s2)] (takeTailR (a := a) (b := b) t f) =
      takeTailR (a := a) (b := b) (t + 1) (elimOneLeftR p ⟨t, ht⟩ f) := by
  intro idxT s1 s2
  rw [takeTailR_eq_cons_three ht]
  simp only [elimFrontR]
  refine List.ext_getElem (by simp [takeTailR]; omega) fun q hq1 _ => ?_
  rcases q with _ | _ | q
  · simp only [List.getElem_cons_zero, takeTailR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    rw [elimOneLeftR_eq p haxL haxU ⟨t, ht⟩]
    have h0 : ¬ t + 1 + 0 = t := by omega
    have h1 : t + 1 + 0 = t + 1 := by omega
    simp only [h0, h1, ↓reduceIte]
    rfl
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, takeTailR, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
    rw [elimOneLeftR_eq p haxL haxU ⟨t, ht⟩]
    have h0 : ¬ t + 1 + 1 = t := by omega
    have h1 : ¬ t + 1 + 1 = t + 1 := by omega
    have h2 : t + 1 + 1 = t + 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    rfl
  · simp only [List.getElem_cons_succ, takeTailR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    rw [elimOneLeftR_eq p haxL haxU ⟨t, ht⟩]
    have h0 : ¬ t + 1 + (q + 2) = t := by omega
    have h1 : ¬ t + 1 + (q + 2) = t + 1 := by omega
    have h2 : ¬ t + 1 + (q + 2) = t + 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    exact congrArg f (Fin.ext (by dsimp; omega))

lemma takeTailR_elimFrontR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (lPairs : List (ℝ × ℝ))
    (hl : ∀ t (ht : t < a), lPairs[t]? = some
      (planarSlope p ⟨t, by omega⟩ ⟨a, by omega⟩ + planarSlope p ⟨t, by omega⟩ ⟨a + 1, by omega⟩,
       planarSlope p ⟨t, by omega⟩ ⟨a, by omega⟩ * planarSlope p ⟨t, by omega⟩ ⟨a + 1, by omega⟩))
    (r : Fin (a + 2 + b) → ℝ) :
    ∀ t (ht : t ≤ a),
      elimFrontR (lPairs.take t) (takeTailR (a := a) (b := b) 0 r) =
        takeTailR (a := a) (b := b) t (elimLeftLoopR p t ht r)
  | 0, _ => by simp [elimFrontR, elimLeftLoopR]
  | t + 1, ht => by
    have hprev := takeTailR_elimFrontR p haxL haxU lPairs hl r t (by omega)
    have hsome := hl t (by omega)
    rw [List.take_add_one, hsome, Option.toList_some, elimFrontR_append, hprev]
    exact takeTailR_elimStep p haxL haxU t (by omega) _

lemma takeTailR_reverse_eq {a b : ℕ} (f : Fin (a + 2 + b) → ℝ) :
    (takeTailR (a := a) (b := b) a f).reverse = takeRevFromR (a := a) (b := b) (2 + b) le_rfl f := by
  have hlen : (takeTailR (a := a) (b := b) a f).reverse.length =
      (takeRevFromR (a := a) (b := b) (2 + b) le_rfl f).length := by
    rw [List.length_reverse]
    simp [takeTailR, takeRevFromR]
    omega
  refine List.ext_getElem hlen fun q hq1 hq2 => ?_
  have hqb : q < 2 + b := by simpa [takeRevFromR] using hq2
  simp only [List.getElem_reverse, takeTailR, takeRevFromR, List.length_map, List.length_finRange,
    List.getElem_map, List.getElem_finRange, Fin.val_cast]
  exact congrArg f (Fin.ext (by dsimp; omega))

lemma takeRevFromR_eq_cons_three {a b s : ℕ} (hs : s < b) (f : Fin (a + 2 + b) → ℝ) :
    takeRevFromR (a := a) (b := b) (2 + b - s) (by omega) f =
      f ⟨a + 2 + (b - 1 - s), by omega⟩ ::
        f ⟨a + (b - 1 - s) + 1, by omega⟩ ::
        f ⟨a + (b - 1 - s), by omega⟩ ::
        takeRevFromR (a := a) (b := b) (2 + b - s - 3) (by omega) f := by
  refine List.ext_getElem (by simp [takeRevFromR]; omega) fun q hq1 _ => ?_
  rcases q with _ | _ | _ | q
  · simp only [List.getElem_cons_zero, takeRevFromR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    exact congrArg f (Fin.ext (by dsimp; omega))
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, takeRevFromR, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
    exact congrArg f (Fin.ext (by dsimp; omega))
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, takeRevFromR, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
    exact congrArg f (Fin.ext (by dsimp; omega))
  · simp only [List.getElem_cons_succ, takeRevFromR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    exact congrArg f (Fin.ext (by dsimp; omega))

lemma takeRevFromR_elimStep {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (s : ℕ) (hs : s < b) (f : Fin (a + 2 + b) → ℝ) :
    let idxK : Fin (a + 2 + b) := ⟨a + 2 + (b - 1 - s), by omega⟩
    let u1 := -(planarSlope p ⟨a, by omega⟩ idxK + planarSlope p ⟨a + 1, by omega⟩ idxK)
    let u0 := planarSlope p ⟨a, by omega⟩ idxK * planarSlope p ⟨a + 1, by omega⟩ idxK
    elimFrontR [(u1, u0)] (takeRevFromR (a := a) (b := b) (2 + b - s) (by omega) f) =
      takeRevFromR (a := a) (b := b) (2 + b - (s + 1)) (by omega)
        (elimOneRightR p ⟨b - 1 - s, by omega⟩ f) := by
  intro idxK u1 u0
  rw [takeRevFromR_eq_cons_three hs]
  simp only [elimFrontR]
  refine List.ext_getElem (by simp [takeRevFromR]; omega) fun q hq1 hq2 => ?_
  have hqb : q < 2 + b - (s + 1) := by simpa [takeRevFromR] using hq2
  rcases q with _ | _ | q
  · simp only [List.getElem_cons_zero, takeRevFromR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    rw [elimOneRightR_eq p haxL haxU ⟨b - 1 - s, by omega⟩]
    dsimp only
    have hb : a + (2 + b - (s + 1)) - 1 - 0 = a + (b - 1 - s) + 1 := by omega
    have hne : ¬ a + (b - 1 - s) + 1 = a + (b - 1 - s) := by omega
    simp only [hb, hne, ↓reduceIte, u1, idxK]
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, takeRevFromR, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
    rw [elimOneRightR_eq p haxL haxU ⟨b - 1 - s, by omega⟩]
    dsimp only
    have ha : a + (2 + b - (s + 1)) - 1 - (0 + 1) = a + (b - 1 - s) := by omega
    simp only [ha, ↓reduceIte, u0, idxK]
  · simp only [List.getElem_cons_succ, takeRevFromR, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    rw [elimOneRightR_eq p haxL haxU ⟨b - 1 - s, by omega⟩]
    dsimp only
    have ha : ¬ a + (2 + b - (s + 1)) - 1 - (q + 2) = a + (b - 1 - s) := by omega
    have hb : ¬ a + (2 + b - (s + 1)) - 1 - (q + 2) = a + (b - 1 - s) + 1 := by omega
    have hc : ¬ a + (2 + b - (s + 1)) - 1 - (q + 2) = a + (b - 1 - s) + 2 := by omega
    simp only [ha, hb, hc, ↓reduceIte]
    exact congrArg f (Fin.ext (by dsimp; omega))

lemma takeRevFromR_elimFrontR {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (uPairsRev : List (ℝ × ℝ))
    (hu : ∀ s (hs : s < b), uPairsRev[s]? = some
      (-(planarSlope p ⟨a, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩ +
          planarSlope p ⟨a + 1, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩),
       planarSlope p ⟨a, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩ *
          planarSlope p ⟨a + 1, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩))
    (r : Fin (a + 2 + b) → ℝ) :
    ∀ s (hs : s ≤ b),
      elimFrontR (uPairsRev.take s) (takeRevFromR (a := a) (b := b) (2 + b) le_rfl r) =
        takeRevFromR (a := a) (b := b) (2 + b - s) (by omega) (elimRightPrefixR p s hs r)
  | 0, _ => by simp [elimFrontR, elimRightPrefixR]
  | s + 1, hs => by
    have hprev := takeRevFromR_elimFrontR p haxL haxU uPairsRev hu r s (by omega)
    have hsome := hu s (by omega)
    rw [List.take_add_one, hsome, Option.toList_some, elimFrontR_append, hprev]
    exact takeRevFromR_elimStep p haxL haxU s (by omega) _

theorem planarMat_det_eq_elimFront {a b : ℕ} (p : Fin (a + 2 + b) → Fin 3 → ℝ)
    (haxL : ∀ i : Fin a, p ⟨i.1, by omega⟩ 0 = 0)
    (haxU : ∀ k : Fin b, p ⟨a + 2 + k.1, by omega⟩ 0 = 0)
    (lPairs uPairsRev : List (ℝ × ℝ))
    (hlenL : lPairs.length = a) (hlenU : uPairsRev.length = b)
    (hl : ∀ t (ht : t < a), lPairs[t]? = some
      (planarSlope p ⟨t, by omega⟩ ⟨a, by omega⟩ + planarSlope p ⟨t, by omega⟩ ⟨a + 1, by omega⟩,
       planarSlope p ⟨t, by omega⟩ ⟨a, by omega⟩ * planarSlope p ⟨t, by omega⟩ ⟨a + 1, by omega⟩))
    (hu : ∀ s (hs : s < b), uPairsRev[s]? = some
      (-(planarSlope p ⟨a, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩ +
          planarSlope p ⟨a + 1, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩),
       planarSlope p ⟨a, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩ *
          planarSlope p ⟨a + 1, by omega⟩ ⟨a + 2 + (b - 1 - s), by omega⟩)) :
    let curA := elimFrontR uPairsRev (elimFrontR lPairs (List.ofFn (planarMat p ⟨a, by omega⟩))).reverse
    let curB := elimFrontR uPairsRev (elimFrontR lPairs (List.ofFn (planarMat p ⟨a + 1, by omega⟩))).reverse
    (planarMat p).det = curA.getD 1 0 * curB.getD 0 0 - curA.getD 0 0 * curB.getD 1 0 := by
  intro curA curB
  let idxA : Fin (a + 2 + b) := ⟨a, by omega⟩
  let idxB : Fin (a + 2 + b) := ⟨a + 1, by omega⟩
  let M := planarMat p
  let rA₁ := elimLeftLoopR p a le_rfl (M idxA)
  let rA₂ := elimRightPrefixR p b le_rfl rA₁
  let rB₁ := elimLeftLoopR p a le_rfl (M idxB)
  let rB₂ := elimRightPrefixR p b le_rfl rB₁
  let N₁ := M.updateRow idxA rA₁
  let N₂ := N₁.updateRow idxA rA₂
  let N₃ := N₂.updateRow idxB rB₁
  let N₄ := N₃.updateRow idxB rB₂
  have hAB : idxA ≠ idxB := Fin.ne_of_val_ne (by dsimp [idxA, idxB]; omega)
  have hM_axL : ∀ j : Fin a, M ⟨j.1, by omega⟩ = planarMat p ⟨j.1, by omega⟩ := fun _ => rfl
  have hN₁_det : N₁.det = M.det := det_updateRow_elimLeftLoopR p M hM_axL (by dsimp [idxA]; omega) a le_rfl
  have hN₁_axU : ∀ k : Fin b, N₁ ⟨a + 2 + k.1, by omega⟩ = planarMat p ⟨a + 2 + k.1, by omega⟩ := by
    intro k
    exact Matrix.updateRow_ne (Fin.ne_of_val_ne (by dsimp [idxA]; omega))
  have hN₂_det : N₂.det = N₁.det := by
    have hsub : N₁ idxA = rA₁ := Matrix.updateRow_self
    dsimp [N₂, rA₂]; rw [← hsub]
    exact det_updateRow_elimRightPrefixR p N₁ hN₁_axU (by dsimp [idxA]; omega) b le_rfl
  have hN₂_axL : ∀ j : Fin a, N₂ ⟨j.1, by omega⟩ = planarMat p ⟨j.1, by omega⟩ := by
    intro j
    have hne : (⟨j.1, by omega⟩ : Fin (a + 2 + b)) ≠ idxA := Fin.ne_of_val_ne (by dsimp [idxA]; omega)
    dsimp [N₂, N₁]; rw [Matrix.updateRow_ne hne, Matrix.updateRow_ne hne]
  have hN₂_B : N₂ idxB = M idxB := by
    dsimp [N₂, N₁]; rw [Matrix.updateRow_ne hAB.symm, Matrix.updateRow_ne hAB.symm]
  have hN₃_det : N₃.det = N₂.det := by
    dsimp [N₃, rB₁]; rw [← hN₂_B]
    exact det_updateRow_elimLeftLoopR p N₂ hN₂_axL (by dsimp [idxB]; omega) a le_rfl
  have hN₃_axU : ∀ k : Fin b, N₃ ⟨a + 2 + k.1, by omega⟩ = planarMat p ⟨a + 2 + k.1, by omega⟩ := by
    intro k
    have hneB : (⟨a + 2 + k.1, by omega⟩ : Fin (a + 2 + b)) ≠ idxB := Fin.ne_of_val_ne (by dsimp [idxB]; omega)
    have hneA : (⟨a + 2 + k.1, by omega⟩ : Fin (a + 2 + b)) ≠ idxA := Fin.ne_of_val_ne (by dsimp [idxA]; omega)
    dsimp [N₃, N₂, N₁]; rw [Matrix.updateRow_ne hneB, Matrix.updateRow_ne hneA, Matrix.updateRow_ne hneA]
  have hN₄_det : N₄.det = N₃.det := by
    have hsub : N₃ idxB = rB₁ := Matrix.updateRow_self
    dsimp [N₄, rB₂]; rw [← hsub]
    exact det_updateRow_elimRightPrefixR p N₃ hN₃_axU (by dsimp [idxB]; omega) b le_rfl
  have hN₄_ax : ∀ i : Fin (a + 2 + b), i ≠ idxA → i ≠ idxB → N₄ i = planarMat p i := by
    intro i hiA hiB
    dsimp [N₄, N₃, N₂, N₁]
    rw [Matrix.updateRow_ne hiB, Matrix.updateRow_ne hiB, Matrix.updateRow_ne hiA, Matrix.updateRow_ne hiA]
  have hN₄_A : N₄ idxA = rA₂ := by
    dsimp [N₄, N₃, N₂]; rw [Matrix.updateRow_ne hAB, Matrix.updateRow_ne hAB, Matrix.updateRow_self]
  have hN₄_B : N₄ idxB = rB₂ := Matrix.updateRow_self
  have hbanded : N₄.det = rA₂ idxA * rB₂ idxB - rA₂ idxB * rB₂ idxA := by
    have hL_diag : ∀ i : Fin a, N₄ ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ = 1 := by
      intro i
      rw [show N₄ ⟨i.1, by omega⟩ = planarMat p ⟨i.1, by omega⟩ from
        hN₄_ax _ (Fin.ne_of_val_ne (by dsimp [idxA]; omega)) (Fin.ne_of_val_ne (by dsimp [idxB]; omega))]
      rw [planarMat_axial_lower p haxL haxU i]; simp
    have hL_zero : ∀ i j : Fin a, j < i → N₄ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
      intro i j hij
      rw [show N₄ ⟨i.1, by omega⟩ = planarMat p ⟨i.1, by omega⟩ from
        hN₄_ax _ (Fin.ne_of_val_ne (by dsimp [idxA]; omega)) (Fin.ne_of_val_ne (by dsimp [idxB]; omega))]
      rw [planarMat_axial_lower p haxL haxU i]
      have h0 : ¬ j.1 = i.1 := by omega
      have h1 : ¬ j.1 = i.1 + 1 := by omega
      have h2 : ¬ j.1 = i.1 + 2 := by omega
      simp [h0, h1, h2]
    have hM_zeroL : ∀ (m : Fin 2) (j : Fin a), N₄ ⟨a + m.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
      intro m j
      fin_cases m
      · change N₄ idxA ⟨j.1, by omega⟩ = 0
        rw [hN₄_A]
        exact elimRightPrefixR_zero_left p haxL haxU rA₁
          (fun j' => elimLeftLoopR_zero_lt p haxL haxU a le_rfl (M idxA) j'.1 j'.isLt) b le_rfl j
      · change N₄ idxB ⟨j.1, by omega⟩ = 0
        rw [hN₄_B]
        exact elimRightPrefixR_zero_left p haxL haxU rB₁
          (fun j' => elimLeftLoopR_zero_lt p haxL haxU a le_rfl (M idxB) j'.1 j'.isLt) b le_rfl j
    have hM_zeroU : ∀ (m : Fin 2) (j : Fin b), N₄ ⟨a + m.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 0 := by
      intro m j
      fin_cases m
      · change N₄ idxA ⟨a + 2 + j.1, by omega⟩ = 0
        rw [hN₄_A]
        exact elimRightPrefixR_zero_right p haxL haxU rA₁ b le_rfl j (by simp)
      · change N₄ idxB ⟨a + 2 + j.1, by omega⟩ = 0
        rw [hN₄_B]
        exact elimRightPrefixR_zero_right p haxL haxU rB₁ b le_rfl j (by simp)
    have hU_diag : ∀ j : Fin b, N₄ ⟨a + 2 + j.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 1 := by
      intro j
      rw [show N₄ ⟨a + 2 + j.1, by omega⟩ = planarMat p ⟨a + 2 + j.1, by omega⟩ from
        hN₄_ax _ (Fin.ne_of_val_ne (by dsimp [idxA]; omega)) (Fin.ne_of_val_ne (by dsimp [idxB]; omega))]
      rw [planarMat_axial_upper p haxL haxU j]
      have h0 : ¬ a + 2 + j.1 = a + j.1 := by omega
      have h1 : ¬ a + 2 + j.1 = a + j.1 + 1 := by omega
      have h2 : a + 2 + j.1 = a + j.1 + 2 := by omega
      simp [h2]
    have hU_zero : ∀ i j : Fin b, i < j → N₄ ⟨a + 2 + i.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 0 := by
      intro i j hij
      rw [show N₄ ⟨a + 2 + i.1, by omega⟩ = planarMat p ⟨a + 2 + i.1, by omega⟩ from
        hN₄_ax _ (Fin.ne_of_val_ne (by dsimp [idxA]; omega)) (Fin.ne_of_val_ne (by dsimp [idxB]; omega))]
      rw [planarMat_axial_upper p haxL haxU i]
      have h0 : ¬ a + 2 + j.1 = a + i.1 := by omega
      have h1 : ¬ a + 2 + j.1 = a + i.1 + 1 := by omega
      have h2 : ¬ a + 2 + j.1 = a + i.1 + 2 := by omega
      simp [h0, h1, h2]
    have hLU_zero : ∀ (i : Fin a) (j : Fin b), N₄ ⟨i.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 0 := by
      intro i j
      rw [show N₄ ⟨i.1, by omega⟩ = planarMat p ⟨i.1, by omega⟩ from
        hN₄_ax _ (Fin.ne_of_val_ne (by dsimp [idxA]; omega)) (Fin.ne_of_val_ne (by dsimp [idxB]; omega))]
      rw [planarMat_axial_lower p haxL haxU i]
      have h0 : ¬ a + 2 + j.1 = i.1 := by omega
      have h1 : ¬ a + 2 + j.1 = i.1 + 1 := by omega
      have h2 : ¬ a + 2 + j.1 = i.1 + 2 := by omega
      simp [h0, h1, h2]
    have hd := det_eq_two_by_two_of_banded N₄ hL_diag hL_zero hM_zeroL hM_zeroU hU_diag hU_zero hLU_zero
    simpa [hN₄_A, hN₄_B, idxA, idxB] using hd
  have htakeL : lPairs.take a = lPairs := List.take_of_length_le hlenL.le
  have htakeU : uPairsRev.take b = uPairsRev := List.take_of_length_le hlenU.le
  have hcurA : curA = takeRevFromR (a := a) (b := b) 2 (by omega) rA₂ := by
    have hof : List.ofFn (M idxA) = takeTailR (a := a) (b := b) 0 (M idxA) := by
      refine List.ext_getElem (by simp [takeTailR]) fun k hk1 _ => ?_
      simp [takeTailR]
    have h1 := takeTailR_elimFrontR p haxL haxU lPairs hl (M idxA) a le_rfl
    rw [htakeL] at h1
    have h2 := takeRevFromR_elimFrontR p haxL haxU uPairsRev hu rA₁ b le_rfl
    rw [htakeU] at h2
    calc curA
      _ = elimFrontR uPairsRev (elimFrontR lPairs (List.ofFn (M idxA))).reverse := rfl
      _ = elimFrontR uPairsRev (elimFrontR lPairs (takeTailR 0 (M idxA))).reverse := by rw [hof]
      _ = elimFrontR uPairsRev (takeTailR a rA₁).reverse := by rw [h1]
      _ = elimFrontR uPairsRev (takeRevFromR (2 + b) le_rfl rA₁) := by rw [takeTailR_reverse_eq]
      _ = takeRevFromR 2 (by omega) rA₂ := by simpa [rA₂] using h2
  have hcurB : curB = takeRevFromR (a := a) (b := b) 2 (by omega) rB₂ := by
    have hof : List.ofFn (M idxB) = takeTailR (a := a) (b := b) 0 (M idxB) := by
      refine List.ext_getElem (by simp [takeTailR]) fun k hk1 _ => ?_
      simp [takeTailR]
    have h1 := takeTailR_elimFrontR p haxL haxU lPairs hl (M idxB) a le_rfl
    rw [htakeL] at h1
    have h2 := takeRevFromR_elimFrontR p haxL haxU uPairsRev hu rB₁ b le_rfl
    rw [htakeU] at h2
    calc curB
      _ = elimFrontR uPairsRev (elimFrontR lPairs (List.ofFn (M idxB))).reverse := rfl
      _ = elimFrontR uPairsRev (elimFrontR lPairs (takeTailR 0 (M idxB))).reverse := by rw [hof]
      _ = elimFrontR uPairsRev (takeTailR a rB₁).reverse := by rw [h1]
      _ = elimFrontR uPairsRev (takeRevFromR (2 + b) le_rfl rB₁) := by rw [takeTailR_reverse_eq]
      _ = takeRevFromR 2 (by omega) rB₂ := by simpa [rB₂] using h2
  have hcurA0 : curA.getD 0 0 = rA₂ idxB := by
    rw [hcurA]; simp [takeRevFromR, idxB]
  have hcurA1 : curA.getD 1 0 = rA₂ idxA := by
    rw [hcurA]; simp [takeRevFromR, idxA]
  have hcurB0 : curB.getD 0 0 = rB₂ idxB := by
    rw [hcurB]; simp [takeRevFromR, idxB]
  have hcurB1 : curB.getD 1 0 = rB₂ idxA := by
    rw [hcurB]; simp [takeRevFromR, idxA]
  rw [← hN₁_det, ← hN₂_det, ← hN₃_det, ← hN₄_det, hbanded, hcurA0, hcurA1, hcurB0, hcurB1]

end RowEliminationDet

end AxialTwoOffAxisReduction

section Conjectures1And2Disproof

lemma forall2_map_same {α β γ : Type*} {R : β → γ → Prop}
    {l : List α} {f : α → β} {g : α → γ} (h : ∀ x ∈ l, R (f x) (g x)) :
    List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    exact List.Forall₂.cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

lemma forall2_reverseAux {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ {ax : List α} {ay : List β}, List.Forall₂ R ax ay →
      List.Forall₂ R (List.reverseAux xs ax) (List.reverseAux ys ay) := by
  induction h with
  | nil => intro ax ay hacc; exact hacc
  | cons hr _ ih => intro ax ay hacc; exact ih (List.Forall₂.cons hr hacc)

lemma forall2_reverse {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.reverse ys.reverse :=
  forall2_reverseAux h List.Forall₂.nil

def pts63X (i : Fin 63) : ℤ :=
  if i.1 < 31 then 0 else if i.1 = 31 then 3097 else if i.1 = 32 then 80093 else 0

def pts63Z (i : Fin 63) : ℤ :=
  if i.1 < 31 then i.1
  else if i.1 = 31 then 38539
  else if i.1 = 32 then 40720
  else 40830 + ((i.1 : ℤ) - 33)

lemma pts63Z_strictMono : StrictMono pts63Z := by
  intro i j hij
  have hi := i.2
  have hj := j.2
  have hlt : i.1 < j.1 := hij
  dsimp [pts63Z]
  split_ifs <;> omega

noncomputable def x63Path : ℝ → DistinctPoints 63 :=
  planarPath pts63X pts63Z pts63Z_strictMono

def S63 : ℤ := 100000000000000000000000000000000000

def cLA_rho : List ℤ := [
  3866323744851173220231438558648652443724, 3866224066191715174632515115565423650839, 3866124387548853814037768502197986139321, 3866024708922590422196136015082078919050, 3865925030312926282988741395925990077625, 3865825351719862680428911818334974540570, 3865725673143400898662194877150931619597, 3865625994583542221966375580407811337405, 3865526316040287934751493343903218613471, 3865426637513639321559858988386684491275, 3865326959003597667066071739365073683377, 3865227280510164256077036229525597806832, 3865127602033340373531979503776903777438, 3865027923573127304502468026908706927410, 3864928245129526334192424693870438507148, 3864828566702538747938145842669377327886, 3864728888292165831208318269888735398156, 3864629209898408869604036248826167503143, 3864529531521269148858818550253174772195, 3864429853160747954838625465795872375962, 3864330174816846573541875833937591590849, 3864230496489566291099464068643786564723, 3864130818178908393774777190609716214088, 3864031139884874167963711861131371779219, 3863931461607464900194691418600120660072, 3863831783346681877128682917621537252123, 3863732105102526385559214170758891597629, 3863632426874999712412390792901766764210, 3863532748664103144746913248260275959036, 3863433070469837969754093899985350483323, 3863333392292205474757874062415569728306]

def cLB_rho : List ℤ := [
  8984991401776631639115624530196730587955, 8984946082197711218494594761113079688399, 8984900763503178502982582769018848368966, 8984855445693046874863755030019939440235, 8984810128767329716431109711831283384374, 8984764812726040409986463723757774844418, 8984719497569192337840439766070959325864, 8984674183296798882312453378781475088293, 8984628869908873425730699989807255207710, 8984583557405429350432141962537494793196, 8984538245786480038762495642792388344448, 8984492935052038873076218405178642239712, 8984447625202119235736495698840767346562, 8984402316236734509115228092608156750932, 8984357008155898075593018319537953602752, 8984311700959623317559158320853714079483, 8984266394647923617411616289279870471798, 8984221089220812357557023711771999398605, 8984175784678302920410662411642900161554, 8984130481020408688396451590084488252114, 8984085178247143043946934867085509027269, 8984039876358519369503267321745076572803, 8983994575354551047515202531982042776137, 8983949275235251460441079613640201633575, 8983903976000633990747810258989333819822, 8983858677650712020910865774622096550532, 8983813380185498933414264118746763771645, 8983768083605008110750556937875821712180, 8983722787909252935420816602910424840129, 8983677493098246789934623244620717264026, 8983632199172003056810051788522024625746]

def cAB_rho : ℤ := 7702688346934464932013151924220254266539

def cAU_rho : List ℤ := [
  385228373825189569200114674423694584774, 385287853429095270252235604540536722122, 385347349802746145732014138641960553235, 385406862938375813245705564416573249029, 385466392828220499329615750898202761496, 385525939464519040811183992374450296766, 385585502839512886165541195532298657777, 385645082945446096867548900724627081707, 385704679774565348739324627861629363490, 385764293319119933293259037034443597937, 385823923571361759070530393564824620186, 385883570523545352975121826744469964084, 385943234167927861603346871080692633197, 386002914496769052568888778401564887404, 386062611502331315823359088693482243014, 386122325176879664972380947047361574686, 386182055512681738587202653576437156909, 386241802502007801511846932638899210257, 386301566137130746165801407152476496395, 386361346410326093842255763225543164233, 386421143313871996001891089750475770124, 386480956840049235562226877009844514598, 386540786981141228182531157734638547910, 386600633729434023544299273426143941726, 386660497077216306627306748109359803531, 386720377016779398981241751025998176568, 386780273540417259992922629099211927466, 386840186640426488149105989310276835910, 386900116309106322294890810419564578667, 386960062538758642887724062740327210029]

def cBU_rho : List ℤ := [
  8009307553715239870280483404977890806666, 8009307691679724698975731630036233990647, 8009307830892754492818825107859027210652, 8009307971354329186705364786593290729023, 8009308113064448714947061393138196057395, 8009308256023113011271735586743657018244, 8009308400230322008823318113974209769026, 8009308545686075640161849965038180943451, 8009308692390373837263482531482143056931, 8009308840343216531520477765250656315846, 8009308989544603653741208339111295962777, 8009309139994535134150157808444964282436, 8009309291693010902387920774401486385569, 8009309444640030887511203048420488880645, 8009309598835595017992821818117560535711, 8009309754279703221721705814535694025338, 8009309910972355426002895480762007850133, 8009310068913551557557543141909747508848, 8009310228103291542522913176465564995659, 8009310388541575306452382189002075687750, 8009310550228402774315439184255691680882, 8009310713163773870497685742569730623181, 8009310877347688518800836196702799089925, 8009311042780146642442717810002449534669, 8009311209461148164057270955944109844591, 8009311377390693005694549299035284520503, 8009311546568781088820719977085026494504, 8009311716995412334318063784838678590833, 8009311888670586662484975358977883627991, 8009312061594303993035963364485862152797]

def cLA_lit : List FpIv := [
  ⟨4011541766604204143183260784195170, 4011541766604204143183260784195171⟩, ⟨4011645525255141954315503895842315, 4011645525255141954315503895842316⟩, ⟨4011749289265035207545528639969693, 4011749289265035207545528639969694⟩, ⟨4011853058634298416576046200219218, 4011853058634298416576046200219219⟩, ⟨4011956833363346137791861777846327, 4011956833363346137791861777846328⟩, ⟨4012060613452592970265359488206180, 4012060613452592970265359488206181⟩, ⟨4012164398902453555761988101689253, 4012164398902453555761988101689254⟩, ⟨4012268189713342578745747629257777, 4012268189713342578745747629257778⟩, ⟨4012371985885674766384676752734457, 4012371985885674766384676752734458⟩, ⟨4012475787419864888556341099994992, 4012475787419864888556341099994993⟩, ⟨4012579594316327757853322365215913, 4012579594316327757853322365215914⟩, ⟨4012683406575478229588708274329288, 4012683406575478229588708274329289⟩, ⟨4012787224197731201801583395835898, 4012787224197731201801583395835899⟩, ⟨4012891047183501615262520797128488, 4012891047183501615262520797128489⟩, ⟨4012994875533204453479074546476754, 4012994875533204453479074546476755⟩, ⟨4013098709247254742701273060825743, 4013098709247254742701273060825744⟩, ⟨4013202548326067551927113299559379, 4013202548326067551927113299559380⟩, ⟨4013306392770057992908055804380853, 4013306392770057992908055804380854⟩, ⟨4013410242579641220154520585461663, 4013410242579641220154520585461664⟩, ⟨4013514097755232430941383854011099, 4013514097755232430941383854011100⟩, ⟨4013617958297246865313475601418014, 4013617958297246865313475601418015⟩, ⟨4013721824206099806091078025116746, 4013721824206099806091078025116747⟩, ⟨4013825695482206578875424801329097, 4013825695482206578875424801329098⟩, ⟨4013929572125982552054201204834284, 4013929572125982552054201204834285⟩, ⟨4014033454137843136807045075918844, 4014033454137843136807045075918845⟩, ⟨4014137341518203787111048634658460, 4014137341518203787111048634658461⟩, ⟨4014241234267479999746261142683757, 4014241234267479999746261142683758⟩, ⟨4014345132386087314301192412582100, 4014345132386087314301192412582101⟩, ⟨4014449035874441313178317165087490, 4014449035874441313178317165087491⟩, ⟨4014552944732957621599580234210682, 4014552944732957621599580234210683⟩, ⟨4014656858962051907611902620461649, 4014656858962051907611902620461650⟩]

def cLB_lit : List FpIv := [
  ⟨61341083512624469543101451190450233, 61341083512624469543101451190450234⟩, ⟨61341766224235716211087045823144091, 61341766224235716211087045823144092⟩, ⟨61342448946888972856336793090767587, 61342448946888972856336793090767588⟩, ⟨61343131680584406563167255940218738, 61343131680584406563167255940218739⟩, ⟨61343814425322184416005265277006522, 61343814425322184416005265277006523⟩, ⟨61344497181102473499387758277974040, 61344497181102473499387758277974041⟩, ⟨61345179947925440897961616696477336, 61345179947925440897961616696477337⟩, ⟨61345862725791253696483505160019915, 61345862725791253696483505160019916⟩, ⟨61346545514700078979819709460343041, 61346545514700078979819709460343042⟩, ⟨61347228314652083832945974835971867, 61347228314652083832945974835971868⟩, ⟨61347911125647435340947344247217464, 61347911125647435340947344247217465⟩, ⟨61348593947686300589017996643634802, 61348593947686300589017996643634803⟩, ⟨61349276780768846662461085223936765, 61349276780768846662461085223936766⟩, ⟨61349959624895240646688575688364235, 61349959624895240646688575688364236⟩, ⟨61350642480065649627221084483512336, 61350642480065649627221084483512337⟩, ⟨61351325346280240689687717039612876, 61351325346280240689687717039612877⟩, ⟨61352008223539180919825906000273063, 61352008223539180919825906000273064⟩, ⟨61352691111842637403481249444670562, 61352691111842637403481249444670563⟩, ⟨61353374011190777226607349102204938, 61353374011190777226607349102204939⟩, ⟨61354056921583767475265648559605561, 61354056921583767475265648559605562⟩, ⟨61354739843021775235625271460496036, 61354739843021775235625271460496037⟩, ⟨61355422775504967593962859697415211, 61355422775504967593962859697415212⟩, ⟨61356105719033511636662411596294841, 61356105719033511636662411596294842⟩, ⟨61356788673607574450215120093393949, 61356788673607574450215120093393950⟩, ⟨61357471639227323121219210904689970, 61357471639227323121219210904689971⟩, ⟨61358154615892924736379780687726724, 61358154615892924736379780687726725⟩, ⟨61358837603604546382508635195919290, 61358837603604546382508635195919291⟩, ⟨61359520602362355146524127425315841, 61359520602362355146524127425315842⟩, ⟨61360203612166518115450995753816498, 61360203612166518115450995753816499⟩, ⟨61360886633017202376420202072849278, 61360886633017202376420202072849279⟩, ⟨61361569664914575016668769911503185, 61361569664914575016668769911503186⟩]

def cAU_lit : List FpIv := [
  ⟨-50412778115979841524092565199772227, -50412778115979841524092565199772226⟩, ⟨-50399694358765021069498096396686059, -50399694358765021069498096396686058⟩, ⟨-50386616016385581443982608537927205, -50386616016385581443982608537927204⟩, ⟨-50373543086333811186860046631118260, -50373543086333811186860046631118259⟩, ⟨-50360475566102841243014449757249843, -50360475566102841243014449757249842⟩, ⟨-50347413453186645402384240353390474, -50347413453186645402384240353390473⟩, ⟨-50334356745080040737985532945527497, -50334356745080040737985532945527496⟩, ⟨-50321305439278688042476235300170192, -50321305439278688042476235300170191⟩, ⟨-50308259533279092263262714840694015, -50308259533279092263262714840694014⟩, ⟨-50295219024578602936150803046316952, -50295219024578602936150803046316951⟩, ⟨-50282183910675414617542910418089965, -50282183910675414617542910418089964⟩, ⟨-50269154189068567315183024457368410, -50269154189068567315183024457368409⟩, ⟨-50256129857257946917451362957924648, -50256129857257946917451362957924647⟩, ⟨-50243110912744285621210454763178847, -50243110912744285621210454763178846⟩, ⟨-50230097353029162358204419984979737, -50230097353029162358204419984979736⟩, ⟨-50217089175615003220013221519974678, -50217089175615003220013221519974677⟩, ⟨-50204086378005081881563659533883487, -50204086378005081881563659533883486⟩, ⟨-50191088957703520023198880412947760, -50191088957703520023198880412947759⟩, ⟨-50178096912215287751308171505481594, -50178096912215287751308171505481593⟩, ⟨-50165110239046204017518812794815359, -50165110239046204017518812794815358⟩, ⟨-50152128935702937036451756458016071, -50152128935702937036451756458016070⟩, ⟨-50139152999693004702042905072600748, -50139152999693004702042905072600747⟩, ⟨-50126182428524775002431759036047320, -50126182428524775002431759036047319⟩, ⟨-50113217219707466433419203560266046, -50113217219707466433419203560266045⟩, ⟨-50100257370751148410496205395337360, -50100257370751148410496205395337359⟩, ⟨-50087302879166741679445189223764346, -50087302879166741679445189223764345⟩, ⟨-50074353742466018725515863448244084, -50074353742466018725515863448244083⟩, ⟨-50061409958161604181177264872546606, -50061409958161604181177264872546605⟩, ⟨-50048471523766975232447791546517462, -50048471523766975232447791546517461⟩, ⟨-50035538436796462023804992812504750, -50035538436796462023804992812504749⟩]

def cBU_lit : List FpIv := [
  ⟨-99862753969950431002465676213625296, -99862753969950431002465676213625295⟩, ⟨-99861507143941726480163455358598555, -99861507143941726480163455358598554⟩, ⟨-99860260333521712169837877315858156, -99860260333521712169837877315858155⟩, ⟨-99859013538690387258628903731827885, -99859013538690387258628903731827884⟩, ⟨-99857766759447750926386343290152649, -99857766759447750926386343290152648⟩, ⟨-99856519995793802345669853629451476, -99856519995793802345669853629451475⟩, ⟨-99855273247728540681748943278116812, -99855273247728540681748943278116811⟩, ⟨-99854026515251965092602973606160101, -99854026515251965092602973606160100⟩, ⟨-99852779798364074728921160794103643, -99852779798364074728921160794103642⟩, ⟨-99851533097064868734102577818918711, -99851533097064868734102577818918710⟩, ⟨-99850286411354346244256156457009926, -99850286411354346244256156457009925⟩, ⟨-99849039741232506388200689304245868, -99849039741232506388200689304245867⟩, ⟨-99847793086699348287464831813035926, -99847793086699348287464831813035925⟩, ⟨-99846546447754871056287104346453359, -99846546447754871056287104346453358⟩, ⟨-99845299824399073801615894249404574, -99845299824399073801615894249404573⟩, ⟨-99844053216631955623109457936844594, -99844053216631955623109457936844593⟩, ⟨-99842806624453515613135922999038716, -99842806624453515613135922999038715⟩, ⟨-99841560047863752856773290323870345, -99841560047863752856773290323870344⟩, ⟨-99840313486862666431809436236194986, -99840313486862666431809436236194985⟩, ⟨-99839066941450255408742114654240392, -99839066941450255408742114654240391⟩, ⟨-99837820411626518850778959263052848, -99837820411626518850778959263052847⟩, ⟨-99836573897391455813837485704989583, -99836573897391455813837485704989582⟩, ⟨-99835327398745065346545093787257303, -99835327398745065346545093787257302⟩, ⟨-99834080915687346490239069706496817, -99834080915687346490239069706496816⟩, ⟨-99832834448218298278966588290413768, -99832834448218298278966588290413767⟩, ⟨-99831587996337919739484715256455428, -99831587996337919739484715256455427⟩, ⟨-99830341560046209891260409487533574, -99830341560046209891260409487533573⟩, ⟨-99829095139343167746470525324793411, -99829095139343167746470525324793410⟩, ⟨-99827848734228792310001814877428535, -99827848734228792310001814877428534⟩, ⟨-99826602344703082579450930349541935, -99826602344703082579450930349541934⟩]

def cAB_lit : FpIv := ⟨97207495804125732921361524289836540, 97207495804125732921361524289836541⟩

def rowALit : List FpIv := [
  ⟨-1, 0⟩, ⟨-1, 32⟩, ⟨-273, 32⟩, ⟨-273, 1465⟩, ⟨-5830, 1405⟩,
  ⟨3405, 27042⟩, ⟨-1068142, -1004827⟩, ⟨93508118, 93651659⟩,
  ⟨-7202317385, -7202034909⟩, ⟨473452667133, 473453160270⟩,
  ⟨-26867125327183, -26867124548128⟩, ⟨1327150298139259, 1327150299274246⟩,
  ⟨-57435389731763086, -57435389730210705⟩, ⟨2188581651436562857, 2188581651438587937⟩,
  ⟨-73707385993090280972, -73707385993087730880⟩, ⟨2200028832762557789876, 2200028832762560912411⟩,
  ⟨-58309701784630066427676, -58309701784630062697687⟩, ⟨1373844234344880349093548, 1373844234344880353446235⟩,
  ⟨-28787144377385634564332922, -28787144377385634559362315⟩, ⟨536306495248717229899880532, 536306495248717229905452255⟩,
  ⟨-8875412586638607923645431059, -8875412586638607923639275690⟩, ⟨130273275842818728412431837316, 130273275842818728412438568009⟩,
  ⟨-1692256114132280448864623157466, -1692256114132280448864615842915⟩, ⟨19399642687771418434485230187781, 19399642687771418434485238118081⟩,
  ⟨-195582573116668585847860250558502, -195582573116668585847860241954920⟩, ⟨1726992592350240454546436027814456, 1726992592350240454546436037166169⟩,
  ⟨-13293194195710423056175632608166095, -13293194195710423056175632597994819⟩, ⟨88731771773504025061032648702308063, 88731771773504025061032648713342959⟩,
  ⟨-510766611310601496531707014834208783, -510766611310601496531707014822304796⟩, ⟨2521226248620101637113541779805093782, 2521226248620101637113541779817844976⟩,
  ⟨-10615494589343712558838927058993802017, -10615494589343712558838927058980224925⟩, ⟨37952622146875163334003725791451267961, 37952622146875163334003725791465678700⟩,
  ⟨-114828887628500228747109427782786040229, -114828887628500228747109427782770743728⟩, ⟨293363275019213551623791178962002125631, 293363275019213551623791178962018398969⟩,
  ⟨-631807277688830634926064445922204333715, -631807277688830634926064445922186991003⟩, ⟨1144321883747205937370277862994394727165, 1144321883747205937370277862994413145554⟩,
  ⟨-1733704411876067732212547157208405428730, -1733704411876067732212547157208386151535⟩, ⟨2169725919670815656550214275600563287430, 2169725919670815656550214275600582854436⟩,
  ⟨-2175608748503514485536204503180844785387, -2175608748503514485536204503180825863616⟩, ⟨1602006480663444978965397094949537433168, 1602006480663444978965397094949554588707⟩,
  ⟨-563736358154110659660047351211256843719, -563736358154110659660047351211242428027⟩, ⟨-588612235332689738258515989327596508827, -588612235332689738258515989327585337930⟩,
  ⟨1460409885258878466443713062511076374348, 1460409885258878466443713062511084376817⟩, ⟨-1825618301413467226226704415056153693070, -1825618301413467226226704415056148390556⟩,
  ⟨1708979489845694134389698161881307273016, 1708979489845694134389698161881310522875⟩, ⟨-1308086971070838327242573930886191168472, -1308086971070838327242573930886189325076⟩,
  ⟨847095640097369081354820442001936077950, 847095640097369081354820442001937046553⟩, ⟨-471760432742841378683488099989484842708, -471760432742841378683488099989484370444⟩,
  ⟨227850433025283211864882356657387522912, 227850433025283211864882356657387737369⟩, ⟨-95822396037663811955828557417294521556, -95822396037663811955828557417294430131⟩,
  ⟨35130302485652708701093242836140278442, 35130302485652708701093242836140315605⟩, ⟨-11216310067102334799995294546433649170, -11216310067102334799995294546433634375⟩,
  ⟨3109406523388941193025278844413309527, 3109406523388941193025278844413315509⟩, ⟨-744748398116380763984521131102572625, -744748398116380763984521131102570089⟩,
  ⟨153010559740220445834749475477803408, 153010559740220445834749475477804546⟩, ⟨-26699162341555384103664793309767933, -26699162341555384103664793309767399⟩,
  ⟨3903481539659388517777337739261746, 3903481539659388517777337739262003⟩, ⟨-469333119230344000753633209273254, -469333119230344000753633209273127⟩,
  ⟨45197807727320187382553753577431, 45197807727320187382553753577494⟩, ⟨-3352187165761198233571713998166, -3352187165761198233571713998136⟩,
  ⟨179771774832307597453562806975, 179771774832307597453562806989⟩, ⟨-6204821255735210013070885684, -6204821255735210013070885678⟩,
  ⟨103502911797250217401503952, 103502911797250217401503954⟩]

def rowBLit : List FpIv := [
  ⟨25718296907366656322168637274, 25718296907366656322168637277⟩, ⟨-2096318603171057455596725197082, -2096318603171057455596725196949⟩,
  ⟨83979029981406738983901468093785, 83979029981406738983901468095982⟩, ⟨-2203960193786195524489319769899983, -2203960193786195524489319769876377⟩,
  ⟨42617375750259464595702878759869666, 42617375750259464595702878760056640⟩, ⟨-647474356184435986450837889751858799, -647474356184435986450837889750690775⟩,
  ⟨8048407105479852494768056836652415301, 8048407105479852494768056836658430878⟩, ⟨-84168294911469203837229652895897462068, -84168294911469203837229652895871068481⟩,
  ⟨755707428781060436505213562021233845453, 755707428781060436505213562021335180326⟩, ⟨-5915892787347506256687955055282601294308, -5915892787347506256687955055282252576895⟩,
  ⟨40868950618332550952325480340157143788028, 40868950618332550952325480340158244564432⟩, ⟨-251583728550413410750154155722511339495921, -251583728550413410750154155722508076551757⟩,
  ⟨1391009560973866435019503523989307247066474, 1391009560973866435019503523989316545940624⟩, ⟨-6953361714435836999774682046651661001733748, -6953361714435836999774682046651634966456641⟩,
  ⟨31599453078481584309983399200857948382357343, 31599453078481584309983399200858021147203960⟩, ⟨-131166869287019663002725037845118279377026680, -131166869287019663002725037845118075058931435⟩,
  ⟨499314121960676111284177688841603106220318075, 499314121960676111284177688841603680420337499⟩, ⟨-1749166440540591442498546456271559794287355351, -1749166440540591442498546456271558196774942367⟩,
  ⟨5655818457500169857549451799853527611544639204, 5655818457500169857549451799853531953381466095⟩, ⟨-16923657011174825851526122918141613014278852357, -16923657011174825851526122918141601624984400096⟩,
  ⟨46968553021968169913713607343628727705627286040, 46968553021968169913713607343628756270865565137⟩, ⟨-121139566723124456367978615463906123256871297120, -121139566723124456367978615463906055207595597144⟩,
  ⟨290850565325022843857703272300875307844138681192, 290850565325022843857703272300875461146260788692⟩, ⟨-651025887659103236408732164155549969910987085508, -651025887659103236408732164155549644224702300002⟩,
  ⟨1360256834187289493903614905282284397981913536953, 1360256834187289493903614905282285049357050646115⟩, ⟨-2655868533984436672560903985494707219229334662334, -2655868533984436672560903985494705994054931339402⟩,
  ⟨4850086807079592980297229442938994128548680644588, 4850086807079592980297229442938996294465776345474⟩, ⟨-8290391940829447162020504423809526382822474358887, -8290391940829447162020504423809522785189936875570⟩,
  ⟨13272231430419982810653277233819837012283876449552, 13272231430419982810653277233819842625840646695795⟩, ⟨-19909283750439323015340289485130260749658159189834, -19909283750439323015340289485130252522518305776611⟩,
  ⟨27993092740744518042792241783383130284452735771958, 27993092740744518042792241783383141608385532416381⟩, ⟨-36898902745465069199091232706983617682832367667668, -36898902745465069199091232706983603046882336779567⟩,
  ⟨45600662315203930694738937031391016006140729478869, 45600662315203930694738937031391033765837871127151⟩, ⟨-52831892346359811227990884982767840858181879645476, -52831892346359811227990884982767820631400014351885⟩,
  ⟨57372626164071180351078456222364440811380685532826, 57372626164071180351078456222364462425793365447839⟩, ⟨-58378923957435054552722986762756763598608868742473, -58378923957435054552722986762756741936939002862286⟩,
  ⟨55635341058391931608416834003119414120190504459468, 55635341058391931608416834003119434468633928675403⟩, ⟨-49628141651711197972487884291373771998888843032085, -49628141651711197972487884291373754094167029364810⟩,
  ⟨41405928165109856468005946048131884931789612652136, 41405928165109856468005946048131899676952922380201⟩, ⟨-32281967896476116752671796357775740385633897568158, -32281967896476116752671796357775729031289843347303⟩,
  ⟨23493718056807723216774260801754782188178596075390, 23493718056807723216774260801754790354369440172239⟩, ⟨-15939985106353123005285149243389853396265217079497, -15939985106353123005285149243389847917803507167746⟩,
  ⟨10067672604952115045599447185382785269108452780119, 10067672604952115045599447185382788692282498758193⟩, ⟨-5909300487109144155493812049758958955113123044590, -5909300487109144155493812049758956966353277094050⟩,
  ⟨3217045624248779870684308367389869762590930489575, 3217045624248779870684308367389870834750739301202⟩, ⟨-1620737700866764615539877061885501440736111087882, -1620737700866764615539877061885500905587560567974⟩,
  ⟨753659574724769419245960886104904803166751228976, 753659574724769419245960886104905049824034176428⟩, ⟨-322511516922376564644996224680127562943469346443, -322511516922376564644996224680127458275432105902⟩,
  ⟨126566936964251382654985333498821781937628612460, 126566936964251382654985333498821822687688383020⟩, ⟨-45368568443384536519083080565074202142932167299, -45368568443384536519083080565074187645597761511⟩,
  ⟨14784608716702070097762938173683721862203589961, 14784608716702070097762938173683726553066782559⟩, ⟨-4355937578864408152720125382106317342986348641, -4355937578864408152720125382106315970140961282⟩,
  ⟨1152688262796827078949392793825279974478712203, 1152688262796827078949392793825280335511220472⟩, ⟨-271805267170261133749073616974974206506934221, -271805267170261133749073616974974121860065402⟩,
  ⟨56560124057943051198651590219202457015067335, 56560124057943051198651590219202474540473051⟩, ⟨-10261814838047767215891759443707455663864735, -10261814838047767215891759443707452497139769⟩,
  ⟨1598469867460509384168886176662432175953026, 1598469867460509384168886176662432668043729⟩, ⟨-209476760947093440168654194300751211968294, -209476760947093440168654194300751147428697⟩,
  ⟨22460458760870346289060395314690038907534, 22460458760870346289060395314690045879683⟩, ⟨-1892143998549314337885721388586637798563, -1892143998549314337885721388586637197939⟩,
  ⟨117446393511738600594764450168419056486, 117446393511738600594764450168419095955⟩, ⟨-4775780769250000121954306984242509412, -4775780769250000121954306984242507559⟩,
  ⟨95443735446661736848869453813286932, 95443735446661736848869453813286987⟩]

def cLA_arr : Array FpIv := cLA_lit.toArray
def cLB_arr : Array FpIv := cLB_lit.toArray
def cAU_arr : Array FpIv := cAU_lit.toArray
def cBU_arr : Array FpIv := cBU_lit.toArray

theorem rho63_LA_ok :
    ∀ i : Fin 31,
      rhoCheck S63 (pts63X ⟨31, by omega⟩ - pts63X ⟨i.1, by omega⟩)
        (pts63Z ⟨31, by omega⟩ - pts63Z ⟨i.1, by omega⟩) (cLA_rho[i.1]?.getD 0) = true ∧
      FpIv.slopeIv S63 (pts63X ⟨31, by omega⟩ - pts63X ⟨i.1, by omega⟩)
        (pts63Z ⟨31, by omega⟩ - pts63Z ⟨i.1, by omega⟩) (cLA_rho[i.1]?.getD 0) =
        cLA_arr[i.1]?.getD FpIv.zero := by
  decide

theorem rho63_LB_ok :
    ∀ i : Fin 31,
      rhoCheck S63 (pts63X ⟨32, by omega⟩ - pts63X ⟨i.1, by omega⟩)
        (pts63Z ⟨32, by omega⟩ - pts63Z ⟨i.1, by omega⟩) (cLB_rho[i.1]?.getD 0) = true ∧
      FpIv.slopeIv S63 (pts63X ⟨32, by omega⟩ - pts63X ⟨i.1, by omega⟩)
        (pts63Z ⟨32, by omega⟩ - pts63Z ⟨i.1, by omega⟩) (cLB_rho[i.1]?.getD 0) =
        cLB_arr[i.1]?.getD FpIv.zero := by
  decide

theorem rho63_AB_ok :
    rhoCheck S63 (pts63X ⟨32, by omega⟩ - pts63X ⟨31, by omega⟩)
      (pts63Z ⟨32, by omega⟩ - pts63Z ⟨31, by omega⟩) cAB_rho = true ∧
    FpIv.slopeIv S63 (pts63X ⟨32, by omega⟩ - pts63X ⟨31, by omega⟩)
      (pts63Z ⟨32, by omega⟩ - pts63Z ⟨31, by omega⟩) cAB_rho = cAB_lit := by
  decide

theorem rho63_AU_ok :
    ∀ k : Fin 30,
      rhoCheck S63 (pts63X ⟨33 + k.1, by omega⟩ - pts63X ⟨31, by omega⟩)
        (pts63Z ⟨33 + k.1, by omega⟩ - pts63Z ⟨31, by omega⟩) (cAU_rho[k.1]?.getD 0) = true ∧
      FpIv.slopeIv S63 (pts63X ⟨33 + k.1, by omega⟩ - pts63X ⟨31, by omega⟩)
        (pts63Z ⟨33 + k.1, by omega⟩ - pts63Z ⟨31, by omega⟩) (cAU_rho[k.1]?.getD 0) =
        cAU_arr[k.1]?.getD FpIv.zero := by
  decide

theorem rho63_BU_ok :
    ∀ k : Fin 30,
      rhoCheck S63 (pts63X ⟨33 + k.1, by omega⟩ - pts63X ⟨32, by omega⟩)
        (pts63Z ⟨33 + k.1, by omega⟩ - pts63Z ⟨32, by omega⟩) (cBU_rho[k.1]?.getD 0) = true ∧
      FpIv.slopeIv S63 (pts63X ⟨33 + k.1, by omega⟩ - pts63X ⟨32, by omega⟩)
        (pts63Z ⟨33 + k.1, by omega⟩ - pts63Z ⟨32, by omega⟩) (cBU_rho[k.1]?.getD 0) =
        cBU_arr[k.1]?.getD FpIv.zero := by
  decide

def c63Lit (i j : Fin 63) : FpIv :=
  if i.1 < 31 then
    if j.1 = 31 then cLA_arr[i.1]?.getD FpIv.zero
    else if j.1 = 32 then cLB_arr[i.1]?.getD FpIv.zero
    else FpIv.zero
  else if i.1 = 31 then
    if j.1 = 32 then cAB_lit
    else if 33 ≤ j.1 then cAU_arr[j.1 - 33]?.getD FpIv.zero
    else FpIv.zero
  else if i.1 = 32 then
    if 33 ≤ j.1 then cBU_arr[j.1 - 33]?.getD FpIv.zero
    else FpIv.zero
  else FpIv.zero

lemma S63_pos : 0 < S63 := by decide

lemma x63Path_one_ax (i : Fin 63) (h31 : i.1 ≠ 31) (h32 : i.1 ≠ 32) :
    (x63Path 1).1 i 0 = 0 := by
  have hx : pts63X i = 0 := by
    dsimp [pts63X]; split_ifs <;> omega
  simp [x63Path, planarPath, hx]

lemma c63Lit_mem :
    ∀ i j : Fin 63, i < j → FpIv.FpMem S63 (c63Lit i j) (planarSlope (x63Path 1).1 i j) := by
  intro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
  have hlt : iv < jv := hij
  unfold c63Lit
  dsimp only
  by_cases hi31 : iv < 31
  · simp only [hi31, ↓reduceIte]
    by_cases hj31 : jv = 31
    · subst hj31
      have hrok := rho63_LA_ok ⟨iv, hi31⟩
      simp only [↓reduceIte]
      rw [← hrok.2]
      exact slopeIv_planarPath_one_mem S63_pos pts63X pts63Z pts63Z_strictMono hij hrok.1
    · by_cases hj32 : jv = 32
      · subst hj32
        have hrok := rho63_LB_ok ⟨iv, hi31⟩
        simp only [hj31, ↓reduceIte]
        rw [← hrok.2]
        exact slopeIv_planarPath_one_mem S63_pos pts63X pts63Z pts63Z_strictMono hij hrok.1
      · simp only [hj31, hj32, ↓reduceIte]
        rw [planarSlope_eq_zero_of_x_eq_zero _
          (x63Path_one_ax ⟨iv, hi⟩ (by dsimp; omega) (by dsimp; omega))
          (x63Path_one_ax ⟨jv, hj⟩ (by dsimp; omega) (by dsimp; omega))]
        exact FpIv.zero_mem S63
  · by_cases hi_eq31 : iv = 31
    · subst hi_eq31
      simp only [hi31, ↓reduceIte]
      by_cases hj32 : jv = 32
      · subst hj32
        simp only [↓reduceIte]
        rw [← rho63_AB_ok.2]
        exact slopeIv_planarPath_one_mem S63_pos pts63X pts63Z pts63Z_strictMono hij rho63_AB_ok.1
      · have hj33 : 33 ≤ jv := by omega
        have hj_eq : (⟨jv, hj⟩ : Fin 63) = ⟨33 + (jv - 33), by omega⟩ := Fin.ext (by dsimp; omega)
        have hrok := rho63_AU_ok ⟨jv - 33, by omega⟩
        simp only [hj32, hj33, ↓reduceIte]
        rw [← hrok.2, hj_eq]
        exact slopeIv_planarPath_one_mem S63_pos pts63X pts63Z pts63Z_strictMono
          (show (⟨31, hi⟩ : Fin 63) < ⟨33 + (jv - 33), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          hrok.1
    · by_cases hi_eq32 : iv = 32
      · subst hi_eq32
        have hj33 : 33 ≤ jv := by omega
        have hj_eq : (⟨jv, hj⟩ : Fin 63) = ⟨33 + (jv - 33), by omega⟩ := Fin.ext (by dsimp; omega)
        have hrok := rho63_BU_ok ⟨jv - 33, by omega⟩
        simp only [hi31, hi_eq31, hj33, ↓reduceIte]
        rw [← hrok.2, hj_eq]
        exact slopeIv_planarPath_one_mem S63_pos pts63X pts63Z pts63Z_strictMono
          (show (⟨32, hi⟩ : Fin 63) < ⟨33 + (jv - 33), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          hrok.1
      · simp only [hi31, hi_eq31, hi_eq32, ↓reduceIte]
        rw [planarSlope_eq_zero_of_x_eq_zero _
          (x63Path_one_ax ⟨iv, hi⟩ (by dsimp; omega) (by dsimp; omega))
          (x63Path_one_ax ⟨jv, hj⟩ (by dsimp; omega) (by dsimp; omega))]
        exact FpIv.zero_mem S63

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma rowA63_eq_lit : polyListIv S63 c63Lit ⟨31, by omega⟩ = rowALit := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma rowB63_eq_lit : polyListIv S63 c63Lit ⟨32, by omega⟩ = rowBLit := by decide

def lPairs63Iv : List (FpIv × FpIv) :=
  (List.finRange 31).map fun j =>
    (FpIv.add (c63Lit ⟨j.1, by omega⟩ ⟨31, by omega⟩) (c63Lit ⟨j.1, by omega⟩ ⟨32, by omega⟩),
     FpIv.mulFp S63 (c63Lit ⟨j.1, by omega⟩ ⟨31, by omega⟩) (c63Lit ⟨j.1, by omega⟩ ⟨32, by omega⟩))

def uPairsRev63Iv : List (FpIv × FpIv) :=
  (List.finRange 30).map fun s =>
    let k := 29 - s.1
    (FpIv.neg (FpIv.add (c63Lit ⟨31, by omega⟩ ⟨33 + k, by omega⟩) (c63Lit ⟨32, by omega⟩ ⟨33 + k, by omega⟩)),
     FpIv.mulFp S63 (c63Lit ⟨31, by omega⟩ ⟨33 + k, by omega⟩) (c63Lit ⟨32, by omega⟩ ⟨33 + k, by omega⟩))

noncomputable def lPairs63R : List (ℝ × ℝ) :=
  (List.finRange 31).map fun j =>
    (planarSlope (x63Path 1).1 ⟨j.1, by omega⟩ ⟨31, by omega⟩ +
      planarSlope (x63Path 1).1 ⟨j.1, by omega⟩ ⟨32, by omega⟩,
     planarSlope (x63Path 1).1 ⟨j.1, by omega⟩ ⟨31, by omega⟩ *
      planarSlope (x63Path 1).1 ⟨j.1, by omega⟩ ⟨32, by omega⟩)

noncomputable def uPairsRev63R : List (ℝ × ℝ) :=
  (List.finRange 30).map fun s =>
    let k := 29 - s.1
    (-(planarSlope (x63Path 1).1 ⟨31, by omega⟩ ⟨33 + k, by omega⟩ +
        planarSlope (x63Path 1).1 ⟨32, by omega⟩ ⟨33 + k, by omega⟩),
     planarSlope (x63Path 1).1 ⟨31, by omega⟩ ⟨33 + k, by omega⟩ *
      planarSlope (x63Path 1).1 ⟨32, by omega⟩ ⟨33 + k, by omega⟩)

def curA63Iv : List FpIv := elimFrontIv S63 uPairsRev63Iv (elimFrontIv S63 lPairs63Iv rowALit).reverse
def curB63Iv : List FpIv := elimFrontIv S63 uPairsRev63Iv (elimFrontIv S63 lPairs63Iv rowBLit).reverse

def det2_63_iv : FpIv :=
  FpIv.sub
    (FpIv.mulFp S63 (curA63Iv.getD 1 FpIv.zero) (curB63Iv.getD 0 FpIv.zero))
    (FpIv.mulFp S63 (curA63Iv.getD 0 FpIv.zero) (curB63Iv.getD 1 FpIv.zero))

def det2_63_cert : FpIv :=
  ⟨-2284921978047217236203059003854910729281077760362662,
   -2284921978047217236203058848881996895089575621129377⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma det2_63_eq_cert : det2_63_iv = det2_63_cert := by decide
lemma det2_63_cert_neg : det2_63_cert.hi < 0 := by decide

section ShieldC12

lemma x63Path_one_mat_det_fpMem :
    FpIv.FpMem S63 det2_63_cert (planarMat (x63Path 1).1).det := by
  have haxL : ∀ i : Fin 31, (x63Path 1).1 ⟨i.1, by omega⟩ 0 = 0 :=
    fun i => x63Path_one_ax _ (by dsimp; omega) (by dsimp; omega)
  have haxU : ∀ k : Fin 30, (x63Path 1).1 ⟨31 + 2 + k.1, by omega⟩ 0 = 0 :=
    fun k => x63Path_one_ax _ (by dsimp; omega) (by dsimp; omega)
  have hlenL : lPairs63R.length = 31 := by simp [lPairs63R]
  have hlenU : uPairsRev63R.length = 30 := by simp [uPairsRev63R]
  have hl : ∀ t (ht : t < 31), lPairs63R[t]? = some
      (planarSlope (x63Path 1).1 ⟨t, by omega⟩ ⟨31, by omega⟩ +
        planarSlope (x63Path 1).1 ⟨t, by omega⟩ ⟨32, by omega⟩,
       planarSlope (x63Path 1).1 ⟨t, by omega⟩ ⟨31, by omega⟩ *
        planarSlope (x63Path 1).1 ⟨t, by omega⟩ ⟨32, by omega⟩) := by
    intro t ht
    rw [List.getElem?_eq_getElem (by rw [hlenL]; exact ht)]
    simp only [lPairs63R, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hu : ∀ s (hs : s < 30), uPairsRev63R[s]? = some
      (-(planarSlope (x63Path 1).1 ⟨31, by omega⟩ ⟨31 + 2 + (30 - 1 - s), by omega⟩ +
          planarSlope (x63Path 1).1 ⟨32, by omega⟩ ⟨31 + 2 + (30 - 1 - s), by omega⟩),
       planarSlope (x63Path 1).1 ⟨31, by omega⟩ ⟨31 + 2 + (30 - 1 - s), by omega⟩ *
        planarSlope (x63Path 1).1 ⟨32, by omega⟩ ⟨31 + 2 + (30 - 1 - s), by omega⟩) := by
    intro s hs
    rw [List.getElem?_eq_getElem (by rw [hlenU]; exact hs)]
    simp only [uPairsRev63R, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hdet_eq := planarMat_det_eq_elimFront (a := 31) (b := 30) (x63Path 1).1 haxL haxU
    lPairs63R uPairsRev63R hlenL hlenU hl hu
  have hl_f2 : List.Forall₂ (fun a b => FpIv.FpMem S63 a.1 b.1 ∧ FpIv.FpMem S63 a.2 b.2)
      lPairs63Iv lPairs63R := by
    refine forall2_map_same fun j _ => ?_
    have hc1 := c63Lit_mem ⟨j.1, by omega⟩ ⟨31, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hc2 := c63Lit_mem ⟨j.1, by omega⟩ ⟨32, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    exact ⟨FpIv.add_mem hc1 hc2, FpIv.mulFp_mem S63_pos hc1 hc2⟩
  have hu_f2 : List.Forall₂ (fun a b => FpIv.FpMem S63 a.1 b.1 ∧ FpIv.FpMem S63 a.2 b.2)
      uPairsRev63Iv uPairsRev63R := by
    refine forall2_map_same fun s _ => ?_
    have hc1 := c63Lit_mem ⟨31, by omega⟩ ⟨33 + (29 - s.1), by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hc2 := c63Lit_mem ⟨32, by omega⟩ ⟨33 + (29 - s.1), by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    exact ⟨FpIv.neg_mem (FpIv.add_mem hc1 hc2), FpIv.mulFp_mem S63_pos hc1 hc2⟩
  have hrowA_f2 : List.Forall₂ (FpIv.FpMem S63) curA63Iv
      (elimFrontR uPairsRev63R (elimFrontR lPairs63R (List.ofFn (planarMat (x63Path 1).1 ⟨31, by omega⟩))).reverse) := by
    unfold curA63Iv
    refine elimFrontIv_forall2 S63_pos hu_f2 (forall2_reverse ?_)
    refine elimFrontIv_forall2 S63_pos hl_f2 ?_
    rw [← rowA63_eq_lit]
    exact polyListIv_forall2_ofFn S63_pos c63Lit_mem ⟨31, by omega⟩
  have hrowB_f2 : List.Forall₂ (FpIv.FpMem S63) curB63Iv
      (elimFrontR uPairsRev63R (elimFrontR lPairs63R (List.ofFn (planarMat (x63Path 1).1 ⟨32, by omega⟩))).reverse) := by
    unfold curB63Iv
    refine elimFrontIv_forall2 S63_pos hu_f2 (forall2_reverse ?_)
    refine elimFrontIv_forall2 S63_pos hl_f2 ?_
    rw [← rowB63_eq_lit]
    exact polyListIv_forall2_ofFn S63_pos c63Lit_mem ⟨32, by omega⟩
  have getD_f2 : ∀ {ivs : List FpIv} {rs : List ℝ},
      List.Forall₂ (FpIv.FpMem S63) ivs rs → ∀ k : ℕ, FpIv.FpMem S63 (ivs.getD k FpIv.zero) (rs.getD k 0) := by
    intro ivs rs hf2 k
    induction hf2 generalizing k with
    | nil => simp [FpIv.zero_mem S63]
    | cons ha _ ih =>
      cases k with
      | zero => simpa using ha
      | succ k => simpa [List.getD_cons_succ] using ih k
  rw [← det2_63_eq_cert, hdet_eq]
  unfold det2_63_iv
  exact FpIv.sub_mem
    (FpIv.mulFp_mem S63_pos (getD_f2 hrowA_f2 1) (getD_f2 hrowB_f2 0))
    (FpIv.mulFp_mem S63_pos (getD_f2 hrowA_f2 0) (getD_f2 hrowB_f2 1))

lemma fpNeg {scale : ℤ} {box : FpIv} {x : ℝ}
    (hs : 0 < scale) (hb : box.hi < 0) (h : FpIv.FpMem scale box x) : x < 0 := by
  by_contra! hx
  have sp : (0:ℝ) ≤ scale := by exact_mod_cast hs.le
  have hn : (box.hi : ℝ) < 0 := by exact_mod_cast hb
  exact hn.not_ge ((mul_nonneg sp hx).trans h.2)

lemma zeroFromPath {n : ℕ} (path : ℝ → DistinctPoints n)
    (cont : Continuous (fun s => (atiyahDet (path s)).re))
    (hzero : atiyahDet (path 0) = 1)
    (hy : ∀ s i, (path s).1 i 1 = 0)
    (hz : ∀ s, StrictMono (fun i => (path s).1 i 2))
    (scale : ℤ) (box : FpIv) (hs : 0 < scale) (hb : box.hi < 0)
    (mem : FpIv.FpMem scale box (planarMat (path 1).1).det) :
    ∃ x : DistinctPoints n, atiyahDet x = 0 := by
  have neg := fpNeg hs hb mem
  let f : ℝ → ℝ := fun s => (atiyahDet (path s)).re
  have hr (s : ℝ) := atiyahDet_eq_planarMat_div (path s) (hy s) (hz s)
  have h0 : 0 ≤ f 0 := by simp [f,hzero]
  have h1 : f 1 < 0 := by
    unfold f
    rw [hr 1, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos neg (planarDen_pos (path 1).1)
  obtain ⟨s,_,he⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h1.le,h0⟩)
  refine ⟨path s,?_⟩
  change (atiyahDet (path s)).re = 0 at he
  rw [hr s, Complex.ofReal_re] at he
  rw [hr s, he,Complex.ofReal_zero]

theorem exists_planar_63_atiyahDet_zero :
    ∃ x : DistinctPoints 63, atiyahDet x = 0 := by
  exact zeroFromPath x63Path
    (continuous_planarPath_re pts63X pts63Z pts63Z_strictMono)
    (planarPath_zero_eq_one pts63X pts63Z pts63Z_strictMono)
    (fun _ _ => rfl) (fun _ _ _ h => Int.cast_lt.mpr (pts63Z_strictMono h))
    S63 det2_63_cert S63_pos det2_63_cert_neg x63Path_one_mat_det_fpMem

end ShieldC12

theorem disproof_atiyah_det_nonzero : ¬ AtiyahDetNonzeroProp := by
  intro h
  obtain ⟨x, hx⟩ := exists_planar_63_atiyahDet_zero
  exact h 63 (by norm_num) x hx

theorem disproof_atiyah_conjecture_1 : ¬ AtiyahConjecture1Prop := by
  intro h
  obtain ⟨x, hx⟩ := exists_planar_63_atiyahDet_zero
  have hli := h 63 (by norm_num) x
  exact not_linearIndependent_of_atiyahDet_eq_zero (by norm_num) x hx hli

theorem disproof_atiyah_sutcliffe_conjecture_2 : ¬ AtiyahSutcliffeConjecture2Prop := by
  intro h
  obtain ⟨x, hx⟩ := exists_planar_63_atiyahDet_zero
  have hle := h 63 (by norm_num) x
  rw [hx, norm_zero] at hle
  linarith

end Conjectures1And2Disproof

end Matematyka.AtiyahSutcliffe
