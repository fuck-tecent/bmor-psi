import Mathlib
import Conjectures.OddPerfect.BlueUprecordAcrossScales.UpRecordCharge

open scoped Classical

private def BlueUprecordTarget : Prop := (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let row := fun (n p : ℕ) => sigma (p ^ n.factorization p)
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p => p ≠ q ∧ q ∣ row n p
    let deg := fun (p q : ℕ) => orderOf (p : ZMod q)
    let marked := fun (D n p q : ℕ) =>
      p ∈ incoming n q ∧ 1 < deg p q ∧ deg p q ≤ D ∧ Even (n.factorization p) ∧ p < q
    let block := fun (n : ℕ) =>
      n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let toll := fun (n x : ℕ) =>
      if ∃ q ∈ n.primeFactors, marked 3 n x q then (1 : ℝ) else 2
    let rec walkCost (D n : ℕ) : ℕ → ℕ → ℕ → List ℕ → Prop
      | p, r, c, [] => c ≥ 1 ∧ p ≤ r
      | p, r, c, y :: ys =>
          y ∈ n.primeFactors ∧ p ∈ incoming n y ∧
          if y ≤ r then walkCost D n y r c ys
          else if marked D n p y then walkCost D n y y (c * (D - 1)) ys
          else walkCost D n y y (c * (deg p y - 1)) ys
    let rec walkFinal (D n : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ
      | p, _, c, [] => (p, c)
      | p, r, c, y :: ys =>
          if y ≤ r then walkFinal D n y r c ys
          else if marked D n p y then walkFinal D n y y (c * (D - 1)) ys
          else walkFinal D n y y (c * (deg p y - 1)) ys
    ∀ (D n x : ℕ) (Q : Finset ℕ) (K : ℕ → ℕ),
      Odd n → n.Perfect → x ∈ block n →
      (∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x) →
      (∀ q ∈ Q, ∃ ws : List ℕ,
        walkCost D n q q 1 ws ∧ (walkFinal D n q q 1 ws).1 = x ∧ (walkFinal D n q q 1 ws).2 ≤ K q) →
      (∑ q ∈ Q, (1 : ℝ) / (K q : ℝ)) < toll n x)

theorem Conjectures.OddPerfect.BlueUprecordAcrossScales : BlueUprecordTarget := by
  unfold BlueUprecordTarget
  dsimp only
  have hmain :
      ∀ (wc : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Prop)
        (wf : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ),
        (∀ D n p r c y ys, wc D n p r c (y :: ys) ↔
          (y ∈ n.primeFactors ∧ p ∈ UpwardOrder.incoming n y ∧
            if y ≤ r then wc D n y r c ys
            else if UpwardOrder.edge D n p y then wc D n y y (c * (D - 1)) ys
            else wc D n y y (c * (UpwardOrder.deg p y - 1)) ys)) →
        (∀ D n p r c, wf D n p r c [] = (p, c)) →
        (∀ D n p r c y ys, wf D n p r c (y :: ys) =
          if y ≤ r then wf D n y r c ys
          else if UpwardOrder.edge D n p y then wf D n y y (c * (D - 1)) ys
          else wf D n y y (c * (UpwardOrder.deg p y - 1)) ys) →
        ∀ (D n x : ℕ) (Q : Finset ℕ) (K : ℕ → ℕ),
          Odd n → n.Perfect → x ∈ UpwardOrder.Family385.block n →
          (∀ q ∈ Q, q ∈ UpwardOrder.Family385.block n ∧ q ∣ UpwardOrder.row n x ∧ q < x) →
          (∀ q ∈ Q, ∃ ws : List ℕ, wc D n q q 1 ws ∧ (wf D n q q 1 ws).1 = x ∧ (wf D n q q 1 ws).2 ≤ K q) →
          (∑ q ∈ Q, (1 : ℝ) / (K q : ℝ)) <
            if ∃ q ∈ n.primeFactors, UpwardOrder.edge 3 n x q then (1 : ℝ) else 2 := by
    intro wc wf hwc hwf0 hwfc D n x Q K ho hn hx hs hwalks
    have hback : ∀ q ∈ Q, UpwardOrder.Family385.backWithin D n q x (K q) := by
      intro q hq
      obtain ⟨ws, hok, hfin, hcost⟩ := hwalks q hq
      have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp (hs q hq).1).1
      have haux : ∀ (ws : List ℕ) (p r h u : ℕ),
          UpwardOrder.Family385.RecordWalk D n q p r h u →
          wc D n p r (UpwardOrder.Family385.recordCost D h u) ws →
          ∃ r' h' u',
            UpwardOrder.Family385.RecordWalk D n q
              (wf D n p r (UpwardOrder.Family385.recordCost D h u) ws).1 r' h' u' ∧
            UpwardOrder.Family385.recordCost D h' u' =
              (wf D n p r (UpwardOrder.Family385.recordCost D h u) ws).2 := by
        intro ws
        induction ws with
        | nil =>
          intro p r h u hw _
          rw [hwf0]
          exact ⟨r, h, u, hw, rfl⟩
        | cons y ys ih =>
          intro p r h u hw hstep
          rw [hwc] at hstep
          obtain ⟨hy, hinc, hrest⟩ := hstep
          rw [hwfc]
          by_cases hle : y ≤ r
          · simp only [hle, ↓reduceIte] at hrest ⊢
            exact ih y r h u (hw.stay hy hinc hle) hrest
          · simp only [hle, ↓reduceIte] at hrest ⊢
            have hgt : r < y := Nat.lt_of_not_ge hle
            by_cases he : UpwardOrder.edge D n p y
            · simp only [he, ↓reduceIte] at hrest ⊢
              have hc : UpwardOrder.Family385.recordCost D h u * (D - 1) =
                  UpwardOrder.Family385.recordCost D (h + 1) u := by
                unfold UpwardOrder.Family385.recordCost
                rw [pow_succ]
                ring
              rw [hc] at hrest ⊢
              exact ih y y (h + 1) u (hw.mark hy he hgt) hrest
            · simp only [he, ↓reduceIte] at hrest ⊢
              have hc : UpwardOrder.Family385.recordCost D h u * (UpwardOrder.deg p y - 1) =
                  UpwardOrder.Family385.recordCost D h (u * (UpwardOrder.deg p y - 1)) := by
                unfold UpwardOrder.Family385.recordCost
                ring
              rw [hc] at hrest ⊢
              exact ih y y h (u * (UpwardOrder.deg p y - 1)) (hw.other hy hinc hgt he) hrest
      have h1 : UpwardOrder.Family385.recordCost D 0 1 = 1 := by simp [UpwardOrder.Family385.recordCost]
      have hok' : wc D n q q (UpwardOrder.Family385.recordCost D 0 1) ws := by
        rw [h1]; exact hok
      obtain ⟨r', h', u', hw', hc'⟩ := haux ws q q 0 1 (.start hq_mem) hok'
      rw [h1, hfin] at hw'
      rw [h1] at hc'
      exact ⟨r', h', u', hw', hc'.le.trans hcost⟩
    have hres := UpwardOrder.Family385.across_scales ho hn hx hs hback
    have htoll : (if ∃ q ∈ n.primeFactors, UpwardOrder.edge 3 n x q then (1 : ℝ) else 2) =
        (UpwardOrder.Family385.toll n x : ℝ) := by
      unfold UpwardOrder.Family385.toll
      by_cases h : ∃ q ∈ n.primeFactors, UpwardOrder.edge 3 n x q
      · have hxmem : x ∈ UpwardOrder.sources 3 n :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h⟩
        simp only [h, hxmem, ↓reduceIte, Nat.cast_one]
      · have hxmem : x ∉ UpwardOrder.sources 3 n := by
          intro hm; exact h (Finset.mem_filter.mp hm).2
        simp only [h, hxmem, ↓reduceIte, Nat.cast_ofNat]
    rw [htoll]
    exact hres
  have hedge : ∀ D n p q,
      (p ∈ UpwardOrder.incoming n q ∧ 1 < UpwardOrder.deg p q ∧ UpwardOrder.deg p q ≤ D ∧
        Even (n.factorization p) ∧ p < q) ↔ UpwardOrder.edge D n p q := by
    intro D n p q
    unfold UpwardOrder.edge
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, by omega, h3, h2, h4, h5⟩
    · rintro ⟨h1, _, h3, h2, h4, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
  have h1 := hmain
    (BlueUprecordTarget.walkCost
      (fun n q => n.primeFactors.filter fun p => p ≠ q ∧ q ∣ (p ^ n.factorization p).divisors.sum id)
      (fun p q => orderOf (p : ZMod q)))
    (BlueUprecordTarget.walkFinal
      (fun n q => n.primeFactors.filter fun p => p ≠ q ∧ q ∣ (p ^ n.factorization p).divisors.sum id)
      (fun p q => orderOf (p : ZMod q)))
    (fun D n p r c y ys => by
      change (y ∈ n.primeFactors ∧ p ∈ UpwardOrder.incoming n y ∧
        if y ≤ r then _ else if (p ∈ UpwardOrder.incoming n y ∧ 1 < UpwardOrder.deg p y ∧
          UpwardOrder.deg p y ≤ D ∧ Even (n.factorization p) ∧ p < y) then _ else _) ↔ _
      simp only [hedge]; exact Iff.rfl)
    (fun _ _ _ _ _ => rfl)
    (fun D n p r c y ys => by
      change (if y ≤ r then _ else if (p ∈ UpwardOrder.incoming n y ∧ 1 < UpwardOrder.deg p y ∧
          UpwardOrder.deg p y ≤ D ∧ Even (n.factorization p) ∧ p < y) then _ else _) = _
      simp only [hedge]; rfl)
  intro D n x Q K ho hn hx hs hwalks
  have hx' : x ∈ UpwardOrder.Family385.block n := by
    simpa [UpwardOrder.Family385.block] using hx
  have hs' : ∀ q ∈ Q, q ∈ UpwardOrder.Family385.block n ∧ q ∣ UpwardOrder.row n x ∧ q < x := by
    intro q hq
    have hrow : (x ^ n.factorization x).divisors.sum id = UpwardOrder.row n x := by
      unfold UpwardOrder.row
      rw [Nat.divisors_prime_pow (UpwardOrder.Family385.block_prime hx'), Finset.sum_map]
      rfl
    refine ⟨by simpa [UpwardOrder.Family385.block] using (hs q hq).1,
      hrow ▸ (hs q hq).2.1, (hs q hq).2.2⟩
  have hres := h1 D n x Q K ho hn hx' hs' hwalks
  have hcond : (∃ q ∈ n.primeFactors,
      x ∈ UpwardOrder.incoming n q ∧ 1 < UpwardOrder.deg x q ∧ UpwardOrder.deg x q ≤ 3 ∧
        Even (n.factorization x) ∧ x < q) ↔
      (∃ q ∈ n.primeFactors, UpwardOrder.edge 3 n x q) := by
    constructor
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hedge 3 n x q).mp h⟩
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hedge 3 n x q).mpr h⟩
  change (∑ q ∈ Q, (1 : ℝ) / (K q : ℝ)) <
    if ∃ q ∈ n.primeFactors,
      x ∈ UpwardOrder.incoming n q ∧ 1 < UpwardOrder.deg x q ∧ UpwardOrder.deg x q ≤ 3 ∧
        Even (n.factorization x) ∧ x < q then (1 : ℝ) else 2
  by_cases hc : ∃ q ∈ n.primeFactors, UpwardOrder.edge 3 n x q
  · have hc' := hcond.mpr hc
    simp only [hc, ↓reduceIte] at hres
    simp only [hc', ↓reduceIte]
    exact hres
  · have hc' : ¬ ∃ q ∈ n.primeFactors,
        x ∈ UpwardOrder.incoming n q ∧ 1 < UpwardOrder.deg x q ∧ UpwardOrder.deg x q ≤ 3 ∧
          Even (n.factorization x) ∧ x < q := mt hcond.mp hc
    simp only [hc, ↓reduceIte] at hres
    simp only [hc', ↓reduceIte]
    exact hres
