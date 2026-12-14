import Conjectures.Goldbach.Ogp00ElliottAll.Part00

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Community.HarvestStatements
namespace AllScalesEPSElliott.Community

noncomputable section

def CommunityModFiveThetaStmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 < B ∧
    Filter.Eventually (fun x : ℝ => ∀ ones : Bool,
      |(Finset.sum ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = ones))
          (fun p : ℕ => Real.log (p : ℝ))) -
        (if ones then (1 : ℝ) / 4 else (3 : ℝ) / 4) * x| ≤
        B * x * Real.exp (-c * Real.sqrt (Real.log x))) Filter.atTop

def CommunityMRTShortExpStmt : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
    ∀ α : ℝ,
      let Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
      let M : ℝ := sInf {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
        ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
          v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
            (1 - (f p * star (χ (p : ZMod q) *
              Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
      (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
          (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
        (0 : ℝ) X MeasureTheory.volume) ≤
        B * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
          1 / (Real.log X) ^ (1 / 700 : ℝ))

def CommunityColemanVKStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ B : ℝ, 0 < B ∧ Filter.Eventually (fun X : ℝ =>
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
    χ ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
    ‖Finset.sum ((Nat.primesLE ⌊X / 2⌋₊).filter
        (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) ≤ (p : ℝ)))
      (fun p : ℕ => (χ (p : ZMod q) *
        Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ))‖ ≤ B)
    Filter.atTop

def CommunityOAI007WordwiseTraceStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    Filter.Eventually (fun L : ℝ =>
      ∀ (X : ℝ) (J : ℕ) (bands : Fin J → Finset ℕ) (Q : Finset ℕ) (h l : ℕ) (b : ℤ),
      let P : Finset ℕ := Finset.univ.biUnion bands
      let D : Finset ℕ := (Finset.univ : Finset ((i : Fin J) → bands i)).image
        (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ)))
      let η : ℝ := Real.exp (-(J : ℝ))
      let K : ℝ := Real.exp (4 * (J : ℝ))
      let bins : Finset ℕ := Finset.Icc 0 ⌊100 * L / η⌋₊
      let T : ℕ → ℝ := fun j => X * Real.exp ((j : ℝ) * η)
      let M : ℕ := ⌈Real.exp (103 * L)⌉₊
      let padProd : Finset ℕ → ℕ := fun q => Finset.prod q (fun p => p)
      let binPairs : ℕ → Finset (ℕ × ℕ) := fun j =>
        (D ×ˢ (Q.powerset.image padProd)).filter (fun x =>
          let y := Real.log ((x.1 * x.2 : ℕ) : ℝ)
          (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
            (j : ℝ) * η ≤ y ∧ y < ((j + 1 : ℕ) : ℝ) * η)
      let deg : Finset ℕ → ℤ → ℕ := fun R n => (R.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
      let siteW : ℤ → ℝ := fun n => (5 : ℝ) ^ deg Q n
      let uW : ℕ → ℝ := fun q => (4 : ℝ) ^ q.primeFactors.card
      let cent : ℕ → ℤ → ℝ := fun d n =>
        Finset.prod d.primeFactors (fun p => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹)
      let disp : Bool × (ℕ × ℕ) → ℤ := fun s =>
        (if s.1 then 1 else -1) * (h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)
      let revWalk : List (Bool × (ℕ × ℕ)) → List (Bool × (ℕ × ℕ)) := fun w =>
        w.reverse.map (fun s => (!s.1, s.2))
      let fwdProhib : List (Bool × (ℕ × ℕ)) → Prop := fun w =>
        3 ≤ w.length ∧ w.length ≤ ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
        (∀ p ∈ P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
          p ∣ (w[i.val]'i.isLt).2.1 → p ∣ (w[k.val]'k.isLt).2.1 → p ∣ (w[j.val]'j.isLt).2.1) ∧
        ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
          ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
            ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map disp).sum
      let rare : ℕ → ℤ → Prop := fun j n =>
        ∃ w : List (Bool × (ℕ × ℕ)), fwdProhib w ∧
          (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
            ¬fwdProhib v ∧ ¬fwdProhib (revWalk v)) ∧
          ∀ i : Fin w.length, (w[i.val]'i.isLt).2 ∈ binPairs j ∧
            (((w[i.val]'i.isLt).2.1 * (w[i.val]'i.isLt).2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map disp).sum
      let dens : ℕ → ℕ → ℤ → ℝ := fun j d n =>
        Finset.sum (Finset.univ : Finset ↥Q.powerset) (fun q =>
          let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
          if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * η
          then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ deg Q n else 0)
      let tKeep : ℕ → ℕ → ℤ → Prop := fun j d n =>
        (deg Q n : ℝ) ≤ 400 * Real.log L ∧ dens j d n ≤ K / L ∧ ¬rare j n
      (1 ≤ L ∧ Real.exp (L ^ A) ≤ X ∧ 1 ≤ h ∧ (h : ℝ) ≤ L ^ (1 / 100 : ℝ) ∧
        1 ≤ l ∧ (l : ℝ) ≤ Real.exp L ∧
        Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
        (∀ p ∈ Q ∪ P, Nat.Coprime p (l * h)) ∧
        (∀ i i' : Fin J, i ≠ i' → Disjoint (bands i) (bands i')) ∧
        1 ≤ J ∧ (J : ℝ) ≤ Real.log L / (1200 * W) ∧
        (∀ i : Fin J, let mass := Finset.sum (bands i) (fun p => (p : ℝ)⁻¹); W ≤ mass ∧ mass ≤ 2 * W) ∧
        ∃ Y : Fin J → ℝ, (Finset.sum Finset.univ Y) < 2 * L ∧ ∀ i : Fin J, ∀ p ∈ bands i,
          Nat.Prime p ∧ p % 5 = 1 ∧ L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ L) →
      ∀ j ∈ bins,
        let k : ℕ := ⌊L⌋₊
        let N : ℕ := ⌊T j⌋₊
        let fwdEdge : ℕ → ↥(binPairs j) → Matrix (Fin M) (Fin M) ℂ := fun t e i i' =>
          let n : ℕ := t + i.val + 1
          let n' : ℕ := t + i'.val + 1
          let d : ℕ := e.val.1
          let q : ℕ := e.val.2
          if n' = n + h * q * d ∧ q ∣ n ∧ Int.ModEq (l : ℤ) (n : ℤ) (b * (q : ℤ) * (d : ℤ)) ∧
              tKeep j d (n : ℤ) ∧ tKeep j d (n' : ℤ) then
            ((L * uW q * cent d (n : ℤ) / Real.sqrt (siteW (n : ℤ) * siteW (n' : ℤ)) : ℝ) : ℂ)
          else 0
        let lbl : ↥(binPairs j) → ↥D := fun e =>
          ⟨e.val.1, (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1⟩
        let nbStep : ↥D → Matrix (Fin M) (Fin M) ℂ → Matrix (↥D × Fin M) (↥D × Fin M) ℂ :=
          fun la edge a c => if a.1 ≠ c.1 ∧ c.1 = la then edge a.2 c.2 else 0
        let B : ℕ → ↥(binPairs j) ⊕ ↥(binPairs j) → Matrix (↥D × Fin M) (↥D × Fin M) ℂ := fun t =>
          Sum.elim (fun e => nbStep (lbl e) (fwdEdge t e))
            (fun e => nbStep (lbl e) (fwdEdge t e).conjTranspose)
        let wordOp : ℕ → (Fin k → ↥(binPairs j) ⊕ ↥(binPairs j)) →
            Matrix (↥D × Fin M) (↥D × Fin M) ℂ := fun t w =>
          (List.ofFn (fun r : Fin k => B t (w r))).prod
        Finset.sum (Finset.univ : Finset (↥D × Fin M)) (fun i =>
          Finset.sum (Finset.univ : Finset (↥D × Fin M)) (fun i' =>
            Finset.sum (Finset.univ : Finset (Fin k → ↥(binPairs j) ⊕ ↥(binPairs j))) (fun w =>
              Finset.sum (Finset.univ : Finset (Fin k → ↥(binPairs j) ⊕ ↥(binPairs j))) (fun v =>
                ‖Finset.sum (Finset.range N) (fun t =>
                  (((N : ℝ)⁻¹ : ℝ) : ℂ) * (wordOp t w i i' * star (wordOp t v i i')))‖)))) ≤
          (K * (C₂ * Real.sqrt W) ^ J) ^ (2 * k))
      Filter.atTop

def CommunityOAI007DeletedEnvelopeStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Ccut : ℝ, 0 < Ccut ∧
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    Filter.Eventually (fun L : ℝ =>
      ∀ (X : ℝ) (J : ℕ) (bands : Fin J → Finset ℕ) (Q : Finset ℕ) (h l : ℕ) (b : ℤ),
      let P : Finset ℕ := Finset.univ.biUnion bands
      let D : Finset ℕ := (Finset.univ : Finset ((i : Fin J) → bands i)).image
        (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ)))
      let η : ℝ := Real.exp (-(J : ℝ))
      let K : ℝ := Real.exp (4 * (J : ℝ))
      let V : ℝ := Finset.prod Finset.univ (fun i : Fin J => Finset.sum (bands i) (fun p => (p : ℝ)⁻¹))
      let S : ℝ := Finset.prod Q (fun p => 1 + 4 / (p : ℝ))
      let bins : Finset ℕ := Finset.Icc 0 ⌊100 * L / η⌋₊
      let T : ℕ → ℝ := fun j => X * Real.exp ((j : ℝ) * η)
      let padProd : Finset ℕ → ℕ := fun q => Finset.prod q (fun p => p)
      let binPairs : ℕ → Finset (ℕ × ℕ) := fun j =>
        (D ×ˢ (Q.powerset.image padProd)).filter (fun x =>
          let y := Real.log ((x.1 * x.2 : ℕ) : ℝ)
          (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
            (j : ℝ) * η ≤ y ∧ y < ((j + 1 : ℕ) : ℝ) * η)
      let deg : Finset ℕ → ℤ → ℕ := fun R n => (R.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
      let uW : ℕ → ℝ := fun q => (4 : ℝ) ^ q.primeFactors.card
      let env : ℕ → ℤ → ℝ := fun d n =>
        Finset.prod d.primeFactors (fun p => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + (p : ℝ)⁻¹)
      let disp : Bool × (ℕ × ℕ) → ℤ := fun s =>
        (if s.1 then 1 else -1) * (h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)
      let revWalk : List (Bool × (ℕ × ℕ)) → List (Bool × (ℕ × ℕ)) := fun w =>
        w.reverse.map (fun s => (!s.1, s.2))
      let fwdProhib : List (Bool × (ℕ × ℕ)) → Prop := fun w =>
        3 ≤ w.length ∧ w.length ≤ ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
        (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
        (∀ p ∈ P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
          p ∣ (w[i.val]'i.isLt).2.1 → p ∣ (w[k.val]'k.isLt).2.1 → p ∣ (w[j.val]'j.isLt).2.1) ∧
        ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
          ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
            ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map disp).sum
      let rare : ℕ → ℤ → Prop := fun j n =>
        ∃ w : List (Bool × (ℕ × ℕ)), fwdProhib w ∧
          (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
            ¬fwdProhib v ∧ ¬fwdProhib (revWalk v)) ∧
          ∀ i : Fin w.length, (w[i.val]'i.isLt).2 ∈ binPairs j ∧
            (((w[i.val]'i.isLt).2.1 * (w[i.val]'i.isLt).2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map disp).sum
      let dens : ℕ → ℕ → ℤ → ℝ := fun j d n =>
        Finset.sum (Finset.univ : Finset ↥Q.powerset) (fun q =>
          let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
          if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * η
          then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ deg Q n else 0)
      let keep : ℕ → ℕ → ℤ → Prop := fun j d n =>
        ((deg Q n : ℝ) ≤ 400 * Real.log L ∧ dens j d n ≤ K / L ∧ ¬rare j n) ∧
          (deg P n : ℝ) ≤ 6 * W * (J : ℝ)
      (1 ≤ L ∧ Real.exp (L ^ A) ≤ X ∧ 1 ≤ h ∧ (h : ℝ) ≤ L ^ (1 / 100 : ℝ) ∧
        1 ≤ l ∧ (l : ℝ) ≤ Real.exp L ∧
        Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
        (∀ p ∈ Q ∪ P, Nat.Coprime p (l * h)) ∧
        (∀ i i' : Fin J, i ≠ i' → Disjoint (bands i) (bands i')) ∧
        1 ≤ J ∧ (J : ℝ) ≤ Real.log L / (1200 * W) ∧
        (∀ i : Fin J, let mass := Finset.sum (bands i) (fun p => (p : ℝ)⁻¹); W ≤ mass ∧ mass ≤ 2 * W) ∧
        ∃ Y : Fin J → ℝ, (Finset.sum Finset.univ Y) < 2 * L ∧ ∀ i : Fin J, ∀ p ∈ bands i,
          Nat.Prime p ∧ p % 5 = 1 ∧ L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ L) →
      (Finset.sum bins (fun j =>
        (T j)⁻¹ * Finset.sum (Finset.Icc 1 ⌊T j⌋₊) (fun n =>
          Finset.sum (binPairs j) (fun e =>
            if e.2 ∣ n ∧ ¬(keep j e.1 (n : ℤ) ∧ keep j e.1 ((n + h * e.2 * e.1 : ℕ) : ℤ))
            then uW e.2 * env e.1 (n : ℤ) else 0)))) ≤
        Ccut * S * V * (2 ^ J * (K⁻¹ + L ^ (-100 : ℝ) + Real.exp (-2 * W * (J : ℝ))) +
          Real.exp (-(L ^ (9 / 10 : ℝ)))))
      Filter.atTop

def CommunityOAI007TruncatedSiteWeightStmt : Prop :=
  letI := Classical.propDecidable;
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A →
    Filter.Eventually (fun L : ℝ =>
      let Q : Finset ℕ := (Nat.primesLE ⌊Real.exp L⌋₊).filter
        (fun p : ℕ => L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1)
      let S : ℝ := Finset.prod Q (fun p : ℕ => 1 + 4 / (p : ℝ))
      ∀ (N a : ℕ), Real.exp (L ^ A) - 1 ≤ (N : ℝ) →
        (Finset.sum (Finset.range N) (fun t : ℕ =>
          let deg : ℕ := (Q.filter (fun p : ℕ => (p : ℤ) ∣ ((t + a + 1 : ℕ) : ℤ))).card
          if (deg : ℝ) ≤ 400 * Real.log L then (5 : ℝ) ^ deg else 0)) ≤ 2 * (N : ℝ) * S)
      Filter.atTop

end
end AllScalesEPSElliott.Community

-- AllScalesEPSElliott.Community.HarvestGlue
namespace AllScalesEPSElliott.Community

noncomputable section

theorem modFiveThetaInput_of_community (h : CommunityModFiveThetaStmt) :
    ModFiveThetaInput := ⟨h⟩

theorem mrtShortExponentialInput_of_community (h : CommunityMRTShortExpStmt) :
    MRTShortExponentialInput := ⟨h⟩

theorem colemanVKPrimeSumInput_of_community (h : CommunityColemanVKStmt) :
    ColemanVKPrimeSumInput := by
  obtain ⟨B, hB, hev⟩ := h
  refine ⟨B, hB, hev.mono fun X hX q hq hqQ χ t ht hor => ?_⟩
  have h1 := hX q hq hqQ χ t ht hor
  have hfeq : ∀ (inst : DecidablePred _),
      @Finset.filter ℕ (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) ≤ (p : ℝ))
        inst (Nat.primesLE ⌊X / 2⌋₊) = vkBand X := by
    intro inst; ext p; simp only [Finset.mem_filter, vkBand, primesTo]
  rw [hfeq] at h1
  exact h1

private theorem filter_dec_eq {α : Type*} (s : Finset α) (p : α → Prop)
    (i₁ i₂ : DecidablePred p) : @Finset.filter α p i₁ s = @Finset.filter α p i₂ s := by
  ext x; simp only [Finset.mem_filter]

private theorem image_dec_eq {α β : Type*} (s : Finset α) (f : α → β)
    (i₁ i₂ : DecidableEq β) : @Finset.image α β i₁ f s = @Finset.image α β i₂ f s := by
  ext x; simp only [Finset.mem_image]

private theorem image_univ_dec_eq {α β : Type*} (f : α → β)
    (f₁ f₂ : Fintype α) (i₁ i₂ : DecidableEq β) :
    @Finset.image α β i₁ f (@Finset.univ α f₁) = @Finset.image α β i₂ f (@Finset.univ α f₂) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]

private theorem ite_dec_eq {α : Type*} {p q : Prop} (hpq : p ↔ q)
    (i₁ : Decidable p) (i₂ : Decidable q) (a b : α) :
    @ite α p i₁ a b = @ite α q i₂ a b := by
  by_cases hp : p
  · have hq : q := hpq.mp hp; simp [hp, hq]
  · have hq : ¬q := fun h => hp (hpq.mpr h); simp [hp, hq]

private theorem ite_congr_eq {α : Type*} {p q : Prop} {i₁ : Decidable p} {i₂ : Decidable q}
    {a₁ a₂ b₁ b₂ : α} (hpq : p ↔ q) (ha : p → a₁ = a₂) (hb : ¬p → b₁ = b₂) :
    @ite α p i₁ a₁ b₁ = @ite α q i₂ a₂ b₂ := by
  by_cases hp : p
  · have hq : q := hpq.mp hp; simp [hp, hq, ha hp]
  · have hq : ¬q := fun h => hp (hpq.mpr h); simp [hp, hq, hb hp]

private theorem dens_eq_binDensity (G : Stage2Graph.Data) (j d : ℕ) (n : ℤ)
    (fPow : Fintype ↥G.Q.powerset)
    (iQ : DecidablePred (fun p : ℕ => (p : ℤ) ∣ n))
    (iB : ∀ q : ↥G.Q.powerset, Decidable ((∀ p ∈ q.val, (p : ℤ) ∣ n) ∧
      (j : ℝ) * Real.exp (-(G.J : ℝ)) ≤ Real.log (((Finset.prod q.val (fun p => p)) * d : ℕ) : ℝ) ∧
      Real.log (((Finset.prod q.val (fun p => p)) * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.exp (-(G.J : ℝ)))) :
    Finset.sum (@Finset.univ ↥G.Q.powerset fPow) (fun q =>
      @ite ℝ ((∀ p ∈ q.val, (p : ℤ) ∣ n) ∧
        (j : ℝ) * Real.exp (-(G.J : ℝ)) ≤ Real.log (((Finset.prod q.val (fun p => p)) * d : ℕ) : ℝ) ∧
        Real.log (((Finset.prod q.val (fun p => p)) * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.exp (-(G.J : ℝ))) (iB q)
        ((4 : ℝ) ^ q.val.card / (5 : ℝ) ^ (@Finset.filter ℕ (fun p : ℕ => (p : ℤ) ∣ n) iQ G.Q).card)
        0) = G.density j d n := by
  unfold Stage2Graph.Data.density Stage2Graph.Data.η DirectedSpectral.binDensity
    DirectedSpectral.binWeight DirectedSpectral.paddingProduct
  refine Finset.sum_congr (by ext q; simp) (fun q _ => ?_)
  have hcard : (@Finset.filter ℕ (fun p : ℕ => (p : ℤ) ∣ n) iQ G.Q).card =
      (G.Q.filter (fun p : ℕ => (p : ℤ) ∣ 0 + n)).card := by
    congr 1; ext p; simp only [Finset.mem_filter, zero_add]
  rw [hcard]
  exact ite_dec_eq (by simp only [zero_add]) _ _ _ _

private theorem disp_fun_eq (G : Stage2Graph.Data) (iBool : ∀ s : Bool × (ℕ × ℕ), Decidable (s.1 = true)) :
    G.displacement =
    (fun s : Bool × (ℕ × ℕ) =>
      (@ite ℤ (s.1 = true) (iBool s) 1 (-1)) * (G.h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)) := by
  funext s; unfold Stage2Graph.Data.displacement; congr 3; exact ite_dec_eq Iff.rfl _ _ _ _

private theorem fwdProhib_iff (G : Stage2Graph.Data) (P : Finset ℕ) (hP : G.P = P)
    (iBool : ∀ s : Bool × (ℕ × ℕ), Decidable (s.1 = true)) (w : List (Bool × (ℕ × ℕ))) :
    G.forwardProhibited w ↔
    (3 ≤ w.length ∧ w.length ≤ ⌊G.L ^ (1 / 10 : ℝ)⌋₊ ∧
      (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
      (∀ p ∈ P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
        p ∣ (w[i.val]'i.isLt).2.1 → p ∣ (w[k.val]'k.isLt).2.1 → p ∣ (w[j.val]'j.isLt).2.1) ∧
      ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
        ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
          ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧
            (p : ℤ) ∣ ((w.drop a).map (fun s : Bool × (ℕ × ℕ) =>
              (@ite ℤ (s.1 = true) (iBool s) 1 (-1)) * (G.h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ))).sum) := by
  unfold Stage2Graph.Data.forwardProhibited
  rw [hP, disp_fun_eq G iBool]

private theorem rareSite_iff_helper (G : Stage2Graph.Data) (j : ℕ) (n : ℤ)
    (bp : Finset (ℕ × ℕ)) (hbp : G.binPairs j = bp)
    (iBool : ∀ s : Bool × (ℕ × ℕ), Decidable (s.1 = true))
    (fwd : List (Bool × (ℕ × ℕ)) → Prop)
    (hfwd : ∀ w, G.forwardProhibited w ↔ fwd w) :
    G.rareSite j n ↔
    (∃ w : List (Bool × (ℕ × ℕ)), fwd w ∧
      (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
        ¬fwd v ∧ ¬fwd (v.reverse.map (fun s => (!s.1, s.2)))) ∧
      ∀ i : Fin w.length, (w[i.val]'i.isLt).2 ∈ bp ∧
        (((w[i.val]'i.isLt).2.1 * (w[i.val]'i.isLt).2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map (fun s : Bool × (ℕ × ℕ) =>
          (@ite ℤ (s.1 = true) (iBool s) 1 (-1)) * (G.h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ))).sum) := by
  unfold Stage2Graph.Data.rareSite Stage2Graph.Data.reverseWalk
  refine exists_congr fun w =>
    and_congr (hfwd w)
      (and_congr (forall_congr' fun v => imp_congr_right fun _ => imp_congr_right fun _ =>
        and_congr (not_congr (hfwd v)) (not_congr (hfwd (v.reverse.map (fun s => (!s.1, s.2))))))
        (by rw [hbp, disp_fun_eq G iBool]))

private def finsetElemEquiv {α : Type*} {s₁ s₂ : Finset α} (h : s₁ = s₂) : ↥s₁ ≃ ↥s₂ :=
  Equiv.subtypeEquivRight (fun x => by rw [h])

private theorem nb_cond_iff {s₁ s₂ : Finset ℕ} (hs : s₁ = s₂) {β₁ β₂ : Type*} (eβ : β₁ ≃ β₂)
    (a c : ↥s₁ × β₁) (d : ℕ) (hd₁ : d ∈ s₁) (hd₂ : d ∈ s₂) :
    (a.1 ≠ c.1 ∧ c.1 = ⟨d, hd₁⟩) ↔
    ((Prod.map (finsetElemEquiv hs) eβ a).1 ≠
      (Prod.map (finsetElemEquiv hs) eβ c).1 ∧
      (Prod.map (finsetElemEquiv hs) eβ c).1 = ⟨d, hd₂⟩) := by
  simp only [Prod.map_fst, finsetElemEquiv, Equiv.subtypeEquivRight_apply, ne_eq, Subtype.mk.injEq]
  rw [Subtype.ext_iff, Subtype.ext_iff]

private theorem ofFn_matrix_prod_congr {ι₁ ι₂ : Type*}
    {fι₁ : Fintype ι₁} {m₁ : Mul (Matrix ι₁ ι₁ ℂ)} {o₁ : One (Matrix ι₁ ι₁ ℂ)}
    {fι₂ : Fintype ι₂} {m₂ : Mul (Matrix ι₂ ι₂ ℂ)} {o₂ : One (Matrix ι₂ ι₂ ℂ)}
    (eι : ι₁ ≃ ι₂)
    (hm₁ : ∀ A B i j, (@Mul.mul _ m₁ A B) i j = Finset.sum (@Finset.univ ι₁ fι₁) (fun k => A i k * B k j))
    (ho₁ : ∀ i j, (i = j → (@One.one _ o₁) i j = 1) ∧ (i ≠ j → (@One.one _ o₁) i j = 0))
    (hm₂ : ∀ A B i j, (@Mul.mul _ m₂ A B) i j = Finset.sum (@Finset.univ ι₂ fι₂) (fun k => A i k * B k j))
    (ho₂ : ∀ i j, (i = j → (@One.one _ o₂) i j = 1) ∧ (i ≠ j → (@One.one _ o₂) i j = 0)) :
    ∀ {k : ℕ} (f₁ : Fin k → Matrix ι₁ ι₁ ℂ) (f₂ : Fin k → Matrix ι₂ ι₂ ℂ),
      (∀ r i j, f₁ r i j = f₂ r (eι i) (eι j)) →
      ∀ i j,
        (@List.prod (Matrix ι₁ ι₁ ℂ) m₁ o₁ (List.ofFn f₁)) i j =
        (@List.prod (Matrix ι₂ ι₂ ℂ) m₂ o₂ (List.ofFn f₂)) (eι i) (eι j) := by
  intro k
  induction k with
  | zero =>
    intro f₁ f₂ _ i j
    simp only [List.ofFn_zero, List.prod_nil]
    by_cases h : i = j
    · exact ((ho₁ i j).1 h).trans ((ho₂ (eι i) (eι j)).1 (congrArg eι h)).symm
    · exact ((ho₁ i j).2 h).trans ((ho₂ (eι i) (eι j)).2 (fun h' => h (eι.injective h'))).symm
  | succ k ih =>
    intro f₁ f₂ hf i j
    simp only [List.ofFn_succ, List.prod_cons]
    refine Eq.trans (hm₁ _ _ i j) (Eq.trans ?_ (hm₂ _ _ (eι i) (eι j)).symm)
    refine Finset.sum_equiv eι (fun _ => by simp) (fun m _ => ?_)
    rw [hf 0 i m, ih (fun r => f₁ r.succ) (fun r => f₂ r.succ) (fun r => hf r.succ) m j]

private theorem wordSum_congr {ι₁ ι₂ α β : Type*}
    {fι₁ : Fintype ι₁} {m₁ : Mul (Matrix ι₁ ι₁ ℂ)} {o₁ : One (Matrix ι₁ ι₁ ℂ)}
    {fι₂ : Fintype ι₂} {m₂ : Mul (Matrix ι₂ ι₂ ℂ)} {o₂ : One (Matrix ι₂ ι₂ ℂ)}
    {k N : ℕ} {fFn₁ : Fintype (Fin k → α)} {fFn₂ : Fintype (Fin k → β)}
    (eι : ι₁ ≃ ι₂) (e : α ≃ β)
    (hm₁ : ∀ A B i j, (@Mul.mul _ m₁ A B) i j = Finset.sum (@Finset.univ ι₁ fι₁) (fun k => A i k * B k j))
    (ho₁ : ∀ i j, (i = j → (@One.one _ o₁) i j = 1) ∧ (i ≠ j → (@One.one _ o₁) i j = 0))
    (hm₂ : ∀ A B i j, (@Mul.mul _ m₂ A B) i j = Finset.sum (@Finset.univ ι₂ fι₂) (fun k => A i k * B k j))
    (ho₂ : ∀ i j, (i = j → (@One.one _ o₂) i j = 1) ∧ (i ≠ j → (@One.one _ o₂) i j = 0))
    (B₁ : ℕ → α → Matrix ι₁ ι₁ ℂ) (B₂ : ℕ → β → Matrix ι₂ ι₂ ℂ)
    (hB : ∀ t a i j, B₁ t a i j = B₂ t (e a) (eι i) (eι j)) :
    (Finset.sum (@Finset.univ ι₁ fι₁) fun i =>
      Finset.sum (@Finset.univ ι₁ fι₁) fun i' =>
        Finset.sum (@Finset.univ (Fin k → α) fFn₁) fun w =>
          Finset.sum (@Finset.univ (Fin k → α) fFn₁) fun v =>
            ‖Finset.sum (Finset.range N) fun t =>
              (((N : ℝ)⁻¹ : ℝ) : ℂ) *
                ((@List.prod (Matrix ι₁ ι₁ ℂ) m₁ o₁
                    (List.ofFn (fun r : Fin k => B₁ t (w r)))) i i' *
                  star ((@List.prod (Matrix ι₁ ι₁ ℂ) m₁ o₁
                    (List.ofFn (fun r : Fin k => B₁ t (v r)))) i i'))‖) =
    (Finset.sum (@Finset.univ ι₂ fι₂) fun i =>
      Finset.sum (@Finset.univ ι₂ fι₂) fun i' =>
        Finset.sum (@Finset.univ (Fin k → β) fFn₂) fun w =>
          Finset.sum (@Finset.univ (Fin k → β) fFn₂) fun v =>
            ‖Finset.sum (Finset.range N) fun t =>
              (((N : ℝ)⁻¹ : ℝ) : ℂ) *
                ((@List.prod (Matrix ι₂ ι₂ ℂ) m₂ o₂
                    (List.ofFn (fun r : Fin k => B₂ t (w r)))) i i' *
                  star ((@List.prod (Matrix ι₂ ι₂ ℂ) m₂ o₂
                    (List.ofFn (fun r : Fin k => B₂ t (v r)))) i i'))‖) := by
  refine Finset.sum_equiv eι (fun _ => by simp) (fun i _ => ?_)
  refine Finset.sum_equiv eι (fun _ => by simp) (fun i' _ => ?_)
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) e) (fun _ => by simp) (fun w _ => ?_)
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) e) (fun _ => by simp) (fun v _ => ?_)
  congr 1; apply Finset.sum_congr rfl; intro t _
  have hP : ∀ u : Fin k → α,
      (@List.prod (Matrix ι₁ ι₁ ℂ) m₁ o₁ (List.ofFn (fun r : Fin k => B₁ t (u r)))) i i' =
      (@List.prod (Matrix ι₂ ι₂ ℂ) m₂ o₂ (List.ofFn (fun r : Fin k => B₂ t (e (u r))))) (eι i) (eι i') := fun u =>
    ofFn_matrix_prod_congr eι hm₁ ho₁ hm₂ ho₂ _ _ (fun r => hB t (u r)) i i'
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
  rw [hP w, hP v]

theorem oai007Input_of_community
    (hTrace : CommunityOAI007WordwiseTraceStmt)
    (hCut : CommunityOAI007DeletedEnvelopeStmt)
    (hSite : CommunityOAI007TruncatedSiteWeightStmt) :
    OpenAI007WordwiseTraceAndCutInput := by
  obtain ⟨C₁a, hC1a, C₂, hC2, hT⟩ := hTrace
  obtain ⟨C₁b, hC1b, Ccut, hCcut, hC⟩ := hCut
  obtain ⟨C₁c, hC1c, hS⟩ := hSite
  let C₁ : ℝ := max C₁a (max C₁b C₁c)
  have hC1 : 0 < C₁ := lt_of_lt_of_le hC1a (le_max_left _ _)
  refine ⟨C₁, hC1, C₂, hC2, Ccut, hCcut, ?_⟩
  intro A hA1000 hAC1 W hW
  have hAa : C₁a + 20 < A := by linarith [le_max_left C₁a (max C₁b C₁c)]
  have hAb : C₁b + 20 < A := by linarith [(le_max_left C₁b C₁c).trans (le_max_right C₁a (max C₁b C₁c))]
  have hAc : C₁c + 20 < A := by linarith [(le_max_right C₁b C₁c).trans (le_max_right C₁a (max C₁b C₁c))]
  filter_upwards [hT A hA1000 hAa W hW, hC A hA1000 hAb W hW, hS A hA1000 hAc] with L hTL hCL hSL
  intro G hGL hGW hGadm
  subst hGL; subst hGW
  rcases hGadm with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  have hD_eq : ∀ (fD : Fintype ((i : Fin G.J) → G.bands i)) (iD : DecidableEq ℕ),
      G.D = @Finset.image ((i : Fin G.J) → G.bands i) ℕ iD
        (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ))) (@Finset.univ _ fD) :=
    fun fD iD => image_univ_dec_eq _ _ fD _ iD
  have hP_eq : ∀ (iP : DecidableEq ℕ),
      G.P = @Finset.biUnion (Fin G.J) ℕ iP Finset.univ G.bands := by
    intro iP; ext p; simp [Stage2Graph.Data.P]
  have hbp_eq : ∀ (j : ℕ) (fD : Fintype ((i : Fin G.J) → G.bands i)) (iD : DecidableEq ℕ)
      (iQ : DecidableEq ℕ)
      (instBP : DecidablePred (fun x : ℕ × ℕ =>
        (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧
          (j : ℝ) * Real.exp (-(G.J : ℝ)) ≤ Real.log ((x.1 * x.2 : ℕ) : ℝ) ∧
          Real.log ((x.1 * x.2 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.exp (-(G.J : ℝ)))),
      G.binPairs j = @Finset.filter (ℕ × ℕ)
        (fun x : ℕ × ℕ =>
          (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧
            (j : ℝ) * Real.exp (-(G.J : ℝ)) ≤ Real.log ((x.1 * x.2 : ℕ) : ℝ) ∧
            Real.log ((x.1 * x.2 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.exp (-(G.J : ℝ))) instBP
        ((@Finset.image ((i : Fin G.J) → G.bands i) ℕ iD
            (fun t => Finset.prod Finset.univ (fun i => (t i : ℕ))) (@Finset.univ _ fD)) ×ˢ
          (@Finset.image (Finset ℕ) ℕ iQ (fun q => Finset.prod q (fun p => p)) G.Q.powerset)) := by
    intro j fD iD iQ instBP
    unfold Stage2Graph.Data.binPairs Stage2Graph.Data.η DirectedSpectral.paddingProduct
    rw [← hD_eq fD iD, ← image_dec_eq G.Q.powerset (fun q => Finset.prod q (fun p => p)) _ iQ]
    exact filter_dec_eq _ _ _ instBP
  have hdeg_eq : ∀ (R : Finset ℕ) (n : ℤ) (instD : DecidablePred _),
      (@Finset.filter ℕ (fun p : ℕ => (p : ℤ) ∣ n) instD R).card = Stage2Graph.Data.degree R n := by
    intro R n instD; unfold Stage2Graph.Data.degree; congr 1; exact filter_dec_eq _ _ instD _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hTL G.X G.J G.bands G.Q G.h G.l G.b
      ⟨a1, a2, a3, a4, a5, a6, a7.trans (filter_dec_eq _ _ _ _),
        fun p hp => a8 p (by simpa [Stage2Graph.Data.P] using hp),
        a9, a10, a11, fun i => ⟨(a12 i).1, (a12 i).2⟩, a13⟩
    intro j hj
    have h2 := h1 j hj
    refine le_trans (le_of_eq ?_) h2
    unfold Stage2Graph.Data.wordMoment DirectedSpectral.wordOperator
      Stage2Graph.Data.T Stage2Graph.Data.η Stage2Graph.Data.M
    refine wordSum_congr
      (Equiv.prodCongr (finsetElemEquiv (hD_eq _ _)) (Equiv.refl _))
      (Equiv.sumCongr (finsetElemEquiv (hbp_eq j _ _ _ _)) (finsetElemEquiv (hbp_eq j _ _ _ _)))
      (fun _ _ _ _ => rfl)
      (fun i j => ⟨fun h => by subst h; exact ite_eq_left rfl, fun h => ite_eq_right h⟩)
      (fun _ _ _ _ => rfl)
      (fun i j => ⟨fun h => by subst h; exact ite_eq_left rfl, fun h => ite_eq_right h⟩)
      _ _ (fun t s a c => ?_)
    cases s with
    | inl e =>
      simp only [DirectedSpectral.orientedNB, DirectedSpectral.nbStep, Sum.elim_inl,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Stage2Graph.Data.label]
      refine ite_congr_eq (nb_cond_iff _ _ a c e.val.1 _ _) (fun _ => ?_) (fun _ => rfl)
      · unfold Stage2Graph.Data.forwardEdge Stage2Graph.Data.blockSite Stage2Graph.Data.arrival
          Stage2Graph.Data.congruent Stage2Graph.Data.u Stage2Graph.Data.centered
          Stage2Graph.Data.incidence Stage2Graph.Data.siteWeight Stage2Graph.Data.M
        dsimp only
        refine ite_congr_eq ?_ (fun _ => ?_) (fun _ => rfl)
        · dsimp only [Prod.map, Equiv.refl_apply, finsetElemEquiv, Equiv.subtypeEquivRight_apply]
          refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
          · unfold Stage2Graph.Data.traceKeep Stage2Graph.Data.K
            refine and_congr (iff_of_eq (congrArg (fun k : ℕ => (k : ℝ) ≤ 400 * Real.log G.L) (hdeg_eq G.Q _ _).symm))
              (and_congr (iff_of_eq (congrArg (· ≤ Real.exp (4 * (G.J : ℝ)) / G.L) (dens_eq_binDensity G j _ _ _ _ _).symm))
                (not_congr ?_))
            exact rareSite_iff_helper G j _ _ (hbp_eq j _ _ _ _) _ _ (fun w => fwdProhib_iff G _ (hP_eq _) _ w)
          · unfold Stage2Graph.Data.traceKeep Stage2Graph.Data.K
            refine and_congr (iff_of_eq (congrArg (fun k : ℕ => (k : ℝ) ≤ 400 * Real.log G.L) (hdeg_eq G.Q _ _).symm))
              (and_congr (iff_of_eq (congrArg (· ≤ Real.exp (4 * (G.J : ℝ)) / G.L) (dens_eq_binDensity G j _ _ _ _ _).symm))
                (not_congr ?_))
            exact rareSite_iff_helper G j _ _ (hbp_eq j _ _ _ _) _ _ (fun w => fwdProhib_iff G _ (hP_eq _) _ w)
        · dsimp only [Prod.map, Equiv.refl_apply, finsetElemEquiv, Equiv.subtypeEquivRight_apply]
          congr 1; congr 1
          · congr 1; apply Finset.prod_congr rfl; intro p _; congr 1; exact ite_dec_eq Iff.rfl _ _ _ _
          · unfold Stage2Graph.Data.degree; congr 1; congr 1 <;> (congr 1; congr 1; exact filter_dec_eq _ _ _ _)
    | inr e =>
      simp only [DirectedSpectral.orientedNB, DirectedSpectral.nbStep, Sum.elim_inr,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Stage2Graph.Data.label]
      refine ite_congr_eq (nb_cond_iff _ _ a c e.val.1 _ _) (fun _ => ?_) (fun _ => rfl)
      · dsimp only [Matrix.conjTranspose, Matrix.transpose_apply, Matrix.map_apply]
        apply congrArg star
        unfold Stage2Graph.Data.forwardEdge Stage2Graph.Data.blockSite Stage2Graph.Data.arrival
          Stage2Graph.Data.congruent Stage2Graph.Data.u Stage2Graph.Data.centered
          Stage2Graph.Data.incidence Stage2Graph.Data.siteWeight Stage2Graph.Data.M
        dsimp only
        refine ite_congr_eq ?_ (fun _ => ?_) (fun _ => rfl)
        · dsimp only [Prod.map, Equiv.refl_apply, finsetElemEquiv, Equiv.subtypeEquivRight_apply]
          refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
          · unfold Stage2Graph.Data.traceKeep Stage2Graph.Data.K
            refine and_congr (iff_of_eq (congrArg (fun k : ℕ => (k : ℝ) ≤ 400 * Real.log G.L) (hdeg_eq G.Q _ _).symm))
              (and_congr (iff_of_eq (congrArg (· ≤ Real.exp (4 * (G.J : ℝ)) / G.L) (dens_eq_binDensity G j _ _ _ _ _).symm))
                (not_congr ?_))
            exact rareSite_iff_helper G j _ _ (hbp_eq j _ _ _ _) _ _ (fun w => fwdProhib_iff G _ (hP_eq _) _ w)
          · unfold Stage2Graph.Data.traceKeep Stage2Graph.Data.K
            refine and_congr (iff_of_eq (congrArg (fun k : ℕ => (k : ℝ) ≤ 400 * Real.log G.L) (hdeg_eq G.Q _ _).symm))
              (and_congr (iff_of_eq (congrArg (· ≤ Real.exp (4 * (G.J : ℝ)) / G.L) (dens_eq_binDensity G j _ _ _ _ _).symm))
                (not_congr ?_))
            exact rareSite_iff_helper G j _ _ (hbp_eq j _ _ _ _) _ _ (fun w => fwdProhib_iff G _ (hP_eq _) _ w)
        · dsimp only [Prod.map, Equiv.refl_apply, finsetElemEquiv, Equiv.subtypeEquivRight_apply]
          congr 1; congr 1
          · congr 1; apply Finset.prod_congr rfl; intro p _; congr 1; exact ite_dec_eq Iff.rfl _ _ _ _
          · unfold Stage2Graph.Data.degree; congr 1; congr 1 <;> (congr 1; congr 1; exact filter_dec_eq _ _ _ _)
  · have h1 := hCL G.X G.J G.bands G.Q G.h G.l G.b
      ⟨a1, a2, a3, a4, a5, a6, a7.trans (filter_dec_eq _ _ _ _),
        fun p hp => a8 p (by simpa [Stage2Graph.Data.P] using hp),
        a9, a10, a11, fun i => ⟨(a12 i).1, (a12 i).2⟩, a13⟩
    refine le_trans (le_of_eq ?_) h1
    unfold Stage2Graph.Data.deletedEnvelope Stage2Graph.Data.bins Stage2Graph.Data.T
      Stage2Graph.Data.η
    apply Finset.sum_congr rfl; intro j _
    congr 1; apply Finset.sum_congr rfl; intro n _
    rw [hbp_eq j _ _ _ _]
    apply Finset.sum_congr rfl; intro e _
    unfold Stage2Graph.Data.keepPair Stage2Graph.Data.keep Stage2Graph.Data.arrival
      Stage2Graph.Data.u Stage2Graph.Data.envelope Stage2Graph.Data.incidence
    dsimp only
    refine ite_congr_eq ?_ (fun _ => ?_) (fun _ => rfl)
    · refine and_congr Iff.rfl (not_congr (and_congr (and_congr ?_ (by rw [← hP_eq _, hdeg_eq]))
        (and_congr ?_ (by rw [← hP_eq _, hdeg_eq]))))
      · unfold Stage2Graph.Data.traceKeep Stage2Graph.Data.K
        refine and_congr (iff_of_eq (congrArg (fun k : ℕ => (k : ℝ) ≤ 400 * Real.log G.L) (hdeg_eq G.Q _ _).symm))
          (and_congr (iff_of_eq (congrArg (· ≤ Real.exp (4 * (G.J : ℝ)) / G.L) (dens_eq_binDensity G j _ _ _ _ _).symm))
            (not_congr ?_))
        exact rareSite_iff_helper G j _ _ (hbp_eq j _ _ _ _) _ _ (fun w => fwdProhib_iff G _ (hP_eq _) _ w)
      · unfold Stage2Graph.Data.traceKeep Stage2Graph.Data.K
        refine and_congr (iff_of_eq (congrArg (fun k : ℕ => (k : ℝ) ≤ 400 * Real.log G.L) (hdeg_eq G.Q _ _).symm))
          (and_congr (iff_of_eq (congrArg (· ≤ Real.exp (4 * (G.J : ℝ)) / G.L) (dens_eq_binDensity G j _ _ _ _ _).symm))
            (not_congr ?_))
        exact rareSite_iff_helper G j _ _ (hbp_eq j _ _ _ _) _ _ (fun w => fwdProhib_iff G _ (hP_eq _) _ w)
    · congr 1; apply Finset.prod_congr rfl; intro p _; congr 1; exact ite_dec_eq Iff.rfl _ _ _ _
  · intro j _ i
    have hTj : G.X ≤ G.T j := by
      unfold Stage2Graph.Data.T Stage2Graph.Data.η
      exact le_mul_of_one_le_right (lt_of_lt_of_le (Real.exp_pos _) a2).le
        (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) (Real.exp_pos _).le))
    have hNge : Real.exp (G.L ^ A) - 1 ≤ (⌊G.T j⌋₊ : ℝ) := by
      have hlt : G.T j - 1 < (⌊G.T j⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (G.T j)]
      linarith
    have h1 := hSL ⌊G.T j⌋₊ i.val hNge
    dsimp only at h1 ⊢
    have hQeq : ∀ (instQ : DecidablePred _),
        @Finset.filter ℕ (fun p : ℕ => G.L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) instQ
          (Nat.primesLE ⌊Real.exp G.L⌋₊) = G.Q := fun instQ => (a7.trans (filter_dec_eq _ _ _ instQ)).symm
    rw [hQeq] at h1
    refine le_trans (le_of_eq ?_) (h1.trans_eq (by unfold Stage2Graph.Data.S; rfl))
    apply Finset.sum_congr rfl; intro t _
    unfold Stage2Graph.Data.blockSite Stage2Graph.Data.siteWeight
    simp only [hdeg_eq]

end
end AllScalesEPSElliott.Community
