import Mathlib
import Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson.Partition
import Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson.Hankel
import Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson.Poisson
import Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson.Count
import Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson.Clearing

theorem Conjectures.Goldbach.Ms18FqFareyBallPartitionHankelRankAndChar2Poisson : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let q : ℕ := Fintype.card F
  let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
    (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
  (∀ N : ℕ,
    let l0 : ℕ := N / 2
    (∀ α : Fin N → F,
      ∃! p : Polynomial F × Polynomial F × (Fin N → F),
        p.1.Monic ∧
        p.1.natDegree ≤ l0 ∧
        p.2.1.degree < p.1.degree ∧
        IsCoprime p.2.1 p.1 ∧
        (∀ i : Fin N, (i : ℕ) < min N (l0 + p.1.natDegree) → p.2.2 i = 0) ∧
        α = laurentPrefix N p.2.1 p.1 + p.2.2) ∧
    (let centers : Finset (Polynomial F × Polynomial F) :=
       ((Finset.range (l0 + 1)).biUnion (fun d =>
         ((Finset.univ : Finset (Fin d → F)) ×ˢ (Finset.univ : Finset (Fin d → F))).image
           (fun pq => (Polynomial.X ^ d + ofVec d pq.1, ofVec d pq.2)))).filter
         (fun p => IsCoprime p.2 p.1)
     centers.sum (fun p => q ^ (N - min N (l0 + p.1.natDegree))) = q ^ N)) ∧
  (∀ (N : ℕ), 1 ≤ N →
    let l0 : ℕ := N / 2
    ∀ (α β : Fin N → F) (Q a : Polynomial F),
      Q.Monic → Q.natDegree ≤ l0 → a.degree < Q.degree → IsCoprime a Q →
      (∀ i : Fin N, (i : ℕ) < min N (l0 + Q.natDegree) → β i = 0) →
      α = laurentPrefix N a Q + β →
      ∀ (logB : ℕ),
        (((∀ i : Fin N, β i = 0) ∧ logB = Q.natDegree) ∨
         (∃ idx : Fin N, β idx ≠ 0 ∧ (∀ j : Fin N, j < idx → β j = 0) ∧
           logB = Q.natDegree + (N - 1 - (idx : ℕ)))) →
        let αExt : ℕ → F := fun m => if hm : m < N then α ⟨m, hm⟩ else 0
        ∀ (n k : ℕ), (n = N ∨ n = N - 1) → k ≤ n →
          let H : Matrix (Fin (n - k)) (Fin (k + 1)) F :=
            Matrix.of (fun i j => αExt ((i : ℕ) + (j : ℕ)))
          min k (min (n - k) logB) ≤ Matrix.rank H) ∧
  (∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (h u u_inv j1 j2 : Polynomial F),
      h.Monic → 1 ≤ h.natDegree → h ∣ (u * u_inv - 1) →
      let d : ℕ := h.natDegree
      let eh : Polynomial F → ℂ := fun f => ψ ((f.modByMonic h).coeff (d - 1))
      (Finset.univ : Finset (Fin d → F)).sum (fun v =>
        (Finset.univ : Finset (Fin d → F)).sum (fun w =>
          eh (u * ofVec d v * ofVec d w + j1 * ofVec d v + j2 * ofVec d w))) =
        ((q ^ d : ℕ) : ℂ) * eh (-(j1 * j2 * u_inv))) ∧
  (∀ (m : Fin 4 → Polynomial F) (M : Polynomial F) (ε : Fin 4 → F),
    (∀ i : Fin 4, (m i).Monic) →
    M.Monic →
    (∀ i : Fin 4, m i ∣ M) →
    (∀ D : Polynomial F, (∀ i : Fin 4, m i ∣ D) → M ∣ D) →
    (∀ i : Fin 4, ε i = 1 ∨ ε i = -1) →
    let d : Fin 4 → ℕ := fun i => (m i).natDegree
    let dM : ℕ := M.natDegree
    let cleared : (∀ i : Fin 4, Fin (d i) → F) → Polynomial F := fun k =>
      (Finset.univ : Finset (Fin 4)).sum (fun i =>
        Polynomial.C (ε i) * ofVec (d i) (k i) * (M / m i))
    let Φ : (∀ i : Fin 4, Fin (d i) → F) → (Fin dM → F) := fun k j =>
      ((cleared k).modByMonic M).coeff (j : ℕ)
    dM ≤ (Finset.univ : Finset (Fin 4)).sum d ∧
    (∀ k₁ k₂, Φ (k₁ + k₂) = Φ k₁ + Φ k₂) ∧
    (∀ (c : F) k, Φ (c • k) = c • Φ k) ∧
    (∀ k, Φ k = 0 ↔ M ∣ cleared k) ∧
    Function.Surjective Φ ∧
    ((Finset.univ : Finset (∀ i : Fin 4, Fin (d i) → F)).filter (fun k => Φ k = 0)).card =
      q ^ ((Finset.univ : Finset (Fin 4)).sum d - dM))) := by
  intro F inst ft
  exact ⟨(fun n => ⟨uniquePart F n, countPart F n (uniquePart F n)⟩), part2 F, part3 F, part4 F⟩
