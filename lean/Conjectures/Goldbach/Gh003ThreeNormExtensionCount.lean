import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Fourier
import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Extension

open GHThree

theorem Conjectures.Goldbach.Gh003ThreeNormExtensionCount : (by
  classical
  exact
    ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L],
      ∀ (d : ℕ) (ζ : ℂ) (χ : K → ℂ) (t : K), 2 ≤ d → IsPrimitiveRoot ζ d →
      χ 0 = 0 → χ 1 = 1 → (∀ x y : K, χ (x*y) = χ x * χ y) →
      (∀ x : K, x ≠ 0 → χ x ^ d = 1) → (∃ x : K, x ≠ 0 ∧ χ x = ζ) →
      t ≠ 0 → t ≠ 1 →
      let e := Module.finrank K L
      let W := fun (i : ℕ) (x : K) => if x = 0 then (0 : ℂ) else χ x ^ i
      let H := fun (i j k : ℕ) (a b c : K) =>
        W i c * W j (a+b+c) * W k (a*t^2+b*t+c)
      let U := fun i j k : ℕ =>
        let B := ∑ c : K, H i j k 0 1 c
        let C := ∑ b : K, ∑ c : K, H i j k 1 b c
        if i+j+k=0 then (Fintype.card L : ℂ)-3 else
          (Nat.rec (motive := fun _ => ℂ × ℂ) (-2,B)
            (fun _ v => (v.2,-B*v.2-C*v.1)) e).1
      let E := fun x : L => χ (Algebra.norm K x)
      let I := Finset.range d
      ∀ r ∈ I, ∀ s ∈ I, ∀ u ∈ I,
        let A := (Finset.univ : Finset L).filter (fun x =>
          E x = ζ^r ∧ E (x+1) = ζ^s ∧ E (x+algebraMap K L t) = ζ^u)
        (d : ℂ)^3 * (A.card : ℂ) =
          ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, U i j k * (ζ^(r*i+s*j+u*k))⁻¹) := by
  classical
  intro K L _ _ _ _ _ d ζ χ t hd hζ h0 h1 hm hp hex ht ht' e W H U E I r _ s _ u _ A
  let f : K →* ℂ := ⟨⟨χ, h1⟩, hm⟩
  refine GHThree.count f hd hζ h0 hp r s u
    (fun x : L => Algebra.norm K x) (fun x : L => Algebra.norm K (x+1))
    (fun x : L => Algebra.norm K (x+algebraMap K L t)) U ?_
  intro i hi j hj k hk
  change moment L (wt f i) (wt f j) (wt f k) t = U i j k
  by_cases hn : i+j+k = 0
  · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
    exact zero_moment L f ht ht'
  · dsimp only [U]
    rw [ite_eq_right hn]
    exact nonzero_moment L f ht ht' hζ hex (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hn
