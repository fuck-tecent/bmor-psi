import Conjectures.Goldbach.Ogp13DominantGlobal.DgSound
import Conjectures.Goldbach.Ogp13DominantGlobal.DgPrefix
import Conjectures.Goldbach.Ogp13DominantGlobal.DgAlgorithm

namespace DG
open OG

theorem solve (hpow : APos.PowerEstimate) : (by
  classical
  exact
    let val := fun (α : ℂ) (u : List ℤ) => ∑ i ∈ Finset.range u.length, ((List.getD u i 0 : ℤ) : ℂ)*α^i
    let poly := fun (u : List ℤ) => ∑ i ∈ Finset.range u.length, Polynomial.C ((List.getD u i 0 : ℤ) : ℚ)*Polynomial.X^i
    ∃ alg : List ℤ × ℤ × ℤ × ℕ × List (List ℤ) × List (List ℤ) → Bool, Computable alg ∧
    ∀ (P : List ℤ) (l r : ℤ) (d : ℕ) (c v : List (List ℤ)) (α : ℝ) (u : ℕ → ℝ),
    let root := fun x : ℝ => val x P = 0 ∧ l < x*d ∧ x*d < r
    Irreducible (poly P) → root α → (∀ x, root x → x = α) → 0 < d → 0 < c.length → v.length = c.length →
    (∀ i < c.length, (d : ℂ)*u i = val α (List.getD v i [])) →
    (∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ Finset.range c.length, val α (List.getD c i []) * u (n+i)) →
    (∃ m : ℕ, 0 < m ∧ ∀ b < m, ∃ (S : Finset ℂ) (Q : ℂ → Polynomial ℂ),
      (∀ x ∈ S, x ≠ 0 ∧ Q x ≠ 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j : ℕ, 0 < j → x^j ≠ y^j) ∧
      (∀ x ∈ S, (∀ y ∈ S, ‖y‖ ≤ ‖x‖) → (Q x).natDegree = 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, (u (m*n+b) : ℂ) = ∑ x ∈ S, (Q x).eval (n : ℂ)*x^n) →
    (alg (P,l,r,d,c,v) = true ↔ ∀ n, 0 ≤ u n)) := by
  obtain ⟨H,B,hH,hB,hcut⟩ := cut hpow
  obtain ⟨f,hf,hspec⟩ := select_cert hH
  let num := fun x : Input => AP.period (Kval x)
  let stop := fun z : Input × ℕ => B (Kval z.1,(f z).2.2)
  have hnum : Computable num := (AP.Q.pr_period.comp pr_K).to_comp
  have hstop : Computable stop := hB.comp ((pr_K.to_comp.comp Computable.fst).pair
    (Computable.snd.comp (Computable.snd.comp hf)))
  obtain ⟨lim,hlim,hmajor⟩ := maxMap hstop hnum
  let endAt := fun x : Input => Kval x + num x + num x * lim x
  have hend : Computable endAt := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp pr_K.to_comp hnum)
    (Primrec.nat_mul.to_comp.comp hnum hlim)
  obtain ⟨tail,ht,htail⟩ := OG.Effective.algorithm hpow
  obtain ⟨test,hcheck,htest⟩ := prefix_exists
  refine ⟨fun x => tail x && test (x,endAt x), Primrec.and.to_comp.comp ht
    (hcheck.comp (Computable.id.pair hend)),?_⟩
  intro P l r d c v α u
  dsimp only
  intro hp ha huniq hd hk hv hi hr hpr
  have hu : Rec α d c v u := ⟨hi,hr⟩
  let x : Input := (P,l,r,d,c,v)
  change (tail x && test (x,endAt x)) = true ↔ ∀ n, 0 ≤ u n
  rw [Bool.and_eq_true]
  have h₁ : tail x = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n :=
    htail P l r d c v α u hp ha huniq hd hk hv hu hpr
  have h₂ : test (x,endAt x) = true ↔ ∀ n ≤ endAt x, 0 ≤ u n :=
    htest P l r d c v α u hp ha huniq hd hk hv hu _
  rw [h₁,h₂]
  constructor
  · rintro ⟨he,hpfx⟩ s
    rcases le_or_gt s (endAt x) with h|h
    · exact hpfx _ h
    let K := Kval x
    let L := num x
    let j := (s-K) % L
    let n := (s-K) / L
    have hL : 0 < L := Nat.factorial_pos _
    have hj : j < L := Nat.mod_lt _ hL
    change K + L + L * lim x < s at h
    have hsn : K + j + L*n = s := by
      rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (by omega)]
    have hn : lim x < n := by
      by_contra! hle
      have := Nat.mul_le_mul_left L hle
      omega
    have hs := hspec x j (active_of_valid hp ha hd hk hu hpr hj)
    have hbn := (hmajor x j hj).trans_lt hn
    rw [← hsn]
    exact after_cert hpow hcut hp ha huniq hd hk hu he hj (f (x,j)) hs n hbn
  · intro h
    exact ⟨⟨0,fun n _ => h n⟩,fun n _ => h n⟩

end DG
