import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing.Cone
import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing.Series
import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing.Growth

open Filter Topology Complex
open scoped ComplexOrder
namespace ShimBoundary

noncomputable def J (p : ℕ) (x : ℝ) : ℂ :=
  ↑(ds (a p) ((p:ℝ)^(-x)) * (1-((p:ℝ)^(-x))^2)⁻¹)

variable {X : ℝ} {p : ℕ}

lemma small (hp : p.Prime) {x : ℝ} (hx : 1 < x) : 0 < (p:ℝ)^(-x) ∧ (p:ℝ)^(-x) < 1 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg h (by linarith)⟩

lemma Jgood (hp : p.Prime) (hX : 1 < X)
    (ha : ∀ x : ℝ, X < x → (|a p|+1)^2 * (p:ℝ)^(-x) < 1) : Good X (J p) := by
  have h : Good X (fun x => ↑((p:ℝ)^(-x))) := .atom (by exact_mod_cast hp.one_lt)
  unfold J
  simp only [ofReal_mul]
  apply Good.mul
  · apply Good.series (u := fun n x => (↑(d (a p) n ^ 2) : ℂ) * (↑((p:ℝ)^(-x)) : ℂ)^n)
    · exact fun n => (Good.const (by rw [zero_le_real]; positivity)).mul (h.pow n)
    intro x hx
    simpa only [ofReal_mul, ofReal_pow] using
      Complex.hasSum_ofReal.mpr (dsSum (a p) _ (small hp (hX.trans hx)).1 (ha x hx))
  · apply Good.series (u := fun n x => ((↑((p:ℝ)^(-x)) : ℂ)^2)^n)
    · exact fun n => (h.pow 2).pow n
    intro x hx
    obtain ⟨hu,hv⟩ := small hp (hX.trans hx)
    simpa only [ofReal_pow] using
      Complex.hasSum_ofReal.mpr (hasSum_geometric_of_lt_one (sq_nonneg ((p:ℝ)^(-x))) (by nlinarith))

lemma Jone (hp : p.Prime) {x : ℝ} (hx : 1 < x)
    (ha : (|a p|+1)^2 * (p:ℝ)^(-x) < 1) : 1 ≤ J p x := by
  obtain ⟨hu,hv⟩ := small hp hx
  rw [J, ← ofReal_one, real_le_real]
  apply one_le_mul_of_one_le_of_one_le (dsPos _ _ hu ha)
  exact (one_le_inv₀ (by nlinarith : 0 < 1-((p:ℝ)^(-x))^2)).mpr (by nlinarith)

noncomputable def fac (s : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p then
    let u := (p : ℂ) ^ (-s)
    ((1 - u) * (1 - ((MordellReduction.tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
  else 1

lemma factorReal (t u : ℝ) (hu : 0 < u) (hv : u < 1) (ha : (|t|+1)^2 * u < 1) :
    ((1-u) * ((1-u) * (1 - (t ^ 2-2)*u+u^2)))⁻¹ =
      ds t u * (1-u^2)⁻¹ := by
  have h0 : 1-u^2 ≠ 0 := by nlinarith
  apply inv_eq_of_mul_eq_one_right
  calc
    _ = ((1-u)^2 * (1 - (t^2-2)*u + u^2) * ds t u) * (1-u^2)⁻¹ := by ring
    _ = 1 := by rw [dsId _ _ hu hv ha, mul_inv_cancel₀ h0]

lemma castIdentity (p : ℕ) (m : ℤ) (u v : ℝ)
    (h : ((1-u) * ((1-u) * (1 - ((m:ℝ)^2 / (p:ℝ)^11 - 2)*u+u^2)))⁻¹ = v) :
    (1-(u:ℂ))⁻¹ * ((1-(u:ℂ)) * (1 - ((m:ℂ)^2 / (p:ℂ)^11 - 2)*u + (u:ℂ)^2))⁻¹ = (v:ℂ) := by
  rw [← h, ← mul_inv]
  push_cast
  rfl

lemma castPower (p : ℕ) (x : ℝ) : (p:ℂ)^(-(x:ℂ)) = ↑((p:ℝ)^(-x)) := by
  rw [ofReal_cpow (Nat.cast_nonneg p), ofReal_natCast, ofReal_neg]

lemma factorComplex (p : ℕ) (m : ℤ) (t x : ℝ)
    (ea : t ^ 2 = (m:ℝ)^2 / (p:ℝ)^11) (hp : p.Prime) (hx : 1 < x)
    (ha : (|t|+1)^2 * (p:ℝ)^(-x) < 1) :
    let u := (p:ℂ)^(-(x:ℂ))
    (1-u)⁻¹ * ((1-u) * (1 - ((m:ℂ)^2 / (p:ℂ)^11 - 2)*u + u^2))⁻¹ =
      ↑(ds t ((p:ℝ)^(-x)) * (1-((p:ℝ)^(-x))^2)⁻¹) := by
  obtain ⟨hu,hv⟩ := small hp hx
  have e := factorReal _ _ hu hv ha
  rw [ea] at e
  dsimp only
  rw [castPower]
  exact castIdentity p m _ _ e

lemma Jfac (hp : p.Prime) {x : ℝ} (hx : 1 < x)
    (ha : (|a p|+1)^2 * (p:ℝ)^(-x) < 1) :
    (1 - (p:ℂ)^(-(x:ℂ)))⁻¹ * fac x p = J p x := by
  have ea : a p ^ 2 = (MordellReduction.tau p:ℝ)^2 / (p:ℝ)^11 := by
    rw [a, div_pow, Real.sq_sqrt (by positivity)]
  simp only [fac, hp, ↓reduceIte]
  exact factorComplex p _ (a p) x ea hp hx ha

lemma goodEuler {L : ℂ → ℂ} (hp : ∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s))
    {F : ℂ → ℂ} (he : ∀ s : ℂ, s ≠ 1 → F s = riemannZeta s * L s) :
    ∃ X : ℝ, 1 < X ∧ Good X (fun x => F x) ∧ ∀ x : ℝ, X < x → 1 ≤ F x := by
  obtain ⟨X,hX,ha⟩ := growth
  have ht (x : ℝ) (hx : X < x) :
      HasProd (fun p : Nat.Primes => J p.val x) (F x) := by
    have hx' := hX.trans hx
    have hx1 : (x:ℂ) ≠ 1 := by exact_mod_cast hx'.ne'
    rw [he _ hx1]
    have hs : Function.mulSupport (fac x) ⊆ {p | Nat.Prime p} := by
      intro p h
      by_contra hn
      exact h (by simp [fac, show ¬p.Prime from hn])
    have hl := (hasProd_subtype_iff_of_mulSupport_subset hs).mpr (hp x hx')
    convert (riemannZeta_eulerProduct_hasProd (s := x) hx').mul hl using 1
    funext p
    exact (Jfac p.property hx' (ha _ p.property x hx)).symm
  refine ⟨X,hX,?_,?_⟩
  · exact Good.lim (l := atTop)
      (u := fun s : Finset Nat.Primes => fun x => ∏ p ∈ s, J p.val x)
      (.of_forall fun _ => True.intro) (fun s _ => Good.prod s
        (u := fun p : Nat.Primes => J p.val) (fun p => Jgood p.property hX (ha _ p.property))) ht
  intro x hx
  apply ge_of_tendsto (show Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, J p.val x)
    atTop (𝓝 (F x)) from ht x hx)
  filter_upwards with s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hn ih =>
    rw [Finset.prod_insert hn]
    exact one_le_mul_of_one_le_of_one_le (Jone p.property (hX.trans hx) (ha _ p.property x hx)) ih

end ShimBoundary
