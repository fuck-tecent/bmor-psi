import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part003
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomFreq

/- TriCompleteSign -/
section

/-! The sign transfer uses KloostermanScaling from Goldbach-Proofs,
Dyadic2kLitHighModulusGhClosure.Part003 (logtrusoul, Apache-2.0). -/

open Goldbach.Dyadic2k.HighModulus
namespace Tri

theorem complete_sign {q r : ℕ} [NeZero q] (hr : r.Coprime q) (A M N : ℕ)
    (σ τ : ℤ) (hσ : |σ| = 1) :
    kloostermanSum q (-((σ * M : ℤ) : ZMod q))
      ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod q) * (((τ * N : ℤ) : ZMod q) * A)) =
    kloostermanSum q M ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod q) *
      (((-σ * τ : ℤ) : ZMod q) * ((A*N : ℕ) : ZMod q))) := by
  have hs : IsUnit (-(σ : ZMod q)) := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hσ with h | h <;> simp [h]
  have hm : -((σ * M : ℤ) : ZMod q) = (hs.unit : ZMod q) * M := by
    rw [hs.unit_spec, Int.cast_mul, Int.cast_natCast, neg_mul]
  rw [hm, ← kloostermanSum_transfer_unit, hs.unit_spec]
  congr 1
  push_cast
  ring

end Tri

end

/- TriGeomKernel -/
section

/-! Change the modulus from n t to d t c. The extra terms in the extended
c interval vanish by the support condition on the smooth test. -/

open Finset
noncomputable section
namespace Tri.Geom

def row (r t U Q E x n : ℕ) (m k : ℤ) : ℂ :=
  Wc ((n:ℝ)/U) * Wh ((m:ℝ)*E*Q/((n:ℝ)*t)) *
    kernel r (n*t) (E*(2*x)) m k / ((n:ℂ)*t)

def mu (σ : ℤ) (E Q : ℕ) (i : ℕ) : ℝ := ((σ * i : ℤ) : ℝ)*E*Q

theorem row_eq {t : ℕ} (ht : 0 < t) (r d U Q E x c i k : ℕ) (σ τ : ℤ) (hσ : |σ| = 1) :
    row r t U Q E x (d*c) (σ*i) (τ*k) =
      kloTerm r (d*t) (E*(2*x)) (-σ*τ) ((t:ℝ)*U) (mu σ E Q) i k c := by
  have hx : ((d*c:ℕ):ℝ) / U = ((d*t*c:ℕ):ℝ) / ((t:ℝ)*U) := by
    rw [show d*t*c = t*(d*c) by ring, Nat.cast_mul t]
    exact (mul_div_mul_left _ _ (by positivity : (t:ℝ) ≠ 0)).symm
  rw [row, hx, ← Nat.cast_mul (d*c) t, ← Nat.cast_mul (d*c) t,
    show d*c*t = d*t*c by ring]
  unfold kernel kloTerm
  split
  · rename_i h
    let : NeZero (d*t*c) := ⟨h.2⟩
    dsimp only [mu]
    rw [complete_sign h.1 _ i k σ τ hσ]
  · simp

def multiples (d U s s' : ℕ) : Finset ℕ :=
  (Icc 1 (4*U)).filter (fun n => d ∣ n ∧ (s*s').Coprime n)

theorem row_sum {d U : ℕ} (hd : 0 < d) (hu : 0 < U)
    (s s' t Q E x : ℕ) (m k : ℤ) :
    (∑ n ∈ multiples d U s s', row (level s s') t U Q E x n m k) =
      ∑ c ∈ Icc 1 (4*U), row (level s s') t U Q E x (d*c) m k := by
  have hi : Set.InjOn (fun c => d*c) (Icc 1 (4*U) : Finset ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  let f := fun n => row (level s s') t U Q E x n m k
  change (∑ n ∈ multiples d U s s', f n) = ∑ c ∈ Icc 1 (4*U), f (d*c)
  rw [← sum_image (f := f) hi]
  apply sum_subset
  · intro n hn
    obtain ⟨hn, ⟨c,rfl⟩, _⟩ := mem_filter.mp hn
    rw [mem_Icc] at hn
    refine mem_image.mpr ⟨c, mem_Icc.mpr ⟨?_, (Nat.le_mul_of_pos_left c hd).trans hn.2⟩, rfl⟩
    by_contra! hc
    simp [Nat.eq_zero_of_le_zero (by omega : c ≤ 0)] at hn
  · intro n hn hn'
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hn
    have hc' := (mem_Icc.mp hc).1
    dsimp only [f, row]
    by_cases hu' : d*c ≤ 4*U
    · have hcp : ¬ ((level s s').Coprime (d*c*t) ∧ d*c*t ≠ 0) := by
        intro hk
        exact hn' (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hc', hu'⟩, dvd_mul_right _ _,
          level_coprime.mp (Nat.coprime_mul_iff_right.mp hk.1).1⟩)
      rw [kernel, dite_eq_right hcp, mul_zero, zero_div]
    · have hz : Wc (((d*c:ℕ):ℝ) / U) = 0 := by
        by_contra hn
        have hu₁ := (Wc_support (show ((d*c:ℕ):ℝ) / U ∈ Function.support Wc from hn)).2
        have hu₂ := (div_le_iff₀ (by positivity : 0 < (U:ℝ))).mp hu₁
        exact hu' (by exact_mod_cast hu₂)
      rw [hz, zero_mul, zero_mul, zero_div]

theorem kernel_sum {d U t b : ℕ} (hd : 0 < d) (hu : 0 < U) (ht : 0 < t)
    {s s' : ℕ} {A : Finset (ℤ × ℤ)} (ha : supported s s' b A)
    (Q E x j M : ℕ) (a : ℤ → ℤ → ℤ → ℂ) :
    (∑ n ∈ multiples d U s s', ∑ z ∈ A, ∑ m ∈ Slope.freq M,
      a z.1 z.2 m * (Wc ((n:ℝ)/U) * Wh ((m:ℝ)*E*Q/((n:ℝ)*t)) *
        geomOne (E*(2*x)) s s' t n j z.1 z.2 m / ((n:ℂ)*t))) =
      ∑ σ ∈ signs, ∑ τ ∈ signs, ∑ i ∈ Icc 1 M, ∑ k ∈ Icc 1 (ceiling s s' b),
        grouped A s s' t j a (σ*i) (τ*k) *
          ∑ c ∈ Icc 1 (4*U), kloTerm (level s s') (d*t) (E*(2*x)) (-σ*τ)
            ((t:ℝ)*U) (mu σ E Q) i k c := by
  let g := fun m k => ∑ n ∈ multiples d U s s', row (level s s') t U Q E x n m k
  apply Eq.trans _ ((reindex ha t j M a g).trans ?_)
  · rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    dsimp only [g]
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold geomOne row
    ring
  · refine sum_congr rfl fun σ hσ => sum_congr rfl fun τ _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    dsimp only [g]
    rw [row_sum hd hu]
    exact congrArg (_ * ·) (sum_congr rfl fun c _ => row_eq ht _ _ _ _ _ _ c _ _ σ τ (sign_abs hσ))

end Tri.Geom
end

end
