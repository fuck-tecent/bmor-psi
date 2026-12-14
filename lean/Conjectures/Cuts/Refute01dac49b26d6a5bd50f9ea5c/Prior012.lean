import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior009
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior010
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior001
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior005
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior007

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Witt.AxisPowers
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem Deg.divMonomial {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (m : σ →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (divMonomial f m) := by
  intro n hn
  rw [support_divMonomial, Finset.mem_preimage] at hn
  rw [le_sub_iff_add_le, add_comm, ← map_add]
  exact hf _ hn

variable {ι : Type*} [Fintype ι]

def divAxes (f : MvPolynomial σ R) (v : ι → σ) (b : ι → ℕ) : MvPolynomial σ R :=
  divMonomial f (∑ i, Finsupp.single (v i) (b i))

theorem Deg.divAxes {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (v : ι → σ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (v i)) (divAxes f v b) := by
  simpa only [Witt.divAxes, map_sum, Finsupp.weight_single, nsmul_eq_mul] using
    hf.divMonomial (∑ i, Finsupp.single (v i) (b i))

theorem prod_mul_divAxes {f : MvPolynomial σ R} {v : ι → σ} {b : ι → ℕ}
    (hv : Function.Injective v) (hb : ∀ m ∈ f.support, ∀ i, b i ≤ m (v i)) :
    (∏ i, X (v i) ^ b i) * divAxes f v b = f := by
  classical
  let e : σ →₀ ℕ := ∑ i, Finsupp.single (v i) (b i)
  have he (m : σ →₀ ℕ) (hm : m ∈ f.support) : e ≤ m := by
    intro j
    simp only [e, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, v i = j
    · obtain ⟨i, rfl⟩ := h
      simpa [hv.eq_iff] using hb _ hm i
    · simp [not_exists.mp h]
  have hz : modMonomial f e = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases h : e ≤ m
    · exact coeff_modMonomial_of_le f h
    · rw [coeff_modMonomial_of_not_le f h]
      exact not_not.mp (mt mem_support_iff.mpr (mt (he m) h))
  simpa only [hz, add_zero, e, monomial_sum_one, divAxes, X_pow_eq_monomial] using
    divMonomial_add_modMonomial f e

end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Residual.Formal
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other

variable {s : ℕ} {ι R : Type*}

namespace Var

def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other

def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)

end Var

def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)

variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f

def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)

def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

end OAI.NumberTheory.ABC.Residual
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Representatives
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial

variable {σ : Type} {E : ℕ}

def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))

def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i

variable (p s : ℕ) [Fact p.Prime]

def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))

variable {p s}

def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f

def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Residual.Extract
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Count Vanishing

variable {p s : ℕ} {R ι : Type} [CommRing R]

variable [NeZero s] [DecidableEq (Var ι)]

private def penalized (p : ℕ) (pen : ℝ) (i : ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1 + pen • incWt p

private theorem penalized_nonneg (p : ℕ) (i : ι) {pen : ℝ} (hpen : 0 ≤ pen)
    (j : Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _, _⟩ <;> simp [Var.assign]
    · unfold wt
      positivity

variable [Fact p.Prime] [Fintype ι] [CharP R p]

private theorem low_penalized (stability : StabilityLemma)
    (e : ι → ℕ) {f : WP (Fin 2) s R}
    (i : ι) (he : 0 < e i) (hp : e i < p)
    {d : ℝ} (hf : Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i * s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign])
  · intro j
    exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign, wt])

omit [DecidableEq (Var ι)] in

theorem extract (stability : StabilityLemma)
    {e : ι → ℕ} (he : ∀ i, 0 < e i) (hp : ∀ i, e i < p)
    {f : WP (Fin 2) s R} {ord : ι → ℝ}
    (hf : ∀ i, Low xBase (ord i) (powX p (e i) f))
    {r : ℝ} {b : ι → ℕ}
    (hb : ∀ i, (b i : ℝ) ≤ max 0 (ord i - (e i * (s : ℝ)) * r)) :
    (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh, mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized, Witt.weight_add, Finsupp.weight_single_index,
    nsmul_eq_mul, mul_one, Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)

end OAI.NumberTheory.ABC.Residual
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Residual.Substitute
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime]

theorem high_formal_sub_kept [Fintype ι] (r : ℝ)
    (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)

theorem waeval_formal [Fintype ι] {A : Type*} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (Δ y : W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) + Δ, y] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩

variable [Fintype ι] {σ : Type*}

theorem jet_substitute [NeZero s]
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {z : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (Δ y : W p s (WP σ s R))
    (hΔ : WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i, g i ^ e i) + Δ, y] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v, j⟩
  cases v
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw

end OAI.NumberTheory.ABC.Residual
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Agreement
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Residual MvPolynomial

variable {p s T : ℕ} {ε ρ : ℝ} {σ : Type} {E : ℕ}

private theorem powers_le (h : s * ρ ≤ ε / 2) (i : Fin E) :
    let D := T * (p : ℝ) ^ (s - 1)
    (powers p s ε T i : ℝ) ≤
      max 0 ((((powIdx i : ℝ) - 1)/2 - (3/2) * ε * powIdx i) * D -
        (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * ε * powIdx i
  by_cases hrate : 0 ≤ T * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (p : ℝ) ^ (s - 1) * (T * rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate * D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i * D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _

variable [Fact p.Prime]

theorem common_eval (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (z : σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0), eval z (F.a 1)] f := by
  have hd (g : MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW, RingHom.comp_apply, map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common, algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _, hd _⟩) _

variable [NeZero s]

private theorem base_digitW_pow (g : MvPolynomial σ ℤ) :
    W.base (digitW p s g) ^ (p ^ (s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h : q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q, iterateFrobenius_def, digitW, evalU]
  rw [← h]
  simp [q, iterateFrobenius_def]

omit [NeZero s] in

private theorem adapted_eq (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    waeval ![
        (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) + digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he : (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull, he, fromDir_corrected]
  rfl

theorem jet_rep (stability : StabilityLemma)
    (F : Form σ E) (hp : E < p) (h : s * ρ ≤ ε / 2)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota ε T i) * rep F ε ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota ε T i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s ε T i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, rep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Residual.CutCost
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]

theorem deg_residual {e : ι → ℕ} {f : WP (Fin 2) s R}
    {w : Var ι × Fin s → ℝ} {d : ℝ}
    (hf : Deg w d (formal p e f)) (r : ℝ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _

theorem deg_residual_scaled {e : ι → ℕ} {f : WP (Fin 2) s R}
    {g : ι → ℝ} {c c' y d : ℝ}
    (hf : Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc : c ≤ c') (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have hd : Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y) + (c' - c) • incWt p by
        funext ⟨v, j⟩
        cases v <;> simp [incWt, scaledWt, Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b

end OAI.NumberTheory.ABC.Residual
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Residual.Budget
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} {R ι : Type*} [CommRing R] [Fintype ι]
  {e : ι → ℕ} {f : WP (Fin 2) s R} {D : ℝ}

theorem deg_cheaper {x y d : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f) :
    Deg (scaledWt p ![x, y]) (y * D - (y - x) * d) f := by
  rw [show scaledWt p (s := s) ![x, y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i, j⟩
      fin_cases i <;> simp [scaledWt, xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))

variable [Fact p.Prime]

theorem deg_formal {g : ι → ℝ} {x y : ℝ}
    (hf : Deg (scaledWt p ![x, y]) D f)
    (hg : ∑ i, e i * g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_, WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _

theorem deg_formal_energy [CharP R p]
    (hf : Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_, WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _

variable [NeZero s]

theorem deg_residual_cheaper {g : ι → ℝ} {x y d c : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y) (hc : x ≤ c)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f)
    (hg : ∑ i, e i * g i ≤ x) (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y * D - (y - x) * d + (c - x) * r - ∑ i, b i * g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _

theorem deg_residual_energy [CharP R p]
    (hf : Deg (energy p) D f) (r : ℝ) (b : ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base, energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b

end OAI.NumberTheory.ABC.Residual
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Expand
section
section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ τ R : Type*} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}

private theorem expandW_monomial_scaled
    (m : σ →₀ ℕ) (r : W p s R) :
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  rw [monomial_eq, map_mul, expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod, map_prod, map_pow, expandW_X,
    Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _

section
variable {f : MvPolynomial σ (W p s R)}

theorem Deg.expandW_scaled (hf : Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)

theorem Low.expandW_scaled (hf : Low w d f) :
    WLow (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WLow.sum fun m hm => (expandW_monomial_scaled m _).low.mono (hf _ hm)

theorem Homog.expandW_scaled (hf : Homog w d f) :
    WHomog (scaledWt p w) d (expandW f) :=
  WHomog.of hf.deg.expandW_scaled hf.low.expandW_scaled

omit [Fact p.Prime] in
private theorem scaledWt_one : scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]

protected theorem Deg.expandW (hf : Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

protected theorem Low.expandW (hf : Low 1 d f) :
    WLow (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

protected theorem Homog.expandW (hf : Homog 1 d f) :
    WHomog (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

end

protected theorem WEnergy.expandW [CharP R p] (f : MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul, expandW_X]; exact hf.mul WEnergy.wx

omit [Fact p.Prime] in

theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt

theorem WLow.expandW_shift_sub (f : MvPolynomial σ (W p s R))
    (z : σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C, W.algHom_map_C, algebraMap_eq, eval_C, sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, expandW_X, map_mul, map_shift_wx, map_mul, eval_X, map_mul,
      mul_add, add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1 : ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1 : ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx

theorem WLow.expandW_shift {f : MvPolynomial σ (W p s R)}
    {z : σ → W p s R} (h : eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z

variable {z : σ → W p s R} {F : τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}

theorem shift_waeval_centered (x : τ → W p s R)
    (z : σ → W p s R) (Y : τ → W p s (WP σ s R)) (f : WP τ s R) :
    shift z (waeval Y f) =
      waeval (fun i => W.map (shift z) (Y i) - W.map C (x i)) (shift x f) := by
  simp [waeval_shift, algHom_waeval]

theorem Low.waeval_expandW
    (h : Low (wt p) d (shift (fun i => eval z (F i)) f)) :
    Low (wt p) d (shift z (waeval (fun i => Witt.expandW (F i)) f)) := by
  rw [shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z

protected theorem Jet.expandW
    (h : Jet (fun i => eval z (F i)) d f g) :
    Jet z d (waeval (fun i => expandW (F i)) f)
      (waeval (fun i => expandW (F i)) g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z

end OAI.NumberTheory.ABC.Witt
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.ResidualBounds
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial

variable {σ : Type} {E : ℕ}
variable (F : Form σ E)

private def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K

private theorem rate_le (ℓ : Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl

private theorem k_le_rate (ℓ : Fin 3) :
    ∑ i, powIdx i * (F.n ℓ i : ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ

private theorem deg_a (ℓ : Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _

private theorem deg_discrepancy (ℓ : Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate, ite_eq_right (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero

private theorem mu_eq (ℓ : Fin 3) (ε : ℝ) :
    F.mu ε ℓ = F.K - ((F.K : ℝ) - rate F ℓ) * (1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring

variable {p s : ℕ} [Fact p.Prime]

private theorem deg_digitW {a : MvPolynomial σ ℤ} {d : ℝ} (ha : Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW

private theorem deg_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)

private theorem energy_digitW (a : MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _

private theorem energy_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _

variable [NeZero s] {f : WP (Fin 2) s (ZMod p)} {ε ρ : ℝ} {T : ℕ}

theorem deg_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - ε) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ * T - ∑ i, (quota ε T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers, Nat.cast_mul, Nat.cast_pow]
    ring

theorem energy_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s : ℝ) - 1) * (T * (p : ℝ) ^ (s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Residual
section
section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Representatives

private theorem low_inc {p s : ℕ} [Fact p.Prime]
    {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3)
    (z : σ → ℤ) (h : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm

theorem residual_of_stability (stability : StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩

end OAI.NumberTheory.ABC.Rational
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.Core
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

abbrev Mixed (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)

variable {p s : ℕ} {σ K : Type*} [CommRing K]

def ordinary : MvPolynomial σ K →+* Mixed σ s K := map C

def ordShift (x : σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  translate (C ∘ x)

def WittDeg (p : ℕ) (D : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m, Deg (wt p) D (f.coeff m)

def Rect [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ)
    (f g : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)

theorem coeff_ordinary (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (ordinary f : Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..

theorem ordinary_monomial (m : σ →₀ ℕ) (a : K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..

theorem ordinary_translate (f : MvPolynomial σ K) (x : σ → K) :
    (ordinary (translate x f) : Mixed σ s K) = ordShift x (ordinary f) :=
  map_translate ..

theorem totalDegree_ordinary (f : MvPolynomial σ K) :
    (ordinary f : Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)

theorem ordShift_C (x : σ → K) (f : WP σ s K) :
    ordShift x (C f) = C f :=
  translate_C ..

theorem ordShift_X (x : σ → K) (i : σ) :
    ordShift x (X i : Mixed σ s K) = C (C (x i)) + X i :=
  translate_X ..

end OAI.NumberTheory.ABC.Split
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.JetBasic
section
section

namespace OAI.NumberTheory.ABC.Witt.Jet

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}

theorem high (h : Jet z d f g) : High (wt p) d (shift z (f - g)) := h

theorem mono (h : Jet z d f g) (he : e ≤ d) : Jet z e f g :=
  h.high.mono he

theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]

theorem coeff (h : Jet z d f g) {m : σ × Fin s →₀ ℕ}
    (hm : Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub, coeff_sub, sub_eq_zero] using h.high.coeff_eq_zero hm

theorem iff_coeff :
    Jet z d f g ↔ ∀ m : σ × Fin s →₀ ℕ, Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff, fun h m hm => lt_of_not_ge fun hw => ?_⟩
  apply mem_support_iff.mp hm
  change MvPolynomial.coeff m (shift z (f - g)) = 0
  rw [map_sub, MvPolynomial.coeff_sub_apply, h m hw, sub_self]

theorem waeval (h : Jet z d f g) (hd : 0 ≤ d) :
    waeval z f = waeval z g := by
  rw [← constantCoeff_shift, ← constantCoeff_shift]
  exact h.coeff (m := 0) (by simpa)

theorem symm (h : Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm

theorem trans (h : Jet z d f g) (h' : Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)

theorem of_eq (h : f = g) : Jet z d f g := h ▸ refl _

theorem add (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f + u) (g + v) := by
  rw [Jet, add_sub_add_comm, map_add]
  exact h.high.add h'.high

theorem neg (h : Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet, neg_sub_neg] using h.symm

theorem sub (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sub_zero_iff : Jet z d (f - g) 0 ↔ Jet z d f g := by
  rw [Jet, Jet, sub_zero]

theorem mul_left (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (u * f) (u * g) := by
  rw [Jet, ← mul_sub, map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _

theorem mul_right (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (f * u) (g * u) := by
  rw [mul_comm f, mul_comm g]
  exact h.mul_left u

theorem mul (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f * u) (g * v) :=
  (h.mul_right u).trans (h'.mul_left g)

theorem smul (h : Jet z d f g) (r : R) :
    Jet z d (r • f) (r • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact h.mul_left _

theorem pow (h : Jet z d f g) (n : ℕ) : Jet z d (f ^ n) (g ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem sum {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  rw [Jet, ← Finset.sum_sub_distrib, map_sum]
  exact High.sum fun i hi => (h i hi).high

theorem prod {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach _ b]
  exact Finset.prod_hom_rel (refl _) fun i _ _ => (h i i.property).mul

theorem map (h : Jet z d f g) {S : Type*} [CommRing S] (φ : R →+* S) :
    Jet (fun i => W.map φ (z i)) d (map φ f) (map φ g) := by
  rw [Jet, ← map_sub, ← map_shift]
  exact h.high.map φ

end OAI.NumberTheory.ABC.Witt.Jet
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.Rect
section
section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K ι : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}

theorem WittDeg.mono (hf : WittDeg p d f) (h : d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h

theorem WittDeg.zero : WittDeg p d (0 : Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero

theorem WittDeg.add (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f + g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)

theorem WittDeg.sub (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)

theorem WittDeg.mul (hf : WittDeg p d f) (hg : WittDeg p e g) :
    WittDeg p (d + e) (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)

theorem WittDeg.C (ha : Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero

theorem WittDeg.one : WittDeg p 0 (1 : Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)

theorem WittDeg.X (i : σ) : WittDeg p 0 (X i : Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero

theorem WittDeg.ordinary (q : MvPolynomial σ K) :
    WittDeg p 0 (ordinary q : Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl

variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}

theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _

theorem Rect.symm (h : Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm

theorem Rect.trans (h : Rect z d J f g) (h' : Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)

theorem Rect.C (h : Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply, coeff_C_apply]
  split
  · exact h
  · exact .refl _

theorem Rect.add (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f + u) (g + v) := by
  intro m hm
  rw [coeff_add_apply, coeff_add_apply]
  exact (h m hm).add (h' m hm)

theorem Rect.mul (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f * u) (g * v) := by
  classical
  intro m hm
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))

theorem Rect.mul_left (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (u * f) (u * g) :=
  (Rect.refl u).mul h

theorem Rect.mul_right (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (f * u) (g * u) :=
  h.mul (.refl u)

end OAI.NumberTheory.ABC.Split
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.Taylor
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} {s : ℕ} [CommRing K]

def disp (U : σ → WP σ s K) (k : σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i) ^ n

theorem taylor (U : σ → WP σ s K) (Q : MvPolynomial σ K) :
    (C (aeval U Q) : Mixed σ s K) =
      ∑ k ∈ (hasseSeries Q).support, ordinary (hasse k Q) * disp U k := by
  let b : σ → Mixed σ s K := fun i => C (U i) - X i
  let f : K →+* Mixed σ s K := C.comp C
  have h : C.comp (aeval U).toRingHom = eval₂Hom f (X + b) := by
    ext : 2 <;> simp [f, b]
  have h' : eval₂Hom f X = ordinary := by
    ext : 2 <;> simp [f, ordinary]
  change (C.comp (aeval U).toRingHom) Q = _
  rw [h, eval₂Hom_add_vars, h']
  rfl

theorem totalDegree_disp [Nontrivial K] (U : σ → WP σ s K) (k : σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)

theorem totalDegree_hasse_quot [IsDomain K]
    {h r q : MvPolynomial σ K} {k : σ →₀ ℕ}
    (hk : k ∈ (hasseSeries (h*r)).support)
    (hq : hasse k (h*r) = h*q) :
    q.totalDegree + k.degree ≤ r.totalDegree := by
  have hn : hasse k (h*r) ≠ 0 := (mem_support_hasseSeries ..).mp hk
  have ha := degree_le_of_hasse_ne_zero hn
  have hb := totalDegree_hasse_le k (h*r)
  have hc := totalDegree_mul h r
  rw [hq] at hn hb
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega

theorem disp_induction (U : σ → WP σ s K)
    (r : ℝ) (P : ℝ → Mixed σ s K → Prop)
    (one : P 0 1) (atom : ∀ i, P r (C (U i) - X i))
    (mul : ∀ {x y f g}, P x f → P y g → P (x + y) (f * g))
    (k : σ →₀ ℕ) :
    P (r * k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add, Nat.cast_add, mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single, Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
      exact mul ih (atom i)

end OAI.NumberTheory.ABC.Split
end
end
end
