import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Arcs
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Columns
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Determinant
import Mathlib

/-! # Bounds for polynomial coefficients, products and determinants -/

noncomputable section
namespace ReciprocalFloor.Jet
open Finset

variable {H σ : Type} [Field H]

/-- A uniform upper bound for the absolute values of the coefficients. -/
def Gauss (v : AbsoluteValue H ℝ) (p : MvPolynomial σ H) (b : ℝ) : Prop :=
  ∀ i, v (AddMonoidAlgebra.coeff p i) ≤ b

namespace Gauss
variable {v : AbsoluteValue H ℝ} {p q : MvPolynomial σ H} {b c : ℝ}

lemma nonneg (hp : Gauss v p b) : 0 ≤ b :=
  (v.nonneg _).trans (hp 0)

lemma mono (hp : Gauss v p b) (h : b ≤ c) : Gauss v p c :=
  fun i => (hp i).trans h

lemma zero (hb : 0 ≤ b) : Gauss v (0 : MvPolynomial σ H) b := by
  intro i
  simpa using hb

lemma C {z : H} (h : v z ≤ b) :
    Gauss v (MvPolynomial.C z : MvPolynomial σ H) b := by
  classical
  intro i
  rw [MvPolynomial.coeff_C]
  split
  · exact h
  · rw [map_zero]
    exact (v.nonneg _).trans h

lemma monomial {z : H} (m : σ →₀ ℕ) (h : v z ≤ b) :
    Gauss v (MvPolynomial.monomial m z) b := by
  classical
  intro i
  rw [MvPolynomial.coeff_monomial]
  split
  · exact h
  · rw [map_zero]
    exact (v.nonneg _).trans h

lemma one (v : AbsoluteValue H ℝ) : Gauss v (1 : MvPolynomial σ H) 1 := by
  simpa only [map_one] using C (σ:=σ) (map_one v).le

lemma X (v : AbsoluteValue H ℝ) (i : σ) : Gauss v (MvPolynomial.X i) 1 := by
  classical
  intro k
  rw [MvPolynomial.coeff_X]
  split <;> simp

lemma add (hv : IsNonarchimedean v) (hp : Gauss v p b) (hq : Gauss v q b) :
    Gauss v (p+q) b := by
  intro i
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (hv _ _).trans (max_le (hp i) (hq i))

lemma neg (hp : Gauss v p b) : Gauss v (-p) b := by
  intro i
  rw [MvPolynomial.coeff_neg, v.map_neg]
  exact hp i

lemma sub (hv : IsNonarchimedean v) (hp : Gauss v p b) (hq : Gauss v q b) :
    Gauss v (p-q) b := by
  rw [sub_eq_add_neg]
  exact add hv hp hq.neg

lemma scalar_sum {ι : Type} {t : Finset ι} {f : ι → H}
    (hv : IsNonarchimedean v) (hb : 0 ≤ b) (hf : ∀ i ∈ t, v (f i) ≤ b) :
    v (∑ i ∈ t, f i) ≤ b := by
  rcases t.eq_empty_or_nonempty with h|h
  · simpa only [h,Finset.sum_empty,map_zero] using hb
  exact (hv.apply_sum_le_sup (g:=f) h).trans (Finset.sup'_le _ _ hf)

lemma sum {ι : Type} {t : Finset ι} {f : ι → MvPolynomial σ H}
    (hv : IsNonarchimedean v) (hb : 0 ≤ b) (hf : ∀ i ∈ t, Gauss v (f i) b) :
    Gauss v (∑ i ∈ t, f i) b := by
  intro k
  rw [MvPolynomial.coeff_sum]
  exact scalar_sum hv hb fun i hi => hf i hi k

lemma mul (hv : IsNonarchimedean v) (hp : Gauss v p b) (hq : Gauss v q c) :
    Gauss v (p*q) (b*c) := by
  classical
  intro k
  rw [MvPolynomial.coeff_mul]
  refine scalar_sum hv (mul_nonneg hp.nonneg hq.nonneg) ?_
  intro i _
  rw [map_mul]
  exact mul_le_mul (hp i.1) (hq i.2) (v.nonneg _) hp.nonneg

lemma pow (hv : IsNonarchimedean v) (hp : Gauss v p b) (n : ℕ) :
    Gauss v (p ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one v
  | succ n ih => rw [pow_succ,pow_succ]; exact mul hv ih hp

lemma prod {ι : Type} {t : Finset ι} {f : ι → MvPolynomial σ H} {B : ι → ℝ}
    (hv : IsNonarchimedean v) (hf : ∀ i ∈ t, Gauss v (f i) (B i)) :
    Gauss v (∏ i ∈ t, f i) (∏ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact one v
  | insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    exact mul hv (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Gauss

variable {F J : Type} [Field F] [Algebra F H]
  {v : AbsoluteValue H ℝ} {δ : J → Derivation F H H}

lemma gauss_xvar (m : ℕ) (v : AbsoluteValue H ℝ) (j : J) (a : ℕ) :
    Gauss v (xvar m j a) 1 := by
  unfold xvar
  split
  · exact Gauss.X _ _
  · exact Gauss.zero zero_le_one

private lemma gauss_velocity (m : ℕ) (hv : IsNonarchimedean v) (j : J) (a : ℕ) :
    Gauss v (((a:V m J H)+1) * xvar m j a) 1 := by
  have h0 : v ((a:H)+1) ≤ 1 := by
    rw [←Nat.cast_succ]
    exact hv.apply_natCast_le_one (by simp) (map_one v)
  rw [show (a:V m J H)+1 = MvPolynomial.C ((a:H)+1) by simp]
  simpa only [one_mul] using Gauss.mul hv (Gauss.C h0) (gauss_xvar m v j a)

variable [Algebra ℚ H] [Fintype J]

/-- A majorant closed under all directional derivatives gives a uniform
coefficient bound by the triangular Taylor recursion. -/
lemma gauss_tc (m : ℕ) (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    {e : ℝ} (he : 1 ≤ e) {P : H → Prop} {B : H → ℝ}
    (hb : ∀ z, P z → v z ≤ B z)
    (hd : ∀ i z, P z → P (δ i z) ∧ B (δ i z) ≤ e * B z)
    (n : ℕ) {z : H} (hz : P z) : Gauss v (tc m δ n z) (e^n * B z) := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero =>
      rw [tc_zero,pow_zero,one_mul]
      exact Gauss.C (hb _ hz)
    | succ n =>
      have hn : 0 ≤ e := zero_le_one.trans he
      have hB : 0 ≤ B z := (v.nonneg z).trans (hb _ hz)
      have hnn : 0 ≤ e^(n+1) * B z := mul_nonneg (pow_nonneg hn _) hB
      have hq : v (((n:H)+1)⁻¹) ≤ 1 := by
        rw [map_inv₀]
        have h := hQ ((n:ℚ)+1) (by positivity)
        simp only [map_add,map_one,map_natCast] at h
        rw [h,inv_one]
      rw [tc_succ]
      refine (Gauss.mul hv (Gauss.C hq) (Gauss.sum hv hnn ?_)).mono (one_mul _).le
      intro i _
      refine Gauss.sum hv hnn ?_
      intro a _
      obtain ⟨hp,hb'⟩ := hd i z hz
      refine (Gauss.mul hv (gauss_velocity m hv i a) (ih (n-a) (by omega) hp)).mono ?_
      rw [one_mul]
      apply (mul_le_mul_of_nonneg_left hb' (pow_nonneg hn (n-a))).trans
      rw [← mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he (by omega)) hB

lemma gauss_tc_relative (m : ℕ) (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    {e : ℝ} (he : 1 ≤ e) (hd : ∀ i z, v (δ i z) ≤ e * v z) (n : ℕ) (z : H) :
    Gauss v (tc m δ n z) (e^n * v z) :=
  gauss_tc m hv hQ he (P:=fun _ => True) (B:=v) (fun _ _ => le_rfl)
    (fun i z _ => ⟨trivial,hd i z⟩) n trivial

lemma gauss_tc_integral (m : ℕ) (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (hd : ∀ i z, v z ≤ 1 → v (δ i z) ≤ 1) (n : ℕ) {z : H} (hz : v z ≤ 1) :
    Gauss v (tc m δ n z) 1 := by
  simpa only [one_pow,one_mul] using gauss_tc m hv hQ (le_refl (1:ℝ)) (δ:=δ)
    (P:=fun t => v t ≤ 1) (B:=fun _ => 1) (fun _ h => h)
    (fun i t h => ⟨hd i t h,(one_mul _).ge⟩) n hz

end ReciprocalFloor.Jet
end

/-!
A bound for products with two exponents. The first is the weight, charged to the
arbitrarily small loss in the choice of a local differential basis. The second
is charged to the height. Only factors of order greater than m carry a height
cost that can grow with the cutoff D.
-/

noncomputable section
namespace ReciprocalFloor.Jet
open Finset MvPolynomial

variable {H σ : Type} [Field H] {v : AbsoluteValue H ℝ} {η s : ℝ}

def Cost (v : AbsoluteValue H ℝ) (η s : ℝ) (p : MvPolynomial σ H) (n b : ℕ) : Prop :=
  Gauss v p ((η^2)^n * (Real.exp s)^b)

namespace Cost
variable {p q : MvPolynomial σ H} {n b k c : ℕ}

lemma mono (hη : 1 < η) (hs : 0 ≤ s) (hp : Cost v η s p n b) (hn : n ≤ k) (hb : b ≤ c) :
    Cost v η s p k c := by
  have h : 1 ≤ η^2 := one_le_pow₀ hη.le
  exact Gauss.mono hp (mul_le_mul (pow_le_pow_right₀ h hn)
    (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hs) hb) (by positivity) (by positivity))

lemma mul (hv : IsNonarchimedean v) (hp : Cost v η s p n b) (hq : Cost v η s q k c) :
    Cost v η s (p*q) (n+k) (b+c) := by
  unfold Cost at *
  rw [pow_add, pow_add, mul_mul_mul_comm]
  exact Gauss.mul hv hp hq

lemma pow (hv : IsNonarchimedean v) (hp : Cost v η s p n b) (r : ℕ) :
    Cost v η s (p^r) (r*n) (r*b) := by
  unfold Cost at *
  rw [Nat.mul_comm r n, Nat.mul_comm r b, pow_mul, pow_mul, ← mul_pow]
  exact Gauss.pow hv hp r

lemma prod {ι : Type} (hv : IsNonarchimedean v)
    (S : Finset ι) (f : ι → MvPolynomial σ H) (N B : ι → ℕ)
    (hf : ∀ i ∈ S, Cost v η s (f i) (N i) (B i)) :
    Cost v η s (∏ i ∈ S, f i) (∑ i ∈ S, N i) (∑ i ∈ S, B i) := by
  unfold Cost at *
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact Gauss.prod hv hf

lemma monoSubst (hv : IsNonarchimedean v) (φ : EndP σ H) (w : σ → ℕ)
    (h : ∀ i, Cost v η s (φ (X i)) (w i) (w i)) (β : σ →₀ ℕ) :
    Cost v η s (φ (monomial β 1)) (Finsupp.weight w β) (Finsupp.weight w β) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, Finsupp.weight_apply, Finsupp.sum]
  apply prod hv
  intro i _
  rw [map_pow]
  exact pow hv (h i) _

end Cost

def tall (m i : ℕ) := if i ≤ m then 0 else 6

lemma cost_total {m D B d : ℕ} {k r : ℕ → ℕ}
    (hr : ∀ i, m < i → r i = 0)
    (hB : d + (∑ i ∈ Icc 1 m, r i) ≤ B)
    (hD : d + bulk (6*m) k r ≤ D) :
    d + (∑ i ∈ Icc 1 (6*m), (k i * tall m i + r i * 12)) ≤ 12*B + 6*(D/(m+1)) := by
  let t := fun i => if i ≤ m then 0 else k i
  have ht : (∑ i ∈ Icc 1 (6*m), t i) ≤ D/(m+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [sum_mul]
    suffices (∑ i ∈ Icc 1 (6*m), t i * (m+1)) ≤ bulk (6*m) k r by omega
    apply sum_le_sum
    intro i _
    dsimp [t]
    split
    · simp
    · exact Nat.mul_le_mul (by omega) (by omega)
  have he : (∑ i ∈ Icc 1 (6*m), k i * tall m i) = (∑ i ∈ Icc 1 (6*m), t i) * 6 := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by simp [tall, t]
  have hs : (∑ i ∈ Icc 1 m, r i) = ∑ i ∈ Icc 1 (6*m), r i := by
    apply sum_subset
    · exact fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := mem_Icc.mp hi; omega⟩
    · intro i hi hn
      apply hr
      have := mem_Icc.mp hi
      rw [mem_Icc] at hn
      omega
  rw [sum_add_distrib, he, ← sum_mul, ← hs]
  omega

end ReciprocalFloor.Jet
end

namespace ReciprocalFloor.Jet
open Filter Finset
open scoped Topology

theorem det_nonarch {ι H : Type} [Field H] [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue H ℝ} (hv : IsNonarchimedean v)
    {M : Matrix ι ι H} {b : ℝ} (h : ∀ i j, v (M i j) ≤ b) :
    v M.det ≤ b ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply (hv.apply_sum_le_sup univ_nonempty).trans
  refine Finset.sup'_le _ _ ?_
  intro σ _
  have he : v ((Equiv.Perm.sign σ : ℤ) : H) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
  rw [map_mul,he,one_mul,map_prod]
  calc
    _ ≤ ∏ _ : ι, b := prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => h _ _)
    _ = b ^ Fintype.card ι := by rw [prod_const,card_univ]

theorem det_limit {ι H : Type} [Field H] [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue H ℝ} (hv : IsNonarchimedean v) {R s : ℝ} (hR : 0 ≤ R)
    (q D b : ℕ) (f : H)
    (h : ∀ η : ℝ, 1 < η → ∃ (t : H) (M : Matrix ι ι H), t ≠ 0 ∧ v (t⁻¹) ≤ R ∧
      M.det = t^q * f ∧ ∀ i j, v (M i j) ≤ (η^2)^D * (Real.exp s)^b) :
    v f ≤ R^q * Real.exp ((↑(Fintype.card ι * b) : ℝ) * s) := by
  let g := fun η : ℝ => R^q * ((η^2)^D * (Real.exp s)^b) ^ Fintype.card ι
  have h₁ : g 1 = R^q * Real.exp ((↑(Fintype.card ι * b) : ℝ) * s) := by
    unfold g
    rw [one_pow,one_pow,one_mul,Real.exp_nat_mul,Nat.mul_comm, pow_mul]
  have hg : Continuous g := by unfold g; fun_prop
  have hlim : Tendsto g (𝓝[>] (1:ℝ)) (𝓝 (g 1)) :=
    hg.continuousWithinAt
  rw [← h₁]
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨t,M,ht,ht',he,hm⟩ := h η hη
  have hf : f = (t⁻¹)^q * M.det := by
    rw [he,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ht)]
  rw [hf,map_mul,map_pow]
  exact mul_le_mul (pow_le_pow_left₀ (v.nonneg _) ht' q) (det_nonarch hv hm)
    (v.nonneg _) (pow_nonneg hR _)

end ReciprocalFloor.Jet
