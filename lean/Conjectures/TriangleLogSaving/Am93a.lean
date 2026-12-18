import Mathlib
open Set MeasureTheory Filter UnitAddTorus
open scoped Real Topology ComplexConjugate
namespace Am93Local
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι]

def cube : Set (ι → ℝ) := Icc 0 (fun _ => 1)
def q (x : ι → ℝ) : UnitAddTorus ι := fun i => x i

lemma qmp : MeasurePreserving (q (ι:=ι)) (volume.restrict cube) volume := by
  have h : ∀ i : ι, MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Icc (0:ℝ) 1)) volume := by
    intro i
    have hh := AddCircle.measurePreserving_mk 1 0
    rw [zero_add, restrict_Ioc_eq_restrict_Icc] at hh
    convert hh using 1
    simp [volume, AddCircle.haarAddCircle]
  unfold q
  have hh := measurePreserving_pi (fun _ : ι => volume.restrict (Icc (0:ℝ) 1))
    (fun _ : ι => volume) h
  change MeasurePreserving (fun a : ι → ℝ => fun i => (a i : UnitAddCircle)) _ _
  rw [volume_pi (α:=fun _ : ι => ℝ), volume_pi (α:=fun _ : ι => UnitAddCircle)]
  have he : cube (ι:=ι) = univ.pi (fun _ : ι => Icc (0:ℝ) 1) := by
    ext x; simp only [cube, mem_Icc, Set.mem_pi, mem_univ, forall_const, Pi.le_def, Pi.zero_apply]
    exact forall_and.symm
  rw [he, Measure.restrict_pi_pi]
  exact hh

lemma χq (k : ι → ℤ) (x : ι → ℝ) :
    mFourier k (q x) = Complex.exp (Complex.I * ↑(2 * Real.pi * ∑ i, (k i:ℝ)*x i)) := by
  simp only [mFourier, ContinuousMap.coe_mk, q, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum
  ]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

lemma parseval (f : UnitAddTorus ι → ℂ) (hf : Continuous f)
    (hn : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)), f x ≠ 0) :
    HasSum (fun k : ι → ℤ => ‖∫ x, (f x / star (f x)) * star (mFourier k x)‖^2) 1 := by
  let psi := fun x => f x / star (f x)
  have hm : Measurable psi := hf.measurable.div (continuous_star.comp hf).measurable
  have he : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)), ‖psi x‖ = 1 := by
    filter_upwards [hn] with x hx
    simp [psi, norm_ne_zero_iff.mpr hx]
  have hLp : MemLp psi 2 (volume : Measure (UnitAddTorus ι)) :=
    (memLp_top_of_bound hm.aestronglyMeasurable 1 (he.mono (fun _ h => le_of_eq h))).mono_exponent le_top
  let ψ := hLp.toLp psi
  have ha : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)), ψ x = psi x := hLp.coeFn_toLp
  have hi : (∫ x : UnitAddTorus ι, ‖ψ x‖^2) = 1 := by
    calc
      _ = ∫ _ : UnitAddTorus ι, (1 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ha, he] with x hx hy
        simp only [hx, hy, one_pow]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hC (k : ι → ℤ) : mFourierCoeff ψ k =
      ∫ x, psi x * star (mFourier k x) := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx, mFourier_neg, smul_eq_mul, mul_comm]
    rfl
  have hsum := hasSum_sq_mFourierCoeff ψ
  simp only [hi, hC] at hsum
  exact hsum

end
end Am93Local
open Polynomial
namespace Am93Local
noncomputable section

def ν (K n : ℕ) (i : Fin K) : ℕ := n.factorization (i.val+1)
def d (K n : ℕ) : ℕ := ∑ i : Fin K, ν K n i
def χr (K : ℕ) (n : ℕ) (x : Fin K → ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(2 * Real.pi * ∑ i : Fin K, (ν K n i : ℝ) * x i))
def fr (K : ℕ) (x : Fin K → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, χr K n x / (Real.sqrt n : ℂ)

lemma dpos {K n : ℕ} (h : n ∈ Finset.Icc 1 K) (hn : n ≠ 1) : 0 < d K n := by
  have hs := Finset.mem_Icc.mp h
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn
  have kn : 0 < n := by omega
  have pl := Nat.le_of_dvd kn hpn
  let i : Fin K := ⟨p-1, by have := hp.two_le; omega⟩
  have hi : ν K n i = n.factorization p := by
    unfold ν
    change n.factorization (p-1+1) = n.factorization p
    have := hp.two_le
    congr 1
    omega
  exact (by rw [hi]; exact hp.factorization_pos_of_dvd kn.ne' hpn : 0 < ν K n i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (ν K n j)) (Finset.mem_univ i))

def pol (K : ℕ) (x : Fin K → ℝ) : Polynomial ℂ :=
  ∑ n ∈ Finset.Icc 1 K, C (χr K n x / (Real.sqrt n:ℂ)) * X^(d K n)

lemma pol_eval (K : ℕ) (x : Fin K → ℝ) (z : ℂ) :
    (pol K x).eval z = ∑ n ∈ Finset.Icc 1 K,
      (C (χr K n x / (Real.sqrt n:ℂ)) * X^(d K n)).eval z := by
  unfold pol
  exact map_sum (Polynomial.evalRingHom z) _ _

lemma pol_ne {K : ℕ} (hK : 1 ≤ K) (x : Fin K → ℝ) : pol K x ≠ 0 := by
  intro h
  have hv := congrArg (Polynomial.eval 0) h
  have hh : (pol K x).eval 0 = 1 := by
    rw [pol_eval, Finset.sum_eq_single_of_mem 1 (by simp [hK])]
    · simp [d, ν, χr]
    · intro n hn hne
      simp [zero_pow (dpos hn hne).ne']
  rw [hh, Polynomial.eval_zero] at hv
  exact one_ne_zero hv

lemma diag (K n : ℕ) (x : Fin K → ℝ) (t : ℝ) :
    χr K n (fun i => t + x i) =
      χr K n x * (circleMap 0 1 (2*Real.pi*t))^(d K n) := by
  unfold χr d
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, ← Complex.exp_nat_mul,
    ← Complex.exp_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.cast_sum]
  congr 1
  push_cast
  ring

lemma fdiag (K : ℕ) (x : Fin K → ℝ) (t : ℝ) :
    fr K (fun i => t+x i) = (pol K x).eval (circleMap 0 1 (2*Real.pi*t)) := by
  rw [pol_eval]
  unfold fr
  apply Finset.sum_congr rfl
  intro n _
  rw [diag]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

lemma uzero {K : ℕ} (hK : 1 ≤ K) (x : Fin K → ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), fr K (fun i => t+x i) ≠ 0 := by
  let P := pol K x
  let S : Set ℂ := {z | P.IsRoot z}
  have hS : S.Countable := (Polynomial.finite_setOfPred_isRoot (pol_ne hK x)).countable
  have ht := (hS.preimage_circleMap (0:ℂ) (show (1:ℝ) ≠ 0 by norm_num)).preimage
    (show Function.Injective (fun t : ℝ => 2*Real.pi*t) from
      mul_right_injective₀ (by positivity))
  apply ae_iff.mpr
  apply measure_mono_null _ (ht.measure_zero volume)
  intro t h
  simp only [mem_ofPred_eq, not_not] at h
  change (pol K x).IsRoot (circleMap 0 1 (2*Real.pi*t))
  exact (fdiag K x t).symm.trans h

lemma zAll {K : ℕ} (hK : 1 ≤ K) :
    ∀ᵐ x ∂(volume : Measure (Fin K → ℝ)), fr K x ≠ 0 := by
  have hc : Continuous (fr K) := by
    unfold fr χr
    fun_prop
  have hm : MeasurableSet {z : (Fin K → ℝ) × ℝ | fr K (fun i => z.2 + z.1 i) ≠ 0} := by
    exact (isClosed_eq (hc.comp (by fun_prop : Continuous (fun z : (Fin K → ℝ) × ℝ => fun i => z.2+z.1 i))) continuous_const).measurableSet.compl
  have he := (Measure.ae_ae_comm (μ := (volume : Measure (Fin K → ℝ))) (ν := (volume : Measure ℝ)) hm).mp (Filter.Eventually.of_forall (uzero hK))
  obtain ⟨t,ht⟩ := he.exists
  have hp := measurePreserving_add_left (volume : Measure (Fin K → ℝ)) (fun _ => t)
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable (isClosed_eq hc continuous_const).measurableSet.compl).mpr ht

end
end Am93Local

namespace Am93Local
noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def ft (K : ℕ) (x : UnitAddTorus (Fin K)) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, mFourier (fun i => (ν K n i : ℤ)) x / (Real.sqrt n : ℂ)

lemma ftQ (K : ℕ) (x : Fin K → ℝ) : ft K (q x) = fr K x := by
  unfold ft fr
  apply Finset.sum_congr rfl
  intro n _
  rw [χq]
  simp only [χr, Int.cast_natCast]

lemma measureQ {ι : Type*} [Fintype ι] {g : UnitAddTorus ι → ℂ} (hg : Measurable g) :
    ∫ x, g x = ∫ x in (cube (ι:=ι)), g (q x) := by
  rw [← (qmp (ι:=ι)).map_eq]
  exact integral_map qmp.measurable.aemeasurable hg.aestronglyMeasurable

lemma main (K : ℕ) (hK : 2 ≤ K) :
    (∀ᵐ x ∂volume.restrict (cube (ι:=Fin K)), fr K x ≠ 0) ∧
    HasSum (fun k : Fin K → ℤ => ‖∫ x in (cube (ι:=Fin K)),
      fr K x / star (fr K x) *
      star (Complex.exp (Complex.I * ↑(2 * Real.pi * ∑ i, (k i:ℝ)*x i)))‖^2) 1 := by
  have ha : ∀ᵐ x ∂volume.restrict (cube (ι:=Fin K)), fr K x ≠ 0 :=
    (zAll (show 1 ≤ K by omega)).filter_mono (ae_mono Measure.restrict_le_self)
  refine ⟨ha,?_⟩
  have hc : Continuous (ft K) := by unfold ft; fun_prop
  have hm : MeasurableSet {x | ft K x ≠ 0} := (isClosed_eq hc continuous_const).measurableSet.compl
  have hp : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin K))), ft K x ≠ 0 := by
    rw [← (qmp (ι:=Fin K)).map_eq]
    exact (ae_map_iff qmp.measurable.aemeasurable hm).mpr (by simpa only [ftQ] using ha)
  have hh := parseval (ft K) hc hp
  have hC (k : Fin K → ℤ) : (∫ x, ft K x / star (ft K x) * star (mFourier k x)) =
      ∫ x in (cube (ι:=Fin K)), fr K x / star (fr K x) *
        star (Complex.exp (Complex.I * ↑(2 * Real.pi * ∑ i, (k i:ℝ)*x i))) := by
    have hme : Measurable fun x => ft K x / star (ft K x) * star (mFourier k x) := by fun_prop
    rw [measureQ hme]
    simp only [ftQ, χq]
  simp only [hC] at hh
  exact hh

end
end Am93Local

open Am93Local

theorem Conjectures.TriangleLogSaving.Am93a : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ K : ℕ, 2 ≤ K →
 let X := Fin K → ℝ
 let V := Fin K → ℤ
 let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
 let v := fun (n : ℕ) (i : Fin K) => (n.factorization (i.val+1):ℤ)
 let χ := fun (k : V) (x : X) => e (2*Real.pi*∑ i, (k i:ℝ)*x i)
 let I := Finset.Icc 1 K
 let f := fun x => ∑ n ∈ I, χ (v n) x / (Real.sqrt n:ℂ)
 let ψ := fun x => f x / star (f x)
 let C := fun k => ∫ x, ψ x * star (χ k x) ∂μ

 (∀ᵐ x ∂μ, f x ≠ 0) ∧ HasSum (fun k : V => ‖C k‖^2) 1
) := by
  intro e K hK
  simpa only [e, cube, fr, χr, ν, Int.cast_natCast] using main K hK
