import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.Helpers
import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.AlgB
import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.BorelB

/-!
Construction of the smash product B # C[H], subring A, Ore localization T = A_n,
anti-automorphism iota, principal symbol map, and relations among generators of K
(Sections 4 and 6 of Jason Fang and Jason Bell, arXiv:2612.17947).
-/

namespace JacobsonRefute.Main

open JacobsonRefute.Helpers
open JacobsonRefute.Alg
open JacobsonRefute.Borel

abbrev HGrp := Fin 3 → ℤ

/-- Linear combination c_ν = ν_0 + √2 ν_1 + √3 ν_2 in ℂ. -/
noncomputable def cOf (ν : HGrp) : ℂ := ∑ j : Fin 3, (ν j : ℂ) * aVal j

lemma cOf_zero : cOf 0 = 0 := by
  simp [cOf]

lemma cOf_add (μ ν : HGrp) : cOf (μ + ν) = cOf μ + cOf ν := by
  simp only [cOf, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma cOf_neg (ν : HGrp) : cOf (-ν) = -cOf ν := by
  simp only [cOf, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma cOf_inj : Function.Injective cOf := cVec_injective

/-- Standard basis vector e_j in ℤ³. -/
def eBasis (j : Fin 3) : HGrp := Pi.single j 1

lemma cOf_eBasis (j : Fin 3) : cOf (eBasis j) = aVal j := by
  unfold cOf eBasis
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

/-- The shift automorphism τ_ν = σ_{c_ν} on B. -/
noncomputable def tau (ν : HGrp) : B ≃ₐ[ℂ] B := sigmaB (cOf ν)

lemma tau_zero_apply (b : B) : tau 0 b = b := by
  simp [tau, cOf_zero, sigmaB_zero]

lemma tau_add_apply (μ ν : HGrp) (b : B) : tau (μ + ν) b = tau μ (tau ν b) := by
  simp [tau, cOf_add, sigmaB_comp]

lemma tau_add_comm (μ ν : HGrp) (b : B) : tau μ (tau ν b) = tau ν (tau μ b) := by
  rw [← tau_add_apply, ← tau_add_apply, add_comm]

lemma tau_tB_mul (ν : HGrp) :
    tau ν tB * (1 - algebraMap ℂ B (cOf ν) * tB) = tB :=
  sigmaB_tB (cOf ν)

/-- The unit w_ν = (1 - c_ν t)⁻¹ in Bˣ. -/
noncomputable def wUnit (ν : HGrp) : Bˣ := (isUnit_one_sub_c_tB (cOf ν)).unit⁻¹

lemma wUnit_mul_one_sub (ν : HGrp) :
    (wUnit ν : B) * (1 - algebraMap ℂ B (cOf ν) * tB) = 1 := by
  have h : ((isUnit_one_sub_c_tB (cOf ν)).unit : B) = 1 - algebraMap ℂ B (cOf ν) * tB :=
    IsUnit.unit_spec _
  rw [← h]
  exact Units.inv_mul _

lemma one_sub_mul_wUnit (ν : HGrp) :
    (1 - algebraMap ℂ B (cOf ν) * tB) * (wUnit ν : B) = 1 := by
  rw [mul_comm]
  exact wUnit_mul_one_sub ν

lemma tau_tB_eq (ν : HGrp) : tau ν tB = tB * (wUnit ν : B) := by
  have h := tau_tB_mul ν
  calc tau ν tB
      = tau ν tB * ((1 - algebraMap ℂ B (cOf ν) * tB) * (wUnit ν : B)) := by
        rw [one_sub_mul_wUnit, mul_one]
    _ = (tau ν tB * (1 - algebraMap ℂ B (cOf ν) * tB)) * (wUnit ν : B) := by rw [mul_assoc]
    _ = tB * (wUnit ν : B) := by rw [h]

lemma one_sub_cocycle (μ ν : HGrp) :
    tau ν (1 - algebraMap ℂ B (cOf μ) * tB) * (1 - algebraMap ℂ B (cOf ν) * tB) =
      1 - algebraMap ℂ B (cOf (μ + ν)) * tB := by
  rw [map_sub, map_one, map_mul, AlgEquiv.commutes, sub_mul, one_mul, mul_assoc, tau_tB_mul,
    cOf_add, map_add]
  ring

lemma wUnit_cocycle (μ ν : HGrp) :
    tau ν (wUnit μ : B) * (wUnit ν : B) = (wUnit (μ + ν) : B) := by
  have hmul : (tau ν (wUnit μ : B) * (wUnit ν : B)) * (1 - algebraMap ℂ B (cOf (μ + ν)) * tB) =
      1 := by
    rw [← one_sub_cocycle μ ν]
    calc (tau ν (wUnit μ : B) * (wUnit ν : B)) *
          (tau ν (1 - algebraMap ℂ B (cOf μ) * tB) * (1 - algebraMap ℂ B (cOf ν) * tB))
        = (tau ν (wUnit μ : B) * tau ν (1 - algebraMap ℂ B (cOf μ) * tB)) *
          ((wUnit ν : B) * (1 - algebraMap ℂ B (cOf ν) * tB)) := by ring
      _ = tau ν ((wUnit μ : B) * (1 - algebraMap ℂ B (cOf μ) * tB)) *
          ((wUnit ν : B) * (1 - algebraMap ℂ B (cOf ν) * tB)) := by rw [← map_mul]
      _ = tau ν 1 * 1 := by rw [wUnit_mul_one_sub, wUnit_mul_one_sub]
      _ = 1 := by rw [map_one, mul_one]
  calc tau ν (wUnit μ : B) * (wUnit ν : B)
      = (tau ν (wUnit μ : B) * (wUnit ν : B)) *
          ((1 - algebraMap ℂ B (cOf (μ + ν)) * tB) * (wUnit (μ + ν) : B)) := by
        rw [one_sub_mul_wUnit, mul_one]
    _ = ((tau ν (wUnit μ : B) * (wUnit ν : B)) *
          (1 - algebraMap ℂ B (cOf (μ + ν)) * tB)) * (wUnit (μ + ν) : B) := by ring
    _ = (wUnit (μ + ν) : B) := by rw [hmul, one_mul]

lemma wUnit_zero : (wUnit 0 : B) = 1 := by
  have h := wUnit_mul_one_sub 0
  simpa [cOf_zero] using h

lemma coeff_zero_wUnit (ν : HGrp) :
    PowerSeries.coeff 0 ((wUnit ν : B) : PowerSeries ℂ) = 1 := by
  have h := congr_arg (fun x : B => PowerSeries.coeff 0 (x : PowerSeries ℂ)) (wUnit_mul_one_sub ν)
  have h1 : PowerSeries.coeff 0 ((1 - algebraMap ℂ B (cOf ν) * tB : B) : PowerSeries ℂ) = 1 := by
    change PowerSeries.coeff 0 (1 - PowerSeries.C (cOf ν) * PowerSeries.X) = 1
    simp
  rw [Subalgebra.coe_mul, Subalgebra.coe_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, h1, mul_one] at h
  simpa using h

lemma coeff_zero_tau (ν : HGrp) (b : B) :
    PowerSeries.coeff 0 ((tau ν b : B) : PowerSeries ℂ) =
      PowerSeries.coeff 0 (b : PowerSeries ℂ) := by
  change PowerSeries.coeff 0 (sigmaPS (cOf ν) b.1) = PowerSeries.coeff 0 b.1
  change PowerSeries.coeff 0 (sigmaPSFun (cOf ν) b.1) = PowerSeries.coeff 0 b.1
  unfold sigmaPSFun
  simp [borInv]

lemma coeff_pow_mul_tB (k : ℕ) (q : B) :
    PowerSeries.coeff k (((tB ^ k * q : B) : PowerSeries ℂ)) =
      PowerSeries.coeff 0 (q : PowerSeries ℂ) := by
  change PowerSeries.coeff k (PowerSeries.X ^ k * (q : PowerSeries ℂ)) = _
  rw [PowerSeries.coeff_X_pow_mul']
  simp

lemma coeff_k_tau_of_dvd (ν : HGrp) (k : ℕ) {b : B} (hb : tB ^ k ∣ b) :
    PowerSeries.coeff k ((tau ν b : B) : PowerSeries ℂ) =
      PowerSeries.coeff k (b : PowerSeries ℂ) := by
  rcases hb with ⟨q, rfl⟩
  rw [map_mul, map_pow, tau_tB_eq, mul_pow, mul_assoc]
  rw [coeff_pow_mul_tB, coeff_pow_mul_tB]
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_wUnit, one_pow, one_mul,
    coeff_zero_tau]

lemma tB_pow_dvd_tau (ν : HGrp) (k : ℕ) {b : B} (hb : tB ^ k ∣ b) :
    tB ^ k ∣ tau ν b := by
  rcases hb with ⟨q, rfl⟩
  rw [map_mul, map_pow, tau_tB_eq, mul_pow]
  exact ⟨(wUnit ν : B) ^ k * tau ν q, by ring⟩

lemma tB_pow_dvd_tau_iff (ν : HGrp) (k : ℕ) (b : B) :
    tB ^ k ∣ tau ν b ↔ tB ^ k ∣ b := by
  constructor
  · intro h
    have h1 := tB_pow_dvd_tau (-ν) k h
    rwa [← tau_add_apply, neg_add_cancel, tau_zero_apply] at h1
  · exact tB_pow_dvd_tau ν k

lemma tB_pow_dvd_epsB (k : ℕ) {b : B} (hb : tB ^ k ∣ b) : tB ^ k ∣ epsB b := by
  rcases hb with ⟨q, rfl⟩
  rw [map_mul, map_pow, epsB_tB]
  refine ⟨(-1 : B) ^ k * epsB q, ?_⟩
  rw [show (-tB : B) = (-1 : B) * tB by ring, mul_pow]
  ring

lemma epsB_tau (ν : HGrp) (b : B) : epsB (tau ν (epsB b)) = tau (-ν) b := by
  simpa [tau, cOf_neg] using epsB_sigmaB (cOf ν) b

lemma tB_ne_zero : (tB : B) ≠ 0 := by
  intro h
  have h1 := congr_arg (fun x : B => PowerSeries.coeff 1 (x : PowerSeries ℂ)) h
  change PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℂ) = 0 at h1
  simp at h1

/-! ### Part 1: Smash product B # C[H] -/

/-- The smash product B # C[H] with elements ∑ u^ν b_ν and relation b u^ν = u^ν τ_ν(b). -/
structure Smash where
  toFinsupp : HGrp →₀ B

namespace Smash

lemma ext {f g : Smash} (h : ∀ ν, f.toFinsupp ν = g.toFinsupp ν) : f = g := by
  cases f; cases g; congr 1; exact Finsupp.ext h

noncomputable instance : Zero Smash := ⟨⟨0⟩⟩
noncomputable instance : Add Smash := ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance : Neg Smash := ⟨fun f => ⟨-f.toFinsupp⟩⟩
noncomputable instance : Sub Smash := ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩

@[simp] lemma zero_toFinsupp : (0 : Smash).toFinsupp = 0 := rfl
@[simp] lemma add_toFinsupp (f g : Smash) : (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] lemma neg_toFinsupp (f : Smash) : (-f).toFinsupp = -f.toFinsupp := rfl
@[simp] lemma sub_toFinsupp (f g : Smash) : (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl

noncomputable instance : AddCommGroup Smash :=
  { zero_add := fun a => Smash.ext fun ν => by simp
    , add_assoc := fun a b c => Smash.ext fun ν => by simp [add_assoc]
    , add_zero := fun a => Smash.ext fun ν => by simp
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => Smash.ext fun ν => by simp
    , add_comm := fun a b => Smash.ext fun ν => by simp [add_comm]
    sub_eq_add_neg := fun a b => Smash.ext fun ν => by simp [sub_eq_add_neg] }

noncomputable def single (ν : HGrp) (b : B) : Smash := ⟨Finsupp.single ν b⟩

@[simp] lemma single_toFinsupp (ν : HGrp) (b : B) :
    (single ν b).toFinsupp = Finsupp.single ν b := rfl

lemma single_zero (ν : HGrp) : single ν 0 = 0 := Smash.ext fun μ => by simp
lemma single_add (ν : HGrp) (b c : B) : single ν (b + c) = single ν b + single ν c :=
  Smash.ext fun μ => by simp [Finsupp.single_add]

noncomputable def mulAux (f g : Smash) : HGrp →₀ B :=
  f.toFinsupp.sum fun μ b => g.toFinsupp.sum fun ν c => Finsupp.single (μ + ν) (tau ν b * c)

noncomputable instance : Mul Smash := ⟨fun f g => ⟨mulAux f g⟩⟩
noncomputable instance : One Smash := ⟨single 0 1⟩

lemma mul_toFinsupp (f g : Smash) : (f * g).toFinsupp = mulAux f g := rfl
lemma one_toFinsupp : (1 : Smash).toFinsupp = Finsupp.single 0 1 := rfl

lemma single_mul_single (μ ν : HGrp) (b c : B) :
    single μ b * single ν c = single (μ + ν) (tau ν b * c) := by
  apply Smash.ext; intro ρ
  simp only [mul_toFinsupp, mulAux, single_toFinsupp]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ => by simp

lemma mul_add_aux (f g h : Smash) : f * (g + h) = f * g + f * h := by
  apply Smash.ext; intro ρ
  simp only [mul_toFinsupp, mulAux, add_toFinsupp]
  have hinner : ∀ μ b,
      (g.toFinsupp + h.toFinsupp).sum (fun ν c => Finsupp.single (μ + ν) (tau ν b * c)) =
      g.toFinsupp.sum (fun ν c => Finsupp.single (μ + ν) (tau ν b * c)) +
      h.toFinsupp.sum (fun ν c => Finsupp.single (μ + ν) (tau ν b * c)) := fun μ b =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])
  simp_rw [hinner]
  rw [Finsupp.sum_add]

lemma add_mul_aux (f g h : Smash) : (f + g) * h = f * h + g * h := by
  apply Smash.ext; intro ρ
  simp only [mul_toFinsupp, mulAux, add_toFinsupp]
  rw [Finsupp.sum_add_index']
  · intro μ
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun ν _ => by simp
  · intro μ b₁ b₂
    have : (fun ν c => Finsupp.single (μ + ν) (tau ν (b₁ + b₂) * c)) =
        (fun ν c => Finsupp.single (μ + ν) (tau ν b₁ * c) +
          Finsupp.single (μ + ν) (tau ν b₂ * c)) := by
      funext ν c
      rw [map_add, add_mul, Finsupp.single_add]
    rw [this, Finsupp.sum_add]

lemma zero_mul_aux (f : Smash) : 0 * f = 0 :=
  Smash.ext fun ρ => by simp [mul_toFinsupp, mulAux]

lemma mul_zero_aux (f : Smash) : f * 0 = 0 := by
  apply Smash.ext; intro ρ
  simp only [mul_toFinsupp, mulAux, zero_toFinsupp, Finsupp.sum_zero_index]
  rw [Finsupp.sum, Finset.sum_eq_zero (fun _ _ => rfl)]

lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (g : ι → Smash) :
    (∑ i ∈ s, g i).toFinsupp = ∑ i ∈ s, (g i).toFinsupp := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_toFinsupp, ih]

lemma sum_single (f : Smash) :
    f = ∑ ν ∈ f.toFinsupp.support, single ν (f.toFinsupp ν) := by
  apply Smash.ext; intro ρ
  rw [toFinsupp_sum]
  have h := congr_arg (fun x : HGrp →₀ B => x ρ) (Finsupp.sum_single f.toFinsupp).symm
  simpa [Finsupp.sum, single] using h

lemma sum_mul_aux {ι : Type*} (s : Finset ι) (g : ι → Smash) (h : Smash) :
    (∑ i ∈ s, g i) * h = ∑ i ∈ s, g i * h := by
  induction s using Finset.cons_induction with
  | empty => simp [zero_mul_aux]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_mul_aux, ih]

lemma mul_sum_aux {ι : Type*} (h : Smash) (s : Finset ι) (g : ι → Smash) :
    h * (∑ i ∈ s, g i) = ∑ i ∈ s, h * g i := by
  induction s using Finset.cons_induction with
  | empty => simp [mul_zero_aux]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mul_add_aux, ih]

lemma mul_assoc_aux (f g h : Smash) : f * g * h = f * (g * h) := by
  rw [sum_single f, sum_single g, sum_single h]
  simp only [sum_mul_aux, mul_sum_aux]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [single_mul_single, single_mul_single, single_mul_single, single_mul_single, add_assoc,
    map_mul, ← tau_add_apply, add_comm ρ ν, mul_assoc]

lemma one_mul_aux (f : Smash) : 1 * f = f := by
  conv_lhs => rw [sum_single f]
  conv_rhs => rw [sum_single f]
  rw [mul_sum_aux]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change single 0 1 * single ν (f.toFinsupp ν) = single ν (f.toFinsupp ν)
  rw [single_mul_single, zero_add, map_one, one_mul]

lemma mul_one_aux (f : Smash) : f * 1 = f := by
  conv_lhs => rw [sum_single f]
  conv_rhs => rw [sum_single f]
  rw [sum_mul_aux]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change single ν (f.toFinsupp ν) * single 0 1 = single ν (f.toFinsupp ν)
  rw [single_mul_single, add_zero, tau_zero_apply, mul_one]

noncomputable instance : Ring Smash where
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  left_distrib := mul_add_aux
  right_distrib := add_mul_aux
  zero_mul := zero_mul_aux
  mul_zero := mul_zero_aux

noncomputable def bEmb : B →+* Smash where
  toFun b := single 0 b
  map_one' := rfl
  map_mul' b c := by rw [single_mul_single, add_zero, tau_zero_apply]
  map_zero' := single_zero 0
  map_add' b c := single_add 0 b c

lemma bEmb_injective : Function.Injective bEmb := by
  intro b c h
  have := congr_arg (fun x : Smash => x.toFinsupp 0) h
  simpa [bEmb] using this

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → HGrp →₀ B) (ρ : HGrp) :
    (∑ i ∈ s, f i) ρ = ∑ i ∈ s, f i ρ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

noncomputable instance : Algebra ℂ Smash where
  algebraMap := bEmb.comp (algebraMap ℂ B)
  smul c f := ⟨c • f.toFinsupp⟩
  commutes' c f := by
    conv_lhs => rw [sum_single f]
    conv_rhs => rw [sum_single f]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change single 0 (algebraMap ℂ B c) * single ν (f.toFinsupp ν) =
      single ν (f.toFinsupp ν) * single 0 (algebraMap ℂ B c)
    rw [single_mul_single, single_mul_single, zero_add, add_zero, AlgEquiv.commutes,
      tau_zero_apply, mul_comm]
  smul_def' c f := by
    apply Smash.ext; intro ρ
    conv_rhs => rw [sum_single f]
    rw [Finset.mul_sum, toFinsupp_sum, finsupp_finset_sum_apply]
    have hterm : ∀ ν, ((bEmb.comp (algebraMap ℂ B)) c * single ν (f.toFinsupp ν)).toFinsupp ρ =
        (single ν (c • f.toFinsupp ν)).toFinsupp ρ := by
      intro ν
      change (single 0 (algebraMap ℂ B c) * single ν (f.toFinsupp ν)).toFinsupp ρ = _
      rw [single_mul_single, zero_add, AlgEquiv.commutes, Algebra.smul_def]
    simp_rw [hterm]
    simp only [single_toFinsupp, Finsupp.single_apply]
    change (c • f.toFinsupp) ρ = _
    rw [Finsupp.coe_smul, Pi.smul_apply]
    by_cases hmem : ρ ∈ f.toFinsupp.support
    · rw [Finset.sum_eq_single ρ]
      · simp
      · intro ν _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : f.toFinsupp ρ = 0 := Finsupp.notMem_support_iff.mp hmem
      have hsum0 : ∑ ν ∈ f.toFinsupp.support, (if ν = ρ then c • f.toFinsupp ν else 0) = 0 := by
        refine Finset.sum_eq_zero fun ν hν => ?_
        have hne : ν ≠ ρ := fun heq => hmem (heq ▸ hν)
        simp [hne]
      rw [hsum0, h0, smul_zero]

@[simp] lemma smul_toFinsupp (c : ℂ) (f : Smash) : (c • f).toFinsupp = c • f.toFinsupp := rfl

lemma coeff_mul_eq (f g : Smash) (ρ : HGrp) :
    (f * g).toFinsupp ρ =
      ∑ μ ∈ f.toFinsupp.support, ∑ ν ∈ g.toFinsupp.support,
        if μ + ν = ρ then tau ν (f.toFinsupp μ) * g.toFinsupp ν else 0 := by
  rw [mul_toFinsupp, mulAux, Finsupp.sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact Finsupp.single_apply

lemma coeff_sum_single_mul (g : Smash) (m : HGrp → B) (ν : HGrp) :
    (g.toFinsupp.sum fun ρ b => Finsupp.single ρ (m ρ * b)) ν = m ν * g.toFinsupp ν := by
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  by_cases hmem : ν ∈ g.toFinsupp.support
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro ρ _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · have h0 : g.toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have hne : ρ ≠ ν := fun heq => hmem (heq ▸ hρ)
    simp [hne]

/-- Smash is a domain, proved via lexicographic order on ℤ³. -/
instance : NoZeroDivisors Smash := by
  refine ⟨fun {f g} hfg => ?_⟩
  by_contra hne
  have hfg_ne : f ≠ 0 ∧ g ≠ 0 := by
    exact ⟨fun hf => hne (Or.inl hf), fun hg => hne (Or.inr hg)⟩
  rcases hfg_ne with ⟨hf, hg⟩
  have hfs : f.toFinsupp.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hf
    exact Smash.ext fun ν => Finsupp.notMem_support_iff.mp (he ▸ Finset.notMem_empty ν)
  have hgs : g.toFinsupp.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hg
    exact Smash.ext fun ν => Finsupp.notMem_support_iff.mp (he ▸ Finset.notMem_empty ν)
  let sF := f.toFinsupp.support.image toLex
  let sG := g.toFinsupp.support.image toLex
  have hsF : sF.Nonempty := hfs.image _
  have hsG : sG.Nonempty := hgs.image _
  let μ₀ : HGrp := ofLex (sF.max' hsF)
  let ν₀ : HGrp := ofLex (sG.max' hsG)
  have hμ₀_mem : μ₀ ∈ f.toFinsupp.support := by
    have hm := Finset.max'_mem sF hsF
    rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
    have : μ₀ = x := by simp [μ₀, ← hxe]
    rwa [this]
  have hν₀_mem : ν₀ ∈ g.toFinsupp.support := by
    have hm := Finset.max'_mem sG hsG
    rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
    have : ν₀ = x := by simp [ν₀, ← hxe]
    rwa [this]
  have hμ₀_le : ∀ μ ∈ f.toFinsupp.support, toLex μ ≤ toLex μ₀ := fun μ hμ => by
    have : toLex μ ≤ sF.max' hsF := Finset.le_max' sF _ (Finset.mem_image_of_mem _ hμ)
    simpa [μ₀] using this
  have hν₀_le : ∀ ν ∈ g.toFinsupp.support, toLex ν ≤ toLex ν₀ := fun ν hν => by
    have : toLex ν ≤ sG.max' hsG := Finset.le_max' sG _ (Finset.mem_image_of_mem _ hν)
    simpa [ν₀] using this
  have hcoeff := congr_arg (fun x : Smash => x.toFinsupp (μ₀ + ν₀)) hfg
  rw [zero_toFinsupp, Finsupp.coe_zero, Pi.zero_apply, coeff_mul_eq] at hcoeff
  have hsum : (∑ μ ∈ f.toFinsupp.support, ∑ ν ∈ g.toFinsupp.support,
      if μ + ν = μ₀ + ν₀ then tau ν (f.toFinsupp μ) * g.toFinsupp ν else 0) =
      tau ν₀ (f.toFinsupp μ₀) * g.toFinsupp ν₀ := by
    rw [Finset.sum_eq_single μ₀]
    · rw [Finset.sum_eq_single ν₀]
      · simp
      · intro ν _ hne
        have : μ₀ + ν ≠ μ₀ + ν₀ := fun h => hne (add_left_cancel h)
        simp [this]
      · intro hnot; exact False.elim (hnot hν₀_mem)
    · intro μ hμ hneμ
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hlt : toLex μ < toLex μ₀ := lt_of_le_of_ne (hμ₀_le μ hμ) (fun h => hneμ (toLex.injective h))
      have hadd_lt : toLex (μ + ν) < toLex (μ₀ + ν₀) := by
        have h1 : toLex μ + toLex ν < toLex μ₀ + toLex ν₀ := (add_lt_add_of_lt_of_le hlt (hν₀_le ν hν))
        simpa using h1
      have hne : μ + ν ≠ μ₀ + ν₀ := fun h => ne_of_lt hadd_lt (congr_arg toLex h)
      simp [hne]
    · intro hnot; exact False.elim (hnot hμ₀_mem)
  rw [hsum] at hcoeff
  have hf0 : f.toFinsupp μ₀ ≠ 0 := Finsupp.mem_support_iff.mp hμ₀_mem
  have hg0 : g.toFinsupp ν₀ ≠ 0 := Finsupp.mem_support_iff.mp hν₀_mem
  have htau0 : tau ν₀ (f.toFinsupp μ₀) ≠ 0 := fun h => hf0 ((tau ν₀).injective (by simpa using h))
  exact mul_ne_zero htau0 hg0 hcoeff

/-- The monomial u^ν in Smash. -/
noncomputable def uElem (ν : HGrp) : Smash := single ν 1

/-- The uniformizer t in Smash. -/
noncomputable def tS : Smash := bEmb tB

/-- The generator x_j = t * u_j in Smash. -/
noncomputable def xS (j : Fin 3) : Smash := tS * uElem (eBasis j)

lemma single_eq_uElem_mul_bEmb (ν : HGrp) (b : B) :
    single ν b = uElem ν * bEmb b := by
  change single ν b = single ν 1 * single 0 b
  rw [single_mul_single, add_zero, tau_zero_apply, one_mul]

lemma bEmb_mul_uElem (b : B) (ν : HGrp) :
    bEmb b * uElem ν = uElem ν * bEmb (tau ν b) := by
  change single 0 b * single ν 1 = single ν 1 * single 0 (tau ν b)
  rw [single_mul_single, single_mul_single, zero_add, add_zero, tau_zero_apply, mul_one, one_mul]

lemma uElem_mul_uElem (μ ν : HGrp) : uElem μ * uElem ν = uElem (μ + ν) := by
  change single μ 1 * single ν 1 = single (μ + ν) 1
  rw [single_mul_single, map_one, one_mul]

lemma xS_eq_single (j : Fin 3) : xS j = single (eBasis j) (tau (eBasis j) tB) := by
  change single 0 tB * single (eBasis j) 1 = single (eBasis j) (tau (eBasis j) tB)
  rw [single_mul_single, zero_add, mul_one]

/-- Explicit conjugation by t on Smash: adT(∑ u^ν b_ν) = ∑ u^ν (w_ν * b_ν), so adT(f) * t = t * f. -/
noncomputable def adT : Smash ≃+* Smash where
  toFun f := ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν ((wUnit ν : B) * b)⟩
  invFun f := ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν ((1 - algebraMap ℂ B (cOf ν) * tB) * b)⟩
  left_inv f := Smash.ext fun ν => by
    change (⟨f.toFinsupp.sum fun ρ b => Finsupp.single ρ ((wUnit ρ : B) * b)⟩ : Smash).toFinsupp.sum
      (fun ρ b => Finsupp.single ρ ((1 - algebraMap ℂ B (cOf ρ) * tB) * b)) ν = f.toFinsupp ν
    rw [coeff_sum_single_mul, coeff_sum_single_mul, ← mul_assoc, one_sub_mul_wUnit, one_mul]
  right_inv f := Smash.ext fun ν => by
    change (⟨f.toFinsupp.sum fun ρ b =>
      Finsupp.single ρ ((1 - algebraMap ℂ B (cOf ρ) * tB) * b)⟩ : Smash).toFinsupp.sum
      (fun ρ b => Finsupp.single ρ ((wUnit ρ : B) * b)) ν = f.toFinsupp ν
    rw [coeff_sum_single_mul, coeff_sum_single_mul, ← mul_assoc, wUnit_mul_one_sub, one_mul]
  map_mul' f g := by
    let f' : Smash := ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν ((wUnit ν : B) * b)⟩
    let g' : Smash := ⟨g.toFinsupp.sum fun ν b => Finsupp.single ν ((wUnit ν : B) * b)⟩
    apply Smash.ext; intro ρ
    change (f * g).toFinsupp.sum (fun ν b => Finsupp.single ν ((wUnit ν : B) * b)) ρ =
      (f' * g').toFinsupp ρ
    rw [coeff_sum_single_mul, coeff_mul_eq, coeff_mul_eq]
    have hf' : ∀ μ, f'.toFinsupp μ = (wUnit μ : B) * f.toFinsupp μ :=
      fun μ => coeff_sum_single_mul f (fun ν => (wUnit ν : B)) μ
    have hg' : ∀ ν, g'.toFinsupp ν = (wUnit ν : B) * g.toFinsupp ν :=
      fun ν => coeff_sum_single_mul g (fun ν => (wUnit ν : B)) ν
    have hsuppF : f'.toFinsupp.support = f.toFinsupp.support := by
      ext μ
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hf']
      constructor
      · exact right_ne_zero_of_mul
      · intro h hmul
        apply h
        have := congr_arg (fun z : B => (1 - algebraMap ℂ B (cOf μ) * tB) * z) hmul
        rw [← mul_assoc, one_sub_mul_wUnit, one_mul, mul_zero] at this
        exact this
    have hsuppG : g'.toFinsupp.support = g.toFinsupp.support := by
      ext ν
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hg']
      constructor
      · exact right_ne_zero_of_mul
      · intro h hmul
        apply h
        have := congr_arg (fun z : B => (1 - algebraMap ℂ B (cOf ν) * tB) * z) hmul
        rw [← mul_assoc, one_sub_mul_wUnit, one_mul, mul_zero] at this
        exact this
    rw [hsuppF, hsuppG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with heq
    · subst heq
      rw [hf', hg', map_mul, ← wUnit_cocycle μ ν]
      ring
    · simp
  map_add' f g := Smash.ext fun ρ => by
    change ((f + g).toFinsupp.sum fun ν b => Finsupp.single ν ((wUnit ν : B) * b)) ρ =
      (f.toFinsupp.sum fun ν b => Finsupp.single ν ((wUnit ν : B) * b)) ρ +
      (g.toFinsupp.sum fun ν b => Finsupp.single ν ((wUnit ν : B) * b)) ρ
    rw [coeff_sum_single_mul, coeff_sum_single_mul, coeff_sum_single_mul, add_toFinsupp,
      Finsupp.add_apply, mul_add]

lemma adT_coeff (f : Smash) (ν : HGrp) :
    (adT f).toFinsupp ν = (wUnit ν : B) * f.toFinsupp ν :=
  coeff_sum_single_mul f (fun ρ => (wUnit ρ : B)) ν

lemma adT_symm_coeff (f : Smash) (ν : HGrp) :
    (adT.symm f).toFinsupp ν = (1 - algebraMap ℂ B (cOf ν) * tB) * f.toFinsupp ν :=
  coeff_sum_single_mul f (fun ρ => 1 - algebraMap ℂ B (cOf ρ) * tB) ν

lemma tS_toFinsupp : tS.toFinsupp = Finsupp.single 0 tB := rfl

lemma tS_support : tS.toFinsupp.support = {0} := by
  ext ρ
  rw [tS_toFinsupp, Finsupp.mem_support_iff, Finset.mem_singleton, Finsupp.single_apply]
  split_ifs with h0
  · subst h0; simp [tB_ne_zero]
  · simp [Ne.symm h0]

lemma adT_mul_tS (f : Smash) : adT f * tS = tS * f := by
  apply Smash.ext; intro ν
  have h1 : (adT f * tS).toFinsupp ν = (adT f).toFinsupp ν * tB := by
    rw [coeff_mul_eq, tS_support]
    simp only [Finset.sum_singleton, add_zero, tau_zero_apply, tS_toFinsupp, Finsupp.single_eq_same]
    by_cases hmem : ν ∈ (adT f).toFinsupp.support
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : (adT f).toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hne : μ ≠ ν := fun heq => hmem (heq ▸ hμ)
      simp [hne]
  have h2 : (tS * f).toFinsupp ν = tau ν tB * f.toFinsupp ν := by
    rw [coeff_mul_eq, tS_support]
    simp only [Finset.sum_singleton, zero_add, tS_toFinsupp, Finsupp.single_eq_same]
    by_cases hmem : ν ∈ f.toFinsupp.support
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro ρ _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : f.toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      have hne : ρ ≠ ν := fun heq => hmem (heq ▸ hρ)
      simp [hne]
  rw [h1, h2, adT_coeff, tau_tB_eq]
  ring

lemma mul_tS_eq (f : Smash) : f * tS = tS * adT.symm f := by
  have := adT_mul_tS (adT.symm f)
  simpa using this

lemma adT_bEmb (b : B) : adT (bEmb b) = bEmb b := by
  apply Smash.ext; intro ν
  rw [adT_coeff]
  change (wUnit ν : B) * (Finsupp.single (0 : HGrp) b) ν = (Finsupp.single (0 : HGrp) b) ν
  by_cases h : ν = 0
  · subst h; simp [wUnit_zero]
  · simp [Finsupp.single_eq_of_ne h]

lemma adT_symm_bEmb (b : B) : adT.symm (bEmb b) = bEmb b := by
  apply adT.injective
  simp [adT_bEmb]

/-- Conjugation by u_j⁻¹ on Smash: adUInv j (∑ u^ν b_ν) = ∑ u^ν τ_{e_j}(b_ν). -/
noncomputable def adUInv (j : Fin 3) : Smash ≃+* Smash where
  toFun f := ⟨f.toFinsupp.mapRange (tau (eBasis j)) (map_zero _)⟩
  invFun f := ⟨f.toFinsupp.mapRange (tau (-eBasis j)) (map_zero _)⟩
  left_inv f := Smash.ext fun ν => by
    simp only [Finsupp.mapRange_apply, ← tau_add_apply, neg_add_cancel, tau_zero_apply]
  right_inv f := Smash.ext fun ν => by
    simp only [Finsupp.mapRange_apply, ← tau_add_apply, add_neg_cancel, tau_zero_apply]
  map_mul' f g := Smash.ext fun ρ => by
    rw [Finsupp.mapRange_apply, coeff_mul_eq, coeff_mul_eq, map_sum]
    have hsupp : ∀ x : Smash,
        (x.toFinsupp.mapRange (tau (eBasis j)) (map_zero _)).support = x.toFinsupp.support := by
      intro x; ext ν
      simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq,
        map_eq_zero_iff _ (tau (eBasis j)).injective]
    rw [hsupp f, hsupp g]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Finsupp.mapRange_apply]
    split_ifs
    · rw [map_mul, tau_add_comm]
    · exact map_zero _
  map_add' f g := Smash.ext fun ν => by simp [Finsupp.mapRange_apply]

lemma adUInv_coeff (j : Fin 3) (f : Smash) (ν : HGrp) :
    (adUInv j f).toFinsupp ν = tau (eBasis j) (f.toFinsupp ν) := rfl

lemma mul_uElem_eq (f : Smash) (j : Fin 3) :
    f * uElem (eBasis j) = uElem (eBasis j) * adUInv j f := by
  conv_lhs => rw [sum_single f]
  conv_rhs => rw [sum_single (adUInv j f)]
  rw [Finset.sum_mul, Finset.mul_sum]
  have hsupp : (adUInv j f).toFinsupp.support = f.toFinsupp.support := by
    ext ν
    simp only [Finsupp.mem_support_iff, adUInv_coeff, ne_eq,
      map_eq_zero_iff _ (tau (eBasis j)).injective]
  rw [hsupp]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change single ν (f.toFinsupp ν) * single (eBasis j) 1 =
    single (eBasis j) 1 * single ν (tau (eBasis j) (f.toFinsupp ν))
  rw [single_mul_single, single_mul_single, add_comm ν (eBasis j), mul_one, map_one, one_mul]

/-- Conjugation by x_j⁻¹ on Smash: f * x_j = x_j * psi j f. -/
noncomputable def psi (j : Fin 3) : Smash ≃+* Smash := adT.symm.trans (adUInv j)

lemma psi_coeff (j : Fin 3) (f : Smash) (ν : HGrp) :
    (psi j f).toFinsupp ν =
      tau (eBasis j) ((1 - algebraMap ℂ B (cOf ν) * tB) * f.toFinsupp ν) := by
  change (adUInv j (adT.symm f)).toFinsupp ν = _
  rw [adUInv_coeff, adT_symm_coeff]

lemma mul_xS_eq (f : Smash) (j : Fin 3) : f * xS j = xS j * psi j f := by
  change f * (tS * uElem (eBasis j)) = (tS * uElem (eBasis j)) * (adUInv j (adT.symm f))
  rw [← mul_assoc, mul_tS_eq, mul_assoc, mul_uElem_eq, ← mul_assoc]

lemma psi_bEmb (j : Fin 3) (b : B) : psi j (bEmb b) = bEmb (tau (eBasis j) b) := by
  apply Smash.ext; intro ν
  rw [psi_coeff]
  change tau (eBasis j) ((1 - algebraMap ℂ B (cOf ν) * tB) * (Finsupp.single (0 : HGrp) b) ν) =
    (Finsupp.single (0 : HGrp) (tau (eBasis j) b)) ν
  by_cases h : ν = 0
  · subst h; simp [cOf_zero]
  · simp [Finsupp.single_eq_of_ne h]

lemma adT_symm_xS (i : Fin 3) :
    adT.symm (xS i) = xS i * bEmb (1 - algebraMap ℂ B (aVal i) * tB) := by
  rw [xS_eq_single]
  apply Smash.ext; intro ν
  rw [adT_symm_coeff]
  change (1 - algebraMap ℂ B (cOf ν) * tB) * (Finsupp.single (eBasis i) (tau (eBasis i) tB)) ν =
    (single (eBasis i) (tau (eBasis i) tB) * single 0 (1 - algebraMap ℂ B (aVal i) * tB)).toFinsupp ν
  rw [single_mul_single, add_zero, tau_zero_apply]
  by_cases h : ν = eBasis i
  · subst h; simp [cOf_eBasis, mul_comm]
  · simp [Finsupp.single_eq_of_ne h]

lemma psi_xS (i j : Fin 3) :
    psi j (xS i) = xS i * bEmb ((1 - algebraMap ℂ B (aVal i) * tB) * (wUnit (eBasis j) : B)) := by
  rw [xS_eq_single]
  apply Smash.ext; intro ν
  rw [psi_coeff]
  change tau (eBasis j) ((1 - algebraMap ℂ B (cOf ν) * tB) *
      (Finsupp.single (eBasis i) (tau (eBasis i) tB)) ν) =
    (single (eBasis i) (tau (eBasis i) tB) *
      single 0 ((1 - algebraMap ℂ B (aVal i) * tB) * (wUnit (eBasis j) : B))).toFinsupp ν
  rw [single_mul_single, add_zero, tau_zero_apply]
  by_cases h : ν = eBasis i
  · subst h
    simp only [Finsupp.single_eq_same, single_toFinsupp, cOf_eBasis, map_mul]
    rw [tau_tB_eq, map_mul, tau_tB_eq]
    have hcoc := one_sub_cocycle (eBasis i) (eBasis j)
    have hmul : tau (eBasis j) (1 - algebraMap ℂ B (aVal i) * tB) *
        (wUnit (eBasis i + eBasis j) : B) =
        (wUnit (eBasis j) : B) * (1 - algebraMap ℂ B (aVal i) * tB) * (wUnit (eBasis i) : B) := by
      have h2 := congr_arg (fun z : B =>
        z * (wUnit (eBasis j) : B) * (wUnit (eBasis i + eBasis j) : B)) hcoc
      have hl : tau (eBasis j) (1 - algebraMap ℂ B (cOf (eBasis i)) * tB) *
          (1 - algebraMap ℂ B (cOf (eBasis j)) * tB) * (wUnit (eBasis j) : B) *
          (wUnit (eBasis i + eBasis j) : B) =
          tau (eBasis j) (1 - algebraMap ℂ B (aVal i) * tB) * (wUnit (eBasis i + eBasis j) : B) := by
        rw [cOf_eBasis, mul_assoc (tau (eBasis j) _), one_sub_mul_wUnit, mul_one]
      have hr : (1 - algebraMap ℂ B (cOf (eBasis i + eBasis j)) * tB) * (wUnit (eBasis j) : B) *
          (wUnit (eBasis i + eBasis j) : B) = (wUnit (eBasis j) : B) := by
        calc (1 - algebraMap ℂ B (cOf (eBasis i + eBasis j)) * tB) * (wUnit (eBasis j) : B) *
              (wUnit (eBasis i + eBasis j) : B)
            = ((1 - algebraMap ℂ B (cOf (eBasis i + eBasis j)) * tB) *
              (wUnit (eBasis i + eBasis j) : B)) * (wUnit (eBasis j) : B) := by ring
          _ = (wUnit (eBasis j) : B) := by rw [one_sub_mul_wUnit, one_mul]
      rw [hl, hr] at h2
      rw [h2]
      calc (wUnit (eBasis j) : B)
          = (wUnit (eBasis j) : B) * ((1 - algebraMap ℂ B (cOf (eBasis i)) * tB) *
              (wUnit (eBasis i) : B)) := by rw [one_sub_mul_wUnit, mul_one]
        _ = (wUnit (eBasis j) : B) * (1 - algebraMap ℂ B (aVal i) * tB) * (wUnit (eBasis i) : B) := by
            rw [cOf_eBasis, mul_assoc]
    have hcocW : tau (eBasis j) (wUnit (eBasis i) : B) * (wUnit (eBasis j) : B) =
        (wUnit (eBasis i + eBasis j) : B) := wUnit_cocycle (eBasis i) (eBasis j)
    calc tau (eBasis j) (1 - algebraMap ℂ B (aVal i) * tB) *
          (tB * (wUnit (eBasis j) : B) * tau (eBasis j) (wUnit (eBasis i) : B))
        = tB * (tau (eBasis j) (1 - algebraMap ℂ B (aVal i) * tB) *
          (tau (eBasis j) (wUnit (eBasis i) : B) * (wUnit (eBasis j) : B))) := by ring
      _ = tB * (tau (eBasis j) (1 - algebraMap ℂ B (aVal i) * tB) *
          (wUnit (eBasis i + eBasis j) : B)) := by rw [hcocW]
      _ = tB * ((wUnit (eBasis j) : B) * (1 - algebraMap ℂ B (aVal i) * tB) *
          (wUnit (eBasis i) : B)) := by rw [hmul]
      _ = tB * (wUnit (eBasis i) : B) *
          ((1 - algebraMap ℂ B (aVal i) * tB) * (wUnit (eBasis j) : B)) := by ring
  · simp [Finsupp.single_eq_of_ne h]

/-- The scalars λ_j = exp(a_j / 4) for j = 0, 1, 2. -/
noncomputable def lamVal (j : Fin 3) : ℂ := Complex.exp (aVal j / 4)

lemma lamVal_ne_zero (j : Fin 3) : lamVal j ≠ 0 := Complex.exp_ne_zero _

lemma lamVal_zero_ne_one : lamVal 0 ≠ 1 := by
  unfold lamVal aVal aReal
  intro h
  have hre := congr_arg Complex.re h
  dsimp only at hre
  have hexp : Complex.exp (((1 : ℝ) / 4 : ℝ) : ℂ) = (Real.exp ((1 : ℝ) / 4) : ℂ) := by
    rw [Complex.ofReal_exp]
  have h1 : ((1 : ℂ) / 4) = (((1 : ℝ) / 4 : ℝ) : ℂ) := by push_cast; rfl
  simp only [Complex.ofReal_one] at hre
  rw [h1, hexp, Complex.ofReal_re, Complex.one_re] at hre
  have hgt : (1 : ℝ) < Real.exp ((1 : ℝ) / 4) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- Anti-involution iota0 on Smash: b ↦ epsB(b), u_j ↦ u_j. -/
noncomputable def iota0Fun (f : Smash) : Smash :=
  ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν (tau ν (epsB b))⟩

lemma iota0Fun_coeff (f : Smash) (ν : HGrp) :
    (iota0Fun f).toFinsupp ν = tau ν (epsB (f.toFinsupp ν)) := by
  unfold iota0Fun
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  by_cases hmem : ν ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro ρ _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · have h0 : f.toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0, map_zero, map_zero]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have hne : ρ ≠ ν := fun heq => hmem (heq ▸ hρ)
    simp [hne]

lemma iota0Fun_invol (f : Smash) : iota0Fun (iota0Fun f) = f := Smash.ext fun ν => by
  rw [iota0Fun_coeff, iota0Fun_coeff, epsB_tau, ← tau_add_apply, add_neg_cancel, tau_zero_apply]

noncomputable def iota0Equiv : Smash ≃+* Smashᵐᵒᵖ where
  toFun f := MulOpposite.op (iota0Fun f)
  invFun f := iota0Fun (MulOpposite.unop f)
  left_inv f := iota0Fun_invol f
  right_inv f := by simp [iota0Fun_invol]
  map_mul' f g := by
    apply MulOpposite.unop_injective
    change iota0Fun (f * g) = iota0Fun g * iota0Fun f
    apply Smash.ext; intro ρ
    rw [iota0Fun_coeff, coeff_mul_eq, coeff_mul_eq, map_sum, map_sum]
    have hsupp : ∀ x : Smash, (iota0Fun x).toFinsupp.support = x.toFinsupp.support := by
      intro x; ext ν
      simp only [Finsupp.mem_support_iff, iota0Fun_coeff, ne_eq,
        map_eq_zero_iff _ (tau ν).injective, map_eq_zero_iff _ epsB.injective]
    rw [hsupp f, hsupp g, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [iota0Fun_coeff, iota0Fun_coeff]
    by_cases heq : μ + ν = ρ
    · have heq' : ν + μ = ρ := by rwa [add_comm]
      simp only [heq, heq', ↓reduceIte]
      subst heq
      rw [map_mul, map_mul, ← tau_add_apply, add_comm μ ν]
      have h1 : epsB (tau ν (f.toFinsupp μ)) = tau (-ν) (epsB (f.toFinsupp μ)) := by
        have := epsB_tau ν (epsB (f.toFinsupp μ))
        rwa [epsB_epsB] at this
      rw [h1, ← tau_add_apply]
      have hadd : ν + μ + -ν = μ := by abel
      rw [hadd, mul_comm]
    · have heq' : ν + μ ≠ ρ := by rwa [add_comm]
      simp [heq, heq']
  map_add' f g := by
    apply MulOpposite.unop_injective
    change iota0Fun (f + g) = iota0Fun f + iota0Fun g
    exact Smash.ext fun ν => by simp [iota0Fun_coeff]

/-- Diagonal scaling automorphism chi on Smash: u_j ↦ λ_j⁻¹ u_j. -/
noncomputable def chiScale (ν : HGrp) : ℂ := ∏ j : Fin 3, (lamVal j) ^ (-(ν j))

lemma chiScale_zero : chiScale 0 = 1 := by simp [chiScale]

lemma chiScale_add (μ ν : HGrp) : chiScale (μ + ν) = chiScale μ * chiScale ν := by
  simp only [chiScale, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, neg_add]
  exact zpow_add₀ (lamVal_ne_zero j) _ _

lemma chiScale_eBasis (j : Fin 3) : chiScale (eBasis j) = (lamVal j)⁻¹ := by
  unfold chiScale eBasis
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact False.elim (h (Finset.mem_univ j))

lemma chiScale_ne_zero (ν : HGrp) : chiScale ν ≠ 0 := by
  unfold chiScale
  exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (lamVal_ne_zero j)

lemma coeff_sum_single_smul (g : Smash) (s : HGrp → ℂ) (ν : HGrp) :
    (g.toFinsupp.sum fun ρ b => Finsupp.single ρ (s ρ • b)) ν = s ν • g.toFinsupp ν := by
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  by_cases hmem : ν ∈ g.toFinsupp.support
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro ρ _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · have h0 : g.toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have hne : ρ ≠ ν := fun heq => hmem (heq ▸ hρ)
    simp [hne]

noncomputable def chiEquiv : Smash ≃+* Smash where
  toFun f := ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν (chiScale ν • b)⟩
  invFun f := ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν (chiScale (-ν) • b)⟩
  left_inv f := Smash.ext fun ν => by
    change (⟨f.toFinsupp.sum fun ρ b => Finsupp.single ρ (chiScale ρ • b)⟩ : Smash).toFinsupp.sum
      (fun ρ b => Finsupp.single ρ (chiScale (-ρ) • b)) ν = f.toFinsupp ν
    rw [coeff_sum_single_smul, coeff_sum_single_smul, smul_smul, ← chiScale_add, neg_add_cancel,
      chiScale_zero, one_smul]
  right_inv f := Smash.ext fun ν => by
    change (⟨f.toFinsupp.sum fun ρ b => Finsupp.single ρ (chiScale (-ρ) • b)⟩ : Smash).toFinsupp.sum
      (fun ρ b => Finsupp.single ρ (chiScale ρ • b)) ν = f.toFinsupp ν
    rw [coeff_sum_single_smul, coeff_sum_single_smul, smul_smul, ← chiScale_add, add_neg_cancel,
      chiScale_zero, one_smul]
  map_mul' f g := by
    let f' : Smash := ⟨f.toFinsupp.sum fun ν b => Finsupp.single ν (chiScale ν • b)⟩
    let g' : Smash := ⟨g.toFinsupp.sum fun ν b => Finsupp.single ν (chiScale ν • b)⟩
    apply Smash.ext; intro ρ
    change (f * g).toFinsupp.sum (fun ν b => Finsupp.single ν (chiScale ν • b)) ρ =
      (f' * g').toFinsupp ρ
    rw [coeff_sum_single_smul, coeff_mul_eq, coeff_mul_eq, Finset.smul_sum]
    have hf' : ∀ μ, f'.toFinsupp μ = chiScale μ • f.toFinsupp μ :=
      fun μ => coeff_sum_single_smul f chiScale μ
    have hg' : ∀ ν, g'.toFinsupp ν = chiScale ν • g.toFinsupp ν :=
      fun ν => coeff_sum_single_smul g chiScale ν
    have hsuppF : f'.toFinsupp.support = f.toFinsupp.support := by
      ext μ
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hf']
      constructor
      · intro h h0; exact h (by simp [h0])
      · intro h hsmul
        apply h
        have := congr_arg (fun z : B => (chiScale μ)⁻¹ • z) hsmul
        rw [smul_smul, inv_mul_cancel₀ (chiScale_ne_zero μ), one_smul, smul_zero] at this
        exact this
    have hsuppG : g'.toFinsupp.support = g.toFinsupp.support := by
      ext ν
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hg']
      constructor
      · intro h h0; exact h (by simp [h0])
      · intro h hsmul
        apply h
        have := congr_arg (fun z : B => (chiScale ν)⁻¹ • z) hsmul
        rw [smul_smul, inv_mul_cancel₀ (chiScale_ne_zero ν), one_smul, smul_zero] at this
        exact this
    rw [hsuppF, hsuppG]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with heq
    · subst heq
      rw [hf', hg', map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, chiScale_add]
    · simp
  map_add' f g := Smash.ext fun ν => by
    change ((f + g).toFinsupp.sum fun ρ b => Finsupp.single ρ (chiScale ρ • b)) ν =
      (f.toFinsupp.sum fun ρ b => Finsupp.single ρ (chiScale ρ • b)) ν +
      (g.toFinsupp.sum fun ρ b => Finsupp.single ρ (chiScale ρ • b)) ν
    rw [coeff_sum_single_smul, coeff_sum_single_smul, coeff_sum_single_smul, add_toFinsupp,
      Finsupp.add_apply, smul_add]

lemma chiEquiv_coeff (f : Smash) (ν : HGrp) :
    (chiEquiv f).toFinsupp ν = chiScale ν • f.toFinsupp ν :=
  coeff_sum_single_smul f chiScale ν

/-- The anti-automorphism iotaS = Ad_t ∘ chi ∘ iota0 of Smash. -/
noncomputable def iotaS : Smash ≃+* Smashᵐᵒᵖ :=
  iota0Equiv.trans (chiEquiv.trans adT).op

lemma iotaS_coeff (f : Smash) (ν : HGrp) :
    (MulOpposite.unop (iotaS f)).toFinsupp ν =
      (wUnit ν : B) * (chiScale ν • tau ν (epsB (f.toFinsupp ν))) := by
  change (adT (chiEquiv (iota0Fun f))).toFinsupp ν = _
  rw [adT_coeff, chiEquiv_coeff, iota0Fun_coeff]

lemma iotaS_bEmb (b : B) : iotaS (bEmb b) = MulOpposite.op (bEmb (epsB b)) := by
  apply MulOpposite.unop_injective
  apply Smash.ext; intro ν
  rw [iotaS_coeff]
  change (wUnit ν : B) * (chiScale ν • tau ν (epsB ((Finsupp.single (0 : HGrp) b) ν))) =
    (Finsupp.single (0 : HGrp) (epsB b)) ν
  by_cases h : ν = 0
  · subst h; simp [wUnit_zero, chiScale_zero, tau_zero_apply]
  · simp [Finsupp.single_eq_of_ne h]

lemma iotaS_tS : iotaS tS = MulOpposite.op (-tS) := by
  unfold tS
  rw [iotaS_bEmb, epsB_tB, map_neg]

lemma iotaS_xS (j : Fin 3) : iotaS (xS j) = MulOpposite.op (-(lamVal j)⁻¹ • xS j) := by
  apply MulOpposite.unop_injective
  apply Smash.ext; intro ν
  rw [iotaS_coeff, xS_eq_single]
  change (wUnit ν : B) * (chiScale ν • tau ν (epsB ((Finsupp.single (eBasis j) (tau (eBasis j) tB)) ν))) =
    (-(lamVal j)⁻¹ • Finsupp.single (eBasis j) (tau (eBasis j) tB)) ν
  rw [Finsupp.coe_smul, Pi.smul_apply]
  by_cases h : ν = eBasis j
  · subst h
    simp only [Finsupp.single_eq_same, neg_smul, chiScale_eBasis]
    have h1 : epsB (tau (eBasis j) tB) = tau (-eBasis j) (-tB) := by
      have := epsB_tau (eBasis j) (-tB)
      rw [map_neg, epsB_tB, neg_neg] at this
      exact this
    rw [h1, map_neg, map_neg, ← tau_add_apply, add_neg_cancel, tau_zero_apply, tau_tB_eq,
      Algebra.smul_def, Algebra.smul_def]
    ring
  · rw [Finsupp.single_eq_of_ne h]
    simp

lemma iotaS_smul (c : ℂ) (f : Smash) :
    iotaS (c • f) = MulOpposite.op (c • MulOpposite.unop (iotaS f)) := by
  apply MulOpposite.unop_injective
  apply Smash.ext; intro ν
  change (MulOpposite.unop (iotaS (c • f))).toFinsupp ν =
    (c • (MulOpposite.unop (iotaS f)).toFinsupp) ν
  rw [iotaS_coeff, Finsupp.coe_smul, Pi.smul_apply, iotaS_coeff]
  change (wUnit ν : B) * (chiScale ν • tau ν (epsB (c • f.toFinsupp ν))) = _
  rw [map_smul, map_smul, smul_comm, mul_smul_comm]

/-- Crucial commutation identity for Koszul complex in Smash: adT(s_i) * s_j = adT(s_j) * s_i. -/
lemma adT_s_mul_s_symm (i j : Fin 3) :
    adT (xS i - lamVal i • tS) * (xS j - lamVal j • tS) =
      adT (xS j - lamVal j • tS) * (xS i - lamVal i • tS) := by
  have hxx : ∀ k l : Fin 3,
      adT (xS k) * xS l = single (eBasis k + eBasis l)
        (tB ^ 2 * (wUnit (eBasis k + eBasis l) : B) ^ 2) := by
    intro k l
    have had : adT (xS k) = single (eBasis k) (tB * (wUnit (eBasis k) : B) ^ 2) := by
      apply Smash.ext; intro ν
      rw [adT_coeff, xS_eq_single]
      change (wUnit ν : B) * (Finsupp.single (eBasis k) (tau (eBasis k) tB)) ν =
        (Finsupp.single (eBasis k) (tB * (wUnit (eBasis k) : B) ^ 2)) ν
      by_cases h : ν = eBasis k
      · subst h; simp only [Finsupp.single_eq_same, tau_tB_eq]; ring
      · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, mul_zero]
    rw [had, xS_eq_single, single_mul_single]
    congr 1
    rw [map_mul, map_pow, tau_tB_eq]
    have hcoc := wUnit_cocycle (eBasis k) (eBasis l)
    calc tB * (wUnit (eBasis l) : B) * tau (eBasis l) (wUnit (eBasis k) : B) ^ 2 *
          (tB * (wUnit (eBasis l) : B))
        = tB ^ 2 * (tau (eBasis l) (wUnit (eBasis k) : B) * (wUnit (eBasis l) : B)) ^ 2 := by ring
      _ = tB ^ 2 * (wUnit (eBasis k + eBasis l) : B) ^ 2 := by rw [hcoc]
  have had_smul : ∀ (c : ℂ) (f : Smash), adT (c • f) = c • adT f := fun c f =>
    Smash.ext fun ν => by
      simp only [adT_coeff, smul_toFinsupp, Finsupp.coe_smul, Pi.smul_apply, mul_smul_comm]
  have had_t : adT tS = tS := adT_bEmb tB
  have hexp : ∀ k l : Fin 3,
      adT (xS k - lamVal k • tS) * (xS l - lamVal l • tS) =
        single (eBasis k + eBasis l) (tB ^ 2 * (wUnit (eBasis k + eBasis l) : B) ^ 2)
        - lamVal l • (tS * xS k) - lamVal k • (tS * xS l)
        + (lamVal k * lamVal l) • (tS * tS) := by
    intro k l
    have hsub1 : adT (xS k - lamVal k • tS) = adT (xS k) - lamVal k • tS := by
      rw [map_sub, had_smul, had_t]
    rw [hsub1, sub_mul, mul_sub, mul_sub, hxx]
    have h1 : adT (xS k) * (lamVal l • tS) = lamVal l • (tS * xS k) := by
      rw [mul_smul_comm, adT_mul_tS]
    have h2 : (lamVal k • tS) * xS l = lamVal k • (tS * xS l) := smul_mul_assoc _ _ _
    have h3 : (lamVal k • tS) * (lamVal l • tS) = (lamVal k * lamVal l) • (tS * tS) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [h1, h2, h3]
    abel
  rw [hexp i j, hexp j i, add_comm (eBasis i) (eBasis j), mul_comm (lamVal i) (lamVal j)]
  abel

end Smash

end JacobsonRefute.Main
