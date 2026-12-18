import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.Smash

/-!
Subalgebra A ⊆ Smash, Noetherianity via 3-step SkewPoly tower, ideal 𝔫A,
Ore localization T = A_𝔫, principal symbol map, and Lemma 6.1
(Sections 4 and 6 of Jason Fang and Jason Bell, arXiv:2612.17947).
-/

namespace JacobsonRefute.Main

open JacobsonRefute.Helpers
open JacobsonRefute.Alg
open JacobsonRefute.Borel

/-- Total degree |ν| = ν_0 + ν_1 + ν_2 for ν ∈ ℕ³ inside ℤ³. -/
def degNat (ν : HGrp) : ℕ := ∑ j : Fin 3, (ν j).toNat

lemma degNat_zero : degNat 0 = 0 := by simp [degNat]

lemma degNat_add {μ ν : HGrp} (hμ : ∀ j, 0 ≤ μ j) (hν : ∀ j, 0 ≤ ν j) :
    degNat (μ + ν) = degNat μ + degNat ν := by
  simp only [degNat, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ => Int.toNat_add (hμ j) (hν j)

lemma degNat_eBasis (j : Fin 3) : degNat (eBasis j) = 1 := by
  unfold degNat eBasis
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact False.elim (h (Finset.mem_univ j))

/-- The subalgebra A = ⊕_{ν ∈ ℕ³} u^ν t^{|ν|} B of Smash. -/
noncomputable def ASub : Subalgebra ℂ Smash :=
  { carrier := { f : Smash | ∀ ν : HGrp, f.toFinsupp ν ≠ 0 →
      (∀ j, 0 ≤ ν j) ∧ tB ^ degNat ν ∣ f.toFinsupp ν }
    mul_mem' := by
      intro f g hf hg ρ hρ
      rw [Smash.coeff_mul_eq] at hρ
      have hex : ∃ μ ∈ f.toFinsupp.support, ∃ ν ∈ g.toFinsupp.support, μ + ν = ρ := by
        by_contra hall
        apply hρ
        refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν hν => ?_
        have hne : μ + ν ≠ ρ := fun heq => hall ⟨μ, hμ, ν, hν, heq⟩
        simp [hne]
      rcases hex with ⟨μ₀, hμ₀, ν₀, hν₀, hadd₀⟩
      have hnonneg : ∀ j, 0 ≤ ρ j := fun j => by
        rw [← hadd₀]
        exact add_nonneg ((hf μ₀ (Finsupp.mem_support_iff.mp hμ₀)).1 j)
          ((hg ν₀ (Finsupp.mem_support_iff.mp hν₀)).1 j)
      refine ⟨hnonneg, ?_⟩
      rw [Smash.coeff_mul_eq]
      refine Finset.dvd_sum fun μ hμ => Finset.dvd_sum fun ν hν => ?_
      split_ifs with heq
      · have hμ' := hf μ (Finsupp.mem_support_iff.mp hμ)
        have hν' := hg ν (Finsupp.mem_support_iff.mp hν)
        rw [← heq, degNat_add hμ'.1 hν'.1, pow_add]
        exact mul_dvd_mul (tB_pow_dvd_tau ν (degNat μ) hμ'.2) hν'.2
      · exact dvd_zero _
    , add_mem' := by
      intro f g hf hg ν hν
      by_cases hf0 : f.toFinsupp ν = 0
      · have hg0 : g.toFinsupp ν ≠ 0 := fun h => hν (by simp [hf0, h])
        simpa [hf0] using hg ν hg0
      · by_cases hg0 : g.toFinsupp ν = 0
        · simpa [hg0] using hf ν hf0
        · exact ⟨(hf ν hf0).1, dvd_add (hf ν hf0).2 (hg ν hg0).2⟩
    algebraMap_mem' := fun c ν hν => by
      have h0 : ν = 0 := by
        by_contra hne
        apply hν
        change (Finsupp.single (0 : HGrp) (algebraMap ℂ B c)) ν = 0
        exact Finsupp.single_eq_of_ne hne
      subst h0
      exact ⟨fun _ => le_rfl, by simp [degNat_zero]⟩ }

noncomputable abbrev RingA : Type := ASub

noncomputable def bA : B →+* RingA where
  toFun b := ⟨Smash.bEmb b, fun ν hν => by
    have h0 : ν = 0 := by
      by_contra hne
      apply hν
      change (Finsupp.single (0 : HGrp) b) ν = 0
      exact Finsupp.single_eq_of_ne hne
    subst h0
    exact ⟨fun _ => le_rfl, by simp [degNat_zero]⟩⟩
  map_one' := Subtype.ext (map_one Smash.bEmb)
  map_mul' b c := Subtype.ext (map_mul Smash.bEmb b c)
  map_zero' := Subtype.ext (map_zero Smash.bEmb)
  map_add' b c := Subtype.ext (map_add Smash.bEmb b c)

lemma bA_injective : Function.Injective bA := fun _ _ h =>
  Smash.bEmb_injective (congr_arg Subtype.val h)

noncomputable def tA : RingA := bA tB

noncomputable def xA (j : Fin 3) : RingA :=
  ⟨Smash.xS j, fun ν hν => by
    rw [Smash.xS_eq_single] at hν ⊢
    have h0 : ν = eBasis j := by
      by_contra hne
      exact hν (Finsupp.single_eq_of_ne hne)
    subst h0
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi; simp [eBasis]
      · simp [eBasis, Pi.single_eq_of_ne hi]
    · simp only [Smash.single_toFinsupp, Finsupp.single_eq_same, degNat_eBasis, pow_one, tau_tB_eq]
      exact dvd_mul_right tB _⟩

lemma adT_mem_A {f : Smash} (hf : f ∈ ASub) : Smash.adT f ∈ ASub := by
  intro ν hν
  rw [Smash.adT_coeff] at hν ⊢
  have hf0 : f.toFinsupp ν ≠ 0 := right_ne_zero_of_mul hν
  exact ⟨(hf ν hf0).1, dvd_mul_of_dvd_right (hf ν hf0).2 _⟩

lemma adT_symm_mem_A {f : Smash} (hf : f ∈ ASub) : Smash.adT.symm f ∈ ASub := by
  intro ν hν
  rw [Smash.adT_symm_coeff] at hν ⊢
  have hf0 : f.toFinsupp ν ≠ 0 := right_ne_zero_of_mul hν
  exact ⟨(hf ν hf0).1, dvd_mul_of_dvd_right (hf ν hf0).2 _⟩

lemma psi_mem_A (j : Fin 3) {f : Smash} (hf : f ∈ ASub) : Smash.psi j f ∈ ASub := by
  intro ν hν
  rw [Smash.psi_coeff] at hν ⊢
  have h1 : (1 - algebraMap ℂ B (cOf ν) * tB) * f.toFinsupp ν ≠ 0 :=
    fun h => hν (by rw [h, map_zero])
  have hf0 : f.toFinsupp ν ≠ 0 := right_ne_zero_of_mul h1
  exact ⟨(hf ν hf0).1, tB_pow_dvd_tau (eBasis j) (degNat ν) (dvd_mul_of_dvd_right (hf ν hf0).2 _)⟩

lemma psi_symm_mem_A (j : Fin 3) {f : Smash} (hf : f ∈ ASub) :
    (Smash.psi j).symm f ∈ ASub := by
  have heq : (Smash.psi j).symm f = Smash.adT ((Smash.adUInv j).symm f) := rfl
  rw [heq]
  apply adT_mem_A
  intro ν hν
  change tau (-eBasis j) (f.toFinsupp ν) ≠ 0 at hν
  have hf0 : f.toFinsupp ν ≠ 0 := fun h => hν (by rw [h, map_zero])
  exact ⟨(hf ν hf0).1, tB_pow_dvd_tau (-eBasis j) (degNat ν) (hf ν hf0).2⟩

lemma iotaS_mem_A {f : Smash} (hf : f ∈ ASub) :
    MulOpposite.unop (Smash.iotaS f) ∈ ASub := by
  intro ν hν
  rw [Smash.iotaS_coeff] at hν ⊢
  have hf0 : f.toFinsupp ν ≠ 0 := fun h => hν (by simp [h])
  refine ⟨(hf ν hf0).1, ?_⟩
  rw [Algebra.smul_def]
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (tB_pow_dvd_tau ν (degNat ν) (tB_pow_dvd_epsB (degNat ν) (hf ν hf0).2)) _) _

lemma iotaS_symm_mem_A {f : Smash} (hf : f ∈ ASub) :
    Smash.iotaS.symm (MulOpposite.op f) ∈ ASub := by
  have h1 : Smash.iotaS.symm (MulOpposite.op f) =
      Smash.iota0Fun (Smash.chiEquiv.symm (Smash.adT.symm f)) := rfl
  rw [h1]
  intro ν hν
  rw [Smash.iota0Fun_coeff] at hν ⊢
  have hchi : (Smash.chiEquiv.symm (Smash.adT.symm f)).toFinsupp ν =
      Smash.chiScale (-ν) • (Smash.adT.symm f).toFinsupp ν :=
    Smash.coeff_sum_single_smul (Smash.adT.symm f) (fun ρ => Smash.chiScale (-ρ)) ν
  rw [hchi, Smash.adT_symm_coeff] at hν ⊢
  have hf0 : f.toFinsupp ν ≠ 0 := fun h => hν (by simp [h])
  refine ⟨(hf ν hf0).1, ?_⟩
  rw [Algebra.smul_def]
  exact tB_pow_dvd_tau ν (degNat ν)
    (tB_pow_dvd_epsB (degNat ν) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hf ν hf0).2 _) _))

noncomputable def restrictEquivA (e : Smash ≃+* Smash)
    (h1 : ∀ {f}, f ∈ ASub → e f ∈ ASub)
    (h2 : ∀ {f}, f ∈ ASub → e.symm f ∈ ASub) : RingA ≃+* RingA where
  toFun a := ⟨e a.1, h1 a.2⟩
  invFun a := ⟨e.symm a.1, h2 a.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv a := Subtype.ext (e.apply_symm_apply a.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)

/-- The four normal generators q_0 = t, q_1 = x_0, q_2 = x_1, q_3 = x_2 of 𝔫 in RingA. -/
noncomputable def qA : Fin 4 → RingA
  | ⟨0, _⟩ => tA
  | ⟨1, _⟩ => xA 0
  | ⟨2, _⟩ => xA 1
  | ⟨3, _⟩ => xA 2

/-- Their conjugation automorphisms on RingA: a * qA i = qA i * sigmaA i a. -/
noncomputable def sigmaA : Fin 4 → (RingA ≃+* RingA)
  | ⟨0, _⟩ => restrictEquivA Smash.adT.symm adT_symm_mem_A adT_mem_A
  | ⟨1, _⟩ => restrictEquivA (Smash.psi 0) (psi_mem_A 0) (psi_symm_mem_A 0)
  | ⟨2, _⟩ => restrictEquivA (Smash.psi 1) (psi_mem_A 1) (psi_symm_mem_A 1)
  | ⟨3, _⟩ => restrictEquivA (Smash.psi 2) (psi_mem_A 2) (psi_symm_mem_A 2)

lemma hnormA (i : Fin 4) (a : RingA) : a * qA i = qA i * sigmaA i a := by
  fin_cases i
  · exact Subtype.ext (Smash.mul_tS_eq a.1)
  · exact Subtype.ext (Smash.mul_xS_eq a.1 0)
  · exact Subtype.ext (Smash.mul_xS_eq a.1 1)
  · exact Subtype.ext (Smash.mul_xS_eq a.1 2)

lemma hunitA (i j : Fin 4) : ∃ u : RingAˣ, sigmaA j (qA i) = qA i * (u : RingA) := by
  fin_cases j <;> fin_cases i
  · refine ⟨1, Subtype.ext ?_⟩
    change Smash.adT.symm (Smash.bEmb tB) = Smash.bEmb tB * 1
    rw [mul_one]
    exact Smash.adT_symm_bEmb tB
  · let u : RingAˣ := Units.map bA.toMonoidHom (isUnit_one_sub_c_tB (aVal 0)).unit
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.adT_symm_xS 0
  · let u : RingAˣ := Units.map bA.toMonoidHom (isUnit_one_sub_c_tB (aVal 1)).unit
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.adT_symm_xS 1
  · let u : RingAˣ := Units.map bA.toMonoidHom (isUnit_one_sub_c_tB (aVal 2)).unit
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.adT_symm_xS 2
  · let u : RingAˣ := Units.map bA.toMonoidHom (wUnit (eBasis 0))
    refine ⟨u, Subtype.ext ?_⟩
    change Smash.psi 0 (Smash.bEmb tB) = Smash.bEmb tB * Smash.bEmb (wUnit (eBasis 0) : B)
    rw [Smash.psi_bEmb, ← map_mul, tau_tB_eq]
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 0)).unit * wUnit (eBasis 0))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 0 0
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 1)).unit * wUnit (eBasis 0))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 1 0
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 2)).unit * wUnit (eBasis 0))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 2 0
  · let u : RingAˣ := Units.map bA.toMonoidHom (wUnit (eBasis 1))
    refine ⟨u, Subtype.ext ?_⟩
    change Smash.psi 1 (Smash.bEmb tB) = Smash.bEmb tB * Smash.bEmb (wUnit (eBasis 1) : B)
    rw [Smash.psi_bEmb, ← map_mul, tau_tB_eq]
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 0)).unit * wUnit (eBasis 1))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 0 1
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 1)).unit * wUnit (eBasis 1))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 1 1
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 2)).unit * wUnit (eBasis 1))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 2 1
  · let u : RingAˣ := Units.map bA.toMonoidHom (wUnit (eBasis 2))
    refine ⟨u, Subtype.ext ?_⟩
    change Smash.psi 2 (Smash.bEmb tB) = Smash.bEmb tB * Smash.bEmb (wUnit (eBasis 2) : B)
    rw [Smash.psi_bEmb, ← map_mul, tau_tB_eq]
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 0)).unit * wUnit (eBasis 2))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 0 2
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 1)).unit * wUnit (eBasis 2))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 1 2
  · let u : RingAˣ := Units.map bA.toMonoidHom
      ((isUnit_one_sub_c_tB (aVal 2)).unit * wUnit (eBasis 2))
    refine ⟨u, Subtype.ext ?_⟩
    simpa [qA, sigmaA, restrictEquivA, xA, u, bA, IsUnit.unit_spec] using Smash.psi_xS 2 2

/-- The anti-automorphism iotaA on RingA. -/
noncomputable def iotaA : RingA ≃+* RingAᵐᵒᵖ where
  toFun a := MulOpposite.op ⟨MulOpposite.unop (Smash.iotaS a.1), iotaS_mem_A a.2⟩
  invFun a := ⟨Smash.iotaS.symm (MulOpposite.op (MulOpposite.unop a).1),
    iotaS_symm_mem_A (MulOpposite.unop a).2⟩
  left_inv a := Subtype.ext (by simp)
  right_inv a := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    have h := Smash.iotaS.apply_symm_apply (MulOpposite.op (MulOpposite.unop a).1)
    exact congr_arg MulOpposite.unop h
  map_mul' a b := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    exact congr_arg MulOpposite.unop (map_mul Smash.iotaS a.1 b.1)
  map_add' a b := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    exact congr_arg MulOpposite.unop (map_add Smash.iotaS a.1 b.1)

lemma xS_pow_single (j : Fin 3) (n : ℕ) :
    ∃ u : Bˣ, Smash.xS j ^ n = Smash.single (n • eBasis j) (tB ^ n * (u : B)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [pow_zero, zero_smul, Units.val_one, mul_one]
    rfl
  | succ n ih =>
    rcases ih with ⟨u, hu⟩
    rw [pow_succ, hu, Smash.xS_eq_single, Smash.single_mul_single]
    rw [map_mul, map_pow, tau_tB_eq, mul_pow]
    let v : Bˣ := (wUnit (eBasis j)) ^ n * Units.map (tau (eBasis j)).toRingHom.toMonoidHom u *
      wUnit (eBasis j)
    refine ⟨v, ?_⟩
    congr 1
    · rw [succ_nsmul]
    · have hv : (v : B) = (wUnit (eBasis j) : B) ^ n * tau (eBasis j) (u : B) * (wUnit (eBasis j) : B) := rfl
      rw [hv, pow_succ]
      ring

lemma ordered_xS_monomial (n0 n1 n2 : ℕ) :
    ∃ u : Bˣ,
      Smash.xS 0 ^ n0 * Smash.xS 1 ^ n1 * Smash.xS 2 ^ n2 =
        Smash.single (![(n0 : ℤ), (n1 : ℤ), (n2 : ℤ)]) (tB ^ (n0 + n1 + n2) * (u : B)) := by
  rcases xS_pow_single 0 n0 with ⟨u0, h0⟩
  rcases xS_pow_single 1 n1 with ⟨u1, h1⟩
  rcases xS_pow_single 2 n2 with ⟨u2, h2⟩
  rw [h0, h1, h2, Smash.single_mul_single, Smash.single_mul_single]
  have hvec : n0 • eBasis 0 + n1 • eBasis 1 + n2 • eBasis 2 =
      ![(n0 : ℤ), (n1 : ℤ), (n2 : ℤ)] := by
    funext i
    fin_cases i <;> simp [eBasis]
  rw [hvec]
  let w0 : Bˣ := wUnit (n1 • eBasis 1) ^ n0 *
    Units.map (tau (n1 • eBasis 1)).toRingHom.toMonoidHom u0
  have he1 : tau (n1 • eBasis 1) (tB ^ n0 * (u0 : B)) = tB ^ n0 * (w0 : B) := by
    have hw0 : (w0 : B) = (wUnit (n1 • eBasis 1) : B) ^ n0 * tau (n1 • eBasis 1) (u0 : B) := rfl
    rw [hw0, map_mul, map_pow, tau_tB_eq, mul_pow]
    ring
  rw [he1]
  set v01 : Bˣ := w0 * u1
  have hmul01 : tB ^ n0 * (w0 : B) * (tB ^ n1 * (u1 : B)) =
      tB ^ (n0 + n1) * (v01 : B) := by
    have hv01 : (v01 : B) = (w0 : B) * (u1 : B) := rfl
    rw [hv01, pow_add]; ring
  rw [hmul01, map_mul, map_pow, tau_tB_eq, mul_pow]
  let v : Bˣ := wUnit (n2 • eBasis 2) ^ (n0 + n1) *
    Units.map (tau (n2 • eBasis 2)).toRingHom.toMonoidHom v01 * u2
  refine ⟨v, ?_⟩
  congr 1
  have hv : (v : B) = (wUnit (n2 • eBasis 2) : B) ^ (n0 + n1) *
      tau (n2 • eBasis 2) (v01 : B) * (u2 : B) := rfl
  rw [hv, pow_add]
  ring

/-! ### Left and right Noetherianity of RingA via 3-step SkewPoly tower -/

private noncomputable def ASub0 : Subring RingA :=
  { carrier := { a : RingA | ∀ ν : HGrp, a.1.toFinsupp ν ≠ 0 → ν = 0 }
    mul_mem' := fun {a b} ha hb ν hν => by
      rw [Subalgebra.coe_mul, Smash.coeff_mul_eq] at hν
      by_contra hne
      apply hν
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ρ hρ => ?_
      have h1 := ha μ (Finsupp.mem_support_iff.mp hμ)
      have h2 := hb ρ (Finsupp.mem_support_iff.mp hρ)
      subst h1; subst h2
      simp [Ne.symm hne]
    one_mem' := fun ν hν => by
      by_contra hne
      apply hν
      change (Finsupp.single (0 : HGrp) (1 : B)) ν = 0
      exact Finsupp.single_eq_of_ne hne
    , add_mem' := fun {a b} ha hb ν hν => by
      by_cases ha0 : a.1.toFinsupp ν = 0
      · exact hb ν (fun h => hν (by simp [ha0, h]))
      · exact ha ν ha0
    zero_mem' := fun _ h => False.elim (h rfl)
    neg_mem' := fun {a} ha ν hν => ha ν (by simpa using hν) }

private noncomputable def ASub1 : Subring RingA :=
  { carrier := { a : RingA | ∀ ν : HGrp, a.1.toFinsupp ν ≠ 0 → ν 1 = 0 ∧ ν 2 = 0 }
    mul_mem' := fun {a b} ha hb ν hν => by
      rw [Subalgebra.coe_mul, Smash.coeff_mul_eq] at hν
      have hex : ∃ μ ∈ a.1.toFinsupp.support, ∃ ρ ∈ b.1.toFinsupp.support, μ + ρ = ν := by
        by_contra hall; apply hν
        exact Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ρ hρ =>
          by simp [show μ + ρ ≠ ν from fun h => hall ⟨μ, hμ, ρ, hρ, h⟩]
      rcases hex with ⟨μ, hμ, ρ, hρ, rfl⟩
      have h1 := ha μ (Finsupp.mem_support_iff.mp hμ)
      have h2 := hb ρ (Finsupp.mem_support_iff.mp hρ)
      exact ⟨by simp [h1.1, h2.1], by simp [h1.2, h2.2]⟩
    one_mem' := fun ν hν => by
      have h0 : ν = 0 := by
        by_contra hne; apply hν
        change (Finsupp.single (0 : HGrp) (1 : B)) ν = 0
        exact Finsupp.single_eq_of_ne hne
      subst h0; exact ⟨rfl, rfl⟩
    , add_mem' := fun {a b} ha hb ν hν => by
      by_cases ha0 : a.1.toFinsupp ν = 0
      · exact hb ν (fun h => hν (by simp [ha0, h]))
      · exact ha ν ha0
    zero_mem' := fun _ h => False.elim (h rfl)
    neg_mem' := fun {a} ha ν hν => ha ν (by simpa using hν) }

private noncomputable def ASub2 : Subring RingA :=
  { carrier := { a : RingA | ∀ ν : HGrp, a.1.toFinsupp ν ≠ 0 → ν 2 = 0 }
    mul_mem' := fun {a b} ha hb ν hν => by
      rw [Subalgebra.coe_mul, Smash.coeff_mul_eq] at hν
      have hex : ∃ μ ∈ a.1.toFinsupp.support, ∃ ρ ∈ b.1.toFinsupp.support, μ + ρ = ν := by
        by_contra hall; apply hν
        exact Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ρ hρ =>
          by simp [show μ + ρ ≠ ν from fun h => hall ⟨μ, hμ, ρ, hρ, h⟩]
      rcases hex with ⟨μ, hμ, ρ, hρ, rfl⟩
      have h1 := ha μ (Finsupp.mem_support_iff.mp hμ)
      have h2 := hb ρ (Finsupp.mem_support_iff.mp hρ)
      simp [h1, h2]
    one_mem' := fun ν hν => by
      have h0 : ν = 0 := by
        by_contra hne; apply hν
        change (Finsupp.single (0 : HGrp) (1 : B)) ν = 0
        exact Finsupp.single_eq_of_ne hne
      subst h0; rfl
    , add_mem' := fun {a b} ha hb ν hν => by
      by_cases ha0 : a.1.toFinsupp ν = 0
      · exact hb ν (fun h => hν (by simp [ha0, h]))
      · exact ha ν ha0
    zero_mem' := fun _ h => False.elim (h rfl)
    neg_mem' := fun {a} ha ν hν => ha ν (by simpa using hν) }

private lemma ASub0_noeth : IsNoetherianRing ASub0 ∧ IsNoetherian ASub0ᵐᵒᵖ ASub0 := by
  let f : B →+* ASub0 :=
    { toFun := fun b => ⟨bA b, fun ν hν => by
        by_contra hne; apply hν
        change (Finsupp.single (0 : HGrp) b) ν = 0
        exact Finsupp.single_eq_of_ne hne⟩
      map_one' := Subtype.ext (map_one bA)
      map_mul' := fun b c => Subtype.ext (map_mul bA b c)
      map_zero' := Subtype.ext (map_zero bA)
      map_add' := fun b c => Subtype.ext (map_add bA b c) }
  have hsurj : Function.Surjective f := fun ⟨a, ha⟩ => by
    refine ⟨a.1.toFinsupp 0, Subtype.ext (Subtype.ext (Smash.ext fun ν => ?_))⟩
    by_cases h0 : ν = 0
    · subst h0; simp [f, bA, Smash.bEmb]
    · have hzero : a.1.toFinsupp ν = 0 := by
        by_contra hne; exact h0 (ha ν hne)
      rw [hzero]
      change (Finsupp.single (0 : HGrp) (a.1.toFinsupp 0)) ν = 0
      exact Finsupp.single_eq_of_ne h0
  have : IsNoetherianRing B := B_isNoetherianRing
  have : IsNoetherian Bᵐᵒᵖ B := by
    rw [isNoetherian_op_iff_isNoetherianRing_op]
    let eop : B →+* Bᵐᵒᵖ :=
      { toFun := MulOpposite.op
        map_one' := rfl
        map_mul' := fun x y => by rw [← MulOpposite.op_mul, mul_comm]
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact JacobsonRefute.Alg.isNoetherianRing_of_surjective eop MulOpposite.op_surjective
  exact ⟨JacobsonRefute.Alg.isNoetherianRing_of_surjective f hsurj,
    JacobsonRefute.Alg.isNoetherian_op_of_surjective f hsurj⟩

private lemma sigmaA_preserves_supp (j : Fin 3) (a : RingA) (ν : HGrp) :
    ((sigmaA j.succ a).1.toFinsupp ν ≠ 0) ↔ (a.1.toFinsupp ν ≠ 0) := by
  have hcoeff : (sigmaA j.succ a).1.toFinsupp ν =
      tau (eBasis j) ((1 - algebraMap ℂ B (cOf ν) * tB) * a.1.toFinsupp ν) := by
    fin_cases j <;> exact Smash.psi_coeff _ a.1 ν
  rw [hcoeff]
  constructor
  · intro h ha; exact h (by simp [ha])
  · intro ha h
    have h1 : (1 - algebraMap ℂ B (cOf ν) * tB) * a.1.toFinsupp ν = 0 :=
      (tau (eBasis j)).injective (h.trans (map_zero _).symm)
    have h2 : a.1.toFinsupp ν = 0 := by
      have := congr_arg (fun z : B => (wUnit ν : B) * z) h1
      rw [← mul_assoc, wUnit_mul_one_sub, one_mul, mul_zero] at this
      exact this
    exact ha h2

private lemma sigmaA_symm_preserves_supp (j : Fin 3) (a : RingA) (ν : HGrp) :
    (((sigmaA j.succ).symm a).1.toFinsupp ν ≠ 0) ↔ (a.1.toFinsupp ν ≠ 0) := by
  have := sigmaA_preserves_supp j ((sigmaA j.succ).symm a) ν
  simpa using this.symm

private lemma ASub1_noeth : IsNoetherianRing ASub1 ∧ IsNoetherian ASub1ᵐᵒᵖ ASub1 := by
  have h0 := ASub0_noeth
  have : IsNoetherianRing ASub0 := h0.1
  have : IsNoetherian ASub0ᵐᵒᵖ ASub0 := h0.2
  let e1 : ASub0 ≃+* ASub0 :=
    { toFun := fun a => ⟨sigmaA 1 a.1, fun ν hν => a.2 ν ((sigmaA_preserves_supp 0 a.1 ν).mp hν)⟩
      invFun := fun a => ⟨(sigmaA 1).symm a.1, fun ν hν =>
        a.2 ν ((sigmaA_symm_preserves_supp 0 a.1 ν).mp hν)⟩
      left_inv := fun a => Subtype.ext ((sigmaA 1).symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext ((sigmaA 1).apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul (sigmaA 1) a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add (sigmaA 1) a.1 b.1) }
  let x1 : ASub1 := ⟨xA 0, fun ν hν => by
    change (Smash.xS 0).toFinsupp ν ≠ 0 at hν
    rw [Smash.xS_eq_single] at hν
    have h : ν = eBasis 0 := by
      by_contra hne; exact hν (Finsupp.single_eq_of_ne hne)
    subst h; simp [eBasis]⟩
  let incl01 : ASub0 →+* ASub1 :=
    { toFun := fun a => ⟨a.1, fun ν hν => by have h := a.2 ν hν; subst h; exact ⟨rfl, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ1 : SkewPoly ASub0 e1 →+* ASub1 :=
    SkewPoly.lift incl01 x1 (fun c => Subtype.ext (hnormA 1 c.1))
  have hsurj1 : Function.Surjective φ1 := by
    rintro ⟨a, ha⟩
    have hmem_single : ∀ ν ∈ a.1.toFinsupp.support,
        ∃ p : SkewPoly ASub0 e1, (φ1 p).1.1 = Smash.single ν (a.1.toFinsupp ν) := by
      intro ν hν
      have hne : a.1.toFinsupp ν ≠ 0 := Finsupp.mem_support_iff.mp hν
      have h0' := ha ν hne
      have hnn := (a.2 ν hne).1
      have hdvd := (a.2 ν hne).2
      let m0 : ℕ := (ν 0).toNat
      have hνeq : m0 • eBasis 0 = ν := by
        funext i
        fin_cases i
        · simp [m0, eBasis, Int.toNat_of_nonneg (hnn 0)]
        · simp [eBasis, h0'.1]
        · simp [eBasis, h0'.2]
      have hdeg : degNat ν = m0 := by
        unfold degNat; rw [Fin.sum_univ_three]; simp [m0, h0'.1, h0'.2]
      rw [hdeg] at hdvd
      rcases hdvd with ⟨q, hq⟩
      rcases xS_pow_single 0 m0 with ⟨u, hu⟩
      rw [hνeq] at hu
      let b0 : B := (u⁻¹ : Bˣ) * q
      let c0 : ASub0 := ⟨bA b0, fun ρ hρ => by
        by_contra hne'; apply hρ
        change (Finsupp.single (0 : HGrp) b0) ρ = 0
        exact Finsupp.single_eq_of_ne hne'⟩
      refine ⟨SkewPoly.X ^ m0 * SkewPoly.C c0, ?_⟩
      rw [map_mul, map_pow, SkewPoly.lift_X, SkewPoly.lift_C]
      change Smash.xS 0 ^ m0 * Smash.bEmb b0 = Smash.single ν (a.1.toFinsupp ν)
      rw [hu, hq]
      change Smash.single ν (tB ^ m0 * (u : B)) * Smash.single 0 ((u⁻¹ : Bˣ) * q) = _
      rw [Smash.single_mul_single, add_zero, tau_zero_apply]
      congr 1
      calc tB ^ m0 * (u : B) * ((u⁻¹ : Bˣ) * q)
          = tB ^ m0 * ((u : B) * (u⁻¹ : Bˣ)) * q := by ring
        _ = tB ^ m0 * q := by rw [Units.mul_inv, mul_one]
    choose pfun hpfun using hmem_single
    refine ⟨∑ ν ∈ a.1.toFinsupp.support.attach, pfun ν.1 ν.2, Subtype.ext (Subtype.ext ?_)⟩
    let eval1 : SkewPoly ASub0 e1 →+* Smash := ASub.val.toRingHom.comp (ASub1.subtype.comp φ1)
    change eval1 (∑ ν ∈ a.1.toFinsupp.support.attach, pfun ν.1 ν.2) = a.1
    rw [map_sum]
    conv_rhs => rw [Smash.sum_single a.1]
    rw [← Finset.sum_attach a.1.toFinsupp.support]
    exact Finset.sum_congr rfl fun ν _ => hpfun ν.1 ν.2
  have : IsNoetherianRing (SkewPoly ASub0 e1) := SkewPoly.isNoetherianRing
  have : IsNoetherian (SkewPoly ASub0 e1)ᵐᵒᵖ (SkewPoly ASub0 e1) := SkewPoly.isNoetherian_op
  exact ⟨JacobsonRefute.Alg.isNoetherianRing_of_surjective φ1 hsurj1,
    JacobsonRefute.Alg.isNoetherian_op_of_surjective φ1 hsurj1⟩

private lemma ASub2_noeth : IsNoetherianRing ASub2 ∧ IsNoetherian ASub2ᵐᵒᵖ ASub2 := by
  have h1 := ASub1_noeth
  have : IsNoetherianRing ASub1 := h1.1
  have : IsNoetherian ASub1ᵐᵒᵖ ASub1 := h1.2
  let e2 : ASub1 ≃+* ASub1 :=
    { toFun := fun a => ⟨sigmaA 2 a.1, fun ν hν => a.2 ν ((sigmaA_preserves_supp 1 a.1 ν).mp hν)⟩
      invFun := fun a => ⟨(sigmaA 2).symm a.1, fun ν hν =>
        a.2 ν ((sigmaA_symm_preserves_supp 1 a.1 ν).mp hν)⟩
      left_inv := fun a => Subtype.ext ((sigmaA 2).symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext ((sigmaA 2).apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul (sigmaA 2) a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add (sigmaA 2) a.1 b.1) }
  let x2 : ASub2 := ⟨xA 1, fun ν hν => by
    change (Smash.xS 1).toFinsupp ν ≠ 0 at hν
    rw [Smash.xS_eq_single] at hν
    have h : ν = eBasis 1 := by
      by_contra hne; exact hν (Finsupp.single_eq_of_ne hne)
    subst h; simp [eBasis]⟩
  let incl12 : ASub1 →+* ASub2 :=
    { toFun := fun a => ⟨a.1, fun ν hν => (a.2 ν hν).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ2 : SkewPoly ASub1 e2 →+* ASub2 :=
    SkewPoly.lift incl12 x2 (fun c => Subtype.ext (hnormA 2 c.1))
  have hsurj2 : Function.Surjective φ2 := by
    rintro ⟨a, ha⟩
    have hmem_single : ∀ ν ∈ a.1.toFinsupp.support,
        ∃ p : SkewPoly ASub1 e2, (φ2 p).1.1 = Smash.single ν (a.1.toFinsupp ν) := by
      intro ν hν
      have hne : a.1.toFinsupp ν ≠ 0 := Finsupp.mem_support_iff.mp hν
      have h2 := ha ν hne
      have hnn := (a.2 ν hne).1
      have hdvd := (a.2 ν hne).2
      let m0 : ℕ := (ν 0).toNat
      let m1 : ℕ := (ν 1).toNat
      have hdeg : degNat ν = m0 + m1 := by
        unfold degNat; rw [Fin.sum_univ_three]; simp [m0, m1, h2]
      rw [hdeg] at hdvd
      rcases hdvd with ⟨q, hq⟩
      rcases ordered_xS_monomial m0 m1 0 with ⟨u, hu⟩
      simp only [pow_zero, mul_one, add_zero, Nat.cast_zero] at hu
      have hvec : ![(m0 : ℤ), (m1 : ℤ), 0] = ν := by
        funext i; fin_cases i
        · exact Int.toNat_of_nonneg (hnn 0)
        · exact Int.toNat_of_nonneg (hnn 1)
        · exact h2.symm
      rw [hvec] at hu
      let a_l : ASub1 := ⟨xA 0 ^ m0, fun ρ hρ => by
        change (Smash.xS 0 ^ m0).toFinsupp ρ ≠ 0 at hρ
        rcases xS_pow_single 0 m0 with ⟨u', hu'⟩
        rw [hu'] at hρ
        have hρe : ρ = m0 • eBasis 0 := by
          by_contra hne'; exact hρ (Finsupp.single_eq_of_ne hne')
        subst hρe; simp [eBasis]⟩
      let a_r : ASub1 := ⟨bA ((u⁻¹ : Bˣ) * q), fun ρ hρ => by
        have hρ0 : ρ = 0 := by
          by_contra hne'; apply hρ
          change (Finsupp.single (0 : HGrp) _) ρ = 0
          exact Finsupp.single_eq_of_ne hne'
        subst hρ0; exact ⟨rfl, rfl⟩⟩
      refine ⟨SkewPoly.C a_l * SkewPoly.X ^ m1 * SkewPoly.C a_r, ?_⟩
      rw [map_mul, map_mul, map_pow, SkewPoly.lift_C, SkewPoly.lift_X, SkewPoly.lift_C]
      change Smash.xS 0 ^ m0 * Smash.xS 1 ^ m1 * Smash.bEmb ((u⁻¹ : Bˣ) * q) =
        Smash.single ν (a.1.toFinsupp ν)
      rw [hu, hq]
      change Smash.single ν (tB ^ (m0 + m1) * (u : B)) * Smash.single 0 ((u⁻¹ : Bˣ) * q) = _
      rw [Smash.single_mul_single, add_zero, tau_zero_apply]
      congr 1
      calc tB ^ (m0 + m1) * (u : B) * ((u⁻¹ : Bˣ) * q)
          = tB ^ (m0 + m1) * ((u : B) * (u⁻¹ : Bˣ)) * q := by ring
        _ = tB ^ (m0 + m1) * q := by rw [Units.mul_inv, mul_one]
    choose pfun hpfun using hmem_single
    refine ⟨∑ ν ∈ a.1.toFinsupp.support.attach, pfun ν.1 ν.2, Subtype.ext (Subtype.ext ?_)⟩
    let eval2 : SkewPoly ASub1 e2 →+* Smash := ASub.val.toRingHom.comp (ASub2.subtype.comp φ2)
    change eval2 (∑ ν ∈ a.1.toFinsupp.support.attach, pfun ν.1 ν.2) = a.1
    rw [map_sum]
    conv_rhs => rw [Smash.sum_single a.1]
    rw [← Finset.sum_attach a.1.toFinsupp.support]
    exact Finset.sum_congr rfl fun ν _ => hpfun ν.1 ν.2
  have : IsNoetherianRing (SkewPoly ASub1 e2) := SkewPoly.isNoetherianRing
  have : IsNoetherian (SkewPoly ASub1 e2)ᵐᵒᵖ (SkewPoly ASub1 e2) := SkewPoly.isNoetherian_op
  exact ⟨JacobsonRefute.Alg.isNoetherianRing_of_surjective φ2 hsurj2,
    JacobsonRefute.Alg.isNoetherian_op_of_surjective φ2 hsurj2⟩

/-- RingA is left and right Noetherian (Lemma 4.1). -/
theorem A_isNoetherian : IsNoetherianRing RingA ∧ IsNoetherian RingAᵐᵒᵖ RingA := by
  have h2 := ASub2_noeth
  have : IsNoetherianRing ASub2 := h2.1
  have : IsNoetherian ASub2ᵐᵒᵖ ASub2 := h2.2
  let e3 : ASub2 ≃+* ASub2 :=
    { toFun := fun a => ⟨sigmaA 3 a.1, fun ν hν => a.2 ν ((sigmaA_preserves_supp 2 a.1 ν).mp hν)⟩
      invFun := fun a => ⟨(sigmaA 3).symm a.1, fun ν hν =>
        a.2 ν ((sigmaA_symm_preserves_supp 2 a.1 ν).mp hν)⟩
      left_inv := fun a => Subtype.ext ((sigmaA 3).symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext ((sigmaA 3).apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul (sigmaA 3) a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add (sigmaA 3) a.1 b.1) }
  have hcomm3 : ∀ c : ASub2, ASub2.subtype c * xA 2 = xA 2 * ASub2.subtype (e3 c) :=
    fun c => hnormA 3 c.1
  let φ3 : SkewPoly ASub2 e3 →+* RingA :=
    SkewPoly.lift ASub2.subtype (xA 2) hcomm3
  have hsurj3 : Function.Surjective φ3 := by
    intro a
    have hmem_single : ∀ ν ∈ a.1.toFinsupp.support,
        ∃ p : SkewPoly ASub2 e3, (φ3 p).1 = Smash.single ν (a.1.toFinsupp ν) := by
      intro ν hν
      have hne : a.1.toFinsupp ν ≠ 0 := Finsupp.mem_support_iff.mp hν
      have hnn := (a.2 ν hne).1
      have hdvd := (a.2 ν hne).2
      let m0 : ℕ := (ν 0).toNat
      let m1 : ℕ := (ν 1).toNat
      let m2 : ℕ := (ν 2).toNat
      have hdeg : degNat ν = m0 + m1 + m2 := by
        unfold degNat; rw [Fin.sum_univ_three]
      rw [hdeg] at hdvd
      rcases hdvd with ⟨q, hq⟩
      rcases ordered_xS_monomial m0 m1 m2 with ⟨u, hu⟩
      have hvec : ![(m0 : ℤ), (m1 : ℤ), (m2 : ℤ)] = ν := by
        funext i; fin_cases i
        · exact Int.toNat_of_nonneg (hnn 0)
        · exact Int.toNat_of_nonneg (hnn 1)
        · exact Int.toNat_of_nonneg (hnn 2)
      rw [hvec] at hu
      let a_l : ASub2 := ⟨xA 0 ^ m0 * xA 1 ^ m1, fun ρ hρ => by
        change (Smash.xS 0 ^ m0 * Smash.xS 1 ^ m1).toFinsupp ρ ≠ 0 at hρ
        rcases ordered_xS_monomial m0 m1 0 with ⟨u', hu'⟩
        simp only [pow_zero, mul_one, Nat.cast_zero] at hu'
        rw [hu'] at hρ
        have hρe : ρ = ![(m0 : ℤ), (m1 : ℤ), 0] := by
          by_contra hne'; exact hρ (Finsupp.single_eq_of_ne hne')
        subst hρe; rfl⟩
      let a_r : ASub2 := ⟨bA ((u⁻¹ : Bˣ) * q), fun ρ hρ => by
        have hρ0 : ρ = 0 := by
          by_contra hne'; apply hρ
          change (Finsupp.single (0 : HGrp) _) ρ = 0
          exact Finsupp.single_eq_of_ne hne'
        subst hρ0; rfl⟩
      refine ⟨SkewPoly.C a_l * SkewPoly.X ^ m2 * SkewPoly.C a_r, ?_⟩
      dsimp only [φ3]
      rw [map_mul, map_mul, map_pow, SkewPoly.lift_C, SkewPoly.lift_X, SkewPoly.lift_C]
      change Smash.xS 0 ^ m0 * Smash.xS 1 ^ m1 * Smash.xS 2 ^ m2 * Smash.bEmb ((u⁻¹ : Bˣ) * q) =
        Smash.single ν (a.1.toFinsupp ν)
      rw [hu, hq]
      change Smash.single ν (tB ^ (m0 + m1 + m2) * (u : B)) * Smash.single 0 ((u⁻¹ : Bˣ) * q) = _
      rw [Smash.single_mul_single, add_zero, tau_zero_apply]
      congr 1
      calc tB ^ (m0 + m1 + m2) * (u : B) * ((u⁻¹ : Bˣ) * q)
          = tB ^ (m0 + m1 + m2) * ((u : B) * (u⁻¹ : Bˣ)) * q := by ring
        _ = tB ^ (m0 + m1 + m2) * q := by rw [Units.mul_inv, mul_one]
    choose pfun hpfun using hmem_single
    refine ⟨∑ ν ∈ a.1.toFinsupp.support.attach, pfun ν.1 ν.2, Subtype.ext ?_⟩
    let eval3 : SkewPoly ASub2 e3 →+* Smash := ASub.val.toRingHom.comp φ3
    change eval3 (∑ ν ∈ a.1.toFinsupp.support.attach, pfun ν.1 ν.2) = a.1
    rw [map_sum]
    conv_rhs => rw [Smash.sum_single a.1]
    rw [← Finset.sum_attach a.1.toFinsupp.support]
    exact Finset.sum_congr rfl fun ν _ => hpfun ν.1 ν.2
  have : IsNoetherianRing (SkewPoly ASub2 e3) := SkewPoly.isNoetherianRing
  have : IsNoetherian (SkewPoly ASub2 e3)ᵐᵒᵖ (SkewPoly ASub2 e3) := SkewPoly.isNoetherian_op
  exact ⟨JacobsonRefute.Alg.isNoetherianRing_of_surjective φ3 hsurj3,
    JacobsonRefute.Alg.isNoetherian_op_of_surjective φ3 hsurj3⟩

instance : IsNoetherianRing RingA := A_isNoetherian.1
instance : IsNoetherian RingAᵐᵒᵖ RingA := A_isNoetherian.2

/-! ### Ideal 𝔫A, powers 𝔫A^p, augmentation, and Ore localization T = A_𝔫 -/

noncomputable def 𝔫A : Ideal RingA := Ideal.span (Set.range qA)

instance 𝔫A_isTwoSided : 𝔫A.IsTwoSided := normal_span_isTwoSided hnormA

theorem mem_𝔫A_pow_iff (p : ℕ) (a : RingA) :
    a ∈ 𝔫A ^ p ↔ ∀ ν : HGrp, a.1.toFinsupp ν ≠ 0 → tB ^ max p (degNat ν) ∣ a.1.toFinsupp ν := by
  constructor
  · intro ha
    induction p generalizing a with
    | zero =>
      intro ν hν
      simpa using (a.2 ν hν).2
    | succ p ih =>
      rw [Submodule.pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        have hx' := ih x hx
        have hy' : ∀ ν : HGrp, y.1.toFinsupp ν ≠ 0 → tB ^ max 1 (degNat ν) ∣ y.1.toFinsupp ν := by
          refine Submodule.span_induction (p := fun z _ =>
            ∀ ν : HGrp, z.1.toFinsupp ν ≠ 0 → tB ^ max 1 (degNat ν) ∣ z.1.toFinsupp ν) ?_ ?_ ?_ ?_ hy
          · rintro z ⟨i, rfl⟩ ν hν
            fin_cases i
            · have h0 : ν = 0 := by
                by_contra hne; apply hν
                change (Finsupp.single (0 : HGrp) tB) ν = 0
                exact Finsupp.single_eq_of_ne hne
              subst h0; simp [qA, tA, bA, Smash.bEmb, degNat_zero]
            · change (Smash.xS 0).toFinsupp ν ≠ 0 at hν
              change tB ^ max 1 (degNat ν) ∣ (Smash.xS 0).toFinsupp ν
              rw [Smash.xS_eq_single] at hν ⊢
              have h0 : ν = eBasis 0 := by
                by_contra hne; exact hν (Finsupp.single_eq_of_ne hne)
              subst h0; simp [degNat_eBasis, tau_tB_eq]
            · change (Smash.xS 1).toFinsupp ν ≠ 0 at hν
              change tB ^ max 1 (degNat ν) ∣ (Smash.xS 1).toFinsupp ν
              rw [Smash.xS_eq_single] at hν ⊢
              have h0 : ν = eBasis 1 := by
                by_contra hne; exact hν (Finsupp.single_eq_of_ne hne)
              subst h0; simp [degNat_eBasis, tau_tB_eq]
            · change (Smash.xS 2).toFinsupp ν ≠ 0 at hν
              change tB ^ max 1 (degNat ν) ∣ (Smash.xS 2).toFinsupp ν
              rw [Smash.xS_eq_single] at hν ⊢
              have h0 : ν = eBasis 2 := by
                by_contra hne; exact hν (Finsupp.single_eq_of_ne hne)
              subst h0; simp [degNat_eBasis, tau_tB_eq]
          · intro _ h; exact False.elim (h rfl)
          · intro z₁ z₂ _ _ hz₁ hz₂ ν hν
            by_cases h1 : z₁.1.toFinsupp ν = 0
            · simpa [h1] using hz₂ ν (fun h2 => hν (by simp [h1, h2]))
            · by_cases h2 : z₂.1.toFinsupp ν = 0
              · simpa [h2] using hz₁ ν h1
              · exact dvd_add (hz₁ ν h1) (hz₂ ν h2)
          · intro r z _ hz ν hν
            change (r.1 * z.1).toFinsupp ν ≠ 0 at hν
            change tB ^ max 1 (degNat ν) ∣ (r.1 * z.1).toFinsupp ν
            rw [Smash.coeff_mul_eq]
            refine Finset.dvd_sum fun μ hμ => Finset.dvd_sum fun ρ hρ => ?_
            split_ifs with heq
            · have hr' := r.2 μ (Finsupp.mem_support_iff.mp hμ)
              have hz_nn := (z.2 ρ (Finsupp.mem_support_iff.mp hρ)).1
              have hz_d := hz ρ (Finsupp.mem_support_iff.mp hρ)
              have hdeg : degNat ν = degNat μ + degNat ρ := by
                rw [← heq]; exact degNat_add hr'.1 hz_nn
              have hle : max 1 (degNat ν) ≤ degNat μ + max 1 (degNat ρ) := by omega
              refine dvd_trans (pow_dvd_pow tB hle) ?_
              rw [pow_add]
              exact mul_dvd_mul (tB_pow_dvd_tau ρ (degNat μ) hr'.2) hz_d
            · exact dvd_zero _
        intro ν hν
        change tB ^ max (p + 1) (degNat ν) ∣ (x.1 * y.1).toFinsupp ν
        rw [Smash.coeff_mul_eq]
        refine Finset.dvd_sum fun μ hμ => Finset.dvd_sum fun ρ hρ => ?_
        split_ifs with heq
        · have hx_nn := (x.2 μ (Finsupp.mem_support_iff.mp hμ)).1
          have hy_nn := (y.2 ρ (Finsupp.mem_support_iff.mp hρ)).1
          have hxm := hx' μ (Finsupp.mem_support_iff.mp hμ)
          have hym := hy' ρ (Finsupp.mem_support_iff.mp hρ)
          have hdeg : degNat ν = degNat μ + degNat ρ := by
            rw [← heq]; exact degNat_add hx_nn hy_nn
          have hle : max (p + 1) (degNat ν) ≤ max p (degNat μ) + max 1 (degNat ρ) := by omega
          refine dvd_trans (pow_dvd_pow tB hle) ?_
          rw [pow_add]
          exact mul_dvd_mul (tB_pow_dvd_tau ρ (max p (degNat μ)) hxm) hym
        · exact dvd_zero _
      · intro x y hx hy ν hν
        by_cases h1 : x.1.toFinsupp ν = 0
        · simpa [h1] using hy ν (fun h2 => hν (by simp [h1, h2]))
        · by_cases h2 : y.1.toFinsupp ν = 0
          · simpa [h2] using hx ν h1
          · exact dvd_add (hx ν h1) (hy ν h2)
  · intro ha
    have hmem_single : ∀ ν ∈ a.1.toFinsupp.support,
        ∃ z : RingA, z.1 = Smash.single ν (a.1.toFinsupp ν) ∧ z ∈ 𝔫A ^ p := by
      intro ν hν
      have hne : a.1.toFinsupp ν ≠ 0 := Finsupp.mem_support_iff.mp hν
      have hnn := (a.2 ν hne).1
      have hdvd := ha ν hne
      rcases hdvd with ⟨q, hq⟩
      let m0 : ℕ := (ν 0).toNat
      let m1 : ℕ := (ν 1).toNat
      let m2 : ℕ := (ν 2).toNat
      rcases ordered_xS_monomial m0 m1 m2 with ⟨u, hu⟩
      have hvec : ![(m0 : ℤ), (m1 : ℤ), (m2 : ℤ)] = ν := by
        funext i; fin_cases i
        · exact Int.toNat_of_nonneg (hnn 0)
        · exact Int.toNat_of_nonneg (hnn 1)
        · exact Int.toNat_of_nonneg (hnn 2)
      have hdeg : degNat ν = m0 + m1 + m2 := by
        unfold degNat; rw [Fin.sum_univ_three]
      rw [hvec, ← hdeg] at hu
      let k : ℕ := max p (degNat ν) - degNat ν
      let z : RingA := xA 0 ^ m0 * xA 1 ^ m1 * xA 2 ^ m2 * tA ^ k * bA ((u⁻¹ : Bˣ) * q)
      have hz_eq : z.1 = Smash.single ν (a.1.toFinsupp ν) := by
        change Smash.xS 0 ^ m0 * Smash.xS 1 ^ m1 * Smash.xS 2 ^ m2 *
          Smash.bEmb tB ^ k * Smash.bEmb ((u⁻¹ : Bˣ) * q) = Smash.single ν (a.1.toFinsupp ν)
        rw [hu, ← map_pow, mul_assoc, ← map_mul]
        change Smash.single ν (tB ^ degNat ν * (u : B)) *
          Smash.single 0 (tB ^ k * ((u⁻¹ : Bˣ) * q)) = _
        rw [Smash.single_mul_single, add_zero, tau_zero_apply, hq]
        congr 1
        have hadd : degNat ν + k = max p (degNat ν) := Nat.add_sub_of_le (le_max_right p _)
        calc tB ^ degNat ν * (u : B) * (tB ^ k * ((u⁻¹ : Bˣ) * q))
            = (tB ^ degNat ν * tB ^ k) * ((u : B) * (u⁻¹ : Bˣ)) * q := by ring
          _ = tB ^ max p (degNat ν) * q := by rw [← pow_add, hadd, Units.mul_inv, mul_one]
      have hz_mem : z ∈ 𝔫A ^ p := by
        have hpow : ∀ (i : Fin 4) (m : ℕ), qA i ^ m ∈ 𝔫A ^ m := fun i m =>
          Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) m
        have h12 : xA 0 ^ m0 * xA 1 ^ m1 ∈ 𝔫A ^ (m0 + m1) :=
          ideal_pow_mul_pow_le 𝔫A _ _ (Submodule.mul_mem_mul (hpow 1 m0) (hpow 2 m1))
        have h123 : xA 0 ^ m0 * xA 1 ^ m1 * xA 2 ^ m2 ∈ 𝔫A ^ (m0 + m1 + m2) :=
          ideal_pow_mul_pow_le 𝔫A _ _ (Submodule.mul_mem_mul h12 (hpow 3 m2))
        have hprod : xA 0 ^ m0 * xA 1 ^ m1 * xA 2 ^ m2 * tA ^ k ∈ 𝔫A ^ (m0 + m1 + m2 + k) :=
          ideal_pow_mul_pow_le 𝔫A _ _ (Submodule.mul_mem_mul h123 (hpow 0 k))
        have hge : p ≤ m0 + m1 + m2 + k := by
          rw [← hdeg]
          have : degNat ν + k = max p (degNat ν) := Nat.add_sub_of_le (le_max_right p _)
          omega
        have hprod_p : xA 0 ^ m0 * xA 1 ^ m1 * xA 2 ^ m2 * tA ^ k ∈ 𝔫A ^ p :=
          Ideal.pow_le_pow_right hge hprod
        exact (ideal_pow_isTwoSided 𝔫A p).mul_mem_of_left _ hprod_p
      exact ⟨z, hz_eq, hz_mem⟩
    choose zfun hz_eq hz_mem using hmem_single
    have ha_eq : a = ∑ ν ∈ a.1.toFinsupp.support.attach, zfun ν.1 ν.2 := by
      apply Subtype.ext
      change a.1 = ASub.val.toRingHom (∑ ν ∈ a.1.toFinsupp.support.attach, zfun ν.1 ν.2)
      rw [map_sum]
      conv_lhs => rw [Smash.sum_single a.1]
      rw [← Finset.sum_attach a.1.toFinsupp.support]
      exact Finset.sum_congr rfl fun ν _ => (hz_eq ν.1 ν.2).symm
    rw [ha_eq]
    exact (𝔫A ^ p).sum_mem fun ν _ => hz_mem ν.1 ν.2

/-- Augmentation homomorphism augA : RingA →+* ℂ sending a to the constant term of a_0. -/
noncomputable def augA : RingA →+* ℂ where
  toFun a := PowerSeries.coeff 0 ((a.1.toFinsupp 0 : B) : PowerSeries ℂ)
  map_one' := by
    have h1 : ((1 : RingA).1.toFinsupp 0) = 1 := by
      change (Finsupp.single (0 : HGrp) (1 : B)) 0 = 1; simp
    change PowerSeries.coeff 0 (((1 : RingA).1.toFinsupp 0 : B) : PowerSeries ℂ) = 1
    rw [h1]; simp
  map_mul' a b := by
    have hcoeff0 : (a.1 * b.1).toFinsupp 0 = a.1.toFinsupp 0 * b.1.toFinsupp 0 := by
      rw [Smash.coeff_mul_eq]
      have hzero_pair : ∀ μ ∈ a.1.toFinsupp.support, ∀ ν ∈ b.1.toFinsupp.support,
          μ + ν = 0 → μ = 0 ∧ ν = 0 := by
        intro μ hμ ν hν hadd
        have hμnn := (a.2 μ (Finsupp.mem_support_iff.mp hμ)).1
        have hνnn := (b.2 ν (Finsupp.mem_support_iff.mp hν)).1
        constructor <;> (funext j; have hsum := congr_fun hadd j; simp only [Pi.add_apply, Pi.zero_apply] at hsum; have h1 := hμnn j; have h2 := hνnn j; change _ = 0; omega)
      by_cases ha0 : (0 : HGrp) ∈ a.1.toFinsupp.support
      · rw [Finset.sum_eq_single 0]
        · by_cases hb0 : (0 : HGrp) ∈ b.1.toFinsupp.support
          · rw [Finset.sum_eq_single 0]
            · simp [tau_zero_apply]
            · intro ν _ hne; simp [hne]
            · intro hnot; exact False.elim (hnot hb0)
          · have hb0' : b.1.toFinsupp 0 = 0 := Finsupp.notMem_support_iff.mp hb0
            rw [hb0', mul_zero]
            refine Finset.sum_eq_zero fun ν hν => ?_
            have hne : ν ≠ 0 := fun h => hb0 (h ▸ hν)
            simp [hne]
        · intro μ hμ hne
          refine Finset.sum_eq_zero fun ν hν => ?_
          have : μ + ν ≠ 0 := fun h => hne (hzero_pair μ hμ ν hν h).1
          simp [this]
        · intro hnot; exact False.elim (hnot ha0)
      · have ha0' : a.1.toFinsupp 0 = 0 := Finsupp.notMem_support_iff.mp ha0
        rw [ha0', zero_mul]
        refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν hν => ?_
        have hne : μ ≠ 0 := fun h => ha0 (h ▸ hμ)
        have : μ + ν ≠ 0 := fun h => hne (hzero_pair μ hμ ν hν h).1
        simp [this]
    change PowerSeries.coeff 0 (((a.1 * b.1).toFinsupp 0 : B) : PowerSeries ℂ) = _
    rw [hcoeff0, Subalgebra.coe_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
  map_zero' := by simp
  map_add' a b := by
    change PowerSeries.coeff 0 (((a.1.toFinsupp 0 + b.1.toFinsupp 0 : B) : PowerSeries ℂ)) = _
    simp

lemma mem_𝔫A_iff_augA (a : RingA) : a ∈ 𝔫A ↔ augA a = 0 := by
  have h1 := mem_𝔫A_pow_iff 1 a
  rw [Submodule.pow_one] at h1
  rw [h1]
  constructor
  · intro h
    by_cases h0 : a.1.toFinsupp 0 = 0
    · simp [augA, h0]
    · have hdvd := h 0 h0
      rw [degNat_zero, max_eq_left (Nat.zero_le 1), pow_one] at hdvd
      exact (B_dvd_tB_pow_iff (a.1.toFinsupp 0) 1).mp (by simpa using hdvd) 0 (by omega)
  · intro h ν hν
    by_cases h0 : ν = 0
    · subst h0
      rw [degNat_zero, max_eq_left (Nat.zero_le 1), pow_one]
      have : tB ^ 1 ∣ a.1.toFinsupp 0 :=
        (B_dvd_tB_pow_iff (a.1.toFinsupp 0) 1).mpr fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0; exact h
      simpa using this
    · have hnn := (a.2 ν hν).1
      have hpos : 1 ≤ degNat ν := by
        by_contra hlt
        have hz : degNat ν = 0 := by omega
        apply h0
        funext j
        have hsum0 : (ν j).toNat = 0 := by
          have hle : (ν j).toNat ≤ degNat ν :=
            Finset.single_le_sum (f := fun i => (ν i).toNat) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j)
          omega
        have := hnn j
        change ν j = 0
        omega
      rw [max_eq_right hpos]
      exact (a.2 ν hν).2

lemma augA_algebraMap (c : ℂ) : augA (algebraMap ℂ RingA c) = c := by
  have hc : ((algebraMap ℂ RingA c).1.toFinsupp 0) = algebraMap ℂ B c := by
    change (Finsupp.single (0 : HGrp) (algebraMap ℂ B c)) 0 = algebraMap ℂ B c; simp
  change PowerSeries.coeff 0 (((algebraMap ℂ RingA c).1.toFinsupp 0 : B) : PowerSeries ℂ) = c
  rw [hc]
  change PowerSeries.coeff 0 (PowerSeries.C c) = c
  simp

noncomputable def S_ore : Submonoid RingA where
  carrier := { a : RingA | augA a ≠ 0 }
  mul_mem' {a b} ha hb := by
    change augA (a * b) ≠ 0; rw [map_mul]; exact mul_ne_zero ha hb
  one_mem' := by
    change augA 1 ≠ 0; rw [map_one]; exact one_ne_zero

lemma mem_S_ore_iff (a : RingA) : a ∈ S_ore ↔ a ∉ 𝔫A := by
  change augA a ≠ 0 ↔ a ∉ 𝔫A
  rw [mem_𝔫A_iff_augA]

lemma zero_notMem_S_ore : (0 : RingA) ∉ S_ore := by
  rw [mem_S_ore_iff]; exact not_not.mpr 𝔫A.zero_mem

lemma ore_conditions_A :
    (∀ (r : RingA) (s : S_ore), ∃ (r' : RingA) (s' : S_ore), (s' : RingA) * r = r' * (s : RingA)) ∧
    (∀ (r : RingA) (s : S_ore), ∃ (r' : RingA) (s' : S_ore), r * (s' : RingA) = (s : RingA) * r') := by
  refine ore_of_artinRees hnormA hunitA S_ore mem_S_ore_iff ?_
  intro b hb
  have hne : augA b ≠ 0 := hb
  let c : RingA := algebraMap ℂ RingA (augA b)⁻¹
  have hc1 : 1 - c * b ∈ 𝔫A := by
    rw [mem_𝔫A_iff_augA, map_sub, map_one, map_mul, augA_algebraMap, inv_mul_cancel₀ hne, sub_self]
  have hc2 : 1 - b * c ∈ 𝔫A := by
    rw [mem_𝔫A_iff_augA, map_sub, map_one, map_mul, augA_algebraMap, mul_inv_cancel₀ hne, sub_self]
  exact ⟨⟨c, hc1⟩, ⟨c, hc2⟩⟩

noncomputable instance instOreSetA : OreLocalization.OreSet S_ore :=
  (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr ore_conditions_A.1).some

/-- The localized ring T = A_𝔫 = OreLocalization S_ore RingA. -/
abbrev RingT := OreLocalization S_ore RingA

noncomputable def numT : RingA →+* RingT := OreLocalization.numeratorRingHom

lemma numT_injective : Function.Injective numT := by
  refine OreLocalization.numeratorHom_inj fun s hs r hr => ?_
  have hs0 : s ≠ 0 := fun h0 => zero_notMem_S_ore (h0 ▸ hs)
  exact (mul_eq_zero.mp hr).resolve_left hs0

instance : NoZeroDivisors RingT := ore_noZeroDivisors zero_notMem_S_ore
instance : IsNoetherianRing RingT := ore_isNoetherianRing S_ore
instance : IsNoetherian RingTᵐᵒᵖ RingT := ore_isNoetherian_op ore_conditions_A.2

lemma sigmaA_preserves_S (i : Fin 4) (a : RingA) : sigmaA i a ∈ S_ore ↔ a ∈ S_ore := by
  have haug : augA (sigmaA i a) = augA a := by
    fin_cases i
    · change PowerSeries.coeff 0 (((Smash.adT.symm a.1).toFinsupp 0 : B) : PowerSeries ℂ) = _
      rw [Smash.adT_symm_coeff, cOf_zero, map_zero, zero_mul, sub_zero, one_mul]; rfl
    · change PowerSeries.coeff 0 (((Smash.psi 0 a.1).toFinsupp 0 : B) : PowerSeries ℂ) = _
      rw [Smash.psi_coeff, cOf_zero, map_zero, zero_mul, sub_zero, one_mul, coeff_zero_tau]; rfl
    · change PowerSeries.coeff 0 (((Smash.psi 1 a.1).toFinsupp 0 : B) : PowerSeries ℂ) = _
      rw [Smash.psi_coeff, cOf_zero, map_zero, zero_mul, sub_zero, one_mul, coeff_zero_tau]; rfl
    · change PowerSeries.coeff 0 (((Smash.psi 2 a.1).toFinsupp 0 : B) : PowerSeries ℂ) = _
      rw [Smash.psi_coeff, cOf_zero, map_zero, zero_mul, sub_zero, one_mul, coeff_zero_tau]; rfl
  change augA (sigmaA i a) ≠ 0 ↔ augA a ≠ 0
  rw [haug]

lemma iotaA_preserves_S (a : RingA) : MulOpposite.unop (iotaA a) ∈ S_ore ↔ a ∈ S_ore := by
  have haug : augA (MulOpposite.unop (iotaA a)) = augA a := by
    change PowerSeries.coeff 0 (((MulOpposite.unop (Smash.iotaS a.1)).toFinsupp 0 : B) : PowerSeries ℂ) = _
    rw [Smash.iotaS_coeff, wUnit_zero, Smash.chiScale_zero, one_smul, one_mul, tau_zero_apply]
    change PowerSeries.coeff 0 (epsPSFun (a.1.toFinsupp 0).1) = _
    simp [epsPSFun, augA]
  change augA (MulOpposite.unop (iotaA a)) ≠ 0 ↔ augA a ≠ 0
  rw [haug]

noncomputable def sigmaT (i : Fin 4) : RingT ≃+* RingT :=
  ore_mapEquiv (sigmaA i) (sigmaA_preserves_S i)

noncomputable def iotaT : RingT ≃+* RingTᵐᵒᵖ :=
  ore_mapAntiEquiv iotaA iotaA_preserves_S

noncomputable def qT (i : Fin 4) : RingT := numT (qA i)

lemma hnormT (i : Fin 4) (x : RingT) : x * qT i = qT i * sigmaT i x := by
  induction x using OreLocalization.ind with | _ r s =>
  have hmul : numT (s : RingA) * (r /ₒ s) = numT r := OreLocalization.mul_cancel
  have hs0 : numT (s : RingA) ≠ 0 := fun h =>
    zero_notMem_S_ore (numT_injective (h.trans (map_zero numT).symm) ▸ s.2)
  have hsig_num : ∀ a : RingA, sigmaT i (numT a) = numT (sigmaA i a) := fun a => by
    unfold sigmaT numT; exact ore_mapEquiv_num (sigmaA i) (sigmaA_preserves_S i) a
  have h1 : numT (s : RingA) * ((r /ₒ s) * qT i) = numT (s : RingA) * (qT i * sigmaT i (r /ₒ s)) := by
    calc numT (s : RingA) * ((r /ₒ s) * qT i)
        = (numT (s : RingA) * (r /ₒ s)) * qT i := by rw [mul_assoc]
      _ = numT r * numT (qA i) := by rw [hmul]; rfl
      _ = numT (r * qA i) := (map_mul numT _ _).symm
      _ = numT (qA i * sigmaA i r) := by rw [hnormA]
      _ = qT i * numT (sigmaA i r) := map_mul numT _ _
      _ = qT i * sigmaT i (numT r) := by rw [hsig_num]
      _ = qT i * sigmaT i (numT (s : RingA) * (r /ₒ s)) := by rw [hmul]
      _ = qT i * (sigmaT i (numT (s : RingA)) * sigmaT i (r /ₒ s)) := by rw [map_mul]
      _ = (qT i * numT (sigmaA i (s : RingA))) * sigmaT i (r /ₒ s) := by
          rw [hsig_num, mul_assoc]
      _ = numT (qA i * sigmaA i (s : RingA)) * sigmaT i (r /ₒ s) := by
          unfold qT; rw [← map_mul]
      _ = numT ((s : RingA) * qA i) * sigmaT i (r /ₒ s) := by rw [← hnormA]
      _ = (numT (s : RingA) * qT i) * sigmaT i (r /ₒ s) := by rw [map_mul]; rfl
      _ = numT (s : RingA) * (qT i * sigmaT i (r /ₒ s)) := by rw [mul_assoc]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub, sub_eq_zero]; exact h1)).resolve_left hs0)

lemma hunitT (i j : Fin 4) : ∃ u : RingTˣ, sigmaT j (qT i) = qT i * (u : RingT) := by
  rcases hunitA i j with ⟨u, hu⟩
  refine ⟨Units.map numT.toMonoidHom u, ?_⟩
  unfold qT sigmaT numT
  rw [ore_mapEquiv_num, hu, map_mul]
  rfl

/-- Maximal ideal 𝔪T = 𝔫A * T of RingT. -/
noncomputable def 𝔪T : Ideal RingT := Ideal.span (Set.range qT)

instance 𝔪T_isTwoSided : 𝔪T.IsTwoSided := normal_span_isTwoSided hnormT

/-- Ring homomorphism T →+* A / 𝔫A^p extending the quotient map A →+* A / 𝔫A^p. -/
noncomputable def quotMod (p : ℕ) : RingT →+* (RingA ⧸ 𝔫A ^ p) := by
  let π : RingA →+* (RingA ⧸ 𝔫A ^ p) := Ideal.Quotient.mk (𝔫A ^ p)
  have hunitS : ∀ s : S_ore, IsUnit (π (s : RingA)) := by
    intro s
    have hne : augA (s : RingA) ≠ 0 := s.2
    let c : RingA := algebraMap ℂ RingA (augA (s : RingA))⁻¹
    let y : RingA := 1 - c * (s : RingA)
    have hy : y ∈ 𝔫A := by
      rw [mem_𝔫A_iff_augA, map_sub, map_one, map_mul, augA_algebraMap, inv_mul_cancel₀ hne, sub_self]
    have hyp : π y ^ p = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hy p)
    let inv_el : RingA ⧸ 𝔫A ^ p := π c * ∑ k ∈ Finset.range p, π y ^ k
    have hcomm : π c * π (s : RingA) = π (s : RingA) * π c := by
      rw [← map_mul, ← map_mul, Algebra.commutes]
    have hgeom_l : (1 - π y) * (∑ k ∈ Finset.range p, π y ^ k) = 1 := by
      have h := mul_geom_sum (π y) p
      -- (π y - 1) * ∑ = π y ^ p - 1
      have hneg : (1 - π y) * (∑ k ∈ Finset.range p, π y ^ k) =
          -((π y - 1) * (∑ k ∈ Finset.range p, π y ^ k)) := by
        rw [← neg_mul, neg_sub]
      rw [hneg, h, hyp, zero_sub, neg_neg]
    have hgeom_r : (∑ k ∈ Finset.range p, π y ^ k) * (1 - π y) = 1 := by
      have h := geom_sum_mul (π y) p
      have hneg : (∑ k ∈ Finset.range p, π y ^ k) * (1 - π y) =
          -((∑ k ∈ Finset.range p, π y ^ k) * (π y - 1)) := by
        rw [← mul_neg, neg_sub]
      rw [hneg, h, hyp, zero_sub, neg_neg]
    have h1y : 1 - π y = π c * π (s : RingA) := by
      change 1 - π (1 - c * (s : RingA)) = π c * π (s : RingA)
      rw [RingHom.map_sub, RingHom.map_one, RingHom.map_mul, sub_sub_cancel]
    have hcomm_y : π c * (∑ k ∈ Finset.range p, π y ^ k) = (∑ k ∈ Finset.range p, π y ^ k) * π c := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← RingHom.map_pow, ← RingHom.map_mul, ← RingHom.map_mul, Algebra.commutes]
    refine isUnit_iff_exists.mpr ⟨inv_el, ?_, ?_⟩
    · calc π (s : RingA) * inv_el
          = π (s : RingA) * π c * (∑ k ∈ Finset.range p, π y ^ k) := by rw [mul_assoc]
        _ = (π c * π (s : RingA)) * (∑ k ∈ Finset.range p, π y ^ k) := by rw [hcomm]
        _ = (1 - π y) * (∑ k ∈ Finset.range p, π y ^ k) := by rw [h1y]
        _ = 1 := hgeom_l
    · calc inv_el * π (s : RingA)
          = (π c * ∑ k ∈ Finset.range p, π y ^ k) * π (s : RingA) := rfl
        _ = (∑ k ∈ Finset.range p, π y ^ k) * π c * π (s : RingA) := by rw [hcomm_y]
        _ = (∑ k ∈ Finset.range p, π y ^ k) * (π c * π (s : RingA)) := by rw [mul_assoc]
        _ = (∑ k ∈ Finset.range p, π y ^ k) * (1 - π y) := by rw [h1y]
        _ = 1 := hgeom_r
  let fS : S_ore →* (RingA ⧸ 𝔫A ^ p)ˣ :=
    { toFun := fun s => (hunitS s).unit
      map_one' := Units.ext (by simp)
      map_mul' := fun s₁ s₂ => Units.ext (by simp [IsUnit.unit_spec, map_mul]) }
  exact OreLocalization.universalHom π fS (fun s => (IsUnit.unit_spec (hunitS s)).symm)

lemma quotMod_numT (p : ℕ) (a : RingA) :
    quotMod p (numT a) = Ideal.Quotient.mk (𝔫A ^ p) a :=
  OreLocalization.universalHom_commutes _ _ _

lemma numT_mem_𝔪T_pow {p : ℕ} {a : RingA} (ha : a ∈ 𝔫A ^ p) : numT a ∈ 𝔪T ^ p := by
  induction p generalizing a with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ p ih =>
    rw [Submodule.pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [map_mul]
      refine Submodule.mul_mem_mul (ih hx) ?_
      refine Submodule.span_induction (p := fun z _ => numT z ∈ 𝔪T) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩
      · rw [map_zero]; exact 𝔪T.zero_mem
      · intro z₁ z₂ _ _ h1 h2; rw [map_add]; exact 𝔪T.add_mem h1 h2
      · intro r z _ hz; change numT (r * z) ∈ 𝔪T; rw [map_mul]; exact 𝔪T.mul_mem_left _ hz
    · intro x y hx hy; rw [map_add]; exact (𝔪T ^ p * 𝔪T).add_mem hx hy

lemma mem_𝔪T_pow_iff (p : ℕ) (x : RingT) : x ∈ 𝔪T ^ p ↔ quotMod p x = 0 := by
  constructor
  · intro hx
    have hq : ∀ y ∈ 𝔪T, ∃ z : RingT, quotMod p y = quotMod p z ∧ y ∈ 𝔪T := fun y hy => ⟨y, rfl, hy⟩
    -- Prove directly that quotMod p maps 𝔪T^p into (Ideal.span (mk '' qA))^p = 0
    let K : Ideal (RingA ⧸ 𝔫A ^ p) := Ideal.span (Set.range (fun i => Ideal.Quotient.mk (𝔫A ^ p) (qA i)))
    have hK_two : K.IsTwoSided := by
      refine ⟨fun b hb => ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine Submodule.span_induction (p := fun z _ => z * Ideal.Quotient.mk (𝔫A ^ p) r ∈ K)
        ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨i, rfl⟩
        rw [← RingHom.map_mul]
        have hrev : qA i * r = (sigmaA i).symm r * qA i := by
          have := hnormA i ((sigmaA i).symm r)
          simpa using this.symm
        rw [hrev, RingHom.map_mul]
        exact K.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [zero_mul]; exact K.zero_mem
      · intro z₁ z₂ _ _ h1 h2; rw [add_mul]; exact K.add_mem h1 h2
      · intro c z _ hz; change (c * z) * _ ∈ K; rw [mul_assoc]; exact K.mul_mem_left _ hz
    have hmap : ∀ n : ℕ, ∀ z ∈ 𝔪T ^ n, quotMod p z ∈ K ^ n := by
      intro n
      induction n with
      | zero => intro z _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        intro z hz
        rw [Submodule.pow_succ] at hz ⊢
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro u hu v hv
          rw [map_mul]
          refine Submodule.mul_mem_mul (ih u hu) ?_
          refine Submodule.span_induction (p := fun w _ => quotMod p w ∈ K) ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨i, rfl⟩; change quotMod p (numT (qA i)) ∈ K
            rw [quotMod_numT]; exact Ideal.subset_span ⟨i, rfl⟩
          · rw [map_zero]; exact K.zero_mem
          · intro w₁ w₂ _ _ h1 h2; rw [map_add]; exact K.add_mem h1 h2
          · intro r w _ hw; change quotMod p (r * w) ∈ K; rw [map_mul]; exact K.mul_mem_left _ hw
        · intro u v hu hv; rw [map_add]; exact (K ^ n * K).add_mem hu hv
    have hKp : ∀ n : ℕ, ∀ w ∈ K ^ n, ∃ a ∈ 𝔫A ^ n, w = Ideal.Quotient.mk (𝔫A ^ p) a := by
      intro n
      induction n with
      | zero =>
        intro w _
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨a, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
      | succ n ih =>
        intro w hw
        rw [Submodule.pow_succ] at hw
        refine Submodule.mul_induction_on hw ?_ ?_
        · intro u hu v hv
          rcases ih u hu with ⟨a, ha, rfl⟩
          have hv' : ∃ b ∈ 𝔫A, v = Ideal.Quotient.mk (𝔫A ^ p) b := by
            refine Submodule.span_induction (p := fun z _ => ∃ b ∈ 𝔫A, z = Ideal.Quotient.mk (𝔫A ^ p) b)
              ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨i, rfl⟩; exact ⟨qA i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
            · exact ⟨0, 𝔫A.zero_mem, (map_zero _).symm⟩
            · rintro _ _ _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
              exact ⟨b₁ + b₂, 𝔫A.add_mem hb₁ hb₂, (RingHom.map_add _ _ _).symm⟩
            · rintro c _ _ ⟨b, hb, rfl⟩
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
              exact ⟨r * b, 𝔫A.mul_mem_left r hb, (RingHom.map_mul _ _ _).symm⟩
          rcases hv' with ⟨b, hb, rfl⟩
          exact ⟨a * b, by rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul ha hb,
            (RingHom.map_mul _ _ _).symm⟩
        · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, (𝔫A ^ (n + 1)).add_mem ha hb, (RingHom.map_add _ _ _).symm⟩
    rcases hKp p (quotMod p x) (hmap p x hx) with ⟨a, ha, heq⟩
    rw [heq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  · intro hx
    induction x using OreLocalization.ind with | _ r s =>
    have hmul : numT (s : RingA) * (r /ₒ s) = numT r := OreLocalization.mul_cancel
    have hqr : Ideal.Quotient.mk (𝔫A ^ p) r = 0 := by
      rw [← quotMod_numT, ← hmul, map_mul, hx, mul_zero]
    have hr : r ∈ 𝔫A ^ p := Ideal.Quotient.eq_zero_iff_mem.mp hqr
    have hfrac : r /ₒ s = ((1 : RingA) /ₒ s) * numT r := by
      change r /ₒ s = ((1 : RingA) /ₒ s) * (r /ₒ 1)
      rw [OreLocalization.mul_div_one, one_mul]
    rw [hfrac]
    exact (𝔪T ^ p).mul_mem_left _ (numT_mem_𝔪T_pow hr)

lemma T_isUnit_of_not_mem_𝔪T (x : RingT) (hx : x ∉ 𝔪T) : IsUnit x := by
  induction x using OreLocalization.ind with | _ r s =>
  have hr_not : r ∉ 𝔫A := by
    intro hr
    apply hx
    have hfrac : r /ₒ s = ((1 : RingA) /ₒ s) * numT r := by
      change r /ₒ s = ((1 : RingA) /ₒ s) * (r /ₒ 1)
      rw [OreLocalization.mul_div_one, one_mul]
    rw [hfrac]
    have h1 := numT_mem_𝔪T_pow (p := 1) (by rw [Submodule.pow_one]; exact hr)
    rw [Submodule.pow_one] at h1
    exact 𝔪T.mul_mem_left _ h1
  have hrS : r ∈ S_ore := (mem_S_ore_iff r).mpr hr_not
  let r' : S_ore := ⟨r, hrS⟩
  have hr0 : numT r ≠ 0 := fun h =>
    zero_notMem_S_ore (numT_injective (h.trans (map_zero numT).symm) ▸ hrS)
  have hs0 : numT (s : RingA) ≠ 0 := fun h =>
    zero_notMem_S_ore (numT_injective (h.trans (map_zero numT).symm) ▸ s.2)
  refine isUnit_iff_exists.mpr ⟨(s : RingA) /ₒ r', ?_, ?_⟩
  · have hmul : numT (s : RingA) * ((r /ₒ s) * ((s : RingA) /ₒ r')) = numT (s : RingA) * 1 := by
      have hc0 : numT (s : RingA) * (r /ₒ s) = numT r := OreLocalization.mul_cancel
      rw [← mul_assoc, hc0, mul_one]
      exact OreLocalization.mul_cancel
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub, sub_eq_zero]; exact hmul)).resolve_left hs0)
  · have hmul : numT r * (((s : RingA) /ₒ r') * (r /ₒ s)) = numT r * 1 := by
      have hc1 : numT r * ((s : RingA) /ₒ r') = numT (s : RingA) := OreLocalization.mul_cancel
      rw [← mul_assoc, hc1, mul_one]
      exact OreLocalization.mul_cancel
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub, sub_eq_zero]; exact hmul)).resolve_left hr0)

lemma 𝔪T_ne_top : 𝔪T ≠ ⊤ := by
  intro htop
  have h1 : (1 : RingT) ∈ 𝔪T := htop ▸ Submodule.mem_top
  rw [← Submodule.pow_one 𝔪T, mem_𝔪T_pow_iff, map_one] at h1
  have h1_mem : (1 : RingA) ∈ 𝔫A ^ 1 := Ideal.Quotient.eq_zero_iff_mem.mp h1
  rw [Submodule.pow_one, mem_𝔫A_iff_augA, map_one] at h1_mem
  exact one_ne_zero h1_mem

lemma 𝔪T_le_jacobson : 𝔪T ≤ Ring.jacobson RingT := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hnot : y * x + 1 ∉ 𝔪T := by
    intro hmem
    have h1 : (1 : RingT) ∈ 𝔪T := by
      have : (1 : RingT) = (y * x + 1) - y * x := by abel
      rw [this]
      exact 𝔪T.sub_mem hmem (𝔪T.mul_mem_left y hx)
    exact 𝔪T_ne_top (Ideal.eq_top_of_isUnit_mem 𝔪T h1 isUnit_one)
  obtain ⟨u, hu⟩ := T_isUnit_of_not_mem_𝔪T (y * x + 1) hnot
  refine ⟨(u⁻¹ : RingTˣ), ?_⟩
  rw [Submodule.mem_bot, sub_eq_zero]
  calc ((u⁻¹ : RingTˣ) : RingT) * y * x + ((u⁻¹ : RingTˣ) : RingT)
      = ((u⁻¹ : RingTˣ) : RingT) * (y * x + 1) := by rw [mul_add, mul_one, mul_assoc]
    _ = ((u⁻¹ : RingTˣ) : RingT) * (u : RingT) := by rw [hu]
    _ = 1 := Units.inv_mul u

lemma T_adic_separated_pi (L : Submodule RingT (Fin 3 → RingT)) :
    (⨅ n : ℕ, L ⊔ ((𝔪T ^ n) • (⊤ : Submodule RingT (Fin 3 → RingT)))) = L := by
  refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
  intro v hv
  have hsep := adic_separated_left hnormT hunitT 𝔪T_le_jacobson ((Fin 3 → RingT) ⧸ L)
  have hmk : L.mkQ v ∈ (⨅ n : ℕ, (𝔪T ^ n) • (⊤ : Submodule RingT ((Fin 3 → RingT) ⧸ L))) := by
    rw [Submodule.mem_iInf]
    intro n
    have hvn := (Submodule.mem_iInf _).mp hv n
    rcases Submodule.mem_sup.mp hvn with ⟨l, hl, r, hr, hlr⟩
    have hq : L.mkQ v = L.mkQ r := by
      rw [← hlr, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hl, zero_add]
    rw [hq]
    refine Submodule.smul_induction_on hr ?_ ?_
    · intro a ha w _
      rw [map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro w₁ w₂ h₁ h₂
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
  change L.mkQ v ∈ (⨅ n : ℕ, (Ideal.span (Set.range qT) ^ n) •
    (⊤ : Submodule RingT ((Fin 3 → RingT) ⧸ L))) at hmk
  rw [hsep, Submodule.mem_bot] at hmk
  exact (Submodule.Quotient.mk_eq_zero L).mp hmk

/-! ### Part 4: Principal symbol map and Lemma 6.1 (relations among s_j and ker Q) -/

/-- Monomial exponent in ℂ[Y, X₁, X₂, X₃] for degree d and ν ∈ ℕ³ with |ν| ≤ d. -/
private noncomputable def monomOf (d : ℕ) (ν : HGrp) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (d - degNat ν) + Finsupp.single 1 (ν 0).toNat +
    Finsupp.single 2 (ν 1).toNat + Finsupp.single 3 (ν 2).toNat

private lemma monomOf_apply_0 (d : ℕ) (ν : HGrp) : monomOf d ν 0 = d - degNat ν := by
  simp [monomOf]
private lemma monomOf_apply_1 (d : ℕ) (ν : HGrp) : monomOf d ν 1 = (ν 0).toNat := by
  simp [monomOf]
private lemma monomOf_apply_2 (d : ℕ) (ν : HGrp) : monomOf d ν 2 = (ν 1).toNat := by
  simp [monomOf]
private lemma monomOf_apply_3 (d : ℕ) (ν : HGrp) : monomOf d ν 3 = (ν 2).toNat := by
  simp [monomOf]

private lemma weight_single (i : Fin 4) (k : ℕ) :
    (Finsupp.weight 1) (Finsupp.single i k) = k := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

private lemma monomOf_weight {d : ℕ} {ν : HGrp} (hle : degNat ν ≤ d) :
    (Finsupp.weight 1) (monomOf d ν) = d := by
  unfold monomOf
  rw [map_add, map_add, map_add, weight_single, weight_single, weight_single, weight_single]
  unfold degNat at hle ⊢
  rw [Fin.sum_univ_three] at hle ⊢
  omega

private lemma monomOf_inj {d : ℕ} {μ ν : HGrp}
    (hμ : ∀ j, 0 ≤ μ j) (hν : ∀ j, 0 ≤ ν j)
    (heq : monomOf d μ = monomOf d ν) : μ = ν := by
  funext j
  fin_cases j
  · have h := congr_fun (congr_arg DFunLike.coe heq) 1
    rw [monomOf_apply_1, monomOf_apply_1] at h
    have h1 := hμ 0; have h2 := hν 0; change μ 0 = ν 0; omega
  · have h := congr_fun (congr_arg DFunLike.coe heq) 2
    rw [monomOf_apply_2, monomOf_apply_2] at h
    have h1 := hμ 1; have h2 := hν 1; change μ 1 = ν 1; omega
  · have h := congr_fun (congr_arg DFunLike.coe heq) 3
    rw [monomOf_apply_3, monomOf_apply_3] at h
    have h1 := hμ 2; have h2 := hν 2; change μ 2 = ν 2; omega

/-- Principal symbol of a ∈ RingA in degree d. -/
noncomputable def symA (d : ℕ) (a : RingA) : Poly4 :=
  ∑ ν ∈ a.1.toFinsupp.support.filter (fun ν => degNat ν ≤ d),
    MvPolynomial.monomial (monomOf d ν)
      (PowerSeries.coeff d ((a.1.toFinsupp ν : B) : PowerSeries ℂ))

private lemma coeff_symA_monomOf (d : ℕ) (a : RingA) (ν : HGrp)
    (hnn : ∀ j, 0 ≤ ν j) (hle : degNat ν ≤ d) :
    (symA d a).coeff (monomOf d ν) =
      PowerSeries.coeff d ((a.1.toFinsupp ν : B) : PowerSeries ℂ) := by
  unfold symA
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hmem : ν ∈ a.1.toFinsupp.support
  · have hf : ν ∈ a.1.toFinsupp.support.filter (fun ρ => degNat ρ ≤ d) :=
      Finset.mem_filter.mpr ⟨hmem, hle⟩
    rw [Finset.sum_eq_single ν]
    · simp
    · intro ρ hρ hne
      have hρnn := (a.2 ρ (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hρ).1)).1
      have hne' : monomOf d ρ ≠ monomOf d ν := fun h => hne (monomOf_inj hρnn hnn h)
      simp [hne']
    · intro hnot; exact False.elim (hnot hf)
  · have h0 : a.1.toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0]; simp only [Subalgebra.coe_zero, map_zero]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have hρnn := (a.2 ρ (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hρ).1)).1
    have hne : monomOf d ρ ≠ monomOf d ν := fun h =>
      hmem ((monomOf_inj hρnn hnn h) ▸ (Finset.mem_filter.mp hρ).1)
    simp [hne]

private lemma coeff_symA_eq (d : ℕ) (a : RingA) (m : Fin 4 →₀ ℕ) :
    (symA d a).coeff m =
      if (Finsupp.weight 1) m = d then
        PowerSeries.coeff d
          ((a.1.toFinsupp ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)] : B) : PowerSeries ℂ)
      else 0 := by
  by_cases hwt : (Finsupp.weight 1) m = d
  · simp only [hwt, ↓reduceIte]
    let ν : HGrp := ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)]
    have hnn : ∀ j, 0 ≤ ν j := by intro j; fin_cases j <;> simp [ν]
    have hdeg : degNat ν = m 1 + m 2 + m 3 := by
      unfold degNat; rw [Fin.sum_univ_three]; simp [ν]
    have hwt' : m 0 + m 1 + m 2 + m 3 = d := by
      have : (Finsupp.weight 1) m = ∑ i : Fin 4, m i := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp
      rw [this, Fin.sum_univ_four] at hwt
      exact hwt
    have hle : degNat ν ≤ d := by omega
    have hm0 : d - degNat ν = m 0 := by omega
    have hmeq : monomOf d ν = m := by
      ext i
      fin_cases i
      · change monomOf d ν 0 = m 0; rw [monomOf_apply_0, hm0]
      · change monomOf d ν 1 = m 1; rw [monomOf_apply_1]; simp [ν]
      · change monomOf d ν 2 = m 2; rw [monomOf_apply_2]; simp [ν]
      · change monomOf d ν 3 = m 3; rw [monomOf_apply_3]; simp [ν]
    have hcoeff := coeff_symA_monomOf d a ν hnn hle
    rw [hmeq] at hcoeff
    exact hcoeff
  · simp only [hwt, ↓reduceIte]
    unfold symA
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ν hν => ?_
    rw [MvPolynomial.coeff_monomial]
    have hne : monomOf d ν ≠ m := fun heq => hwt (heq ▸ monomOf_weight (Finset.mem_filter.mp hν).2)
    simp [hne]

private lemma symA_hom (d : ℕ) (a : RingA) : (symA d a).IsHomogeneous d := by
  intro m hm
  rw [coeff_symA_eq] at hm
  split_ifs at hm with hwt
  · exact hwt
  · exact False.elim (hm rfl)

private lemma symA_add (d : ℕ) (a b : RingA) : symA d (a + b) = symA d a + symA d b := by
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_symA_eq, coeff_symA_eq, coeff_symA_eq]
  split_ifs
  · change PowerSeries.coeff d
      ((a.1.toFinsupp _ : PowerSeries ℂ) + (b.1.toFinsupp _ : PowerSeries ℂ)) = _
    rw [map_add]
  · simp

private lemma symA_neg (d : ℕ) (a : RingA) : symA d (-a) = -symA d a := by
  ext m
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_symA_eq, coeff_symA_eq]
  split_ifs
  · change PowerSeries.coeff d (-(a.1.toFinsupp _ : PowerSeries ℂ)) = _
    rw [map_neg]
  · simp

private lemma symA_smul (d : ℕ) (c : ℂ) (a : RingA) : symA d (c • a) = MvPolynomial.C c * symA d a := by
  ext m
  rw [MvPolynomial.coeff_C_mul, coeff_symA_eq, coeff_symA_eq]
  split_ifs
  · change PowerSeries.coeff d (c • (a.1.toFinsupp _ : PowerSeries ℂ)) = _
    rw [map_smul, smul_eq_mul]
  · simp

private lemma symA_ker (d : ℕ) {a : RingA} (ha : a ∈ 𝔫A ^ d) :
    symA d a = 0 ↔ a ∈ 𝔫A ^ (d + 1) := by
  rw [mem_𝔫A_pow_iff] at ha ⊢
  constructor
  · intro h0 ν hν
    by_cases hle : degNat ν ≤ d
    · rw [show max (d + 1) (degNat ν) = d + 1 by omega, B_dvd_tB_pow_iff]
      intro k hk
      by_cases hkd : k < d
      · have hda := ha ν hν
        rw [show max d (degNat ν) = d by omega] at hda
        exact (B_dvd_tB_pow_iff _ d).mp hda k hkd
      · have hkeq : k = d := by omega
        rw [hkeq]
        have hc := congr_arg (fun p : Poly4 => p.coeff (monomOf d ν)) h0
        rw [coeff_symA_monomOf d a ν (a.2 ν hν).1 hle] at hc
        simpa using hc
    · rw [show max (d + 1) (degNat ν) = degNat ν by omega]
      exact (a.2 ν hν).2
  · intro ha1
    ext m
    rw [coeff_symA_eq, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hwt
    · let ν : HGrp := ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)]
      by_cases hν : a.1.toFinsupp ν = 0
      · change PowerSeries.coeff d ((a.1.toFinsupp ν : B) : PowerSeries ℂ) = 0
        rw [hν]; simp
      · have hdeg : degNat ν ≤ d := by
          have : (Finsupp.weight 1) m = ∑ i : Fin 4, m i := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
            simp
          rw [this, Fin.sum_univ_four] at hwt
          unfold degNat; rw [Fin.sum_univ_three]; simp [ν]; omega
        have hdvd := ha1 ν hν
        rw [show max (d + 1) (degNat ν) = d + 1 by omega] at hdvd
        exact (B_dvd_tB_pow_iff _ (d + 1)).mp hdvd d (Nat.lt_succ_self d)
    · rfl

private lemma symA_eq_zero_of_mem_succ (d : ℕ) {a : RingA} (ha : a ∈ 𝔫A ^ (d + 1)) :
    symA d a = 0 :=
  (symA_ker d (Ideal.pow_le_pow_right (Nat.le_succ d) ha)).mpr ha

private lemma symA_mul_tA (d : ℕ) (a : RingA) :
    symA (d + 1) (a * tA) = symA d a * MvPolynomial.X 0 := by
  ext m
  rw [coeff_symA_eq, MvPolynomial.coeff_mul_X']
  have hwt_iff : (Finsupp.weight 1) m = d + 1 → 0 ∈ m.support →
      (Finsupp.weight 1) (m - Finsupp.single (0 : Fin 4) (1 : ℕ)) = d := by
    intro hwt hm0
    have hge : Finsupp.single (0 : Fin 4) (1 : ℕ) ≤ m := by
      intro i
      by_cases hi : i = 0
      · subst hi; have := Finsupp.mem_support_iff.mp hm0; simp; omega
      · simp [Finsupp.single_eq_of_ne hi]
    have hsplit := tsub_add_cancel_of_le hge
    have hw : (Finsupp.weight 1) (m - Finsupp.single (0 : Fin 4) (1 : ℕ)) + 1 =
        (Finsupp.weight 1) m := by
      conv_rhs => rw [← hsplit]
      rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp
    omega
  have hcoeff_t : ∀ ν : HGrp, (a.1 * Smash.tS).toFinsupp ν = a.1.toFinsupp ν * tB := by
    intro ν
    rw [Smash.coeff_mul_eq, Smash.tS_support]
    simp only [Finset.sum_singleton, add_zero, tau_zero_apply, Smash.tS_toFinsupp,
      Finsupp.single_eq_same]
    by_cases hmem : ν ∈ a.1.toFinsupp.support
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : a.1.toFinsupp ν = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hne : μ ≠ ν := fun heq => hmem (heq ▸ hμ)
      simp [hne]
  split_ifs with hwt hm0 hm0'
  · rw [coeff_symA_eq]
    have hwt' := hwt_iff hwt hm0
    simp only [hwt', ↓reduceIte]
    have hvec : ![( (m - Finsupp.single (0 : Fin 4) (1 : ℕ)) 1 : ℤ),
        ((m - Finsupp.single (0 : Fin 4) (1 : ℕ)) 2 : ℤ),
        ((m - Finsupp.single (0 : Fin 4) (1 : ℕ)) 3 : ℤ)] = ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)] := by
      funext j; fin_cases j <;> simp
    rw [hvec]
    change PowerSeries.coeff (d + 1) (((a.1 * Smash.tS).toFinsupp _ : B) : PowerSeries ℂ) = _
    rw [hcoeff_t, Subalgebra.coe_mul]
    change PowerSeries.coeff (d + 1) ((a.1.toFinsupp _ : PowerSeries ℂ) * PowerSeries.X) = _
    rw [mul_comm, PowerSeries.coeff_succ_X_mul]
  · have hm0z : m 0 = 0 := by
      by_contra hne; exact hm0 (Finsupp.mem_support_iff.mpr hne)
    let ν : HGrp := ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)]
    change PowerSeries.coeff (d + 1) (((a.1 * Smash.tS).toFinsupp ν : B) : PowerSeries ℂ) = 0
    rw [hcoeff_t]
    by_cases hν : a.1.toFinsupp ν = 0
    · simp [hν]
    · have hdeg : degNat ν = d + 1 := by
        have : (Finsupp.weight 1) m = ∑ i : Fin 4, m i := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp
        rw [this, Fin.sum_univ_four, hm0z, zero_add] at hwt
        unfold degNat; rw [Fin.sum_univ_three]; simp [ν]; exact hwt
      have hdvd : tB ^ (d + 1) ∣ a.1.toFinsupp ν := hdeg ▸ (a.2 ν hν).2
      have hdvd2 : tB ^ (d + 2) ∣ a.1.toFinsupp ν * tB := by
        rw [pow_succ]; exact mul_dvd_mul_right hdvd tB
      exact (B_dvd_tB_pow_iff _ (d + 2)).mp hdvd2 (d + 1) (Nat.lt_succ_self _)
  · rw [coeff_symA_eq]
    have hnot : (Finsupp.weight 1) (m - Finsupp.single (0 : Fin 4) (1 : ℕ)) ≠ d := by
      intro heq
      apply hwt
      have hge : Finsupp.single (0 : Fin 4) (1 : ℕ) ≤ m := by
        intro i
        by_cases hi : i = 0
        · subst hi; have := Finsupp.mem_support_iff.mp hm0'; simp; omega
        · simp [Finsupp.single_eq_of_ne hi]
      have hsplit := tsub_add_cancel_of_le hge
      conv_lhs => rw [← hsplit]
      rw [map_add, heq, weight_single]
    simp [hnot]
  · rfl

private lemma symA_mul_xA (d : ℕ) {a : RingA} (ha : a ∈ 𝔫A ^ d) (j : Fin 3) :
    symA (d + 1) (a * xA j) = symA d a * MvPolynomial.X j.succ := by
  ext m
  rw [coeff_symA_eq, MvPolynomial.coeff_mul_X']
  have hcoeff_x : ∀ ν : HGrp,
      (a.1 * Smash.xS j).toFinsupp ν = tau (eBasis j) (a.1.toFinsupp (ν - eBasis j) * tB) := by
    intro ν
    rw [Smash.xS_eq_single, Smash.coeff_mul_eq]
    have hsupp : (Smash.single (eBasis j) (tau (eBasis j) tB)).toFinsupp.support = {eBasis j} := by
      ext ρ
      simp only [Smash.single_toFinsupp, Finsupp.mem_support_iff, Finset.mem_singleton,
        Finsupp.single_apply]
      have hne : tau (eBasis j) tB ≠ 0 := fun h => tB_ne_zero ((tau (eBasis j)).injective (by simpa using h))
      split_ifs with h0
      · subst h0; simp [hne]
      · simp [Ne.symm h0]
    rw [hsupp]
    simp only [Finset.sum_singleton, Smash.single_toFinsupp, Finsupp.single_eq_same, map_mul]
    by_cases hmem : ν - eBasis j ∈ a.1.toFinsupp.support
    · rw [Finset.sum_eq_single (ν - eBasis j)]
      · simp
      · intro μ _ hne
        have : μ + eBasis j ≠ ν := fun heq => hne (eq_sub_of_add_eq heq)
        simp [this]
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : a.1.toFinsupp (ν - eBasis j) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, map_zero, zero_mul]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have : μ + eBasis j ≠ ν := fun heq => hmem (eq_sub_of_add_eq heq ▸ hμ)
      simp [this]
  split_ifs with hwt hmj hmj'
  · rw [coeff_symA_eq]
    have hge : Finsupp.single j.succ (1 : ℕ) ≤ m := by
      intro i
      by_cases hi : i = j.succ
      · subst hi; have := Finsupp.mem_support_iff.mp hmj; simp; omega
      · simp [Finsupp.single_eq_of_ne hi]
    have hwt' : (Finsupp.weight 1) (m - Finsupp.single j.succ (1 : ℕ)) = d := by
      have hsplit := tsub_add_cancel_of_le hge
      have hw : (Finsupp.weight 1) (m - Finsupp.single j.succ (1 : ℕ)) + 1 = (Finsupp.weight 1) m := by
        conv_rhs => rw [← hsplit]
        rw [map_add, weight_single]
      omega
    simp only [hwt', ↓reduceIte]
    let ν : HGrp := ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)]
    let ν' : HGrp := ![((m - Finsupp.single j.succ (1 : ℕ)) 1 : ℤ),
      ((m - Finsupp.single j.succ (1 : ℕ)) 2 : ℤ),
      ((m - Finsupp.single j.succ (1 : ℕ)) 3 : ℤ)]
    have hsub : ν - eBasis j = ν' := by
      have hpos : 1 ≤ m j.succ := by
        have := Finsupp.mem_support_iff.mp hmj; omega
      funext i
      fin_cases j
      · have hpos1 : 1 ≤ m 1 := hpos
        fin_cases i <;> simp [ν, ν', eBasis]
        omega
      · have hpos2 : 1 ≤ m 2 := hpos
        fin_cases i <;> simp [ν, ν', eBasis]
        omega
      · have hpos3 : 1 ≤ m 3 := hpos
        fin_cases i <;> simp [ν, ν', eBasis]
        omega
    change PowerSeries.coeff (d + 1) (((a.1 * Smash.xS j).toFinsupp ν : B) : PowerSeries ℂ) =
      PowerSeries.coeff d ((a.1.toFinsupp ν' : B) : PowerSeries ℂ)
    rw [hcoeff_x, hsub]
    by_cases hν' : a.1.toFinsupp ν' = 0
    · rw [hν']; simp
    · have ha' := (mem_𝔫A_pow_iff d a).mp ha ν' hν'
      have hdvd_d : tB ^ d ∣ a.1.toFinsupp ν' := dvd_trans (pow_dvd_pow tB (le_max_left d _)) ha'
      have hdvd_d1 : tB ^ (d + 1) ∣ a.1.toFinsupp ν' * tB := by
        rw [pow_succ]; exact mul_dvd_mul_right hdvd_d tB
      rw [coeff_k_tau_of_dvd (eBasis j) (d + 1) hdvd_d1, Subalgebra.coe_mul]
      change PowerSeries.coeff (d + 1) ((a.1.toFinsupp ν' : PowerSeries ℂ) * PowerSeries.X) = _
      rw [mul_comm, PowerSeries.coeff_succ_X_mul]
  · have hmjz : m j.succ = 0 := by
      by_contra hne; exact hmj (Finsupp.mem_support_iff.mpr hne)
    let ν : HGrp := ![(m 1 : ℤ), (m 2 : ℤ), (m 3 : ℤ)]
    change PowerSeries.coeff (d + 1) (((a.1 * Smash.xS j).toFinsupp ν : B) : PowerSeries ℂ) = 0
    rw [hcoeff_x]
    have hneg : (ν - eBasis j) j < 0 := by
      fin_cases j
      · have hm1 : m 1 = 0 := hmjz
        simp [ν, eBasis, hm1]
      · have hm2 : m 2 = 0 := hmjz
        simp [ν, eBasis, hm2]
      · have hm3 : m 3 = 0 := hmjz
        simp [ν, eBasis, hm3]
    have h0 : a.1.toFinsupp (ν - eBasis j) = 0 := by
      by_contra hne
      have hnn := (a.2 (ν - eBasis j) hne).1 j
      omega
    simp [h0]
  · rw [coeff_symA_eq]
    have hnot : (Finsupp.weight 1) (m - Finsupp.single j.succ (1 : ℕ)) ≠ d := by
      intro heq; apply hwt
      have hge : Finsupp.single j.succ (1 : ℕ) ≤ m := by
        intro i
        by_cases hi : i = j.succ
        · subst hi; have := Finsupp.mem_support_iff.mp hmj'; simp; omega
        · simp [Finsupp.single_eq_of_ne hi]
      have hsplit := tsub_add_cancel_of_le hge
      conv_lhs => rw [← hsplit]
      rw [map_add, heq, weight_single]
    simp [hnot]
  · rfl

private lemma symA_surj (d : ℕ) (p : Poly4) (hp : p.IsHomogeneous d) :
    ∃ a ∈ 𝔫A ^ d, symA d a = p := by
  have hmonom : ∀ (m : Fin 4 →₀ ℕ), (Finsupp.weight 1) m = d →
      ∃ a ∈ 𝔫A ^ d, symA d a = MvPolynomial.monomial m 1 := by
    intro m hm
    have hwt : m 0 + m 1 + m 2 + m 3 = d := by
      have : (Finsupp.weight 1) m = ∑ i : Fin 4, m i := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp
      rw [this, Fin.sum_univ_four] at hm
      exact hm
    -- Build monomial by multiplying 1 by tA (m 0 times), xA 0 (m 1 times), xA 1 (m 2 times), xA 2 (m 3 times)
    have hmul_step : ∀ (n : ℕ) (a : RingA) (k : ℕ) (j : Fin 3),
        a ∈ 𝔫A ^ k → a * xA j ^ n ∈ 𝔫A ^ (k + n) ∧
        symA (k + n) (a * xA j ^ n) = symA k a * MvPolynomial.X j.succ ^ n := by
      intro n
      induction n with
      | zero => intro a k j ha; simp [ha]
      | succ n ih =>
        intro a k j ha
        rcases ih a k j ha with ⟨hmem, hsym⟩
        have hmem' : a * xA j ^ (n + 1) ∈ 𝔫A ^ (k + n + 1) := by
          rw [pow_succ, ← mul_assoc, Submodule.pow_succ]
          exact Submodule.mul_mem_mul hmem (Ideal.subset_span ⟨j.succ, by fin_cases j <;> rfl⟩)
        refine ⟨by simpa [add_assoc] using hmem', ?_⟩
        rw [show k + (n + 1) = (k + n) + 1 by omega, pow_succ, ← mul_assoc,
          symA_mul_xA (k + n) hmem j, hsym, pow_succ, mul_assoc]
    have hmul_t : ∀ (n : ℕ), tA ^ n ∈ 𝔫A ^ n ∧ symA n (tA ^ n) = MvPolynomial.X 0 ^ n := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ?_⟩
        ext m'
        rw [pow_zero, pow_zero, coeff_symA_eq, MvPolynomial.coeff_one]
        by_cases hm' : m' = 0
        · subst hm'
          have h0vec : (![(0 : ℤ), 0, 0] : HGrp) = 0 := by funext j; fin_cases j <;> rfl
          have h1 : (1 : Smash).toFinsupp 0 = 1 := by
            change (Finsupp.single (0 : HGrp) (1 : B)) 0 = 1; simp
          simp only [Finsupp.coe_zero, Pi.zero_apply, map_zero, ↓reduceIte, Nat.cast_zero,
            Subalgebra.coe_one]
          rw [h0vec, h1]
          simp
        · have hne : (Finsupp.weight 1) m' ≠ 0 := by
            intro hz
            apply hm'
            ext i
            have : (Finsupp.weight 1) m' = ∑ j : Fin 4, m' j := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
              simp
            rw [this] at hz
            exact Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)
          simp [hne, Ne.symm hm']
      | succ n ih =>
        refine ⟨Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (0 : Fin 4))) (n + 1), ?_⟩
        rw [pow_succ, symA_mul_tA, ih.2, pow_succ]
    rcases hmul_t (m 0) with ⟨h0m, h0s⟩
    rcases hmul_step (m 1) (tA ^ m 0) (m 0) 0 h0m with ⟨h1m, h1s⟩
    rcases hmul_step (m 2) (tA ^ m 0 * xA 0 ^ m 1) (m 0 + m 1) 1 h1m with ⟨h2m, h2s⟩
    rcases hmul_step (m 3) (tA ^ m 0 * xA 0 ^ m 1 * xA 1 ^ m 2) (m 0 + m 1 + m 2) 2 h2m with ⟨h3m, h3s⟩
    rw [hwt] at h3m h3s
    refine ⟨tA ^ m 0 * xA 0 ^ m 1 * xA 1 ^ m 2 * xA 2 ^ m 3, h3m, ?_⟩
    rw [h3s, h2s, h1s, h0s]
    have hmon : MvPolynomial.monomial m (1 : ℂ) =
        MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 := by
      have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
          Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hm_eq]
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    exact hmon.symm
  have hterm : ∀ m ∈ p.support, ∃ a ∈ 𝔫A ^ d, symA d a = MvPolynomial.monomial m (p.coeff m) := by
    intro m hm
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨a, ha, hsym⟩ := hmonom m hdeg
    refine ⟨p.coeff m • a, ?_, ?_⟩
    · rw [Algebra.smul_def]; exact (𝔫A ^ d).mul_mem_left _ ha
    · rw [symA_smul, hsym, MvPolynomial.C_mul_monomial, mul_one]
  choose afun hafun_mem hafun_sym using hterm
  refine ⟨∑ m ∈ p.support.attach, afun m.1 m.2, (𝔫A ^ d).sum_mem fun m _ => hafun_mem m.1 m.2, ?_⟩
  have hsum_sym : ∀ (s : Finset { x // x ∈ p.support }),
      symA d (∑ m ∈ s, afun m.1 m.2) = ∑ m ∈ s, symA d (afun m.1 m.2) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact symA_eq_zero_of_mem_succ d (𝔫A ^ (d + 1)).zero_mem
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, symA_add, ih]
  rw [hsum_sym]
  conv_rhs => rw [p.as_sum, ← Finset.sum_attach p.support]
  exact Finset.sum_congr rfl fun m _ => hafun_sym m.1 m.2

/-- Principal symbol on RingT lifted from symA via quotMod (d + 1). -/
noncomputable def symT (d : ℕ) (x : RingT) : Poly4 :=
  symA d (Ideal.Quotient.mk_surjective (quotMod (d + 1) x)).choose

private lemma symT_eq_symA_of_quot (d : ℕ) {x : RingT} {a : RingA}
    (h : quotMod (d + 1) x = Ideal.Quotient.mk (𝔫A ^ (d + 1)) a) :
    symT d x = symA d a := by
  unfold symT
  set b := (Ideal.Quotient.mk_surjective (quotMod (d + 1) x)).choose
  have hb : Ideal.Quotient.mk (𝔫A ^ (d + 1)) b = quotMod (d + 1) x :=
    (Ideal.Quotient.mk_surjective (quotMod (d + 1) x)).choose_spec
  have hdiff : b - a ∈ 𝔫A ^ (d + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, hb, h, sub_self]
  have h0 : symA d (b - a) = 0 := symA_eq_zero_of_mem_succ d hdiff
  rw [sub_eq_add_neg, symA_add, symA_neg] at h0
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)

private lemma symT_numT (d : ℕ) (a : RingA) : symT d (numT a) = symA d a :=
  symT_eq_symA_of_quot d (quotMod_numT (d + 1) a)

private lemma quotMod_factor (k : ℕ) (y : RingT) :
    quotMod k y =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k)) (quotMod (k + 1) y) := by
  induction y using OreLocalization.ind with | _ r s =>
  have hmul : numT (s : RingA) * (r /ₒ s) = numT r := OreLocalization.mul_cancel
  have hs_unit : IsUnit (numT (s : RingA)) :=
    T_isUnit_of_not_mem_𝔪T _ (fun hm => by
      rw [← Submodule.pow_one 𝔪T, mem_𝔪T_pow_iff, quotMod_numT] at hm
      have hmem : (s : RingA) ∈ 𝔫A ^ 1 := Ideal.Quotient.eq_zero_iff_mem.mp hm
      rw [Submodule.pow_one] at hmem
      exact (mem_S_ore_iff _).mp s.2 hmem)
  apply (hs_unit.map (quotMod k)).mul_left_cancel
  rw [← RingHom.map_mul, hmul, quotMod_numT k r, quotMod_numT k (s : RingA)]
  let fac := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := 𝔫A) (Nat.le_succ k))
  have h2 : fac (quotMod (k + 1) (numT (s : RingA))) * fac (quotMod (k + 1) (r /ₒ s)) =
      fac (quotMod (k + 1) (numT r)) := by
    rw [← RingHom.map_mul, ← RingHom.map_mul, hmul]
  rw [quotMod_numT (k + 1) (s : RingA), quotMod_numT (k + 1) r] at h2
  have hfs : fac (Ideal.Quotient.mk (𝔫A ^ (k + 1)) (s : RingA)) =
      Ideal.Quotient.mk (𝔫A ^ k) (s : RingA) := Ideal.Quotient.factor_mk _ _
  have hfr : fac (Ideal.Quotient.mk (𝔫A ^ (k + 1)) r) =
      Ideal.Quotient.mk (𝔫A ^ k) r := Ideal.Quotient.factor_mk _ _
  rw [hfs, hfr] at h2
  exact h2.symm

/-- The Koszul generators s_j, α_j, β_j in RingT. -/
noncomputable def sA (j : Fin 3) : RingA := xA j - Smash.lamVal j • tA
noncomputable def αA (j : Fin 3) : RingA := (sigmaA 0).symm (sA j)
noncomputable def βA (j : Fin 3) : RingA := (sigmaA 0).symm (αA j)

noncomputable def sT (j : Fin 3) : RingT := numT (sA j)
noncomputable def αT (j : Fin 3) : RingT := numT (αA j)
noncomputable def βT (j : Fin 3) : RingT := numT (βA j)

lemma αT_mul_sT_symm (i j : Fin 3) : αT i * sT j = αT j * sT i := by
  unfold αT sT
  rw [← map_mul, ← map_mul]
  exact congr_arg numT (Subtype.ext (Smash.adT_s_mul_s_symm i j))

lemma βT_mul_αT_symm (i j : Fin 3) : βT i * αT j = βT j * αT i := by
  unfold βT αT
  rw [← map_mul, ← map_mul]
  have h : αA i * sA j = αA j * sA i := Subtype.ext (Smash.adT_s_mul_s_symm i j)
  have h2 := congr_arg (sigmaA 0).symm h
  exact congr_arg numT (by simpa [map_mul, βA, αA] using h2)

lemma αA_mul_tA (j : Fin 3) : αA j * tA = tA * sA j := by
  have h := hnormA 0 (αA j)
  change αA j * tA = tA * sigmaA 0 ((sigmaA 0).symm (sA j)) at h
  rwa [RingEquiv.apply_symm_apply] at h

lemma βA_mul_tA (j : Fin 3) : βA j * tA = tA * αA j := by
  have h := hnormA 0 (βA j)
  change βA j * tA = tA * sigmaA 0 ((sigmaA 0).symm (αA j)) at h
  rwa [RingEquiv.apply_symm_apply] at h

lemma αT_mul_tT (j : Fin 3) : αT j * numT tA = numT tA * sT j := by
  unfold αT sT; rw [← map_mul, ← map_mul, αA_mul_tA]

lemma βT_mul_tT (j : Fin 3) : βT j * numT tA = numT tA * αT j := by
  unfold βT αT; rw [← map_mul, ← map_mul, βA_mul_tA]

lemma sA_mem_𝔫A (j : Fin 3) : sA j ∈ 𝔫A := by
  unfold sA
  have hxj : xA j ∈ 𝔫A := by
    fin_cases j
    · exact Ideal.subset_span (Set.mem_range_self (1 : Fin 4))
    · exact Ideal.subset_span (Set.mem_range_self (2 : Fin 4))
    · exact Ideal.subset_span (Set.mem_range_self (3 : Fin 4))
  refine 𝔫A.sub_mem hxj ?_
  rw [Algebra.smul_def]
  exact 𝔫A.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self (0 : Fin 4)))

lemma αA_sub_sA_mem_𝔫A_sq (j : Fin 3) : αA j - sA j ∈ 𝔫A ^ 2 := by
  rw [mem_𝔫A_pow_iff]
  intro ν hν
  have hval : (αA j - sA j).1 = Smash.adT (Smash.xS j) - Smash.xS j := by
    change Smash.adT (Smash.xS j - Smash.lamVal j • Smash.tS) -
      (Smash.xS j - Smash.lamVal j • Smash.tS) = _
    have hsm : Smash.adT (Smash.lamVal j • Smash.tS) = Smash.lamVal j • Smash.tS := by
      apply Smash.ext; intro ρ
      simp only [Smash.adT_coeff, Smash.smul_toFinsupp, Finsupp.coe_smul, Pi.smul_apply]
      rw [Smash.tS_toFinsupp]
      by_cases h0 : ρ = 0
      · subst h0; simp [wUnit_zero]
      · simp [Finsupp.single_eq_of_ne h0]
    rw [map_sub, hsm]; abel
  rw [hval] at hν ⊢
  have hcoeff : (Smash.adT (Smash.xS j) - Smash.xS j).toFinsupp ν =
      ((wUnit ν : B) - 1) * (Smash.xS j).toFinsupp ν := by
    rw [Smash.sub_toFinsupp, Finsupp.sub_apply, Smash.adT_coeff]; ring
  rw [hcoeff, Smash.xS_eq_single] at hν ⊢
  have h0 : ν = eBasis j := by
    by_contra hne
    apply hν
    change ((wUnit ν : B) - 1) * (Finsupp.single (eBasis j) (tau (eBasis j) tB)) ν = 0
    rw [Finsupp.single_eq_of_ne hne, mul_zero]
  subst h0
  rw [degNat_eBasis, max_eq_left (by omega : 1 ≤ 2), Smash.single_toFinsupp, Finsupp.single_eq_same,
    tau_tB_eq]
  have hdvd1 : tB ^ 1 ∣ (wUnit (eBasis j) : B) - 1 := by
    rw [B_dvd_tB_pow_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, coeff_zero_wUnit]
    simp
  rw [pow_one] at hdvd1
  have : ((wUnit (eBasis j) : B) - 1) * (tB * (wUnit (eBasis j) : B)) =
      (((wUnit (eBasis j) : B) - 1) * tB) * (wUnit (eBasis j) : B) := by ring
  rw [this, pow_two]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_right hdvd1 tB) _

lemma βA_sub_αA_mem_𝔫A_sq (j : Fin 3) : βA j - αA j ∈ 𝔫A ^ 2 := by
  have h := αA_sub_sA_mem_𝔫A_sq j
  rw [mem_𝔫A_pow_iff] at h ⊢
  intro ν hν
  have heq : (βA j - αA j).1 = Smash.adT (αA j - sA j).1 := by
    change Smash.adT (αA j).1 - Smash.adT (sA j).1 = Smash.adT ((αA j).1 - (sA j).1)
    rw [map_sub]
  rw [heq, Smash.adT_coeff] at hν ⊢
  have hne : (αA j - sA j).1.toFinsupp ν ≠ 0 := right_ne_zero_of_mul hν
  exact dvd_mul_of_dvd_right (h ν hne) _

lemma αA_mem_𝔫A (j : Fin 3) : αA j ∈ 𝔫A := by
  have h1 := Ideal.pow_le_pow_right (by omega : 1 ≤ 2) (αA_sub_sA_mem_𝔫A_sq j)
  rw [Submodule.pow_one] at h1
  have : αA j = (αA j - sA j) + sA j := by abel
  rw [this]; exact 𝔫A.add_mem h1 (sA_mem_𝔫A j)

lemma βA_mem_𝔫A (j : Fin 3) : βA j ∈ 𝔫A := by
  have h1 := Ideal.pow_le_pow_right (by omega : 1 ≤ 2) (βA_sub_αA_mem_𝔫A_sq j)
  rw [Submodule.pow_one] at h1
  have : βA j = (βA j - αA j) + αA j := by abel
  rw [this]; exact 𝔫A.add_mem h1 (αA_mem_𝔫A j)

lemma sT_mem_𝔪T (j : Fin 3) : sT j ∈ 𝔪T := by
  have h := numT_mem_𝔪T_pow (p := 1) (by rw [Submodule.pow_one]; exact sA_mem_𝔫A j)
  rwa [Submodule.pow_one] at h

lemma αT_mem_𝔪T (j : Fin 3) : αT j ∈ 𝔪T := by
  have h := numT_mem_𝔪T_pow (p := 1) (by rw [Submodule.pow_one]; exact αA_mem_𝔫A j)
  rwa [Submodule.pow_one] at h

lemma βT_mem_𝔪T (j : Fin 3) : βT j ∈ 𝔪T := by
  have h := numT_mem_𝔪T_pow (p := 1) (by rw [Submodule.pow_one]; exact βA_mem_𝔫A j)
  rwa [Submodule.pow_one] at h

private lemma symT_mul_sT (d : ℕ) {x : RingT} (hx : x ∈ 𝔪T ^ d) (j : Fin 3) :
    symT (d + 1) (x * sT j) = symT d x * WPoly Smash.lamVal j := by
  obtain ⟨a, ha_eq⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 2) x)
  have ha_d1 : quotMod (d + 1) x = Ideal.Quotient.mk (𝔫A ^ (d + 1)) a := by
    rw [quotMod_factor (d + 1) x, ← ha_eq, Ideal.Quotient.factor_mk]
  have ha_d : a ∈ 𝔫A ^ d := by
    have h0 : quotMod d x = 0 := (mem_𝔪T_pow_iff d x).mp hx
    rw [quotMod_factor d x, ha_d1, Ideal.Quotient.factor_mk] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hmul_q : quotMod (d + 2) (x * sT j) = Ideal.Quotient.mk (𝔫A ^ (d + 2)) (a * sA j) := by
    rw [RingHom.map_mul, ← ha_eq, sT, quotMod_numT, RingHom.map_mul]
  rw [symT_eq_symA_of_quot (d + 1) hmul_q, symT_eq_symA_of_quot d ha_d1]
  unfold sA WPoly
  rw [mul_sub, sub_eq_add_neg, symA_add, symA_neg, symA_mul_xA d ha_d j, mul_smul_comm,
    symA_smul, symA_mul_tA]
  ring

/-- Complete SymbolData for (RingT, 𝔪T, lamVal, sT, αT, βT). -/
noncomputable def symbolDataT : SymbolData RingT 𝔪T Smash.lamVal sT αT βT where
  sym := symT
  s_mem := sT_mem_𝔪T
  α_mem := αT_mem_𝔪T
  β_mem := βT_mem_𝔪T
  sym_hom d x _ := symA_hom d _
  sym_ker d x hx := by
    obtain ⟨a, ha_eq⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 1) x)
    have hx_a : a ∈ 𝔫A ^ d := by
      have h0 : quotMod d x = 0 := (mem_𝔪T_pow_iff d x).mp hx
      rw [quotMod_factor d x, ← ha_eq, Ideal.Quotient.factor_mk] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [symT_eq_symA_of_quot d ha_eq.symm, symA_ker d hx_a, mem_𝔪T_pow_iff (d + 1) x, ← ha_eq,
      Ideal.Quotient.eq_zero_iff_mem]
  sym_surj d p hp := by
    obtain ⟨a, ha, hsym⟩ := symA_surj d p hp
    exact ⟨numT a, numT_mem_𝔪T_pow ha, by rw [symT_numT, hsym]⟩
  sym_add d x y _ _ := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 1) x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 1) y)
    have hab : quotMod (d + 1) (x + y) = Ideal.Quotient.mk (𝔫A ^ (d + 1)) (a + b) := by
      rw [RingHom.map_add, RingHom.map_add, ha, hb]
    rw [symT_eq_symA_of_quot d hab, symT_eq_symA_of_quot d ha.symm,
      symT_eq_symA_of_quot d hb.symm, symA_add]
  sym_neg d x _ := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 1) x)
    have hna : quotMod (d + 1) (-x) = Ideal.Quotient.mk (𝔫A ^ (d + 1)) (-a) := by
      rw [RingHom.map_neg, RingHom.map_neg, ha]
    rw [symT_eq_symA_of_quot d hna, symT_eq_symA_of_quot d ha.symm, symA_neg]
  sym_s d x hx j := symT_mul_sT d hx j
  sym_α d x hx j := by
    have hdiff : x * αT j - x * sT j ∈ 𝔪T ^ (d + 2) := by
      rw [← mul_sub]
      have h2 : αT j - sT j ∈ 𝔪T ^ 2 := by
        unfold αT sT; rw [← map_sub]; exact numT_mem_𝔪T_pow (αA_sub_sA_mem_𝔫A_sq j)
      exact ideal_pow_mul_pow_le 𝔪T d 2 (Submodule.mul_mem_mul hx h2)
    have hq : quotMod (d + 2) (x * αT j) = quotMod (d + 2) (x * sT j) := by
      have h0 : quotMod (d + 2) (x * αT j - x * sT j) = 0 := (mem_𝔪T_pow_iff (d + 2) _).mp hdiff
      rw [RingHom.map_sub] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 2) (x * sT j))
    rw [symT_eq_symA_of_quot (d + 1) (hq.trans ha.symm), ← symT_eq_symA_of_quot (d + 1) ha.symm]
    exact symT_mul_sT d hx j
  sym_β d x hx j := by
    have hdiff : x * βT j - x * sT j ∈ 𝔪T ^ (d + 2) := by
      rw [← mul_sub]
      have h2 : βT j - sT j ∈ 𝔪T ^ 2 := by
        unfold βT sT; rw [← map_sub]
        have hba : βA j - sA j = (βA j - αA j) + (αA j - sA j) := by abel
        rw [hba]
        exact numT_mem_𝔪T_pow ((𝔫A ^ 2).add_mem (βA_sub_αA_mem_𝔫A_sq j) (αA_sub_sA_mem_𝔫A_sq j))
      exact ideal_pow_mul_pow_le 𝔪T d 2 (Submodule.mul_mem_mul hx h2)
    have hq : quotMod (d + 2) (x * βT j) = quotMod (d + 2) (x * sT j) := by
      have h0 : quotMod (d + 2) (x * βT j - x * sT j) = 0 := (mem_𝔪T_pow_iff (d + 2) _).mp hdiff
      rw [RingHom.map_sub] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (quotMod (d + 2) (x * sT j))
    rw [symT_eq_symA_of_quot (d + 1) (hq.trans ha.symm), ← symT_eq_symA_of_quot (d + 1) ha.symm]
    exact symT_mul_sT d hx j

/-- Lemma 6.1(1) for RingT. -/
theorem relations_of_sT (v : Fin 3 → RingT) (hv : ∑ j : Fin 3, v j * sT j = 0) :
    ∃ u : Fin 3 → RingT, v = mulQ αT u :=
  lift_koszul_rel symbolDataT αT_mul_sT_symm T_adic_separated_pi v hv

/-- Lemma 6.1(2) for RingT. -/
theorem ker_of_mulQ_T (v : Fin 3 → RingT) (hv : mulQ αT v = 0) :
    ∃ a : RingT, v = mulE βT a :=
  lift_koszul_ker symbolDataT βT_mul_αT_symm T_adic_separated_pi v hv

end JacobsonRefute.Main
