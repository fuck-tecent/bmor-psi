import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part020
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WienerIkehara
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part005
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part006

section
namespace GoldbachDot.HinzPrincipalMangoldt
open Complex Set Filter
open HinzGoldenEuler HinzGoldenSlope HinzGoldenEulerBoundary HinzEulerDerivative HinzEulerPrimePowers
open HinzDirichletGrouping HinzPrincipalTauberianBoundary HinzPrincipalPole
open scoped Classical NumberField Topology
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

abbrev PP := Σ _ : PS, ℕ

noncomputable def ppNorm (j : PP) : ℕ := (Ideal.absNorm j.1.asIdeal)^(j.2+1)

noncomputable def ppLog (j : PP) : ℝ := Real.log (N j.1)

noncomputable def mangoldtCoeff (n : ℕ) : ℝ := ∑' j : {j : PP // ppNorm j=n}, ppLog j.1

theorem ppNorm_ne_zero (j : PP) : ppNorm j≠0 :=
  pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr j.1.ne_bot)

theorem ppLog_nonneg (j : PP) : 0≤ppLog j := Real.log_nonneg (by linarith [N_ge_two j.1])

theorem mangoldtCoeff_nonneg : 0≤mangoldtCoeff := fun _ => tsum_nonneg fun j => ppLog_nonneg j.1

theorem ppTerm_eq (j : PP) (z : ℂ) :
    powerTerm (N j.1) 1 z j.2 = (ppLog j:ℂ)*(ppNorm j:ℂ)^(-z) := by
  have h0 : 0<N j.1 := by linarith [N_ge_two j.1]
  have hN : (N j.1:ℂ)≠0 := by exact_mod_cast h0.ne'
  have hu : localPower (N j.1) 1 z = (N j.1:ℂ)^(-z) := by
    rw [localPower,one_mul,Complex.cpow_def_of_ne_zero hN,← Complex.ofReal_log h0.le,mul_comm (-z)]
  rw [powerTerm,hu]
  change (ppLog j:ℂ)*((Ideal.absNorm j.1.asIdeal:ℂ)^(-z))^(j.2+1) = _
  rw [←Complex.cpow_nat_mul,Complex.natCast_cpow_natCast_mul]
  simp [ppNorm]

theorem principal_mangoldt_LSeries {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) :
    -logDeriv (angularL ht hn hr 0) z = LSeries (fun n => (mangoldtCoeff n:ℂ)) z := by
  have he : logDeriv (angularL ht hn hr 0) z =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) 1 s)) z := by
    have hopen : IsOpen {w : ℂ | 1<w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hloc : z∈{w : ℂ | 1<w.re} := hz
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    filter_upwards [hopen.mem_nhds hloc] with w hw
    rw [angularL_logEuler_eq ht hn hr 0 hw]
    have hW (p : PS) : W ht hn hr 0 p=1 := mode_zero ht hn hr (hj p)
    simp only [hW]
  rw [he,negative_logDeriv_eq_prime_powers N (fun _ => 1) N_ge_two (by simp)
    (N_summable ht hn hr) hz]
  simp_rw [ppTerm_eq]
  have hs : Summable (fun j : PP => ‖(ppLog j:ℂ)*(ppNorm j:ℂ)^(-z)‖) := by
    simpa only [ppTerm_eq] using powerTerm_summable_sigma N (fun _ => 1) N_ge_two (by simp)
      (N_summable ht hn hr) hz
  rw [group_tsum_eq_LSeries ppNorm (fun j => (ppLog j:ℂ)) ppNorm_ne_zero z hs]
  apply congrArg (fun f => LSeries f z)
  funext n
  exact (Complex.ofReal_tsum (fun j : {j : PP // ppNorm j=n} => ppLog j.1)).symm

theorem tauberian_boundary_condition {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ G : ℂ→ℂ, ContinuousOn G {z : ℂ | 1≤z.re} ∧
      Set.EqOn G (fun z => LSeries (fun n => (mangoldtCoeff n:ℂ)) z-1/(z-1)) {z : ℂ | 1<z.re} := by
  refine ⟨fun z => -logDeriv (regularPrincipal ht hn hr) z,regularPrincipal_logderiv_continuous ht hn hr,?_⟩
  intro z hz
  exact (regularPrincipal_logderiv_agrees ht hn hr hz).trans (by rw [principal_mangoldt_LSeries ht hn hr hz])

end
end GoldbachDot.HinzPrincipalMangoldt

end

section
namespace GoldbachDot.HinzPrimeNormArithmetic
open Complex Set
open HinzGoldenSlope HinzGoldenEuler
open scoped Classical NumberField BigOperators
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem under_nat_prime (P : PS) :
    ∃ p : ℕ, p.Prime ∧ P.asIdeal.under ℤ = Ideal.span {(p:ℤ)} := by
  letI : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  have hmax : (P.asIdeal.under ℤ).IsMaximal := inferInstance
  have hnb : P.asIdeal.under ℤ ≠ ⊥ := by
    have hnon : ¬IsField ℤ := Int.not_isField
    exact Ring.ne_bot_of_isMaximal_of_not_isField hmax hnon
  exact (Ideal.isPrime_int_iff.mp hmax.isPrime).resolve_left hnb

theorem norm_above_rational_prime (P : PS) {p : ℕ} (he : P.asIdeal.under ℤ = Ideal.span {(p:ℤ)}) :
    Ideal.absNorm P.asIdeal = p ^ P.asIdeal.inertiaDeg ℤ := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : P.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := ⟨he.symm⟩
  simpa using (Ideal.natAbs_pow_inertiaDeg (p:ℤ) P.asIdeal).symm

theorem sum_inertiaDeg_le_two (p : ℕ) (hp : p.Prime) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ ≤ 2 := by
  let q : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hn : q≠⊥ := by simp [q,hp.ne_zero]
  have hpr : q.IsPrime := (Ideal.span_singleton_prime (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  letI : q.IsMaximal := hpr.isMaximal hn
  have hsum := Ideal.sum_ramification_inertia (𝓞 K) ℚ K hn
  have hK : Module.finrank ℚ K=2 := QuadraticAlgebra.finrank_eq_two (1:ℚ) 1
  rw [hK] at hsum
  change ∑ P ∈ IsDedekindDomain.primesOverFinset q (𝓞 K), P.inertiaDeg ℤ ≤ 2
  rw [← hsum]
  apply Finset.sum_le_sum
  intro P hP
  have hdata := (IsDedekindDomain.mem_primesOverFinset_iff hn _).mp hP
  letI : P.IsPrime := hdata.1
  letI : P.LiesOver q := hdata.2
  letI : P.IsMaximal := hdata.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hn hdata)
  have he : 0<q.ramificationIdx' P := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx q P hn]
    exact Ideal.ramificationIdx_pos ℤ P
  rw [← Ideal.inertiaDeg_eq_inertiaDeg' q P]
  exact Nat.le_mul_of_pos_left _ he


open HinzPrincipalMangoldt
open scoped ArithmeticFunction

theorem ppNorm_primePower (j : PP) :
    ∃ p k : ℕ, p.Prime ∧ k≠0 ∧ ppNorm j=p^k ∧ j.1.asIdeal.under ℤ = Ideal.span {(p:ℤ)} := by
  obtain ⟨p,hp,he⟩ := under_nat_prime j.1
  letI : j.1.asIdeal.IsPrime := j.1.isPrime
  have hpos : 0<j.1.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ _
  refine ⟨p,j.1.asIdeal.inertiaDeg ℤ*(j.2+1),hp,
    mul_ne_zero hpos.ne' (Nat.succ_ne_zero _),?_,he⟩
  rw [ppNorm,norm_above_rational_prime j.1 he,pow_mul]

theorem mangoldtCoeff_le_two_vonMangoldt (n : ℕ) :
    mangoldtCoeff n≤2*ArithmeticFunction.vonMangoldt n := by
  let T := {j : PP // ppNorm j=n}
  rcases isEmpty_or_nonempty T with hEmpty | ⟨j0⟩
  · letI : IsEmpty T := hEmpty
    change (∑' j : T, ppLog j.1) ≤ _
    rw [tsum_empty]
    exact mul_nonneg (by norm_num) (ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨jj⟩ := j0
  obtain ⟨p,k,hp,hk,hpow,hup⟩ := ppNorm_primePower jj.1
  have hn : n = p^k := jj.2.symm.trans hpow
  let q : Ideal ℤ := Ideal.span {(p:ℤ)}
  let U := IsDedekindDomain.primesOverFinset q (𝓞 K)
  have hq0 : q≠⊥ := by simp [q,hp.ne_zero]
  have hqprime : q.IsPrime := (Ideal.span_singleton_prime (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  letI : q.IsMaximal := hqprime.isMaximal hq0
  have hunder (j : T) : j.1.1.asIdeal.under ℤ = q := by
    obtain ⟨p',k',hp',hk',hpow',hu'⟩ := ppNorm_primePower j.1
    have hpn : p'∣n := j.2 ▸ (hpow' ▸ dvd_pow_self p' hk')
    have he : p'=p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp
      (hp'.dvd_of_dvd_pow (hn ▸ hpn))
    simpa [he,q] using hu'
  let φ (j : T) : Ideal (𝓞 K) := j.1.1.asIdeal
  have hφ (j : T) : φ j∈U := (IsDedekindDomain.mem_primesOverFinset_iff hq0 _).mpr
    ⟨j.1.1.isPrime,⟨(hunder j).symm⟩⟩
  have hInj : Function.Injective φ := by
    intro i j he
    have hP : i.1.1=j.1.1 := IsDedekindDomain.HeightOneSpectrum.ext he
    have hN : 2 ≤ Ideal.absNorm j.1.1.asIdeal := by
      have h := N_ge_two j.1.1
      change (2:ℝ) ≤ (Ideal.absNorm j.1.1.asIdeal:ℝ) at h
      exact_mod_cast h
    have hpp : (Ideal.absNorm j.1.1.asIdeal)^(i.1.2+1) =
        (Ideal.absNorm j.1.1.asIdeal)^(j.1.2+1) := by
      have hh := i.2.trans j.2.symm
      change (Ideal.absNorm i.1.1.asIdeal)^(i.1.2+1) =
        (Ideal.absNorm j.1.1.asIdeal)^(j.1.2+1) at hh
      rwa [hP] at hh
    have hK := Nat.pow_right_injective hN hpp
    apply Subtype.ext
    exact Sigma.ext hP (heq_of_eq (Nat.add_right_cancel hK))
  let E : T ↪ {P // P∈U} := ⟨fun j => ⟨φ j,hφ j⟩,fun _ _ h => hInj (congrArg Subtype.val h)⟩
  letI : Finite T := Finite.of_injective E E.injective
  letI : Fintype T := Fintype.ofFinite _
  let W (P : Ideal (𝓞 K)) : ℝ := (P.inertiaDeg ℤ:ℝ)*Real.log p
  have hweight (j : T) : ppLog j.1 = W (φ j) := by
    change Real.log (Ideal.absNorm j.1.1.asIdeal : ℝ) = _
    rw [norm_above_rational_prime j.1.1 (hunder j),Nat.cast_pow,Real.log_pow]
  have hW (P : Ideal (𝓞 K)) : 0≤W P := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  have hsum : mangoldtCoeff n ≤ ∑ P ∈ U,W P := by
    change (∑' j : T, ppLog j.1) ≤ _
    rw [tsum_fintype]
    simp_rw [hweight]
    rw [← Finset.sum_image hInj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro P hP
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hP
      exact hφ j) (fun P _ _ => hW P)
  refine hsum.trans ?_
  unfold W
  rw [← Finset.sum_mul,hn,ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have htwo : (∑ P ∈ U,(P.inertiaDeg ℤ:ℝ)) ≤ 2 := by
    exact_mod_cast sum_inertiaDeg_le_two p hp
  exact mul_le_mul_of_nonneg_right htwo (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

theorem mangoldtCoeff_sum_range_le (n : ℕ) :
    ∑ i ∈ Finset.range n,mangoldtCoeff i ≤ (2*(Real.log 4+4))*n := by
  have h := Finset.sum_le_sum (s:=Finset.range n) (fun i _ => mangoldtCoeff_le_two_vonMangoldt i)
  apply h.trans
  rw [← Finset.mul_sum]
  have hsub : Finset.range n ⊆ Finset.Icc 0 n := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_range.mp hi).le⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg (n:=i))
  have hc : ∑ i ∈ Finset.Icc 0 n,ArithmeticFunction.vonMangoldt i ≤ (Real.log 4+4)*n := by
    rw [← Finset.insert_left_Ioc (Nat.zero_le n),Finset.sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero,zero_add]
    simpa [Chebyshev.psi] using Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (Nat.cast_nonneg n)
  exact (mul_le_mul_of_nonneg_left (hh.trans hc) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end
end GoldbachDot.HinzPrimeNormArithmetic

end

section
namespace GoldbachDot.HinzPrincipalIdealPNT
open Filter HinzPrincipalMangoldt HinzPrimeNormArithmetic

 

theorem principal_ideal_psi_PNT {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 0 ⌊x⌋₊,mangoldtCoeff n)/x) atTop (nhds 1) := by
  obtain ⟨G,hGc,hGe⟩ := tauberian_boundary_condition ht hn hr
  exact WienerIkehara.tendsto_sum_div (C := 2*(Real.log 4+4)) (A := 1) (G := G)
    mangoldtCoeff_sum_range_le hGc hGe mangoldtCoeff_nonneg

end GoldbachDot.HinzPrincipalIdealPNT

end

section
namespace GoldbachDot.GoldenTypeI
open GoldenModulus (GMod)
open HinzVaughan (normI)
open scoped Classical BigOperators

noncomputable def typeIConstant (D : ℕ) : ℝ :=
  let F := 3+1/Real.log 2
  8*(2*(D:ℝ)*F+336*(D:ℝ)*F^2+84*(3+(D:ℝ))*F^2)

 


theorem hinz_typeI_quadratic {r s W H U Q : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (hQ : 1≤Q) (A B E : ℕ) (hB : 2*E+A+9≤B)
    (hU' : U≤(1+Real.log (W*H))^E) (hQ' : Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^B)
    (D : Finset GZ) (hd : ∀ d∈D, d≠0 ∧ 1 < Nat.card (GMod d) ∧ normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D, ∀ χ∈J d, GoldenGauss.PrimitiveOnCongruenceKernels χ) :
    ∃ I : Finset (Ideal GZ),
      (∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) ∧
      let T (d : GZ) (χ : MulChar (GMod d) ℂ) (x y : ℝ) : ℂ :=
        actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
        actualS3 htr hnm hW hH I x y χ
      ∃ X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ,
        (∀ d χ x y, ‖T d χ x y‖ ≤ ‖T d χ (X d χ) (Y d χ)‖) ∧
        (∑ d ∈ D, charMean (J d) (fun χ => T d χ (X d χ) (Y d χ))) ≤
          typeIConstant E*(W*H)/(1+Real.log (W*H))^(A+3) := by
  obtain ⟨I,hI⟩ := exists_all_small_ideals htr hnm hr1 (zero_lt_one.trans_le hU)
  obtain ⟨K,hK,hbudget⟩ := actual_typeI_choose_range hWH hU hQ A B E hB hU' hQ'
  obtain ⟨X,Y,hXY,hM⟩ := actualS123_max_moduli htr hnm hr1 hW hH hWH hU hQ K hK D
    (fun d h => ⟨(hd d h).1,(hd d h).2.2⟩) hdist J
    (fun d h χ hc => genuine_primitive_ne_one (hd d h).1 (hd d h).2.1 (hJ d h χ hc))
    I (fun a ha => (hI a).mp ha)
  exact ⟨I,hI,X,Y,hXY,hM.trans hbudget⟩

end GoldbachDot.GoldenTypeI

end

section
namespace GoldbachDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators

 


theorem residue_box_count {r s L V W H : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d≠0) (a : GMod d) :
    fiberCount (cellPoints htr hnm L V hW hH) a ≤
      ⌊W*H/(Nat.card (GMod d) : ℝ)⌋₊+1 := by
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm hd
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I:=Ideal.span {d}) a
  rw [fiber_count_cell htr hnm hW hH hq hrq hsq p]
  have hp : (Nat.card (GMod d) : ℝ) = σ r q*σ s q := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_of_pos (mul_pos hrq hsq)]
  have he : W/σ r q*(H/σ s q) = W*H/(Nat.card (GMod d) : ℝ) := by rw [hp]; ring
  rw [←he]
  apply rectangle_pack htr hnm (div_pos hW hrq).le (div_pos hH hsq)
  intro n hn
  obtain ⟨x0,x1,y0,y1⟩ := (mem_cellPoints ..).mp hn
  exact ⟨x0.le,x1,y0.le,y1⟩

end GoldbachDot.GoldenTypeI

end
