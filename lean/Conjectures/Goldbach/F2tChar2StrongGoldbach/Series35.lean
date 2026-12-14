import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series26
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series28
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series30
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series33
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series34
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

-- Adapted for this bundle from SuperPolyChar2.Part46lFixedPrimeProgressions. See entry for licenses and changes.
section Part46lFixedPrimeProgressions
namespace SuperPolyChar2.Part46l

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 SuperPolyChar2.Part47c
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite35x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite35x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
private theorem sum_via_residues {m a : K[X]} (hm : m.Monic) (ha : IsCoprime m a)
    (χ : PolynomialCharacter m) {n : ℕ} (dn : m.natDegree≤ n) :
    (∑ F : MonicDegK K n, χ.value (a*F.1)) =
      ∑ r : degreeLT K m.natDegree, ((qK K)^(n-m.natDegree):ℕ) * (χ.value r.1 : ℂ) := by
  classical
  let res (F : MonicDegK K n) : degreeLT K m.natDegree :=
    ⟨(a*F.1)%ₘm,Polynomial.mem_degreeLT.mpr (by
      rw [←degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm)⟩
  rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=res) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro r _
  have rmod : r.1 %ₘ m = r.1 := (modByMonic_eq_self_iff hm).mpr (by
    rw [degree_eq_natDegree hm.ne_zero];exact mem_degreeLT.mp r.2)
  have iffR (F : MonicDegK K n) : res F=r ↔ m∣a*F.1-r.1 := by
    rw [← modByMonic_eq_zero_iff_dvd hm,sub_modByMonic,rmod,sub_eq_zero]
    exact Subtype.ext_iff
  have setEq : (univ.filter (fun F => res F=r)) =
      univ.filter (fun F : MonicDegK K n => m∣a*F.1 + -r.1) := by
    ext F; simpa [sub_eq_add_neg] using iffR F
  calc
    _ = ∑ _F ∈ univ.filter (fun F => res F=r), χ.value r.1 := by
      apply sum_congr rfl
      intro F hf
      exact χ.periodic _ _ ((iffR F).mp (mem_filter.mp hf).2)
    _ = _ := by
      rw [sum_const, setEq, Part34.card_monicDegK_ap_dvd_eq hm ha dn, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem monic_sum_zero {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hχ : ¬χ.IsPrincipal) {n : ℕ} (dn : m.natDegree≤ n) : χ.monicSum n=0 := by
  classical
  unfold PolynomialCharacter.IsPrincipal at hχ
  push Not at hχ
  obtain ⟨a,ha,hval⟩ := hχ
  have eqn := (sum_via_residues hm ha.symm χ dn).trans
    (sum_via_residues (a:=1) hm isCoprime_one_right χ dn).symm
  simp only [map_mul,←mul_sum,one_mul] at eqn
  change χ.value a * χ.monicSum n=χ.monicSum n at eqn
  exact (mul_eq_zero.mp (show (χ.value a-1)*χ.monicSum n=0 by linear_combination eqn)).resolve_left
    (sub_ne_zero.mpr hval)

set_option maxHeartbeats 4000000 in
noncomputable def sqChar {m : K[X]} (χ : PolynomialCharacter m) : PolynomialCharacter m where
  value := χ.value^2
  periodic f g h := by change (χ.value f)^2=(χ.value g)^2;rw [χ.periodic f g h]
  norm_eq f := by
    change ‖(χ.value f)^2‖=_
    rw [norm_pow,χ.norm_eq]
    split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
private theorem three_four_one (w : ℂ) (hw : ‖w‖≤1) :
    0 ≤ 3 + 4*w.re + (w^2).re := by
  rw [sq,Complex.mul_re]
  have hsq := mul_self_le_mul_self (norm_nonneg w) hw
  have he := Complex.sq_norm w
  rw [Complex.normSq_apply] at he
  nlinarith only [he,hsq,sq_nonneg (1+w.re)]

set_option maxHeartbeats 4000000 in
theorem euler_trace_three_four_one [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0< n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n * χ.eulerTrace n).re +
      ((w^n)^2 * (sqChar χ).eulerTrace n).re := by
  classical
  have term (d : ℕ) (P : K[X]) :
      0 ≤ 3*(d:ℝ) + 4*(w^n * ((d:ℂ)*(χ.value P)^(n/d))).re +
        ((w^n)^2 * ((d:ℂ)*((sqChar χ).value P)^(n/d))).re := by
    let z := w^n*(χ.value P)^(n/d)
    have h1 : ‖χ.value P‖≤1 := by rw [χ.norm_eq];split_ifs <;> norm_num
    have hz : ‖z‖≤1 := by
      simp only [z,norm_mul,norm_pow,hw,one_pow,one_mul]
      exact pow_le_one₀ (norm_nonneg _) h1
    have hsq : ((sqChar χ).value P)^(n/d)=((χ.value P)^(n/d))^2 := by
      change ((χ.value P)^2)^(n/d)=_
      rw [←pow_mul,←pow_mul,Nat.mul_comm 2]
    rw [hsq, show w^n*((d:ℂ)*(χ.value P)^(n/d))=(d:ℂ)*z by dsimp [z];ring,
      show (w^n)^2*((d:ℂ)*((χ.value P)^(n/d))^2)=(d:ℂ)*z^2 by dsimp [z];ring]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) (three_four_one z hz)]
  have sumpos := sum_nonneg (s:=n.divisors) (fun d _ =>
    sum_nonneg (s:=monicIrredFinsetK K d) (fun P _ => term d P))
  have total : (∑ d ∈ n.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d:ℝ)) = (qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℝ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors, Iq K d*d=qK K^n)
  rw [←total]
  simpa only [PolynomialCharacter.eulerTrace,Finset.mul_sum,Complex.re_sum,
    Finset.sum_add_distrib] using sumpos

open Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
noncomputable def degreeMean (u : ℕ→ℝ) (N : ℕ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ j ∈ range N, u (j+1)

set_option maxHeartbeats 4000000 in
theorem cesaro_mode (z : ℂ) (hz : ‖z‖≤1) :
    Tendsto (degreeMean (fun n => (z^n).re)) atTop (𝓝 (if z=1 then 1 else 0)) := by
  classical
  by_cases h1 : z=1
  · subst z
    simp only [ite_true,one_pow,Complex.one_re]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    simp [degreeMean,hne]
  rw [ite_eq_right h1]
  have bound (n : ℕ) : ‖∑ j ∈ range n,z^(j+1)‖ ≤ 2/‖z-1‖ := by
    simp_rw [pow_succ]
    rw [←sum_mul,geom_sum_eq h1,norm_mul,norm_div]
    have num : ‖z^n-1‖≤2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow,norm_one]; linarith [pow_le_one₀ (n:=n) (norm_nonneg z) hz])
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (div_le_div_of_nonneg_right num (norm_nonneg _))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat (2/‖z-1‖))
  intro n
  dsimp only [degreeMean]
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),←Complex.re_sum]
  calc _ ≤ (n:ℝ)⁻¹ * (2/‖z-1‖) := mul_le_mul_of_nonneg_left
             ((Complex.abs_re_le_norm _).trans (bound n)) (by positivity)
       _ = _ := by ring

set_option maxHeartbeats 4000000 in
private theorem degreeMean_sum {ι : Type*} [Fintype ι] (u : ι→ℕ→ℝ) (N : ℕ) :
    degreeMean (fun n => ∑ i,u i n) N = ∑ i, degreeMean (u i) N := by
  unfold degreeMean;rw [sum_comm, mul_sum]

set_option maxHeartbeats 4000000 in
private theorem cesaro_modes {ι : Type*} [Fintype ι] (z : ι→ℂ) (hz : ∀ i, ‖z i‖≤1) :
    Tendsto (degreeMean (fun n => (∑ i,(z i)^n).re)) atTop
      (𝓝 (∑ i, if z i=1 then (1:ℝ) else 0)) := by
  simp only [Complex.re_sum]
  have eqn : degreeMean (fun n => ∑ i,((z i)^n).re) =
      fun N => ∑ i, degreeMean (fun n => ((z i)^n).re) N := by
    funext N; exact degreeMean_sum _ _
  rw [eqn]
  exact tendsto_finsetSum _ fun i _ => cesaro_mode _ (hz i)

set_option maxHeartbeats 4000000 in
theorem reciprocal_norm_le_of_trace_bound {ι : Type*} [Fintype ι]
    {q : ℝ} (qpos : 0 < q) (α : ι → ℂ)
    (bound : ∀ n : ℕ, 0 < n → ‖∑ i, (α i)^n‖ ≤ q^n) (i : ι) :
    ‖α i‖ ≤ q := by
  classical
  by_contra! fail
  obtain ⟨j,_,maxj⟩ := univ.exists_max_image (fun t => ‖α t‖) ⟨i,mem_univ _⟩
  have large := fail.trans_le (maxj i (mem_univ _))
  have pos := qpos.trans large
  have nz : α j≠0 := norm_pos_iff.mp pos
  let z (t : ι) := α t/α j
  have small (t : ι) : ‖z t‖≤1 := by
    change ‖α t/α j‖≤1
    rw [norm_div,div_le_one pos];exact maxj t (mem_univ _)
  have rate : q/‖α j‖ < 1 := (div_lt_one pos).mpr large
  have hn (n:ℕ) (h : 0< n) : ‖∑ t,(z t)^n‖ ≤ (q/‖α j‖)^n := by
    simp only [z,div_pow,←sum_div,norm_div,norm_pow]
    exact div_le_div_of_nonneg_right (bound n h) (by positivity)
  have vanish : Tendsto (fun n:ℕ => (∑ t,(z t)^(n+1)).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      (Complex.abs_re_le_norm _).trans (hn (n+1) (by omega)))
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) rate).comp
      (tendsto_add_atTop_nat 1)
  have zero := vanish.cesaro
  have ident := tendsto_nhds_unique zero (cesaro_modes z small)
  have zj : z j=1 := div_self nz
  have one : (1:ℝ) ≤ ∑ t, if z t=1 then (1:ℝ) else 0 := by
    have H := single_le_sum (f:=fun t => if z t=1 then (1:ℝ) else 0)
      (fun t _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa only [zj,ite_true] using H
  linarith

set_option maxHeartbeats 4000000 in
theorem reciprocal_norm_le [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (trace : ∀ n:ℕ, 0< n → χ.eulerTrace n = -(∑ i, (α i)^n)) (i : ι) :
    ‖α i‖ ≤ (qK K:ℝ) := by
  apply reciprocal_norm_le_of_trace_bound (qK_cast_pos (K:=K)) α _ i
  intro n hn
  simpa only [trace n hn,norm_neg] using χ.norm_eulerTrace_le hn

set_option maxHeartbeats 4000000 in
private noncomputable def rotated {m : K[X]} (χ : PolynomialCharacter m) (w : ℂ) (n : ℕ) : ℝ :=
  (w^n*χ.eulerTrace n).re/(qK K:ℝ)^n

set_option maxHeartbeats 4000000 in
private theorem rotated_limit [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m) (w : ℂ)
    (hw : ‖w‖=1) {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (tr : ∀ n:ℕ, 0< n → χ.eulerTrace n = -(∑ i, (α i)^n)) :
    Tendsto (degreeMean (rotated χ w)) atTop
      (𝓝 (-(∑ i, if w*α i/(qK K:ℂ)=1 then (1:ℝ) else 0))) := by
  let z := fun i => w*α i/(qK K:ℂ)
  have hz (i) : ‖z i‖≤1 := by
    simp only [z,norm_div,norm_mul,hw,one_mul,Complex.norm_natCast]
    exact (div_le_one (qK_cast_pos (K:=K))).mpr (reciprocal_norm_le χ α tr i)
  have h (n : ℕ) (hn : 0< n) : rotated χ w n = -(∑ i,(z i)^n).re := by
    simp only [z,div_pow,mul_pow,←sum_div,←mul_sum,rotated,tr n hn,mul_neg,Complex.neg_re]
    rw [show (qK K:ℂ)^n=((qK K:ℝ)^n:ℝ) by push_cast;rfl,Complex.div_ofReal_re]
    ring
  have hh : degreeMean (rotated χ w) = fun N => -degreeMean (fun n => (∑ i,(z i)^n).re) N := by
    funext N
    simp only [degreeMean, h _ (Nat.succ_pos _), sum_neg_distrib, mul_neg]
  rw [hh];exact (cesaro_modes z hz).neg

set_option maxHeartbeats 4000000 in
theorem principal_trace_error [CharP K 2] {m : K[X]} (hm : m≠0)
    (χ : PolynomialCharacter m) (H : χ.IsPrincipal) {n : ℕ} (hn : 0< n) :
    ‖χ.eulerTrace n-(qK K:ℂ)^n‖ ≤
      ∑ d ∈ range (m.natDegree+1), 2*(d:ℝ)*(Iq K d : ℝ) := by
  classical
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℂ))=(qK K:ℂ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℂ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  rw [←total,PolynomialCharacter.eulerTrace,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  let cost (d : ℕ) := 2*(d:ℝ)*(Iq K d:ℝ)
  have bound (d : ℕ) : ‖(∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d))-
      ∑ _P ∈ monicIrredFinsetK K d, (d:ℂ)‖ ≤ if d≤ m.natDegree then cost d else 0 := by
    split_ifs with dm
    · rw [←sum_sub_distrib];apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d, 2*(d:ℝ) := sum_le_sum fun P _ => by
          apply (norm_sub_le ..).trans
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          have Hnorm : ‖χ.value P‖≤1 := by rw [χ.norm_eq];split_ifs <;> norm_num
          have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=n/d) (norm_nonneg _) Hnorm)
            (Nat.cast_nonneg d : (0:ℝ)≤_)
          linarith
        _ = cost d := by simp only [sum_const,nsmul_eq_mul,cost,Iq];ring
    · have same (P : K[X]) (hP : P∈ monicIrredFinsetK K d) : χ.value P=1 := by
        obtain ⟨_,ir,dP⟩ := GoldbachF2tExp2CorrAux.Part27b2A.mem_monicIrredFinsetK_iff.mp hP
        apply H
        refine (ir.isCoprime_or_dvd m).resolve_right ?_
        intro dvd
        have le := natDegree_le_of_dvd dvd hm
        omega
      have hh : (∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d)) =
          ∑ _P ∈ monicIrredFinsetK K d,(d:ℂ) := sum_congr rfl fun P hp => by simp [same P hp]
      rw [hh,sub_self,norm_zero]
  apply (sum_le_sum fun d _ => bound d).trans
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr (by
    have := (mem_filter.mp hd).2;omega)) (fun _ _ _ => by dsimp [cost];positivity)

set_option maxHeartbeats 4000000 in
private theorem principal_rotated_limit [CharP K 2] {m : K[X]} (hm : m≠0)
    (χ : PolynomialCharacter m) (H : χ.IsPrincipal) (w : ℂ) (hw : ‖w‖=1) :
    Tendsto (degreeMean (rotated χ w)) atTop (𝓝 (if w=1 then 1 else 0)) := by
  let C := ∑ d ∈ range (m.natDegree+1),2*(d:ℝ)*(Iq K d:ℝ)
  have hq := qK_cast_pos (K:=K)
  have gr := qK_cast_ge_two (K:=K)
  have diff (n : ℕ) (hn : 0< n) : |rotated χ w n-(w^n).re| ≤ C/(qK K:ℝ)^n := by
    have hd := principal_trace_error hm χ H hn
    have Hre : rotated χ w n-(w^n).re =
        (w^n*(χ.eulerTrace n-(qK K:ℂ)^n)).re/(qK K:ℝ)^n := by
      simp only [rotated,mul_sub,Complex.sub_re]
      have scalar (v : ℂ) (t : ℝ) : (v*(t:ℂ)).re=v.re*t := by
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [show (w^n*(qK K:ℂ)^n).re=(w^n).re*(qK K:ℝ)^n by
        simpa only [Complex.ofReal_pow,Complex.ofReal_natCast] using scalar (w^n) ((qK K:ℝ)^n)]
      field_simp
    rw [Hre,abs_div,abs_of_pos (pow_pos hq _)]
    apply div_le_div_of_nonneg_right _ (pow_pos hq _).le
    exact (Complex.abs_re_le_norm _).trans (by simpa only [norm_mul,norm_pow,hw,one_pow,one_mul] using hd)
  have toZero : Tendsto (fun j : ℕ => rotated χ w (j+1)-(w^(j+1)).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun j => diff _ (Nat.succ_pos j))
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(qK K:ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv] using hh.const_mul C
  have comb := toZero.cesaro.add (cesaro_mode w hw.le)
  simp only [zero_add] at comb
  exact comb.congr (fun N => by simp [degreeMean,sum_sub_distrib,mul_sub])

set_option maxHeartbeats 4000000 in
private theorem averaged_341 [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m) (w : ℂ)
    (hw : ‖w‖=1) (N : ℕ) (hN : 0< N) :
    0 ≤ 3+4*degreeMean (rotated χ w) N + degreeMean (rotated (sqChar χ) (w^2)) N := by
  have term (n : ℕ) (hn : 0< n) : 0≤3+4*rotated χ w n+rotated (sqChar χ) (w^2) n := by
    have he := div_nonneg (euler_trace_three_four_one χ w hw hn)
      (pow_nonneg (qK_cast_pos (K:=K)).le n)
    have pos := pow_pos (qK_cast_pos (K:=K)) n
    rw [add_div,add_div,mul_div_assoc,div_self pos.ne',mul_one,mul_div_assoc] at he
    simpa only [rotated,←pow_mul,Nat.mul_comm 2 n] using he
  have sum := Finset.sum_nonneg (s:=range N) (fun i _ => term (i+1) (by omega))
  have ord := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N : (0:ℝ)≤_)) sum
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum] at ord
  unfold degreeMean
  have nz : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [nz] at ord ⊢
  nlinarith only [ord]

set_option maxHeartbeats 4000000 in
theorem peripheral_exception [CharP K 2] {m : K[X]} (hm : m≠0) (χ : PolynomialCharacter m)
    {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (tr : ∀ n:ℕ, 0< n → χ.eulerTrace n = -(∑ i,(α i)^n))
    (tr₂ : ¬(sqChar χ).IsPrincipal → ∃ d : ℕ, ∃ β : Fin d→ℂ,
      ∀ n:ℕ, 0< n → (sqChar χ).eulerTrace n = -(∑ i,(β i)^n))
    (i : ι) (he : ‖α i‖=(qK K:ℝ)) :
    (sqChar χ).IsPrincipal ∧ (α i=(qK K:ℂ) ∨ α i= -(qK K:ℂ)) := by
  classical
  let q : ℂ := qK K
  let w := q/α i
  have qa : 0<(qK K:ℝ) := qK_cast_pos
  have nz : α i≠0 := norm_pos_iff.mp (he ▸ qa)
  have qnz : q≠0 := by dsimp [q];exact_mod_cast (Fintype.card_ne_zero (α:=K))
  have hw : ‖w‖=1 := by simp [w,q,he,qa.ne']
  have hw₂ : ‖w^2‖=1 := by rw [norm_pow,hw,one_pow]
  let mass : ℝ := ∑ j, if w*α j/q=1 then (1:ℝ) else 0
  have hi : w*α i/q=1 := by dsimp [w];field_simp
  have large : 1≤ mass := by
    have h := Finset.single_le_sum (f:=fun j => if w*α j/q=1 then (1:ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)
    simpa only [hi,ite_true] using h
  have H₁ : Tendsto (degreeMean (rotated χ w)) atTop (𝓝 (-mass)) := rotated_limit χ w hw α tr
  have force {b : ℝ} (H₂ : Tendsto (degreeMean (rotated (sqChar χ) (w^2))) atTop (𝓝 b)) :
      0< b := by
    have lim := (tendsto_const_nhds (x:=(3:ℝ))).add (H₁.const_mul 4) |>.add H₂
    have pos : 0≤3+4*(-mass)+b := le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun N =>
      by by_cases hn : 0< N
         · exact averaged_341 χ w hw N hn
         · simp [show N=0 by omega,degreeMean])
    linarith
  have principal : (sqChar χ).IsPrincipal := by
    by_contra h
    obtain ⟨d,β,trace₂⟩ := tr₂ h
    have c := force (rotated_limit (sqChar χ) (w^2) hw₂ β trace₂)
    exact (not_lt_of_ge (neg_nonpos.mpr (sum_nonneg fun j _ => by split_ifs <;> norm_num))) c
  have unitSq := force (principal_rotated_limit hm (sqChar χ) principal (w^2) hw₂)
  have w2 : w^2=1 := by by_contra h;simp [h] at unitSq
  refine ⟨principal,?_⟩
  rcases sq_eq_one_iff.mp w2 with h|h
  · exact Or.inl (by have h' := (div_eq_iff nz).mp h; simpa using h'.symm)
  · right
    have h' := (div_eq_iff nz).mp h
    linear_combination h'

set_option maxHeartbeats 4000000 in
private theorem proper_prime_power_error [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {n : ℕ} (hn : 0< n) :
    ‖χ.eulerTrace n - n * ∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  classical
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤ qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d)
  have er : χ.eulerTrace n - n*∑ P ∈ monicIrredFinsetK K n, χ.value P =
      ∑ d ∈ n.properDivisors, row d := by
    unfold PolynomialCharacter.eulerTrace
    rw [←Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hn,pow_one,←mul_sum,row]
    ring
  have bound (d : ℕ) (hd : d∈ n.properDivisors) : ‖row d‖≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤ n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤ k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : ‖row d‖ ≤ d * (Iq K d : ℝ) := by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
            (by rw [χ.norm_eq];split_ifs <;> norm_num))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc ‖row d‖ ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  rw [er]
  apply (norm_sum_le ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

set_option maxHeartbeats 4000000 in
theorem prime_mean_of_strict_roots [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (tr : ∀ n:ℕ, 0< n → χ.eulerTrace n= -(∑ i,(α i)^n))
    (strict : ∀ i, ‖α i‖ < (qK K:ℝ)) :
    Tendsto (fun n => (∑ P ∈ monicIrredFinsetK K n, χ.value P)/(Iq K n:ℂ)) atTop (𝓝 0) := by
  classical
  let q : ℝ := qK K
  have q0 : 0< q := qK_cast_pos
  have q1 : 1< q := by dsimp only [q];linarith [qK_cast_ge_two (K:=K)]
  let r := Real.sqrt q / q
  have rnon : 0≤ r := div_nonneg (Real.sqrt_nonneg _) q0.le
  have rsmall : r<1 := (div_lt_one q0).mpr ((Real.sqrt_lt' q0).mpr (by nlinarith))
  let seq (n : ℕ) := ∑ i,(‖α i‖/q)^n
  have seq0 : Tendsto seq atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ =>
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg (α i)) q0.le)
        ((div_lt_one q0).mpr (strict i)))
  have major : Tendsto (fun n : ℕ => 2*(seq n + n*r^n)) atTop (𝓝 0) := by
    simpa using (seq0.add (tendsto_self_mul_const_pow_of_lt_one rnon rsmall)).const_mul 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ major
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S := ∑ P ∈ monicIrredFinsetK K n, χ.value P
  have qn := pow_pos q0 n
  have piLow : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q];exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0<(Iq K n:ℝ) := by
    by_contra! hz
    have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hz
    linarith
  have er := proper_prime_power_error χ hn
  have hh := norm_sub_le (χ.eulerTrace n) (χ.eulerTrace n-(n:ℂ)*S)
  rw [sub_sub_cancel,norm_mul,Complex.norm_natCast] at hh
  have A : (n:ℝ)*‖S‖≤(∑ i,‖α i‖^n)+n*(Real.sqrt q)^n := by
    have et : ‖χ.eulerTrace n‖≤∑ i,‖α i‖^n := by
      rw [tr n hn,norm_neg]
      simpa only [norm_pow] using (norm_sum_le (univ : Finset ι) (fun i => (α i)^n))
    exact hh.trans (add_le_add et er)
  have pre : ‖S‖/(Iq K n:ℝ) ≤ 2*(((n:ℝ)*‖S‖)/q^n) := by
    rw [←mul_div_assoc,div_le_div_iff₀ ip qn]
    nlinarith only [mul_le_mul_of_nonneg_right piLow (norm_nonneg S)]
  rw [norm_div,Complex.norm_natCast]
  apply (pre.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right A qn.le)
    (by norm_num : (0:ℝ)≤2))).trans_eq
  simp only [seq,r,div_pow,sum_div,add_div,mul_div_assoc]

end SuperPolyChar2.Part46l

end Part46lFixedPrimeProgressions

-- Adapted for this bundle from SuperPolyChar2.Part47i2NewtonRoots. See entry for licenses and changes.
section Part47i2NewtonRoots
namespace SuperPolyChar2.Part47i

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part47c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite35x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem monicSum_zero_degree {m : K[X]} (χ : PolynomialCharacter m) : χ.monicSum 0=1 := by
  classical
  let one : MonicDegK K 0 := ⟨1,monic_one,natDegree_one⟩
  unfold PolynomialCharacter.monicSum
  rw [sum_eq_single one]
  · exact map_one _
  · intro a _ ha
    exact (ha (Subtype.ext (eq_one_of_monic_natDegree_zero a.2.1 a.2.2))).elim
  · simp

set_option maxHeartbeats 4000000 in
theorem coeff_lPolynomial {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) (n : ℕ) : χ.lPolynomial.coeff n = χ.monicSum n := by
  classical
  by_cases h : n< m.natDegree
  · simp [PolynomialCharacter.lPolynomial,coeff_monomial,Finsupp.single_apply,h]
  · rw [Part46l.monic_sum_zero hm χ hnp (by omega)]
    simp [PolynomialCharacter.lPolynomial,coeff_monomial,Finsupp.single_apply,h]

set_option maxHeartbeats 4000000 in
theorem factor_unit_constant (n : ℕ) (p : ℂ[X]) (dn : p.natDegree=n) (h0 : p.coeff 0=1) :
    ∃ α : Fin n → ℂ, p=∏ i, (1-C (α i)*X) := by
  classical
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨Fin.elim0,?_⟩
      rw [eq_C_of_natDegree_eq_zero dn,h0]
      simp
    | succ n =>
      have pn : p≠0 := fun e => by simp [e] at h0
      obtain ⟨z,root⟩ := IsAlgClosed.exists_root p (by
        exact (natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)).ne')
      have zn : z≠0 := by
        intro e
        subst z
        have v : p.eval 0=0 := root
        rw [← coeff_zero_eq_eval_zero,h0] at v
        exact one_ne_zero v
      obtain ⟨b,eqp⟩ := dvd_iff_isRoot.mpr root
      have bn : b≠0 := fun e => pn (by simp [eqp,e])
      have db : b.natDegree=n := by
        rw [eqp,natDegree_mul (X_sub_C_ne_zero _) bn,natDegree_X_sub_C] at dn
        omega
      let q := C (-z)*b
      have dq : q.natDegree=n := (natDegree_C_mul (neg_ne_zero.mpr zn)).trans db
      have eq : p=(1-C z⁻¹*X)*q := by
        dsimp [q]
        rw [eqp,map_neg]
        have hC : C z⁻¹ * (C z : ℂ[X])=1 := by rw [←map_mul, inv_mul_cancel₀ zn, map_one]
        linear_combination -(X*b)*hC
      have hq : q.coeff 0=1 := by
        rw [coeff_zero_eq_eval_zero,eq,eval_mul] at h0
        simpa [coeff_zero_eq_eval_zero] using h0
      obtain ⟨a,ha⟩ := ih n (by omega) q dq hq
      refine ⟨Fin.cons z⁻¹ a,?_⟩
      rw [eq,ha,Fin.prod_univ_succ]
      simp

set_option maxHeartbeats 4000000 in
private theorem geometric_coeff (p b : ℂ[X]) (a : ℂ) (eq : p=(1-C a*X)*b) (n : ℕ) :
    (∑ k ∈ range (n+1), a^(k+1)*p.coeff (n-k))=a*b.coeff n := by
  have eq' : p=b-C a*(b*X) := by rw [eq];ring
  induction n with
  | zero => simp [eq']
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero,zero_add,pow_one]
    have factor : (∑ k ∈ range (n+1), a^(k+1+1)*p.coeff (n-k)) =
        a*(∑ k ∈ range (n+1), a^(k+1)*p.coeff (n-k)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; rw [pow_succ];ring
    rw [factor,ih,eq',coeff_sub,coeff_C_mul,coeff_mul_X]
    ring

set_option maxHeartbeats 4000000 in
theorem root_recurrence {d : ℕ} (a : Fin d→ℂ) (p : ℂ[X])
    (hp : p=∏ i, (1-C (a i)*X)) (n : ℕ) :
    ((n+1:ℕ):ℂ)*p.coeff (n+1) =
      ∑ k ∈ range (n+1), (-(∑ i, (a i)^(k+1)))*p.coeff (n-k) := by
  classical
  let b (i : Fin d) := ∏ l ∈ univ.erase i, (1-C (a l)*X)
  have sep (i) : p=(1-C (a i)*X)*b i :=
    hp.trans (mul_prod_erase univ (fun i => 1-C (a i)*X) (mem_univ i)).symm
  have deriv : p.derivative = ∑ i, -(C (a i))*b i := by
    rw [hp,derivative_prod_finset]
    apply sum_congr rfl
    intro i _
    simp only [derivative_sub,derivative_one,derivative_C_mul_X,zero_sub]
    exact mul_comm _ _
  rw [Nat.cast_add,Nat.cast_one,mul_comm,← coeff_derivative,deriv,finsetSum_coeff]
  calc
    _ = -∑ i, ∑ k ∈ range (n+1), (a i)^(k+1)*p.coeff (n-k) := by
      rw [←sum_neg_distrib];apply sum_congr rfl;intro i _
      rw [geometric_coeff p (b i) (a i) (sep i),neg_mul,coeff_neg,coeff_C_mul]
    _ = _ := by rw [sum_comm];simp only [sum_mul,neg_mul,sum_neg_distrib]

set_option maxHeartbeats 4000000 in
theorem hasEulerTraceIdentity {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) : χ.HasEulerTraceIdentity := by
  intro d a hf j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have H := monicSum_recurrence χ (n+1)
    have E := root_recurrence a χ.lPolynomial hf n
    simp_rw [coeff_lPolynomial hm χ hnp] at E
    have translate (f : ℕ→ℂ) : (∑ k ∈ Icc 1 (n+1),f k)=∑ k ∈ range (n+1), f (k+1) := by
      refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range]; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr (by omega)
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k _; omega
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; congr 1;omega
    rw [translate] at H
    simp only [Nat.add_sub_add_right] at H
    rw [sum_range_succ] at H E
    have prior : (∑ k ∈ range n, χ.eulerTrace (k+1)*χ.monicSum (n-k)) =
        ∑ k ∈ range n, (-(∑ i, (a i)^(k+1)))*χ.monicSum (n-k) := by
      apply sum_congr rfl
      intro k hk
      rw [ih (k+1) (by rw [mem_range] at hk;omega) (by omega)]
    rw [prior] at H
    simp only [Nat.sub_self,monicSum_zero_degree,mul_one] at H E
    exact add_left_cancel (H.symm.trans E)

set_option maxHeartbeats 4000000 in
theorem exists_reciprocal_traces {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) : ∃ (d : ℕ) (α : Fin d → ℂ), χ.RootFactorization α ∧
      ∀ j : ℕ, 1≤ j → χ.eulerTrace j=-(∑ i, (α i)^j) := by
  obtain ⟨α,hα⟩ := factor_unit_constant χ.lPolynomial.natDegree χ.lPolynomial rfl
    ((coeff_lPolynomial hm χ hnp 0).trans (monicSum_zero_degree χ))
  exact ⟨_,α,hα,hasEulerTraceIdentity hm χ hnp _ α hα⟩

end SuperPolyChar2.Part47i

end Part47i2NewtonRoots

-- Adapted for this bundle from SuperPolyChar2.Part47jCharacterWeights. See entry for licenses and changes.
section Part47jCharacterWeights
namespace SuperPolyChar2.Part47j

open Polynomial Finset UniqueFactorizationMonoid
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open Part36b1b Part36b2b Part46f Part46h1 Part47c
open scoped Classical
noncomputable local instance localFinite35x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {m : K[X]}

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem supp_product {F : K[X]} (hm : F.Monic) (hs : Squarefree F) :
    (∏ P ∈ irredSuppK F,P)=F := by
  classical
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  rw [irredSuppK,←Multiset.toFinset_eq nd]
  simpa [Finset.prod] using prod_normalizedFactors_monic hm

set_option maxHeartbeats 4000000 in
theorem monic_divisor_mobius {F : K[X]} (hm : F.Monic) :
    ∑ D ∈ monicDivisorsK F, muK D = if F=1 then 1 else 0 := by
  classical
  let S := irredSuppK F
  let prodP := fun U : Finset K[X] => ∏ p ∈ U,p
  have stats {U : Finset K[X]} (hu : U ⊆ S) :
      (prodP U).Monic ∧ Squarefree (prodP U) ∧ irredSuppK (prodP U)=U ∧ prodP U ∣ F := by
    have hmon (p) (hp:p∈ U) := monic_of_mem_irredSuppK (hu hp)
    have hprime (p) (hp:p∈ U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id hmon, squarefree_of_monic_prod_primes_K U hmon hprime,
      irredSuppK_prod_monic_primes U (fun p h => ⟨hmon p h,hprime p h⟩),
      (prod_monic_primes_dvd_iff_K hmon hprime F).mpr (fun p h =>
        ((mem_irredSuppK_iff hm.ne_zero).mp (hu h)).2.2)⟩
  have setEq : (monicDivisorsK F).filter Squarefree = S.powerset.image prodP := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      obtain ⟨hD,hDF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      refine mem_image.mpr ⟨irredSuppK D,mem_powerset.mpr ?_, supp_product hD hs⟩
      intro p hp
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hD.ne_zero).mp hp
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,pd.trans hDF⟩
    · intro hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      obtain ⟨hmU,hs,_,hD⟩ := stats (mem_powerset.mp hU)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨hmU,hD⟩,hs⟩
  have inj : Set.InjOn prodP S.powerset := by
    intro U hU V hV eq
    exact (stats (mem_powerset.mp hU)).2.2.1.symm.trans
      ((congrArg irredSuppK eq).trans (stats (mem_powerset.mp hV)).2.2.1)
  have supp0 : S=∅ ↔ F=1 := by
    constructor
    · intro e
      have empty : normalizedFactors F = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        have h : p∈ S := Multiset.mem_toFinset.mpr hp
        simp [e] at h
      simpa [empty] using (prod_normalizedFactors_monic hm).symm
    · rintro rfl
      simp [S,irredSuppK]
  simp only [muK,←sum_filter]
  rw [setEq,sum_image inj]
  calc
    (∑ U ∈ S.powerset, (-1:ℤ)^(normalizedFactors (prodP U)).card) =
        ∑ U ∈ S.powerset, (-1:ℤ)^U.card := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨mU,sU,e,_⟩ := stats (mem_powerset.mp hU)
      have nd := (squarefree_iff_nodup_normalizedFactors mU.ne_zero).mp sU
      have count := congrArg Finset.card e
      change (normalizedFactors (prodP U)).toFinset.card=U.card at count
      rw [Multiset.toFinset_card_of_nodup nd] at count
      rw [count]
    _ = _ := by simp only [Finset.sum_powerset_neg_one_pow_card,supp0]

set_option maxHeartbeats 4000000 in
noncomputable def weightedSeries (χ : PolynomialCharacter m) (f : K[X] → ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ F ∈ monics K n, χ.value F * (f F:ℂ)

set_option maxHeartbeats 4000000 in
noncomputable def LSeries (χ : PolynomialCharacter m) : PowerSeries ℂ :=
  PowerSeries.mk χ.monicSum

set_option maxHeartbeats 4000000 in
noncomputable def weightedCoeff (χ : PolynomialCharacter m) (f : K[X]→ℤ) (n : ℕ) : ℂ :=
  ∑ F ∈ monics K n, χ.value F * (f F:ℂ)

set_option maxHeartbeats 4000000 in
@[simp] theorem coeff_weightedSeries (χ : PolynomialCharacter m) (f : K[X]→ℤ) (n : ℕ) :
    PowerSeries.coeff n (weightedSeries χ f) = weightedCoeff χ f n :=
  PowerSeries.coeff_mk ..

set_option maxHeartbeats 4000000 in
private theorem monicSum_eq (χ : PolynomialCharacter m) (n : ℕ) :
    χ.monicSum n = ∑ F ∈ monics K n, χ.value F := by
  rw [monics,sum_image (fun a _ b _ he => Subtype.ext he)]
  rfl

set_option maxHeartbeats 4000000 in
private theorem factor_layer {D : K[X]} (hD : D.Monic) {n : ℕ} (dn : D.natDegree≤ n)
    (v : K[X]→ℂ) :
    (∑ G ∈ monics K (n-D.natDegree), v G) =
      ∑ F ∈ monics K n, if D∣F then v (F /ₘ D) else 0 := by
  classical
  rw [←sum_filter]
  refine sum_bij (fun G _ => D*G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hg
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hD.mul hm,by rw [hD.natDegree_mul hm,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro G _ H _ he; exact mul_left_cancel₀ hD.ne_zero he
  · intro F hf
    obtain ⟨hF,G,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
    have hG := Monic.of_mul_monic_left hD hm
    exact ⟨G,mem_monic_layer.mpr ⟨hG,by rw [hD.natDegree_mul hG] at hd;omega⟩,rfl⟩
  · intro G _; rw [mul_divByMonic_cancel_left _ hD]

set_option maxHeartbeats 4000000 in
private noncomputable def seriesOf (u : K[X] → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ F ∈ monics K n, u F

set_option maxHeartbeats 4000000 in
private theorem convolution_layer (u v : K[X] → ℂ) (n : ℕ) :
    PowerSeries.coeff n (seriesOf u * seriesOf v) =
      ∑ F ∈ monics K n, ∑ D ∈ monicDivisorsK F, u D * v (F /ₘ D) := by
  classical
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [seriesOf,PowerSeries.coeff_mk]
  let W (D : K[X]) := ∑ F ∈ monics K n, if D ∣ F then u D * v (F /ₘ D) else 0
  have hdeg (D) (hd : D ∈ monicDegLeFinsetK K n) :
      D.natDegree ∈ range (n+1) := mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp hd).2; omega)
  calc
    _ = ∑ j ∈ range (n+1), ∑ D ∈ (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j), W D := by
      apply sum_congr rfl
      intro j hj
      have he : (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j) = monics K j := by
        ext D; simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
        have := mem_range.mp hj
        constructor <;> rintro ⟨h,e⟩
        · exact ⟨h.1,e⟩
        · exact ⟨⟨h,by omega⟩,e⟩
      rw [he,sum_mul]
      apply sum_congr rfl
      intro D hD
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hD
      have H := factor_layer hm (show D.natDegree≤ n by have := mem_range.mp hj; omega)
        (fun G => u D * v G)
      rw [hd,←mul_sum] at H
      exact H
    _ = ∑ D ∈ monicDegLeFinsetK K n, W D := sum_fiberwise_of_maps_to hdeg W
    _ = _ := by
      dsimp only [W]
      rw [sum_comm]
      apply sum_congr rfl
      intro F hF
      rw [←sum_filter]
      congr 1
      unfold monicDivisorsK
      rw [(mem_monic_layer.mp hF).2]

set_option maxHeartbeats 4000000 in
theorem mobius_series_mul_L (χ : PolynomialCharacter m) :
    weightedSeries χ muK * LSeries χ = 1 := by
  classical
  have L : LSeries χ = seriesOf (fun p => χ.value p) := by
    apply PowerSeries.ext
    simp only [LSeries,seriesOf,PowerSeries.coeff_mk,monicSum_eq]
    intro _; trivial
  rw [L]
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (seriesOf (fun p => χ.value p*(muK p:ℂ)) * seriesOf (fun p => χ.value p)) = _
  rw [convolution_layer,PowerSeries.coeff_one]
  calc
    _ = ∑ F ∈ monics K n, if F=1 then (1:ℂ) else 0 := by
      apply sum_congr rfl
      intro F hf
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hf
      have eq (D) (hD : D∈ monicDivisorsK F) :
          χ.value D*(muK D:ℂ)*χ.value (F /ₘ D)=χ.value F*(muK D:ℂ) := by
        obtain ⟨hDM,G,hG⟩ := (mem_monicDivisorsK hm.ne_zero).mp hD
        rw [hG,mul_divByMonic_cancel_left _ hDM,map_mul]; ring
      rw [sum_congr rfl eq, ←mul_sum, ←Int.cast_sum, monic_divisor_mobius hm]
      split_ifs with h <;> simp [h]
    _ = _ := by simp [mem_monic_layer,eq_comm]

set_option maxHeartbeats 4000000 in
theorem LSeries_eq_lPolynomial (χ : PolynomialCharacter m) (hm : m.Monic) (hnp : ¬χ.IsPrincipal) :
    LSeries χ = (χ.lPolynomial : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro n
  simpa only [LSeries,PowerSeries.coeff_mk,Polynomial.coeff_coe] using
    (Part47i.coeff_lPolynomial hm χ hnp n).symm

set_option maxHeartbeats 4000000 in
theorem mobius_series_eq_inv_lPolynomial (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) :
    weightedSeries χ muK = (χ.lPolynomial : PowerSeries ℂ)⁻¹ := by
  have hL := mobius_series_mul_L χ
  rw [LSeries_eq_lPolynomial χ hm hnp] at hL
  let P : PowerSeries ℂ := χ.lPolynomial
  have hc : PowerSeries.constantCoeff P ≠ 0 := by
    change χ.lPolynomial.coeff 0 ≠ 0
    rw [Part47i.coeff_lPolynomial hm χ hnp,Part47i.monicSum_zero_degree]; norm_num
  have hinv := PowerSeries.inv_mul_cancel P hc
  change weightedSeries χ muK * P=1 at hL
  calc _ = (weightedSeries χ muK*P)*P⁻¹ := by rw [mul_assoc,mul_comm P,hinv,mul_one]
       _ = _ := by rw [hL,one_mul]

set_option maxHeartbeats 4000000 in
theorem liouville_convolution [CharP K 2] (χ : PolynomialCharacter m) (n : ℕ) :
    weightedCoeff χ lambdaK n =
      ∑ j ∈ range (n/2+1), (Part46l.sqChar χ).monicSum j * weightedCoeff χ muK (n-2*j) := by
  classical
  let S := monicDegLeFinsetK K (n/2)
  let row (D F : K[X]) :=
    if D^2∣F then (Part46l.sqChar χ).value D *
      (χ.value (F /ₘ D^2)*(muK (F /ₘ D^2):ℂ)) else 0
  have point (F) (hf : F ∈ monics K n) :
      χ.value F*(lambdaK F:ℂ) = ∑ D ∈ S,row D F := by
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hf
    rw [lambdaK_eq_sum_sqDiv_K (N:=n/2) (by omega),lambdaHeadK,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro D hD
    have dm := (mem_monicDegLeFinsetK.mp hD).1
    by_cases hdiv : D^2∣F
    · obtain ⟨G,rfl⟩ := hdiv
      simp only [row,dvd_mul_right,ite_true,mul_divByMonic_cancel_left _ (dm.pow 2),map_mul,map_pow]
      change (χ.value D)^2 * χ.value G * _ = (χ.value D)^2 * (χ.value G * _)
      ring
    · simp only [row,hdiv,ite_false,Int.cast_zero,mul_zero]
  have inner (D) (hD : D ∈ S) :
      ∑ F ∈ monics K n, row D F =
        (Part46l.sqChar χ).value D * weightedCoeff χ muK (n-2*D.natDegree) := by
    obtain ⟨hm,hd⟩ := mem_monicDegLeFinsetK.mp hD
    have deg := hm.natDegree_pow (n:=2)
    have H := factor_layer (hm.pow 2) (show (D^2).natDegree≤ n by rw [deg]; omega)
      (fun G => (Part46l.sqChar χ).value D*(χ.value G * (muK G:ℂ)))
    rw [deg,←mul_sum] at H
    exact H.symm
  unfold weightedCoeff
  rw [sum_congr rfl point,sum_comm,sum_congr rfl inner]
  let W (D : K[X]) := (Part46l.sqChar χ).value D * weightedCoeff χ muK (n-2*D.natDegree)
  have maps (D) (hd : D∈ S) : D.natDegree∈ range (n/2+1) :=
    mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp hd).2; omega)
  rw [←sum_fiberwise_of_maps_to maps W]
  apply sum_congr rfl
  intro j hj
  have he : S.filter (fun D => D.natDegree=j)=monics K j := by
    ext D; simp only [S,mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
    have := mem_range.mp hj
    constructor <;> rintro ⟨h,e⟩
    · exact ⟨h.1,e⟩
    · exact ⟨⟨h,by omega⟩,e⟩
  rw [he,monicSum_eq, sum_mul]
  apply sum_congr rfl
  intro D hD
  dsimp only [W]
  rw [(mem_monic_layer.mp hD).2]
  rfl

set_option maxHeartbeats 4000000 in
theorem monicSum_norm_le (χ : PolynomialCharacter m) (n : ℕ) :
    ‖χ.monicSum n‖≤(qK K:ℝ)^n := by
  classical
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _F : MonicDegK K n,(1:ℝ) := sum_le_sum fun F _ => by
      rw [χ.norm_eq]; split <;> norm_num
    _ = _ := by simp [card_monicDegK]

set_option maxHeartbeats 4000000 in
theorem liouville_series [CharP K 2] (χ : PolynomialCharacter m) :
    weightedSeries χ lambdaK =
      PowerSeries.expand 2 (by decide) (LSeries (Part46l.sqChar χ)) * weightedSeries χ muK := by
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries,liouville_convolution,PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_expand,LSeries,PowerSeries.coeff_mk,coeff_weightedSeries,
    ite_mul,zero_mul,←sum_filter]
  apply sum_bij (fun j _ => 2*j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hj;omega), dvd_mul_right ..⟩
  · intro a _ b _ eq; omega
  · intro j hj
    obtain ⟨hle,k,rfl⟩ := mem_filter.mp hj
    exact ⟨k,mem_range.mpr (by have := mem_range.mp hle;omega),rfl⟩
  · intro j _; simp

set_option maxHeartbeats 4000000 in
theorem liouville_of_mobius_bounds [CharP K 2] (χ : PolynomialCharacter m) (n : ℕ) (E : ℝ)
    (H : ∀ k≤ n, ‖weightedCoeff χ muK k‖≤ (qK K:ℝ)^((k:ℝ)/2+E)) :
    ‖weightedCoeff χ lambdaK n‖ ≤ (n/2+1:ℕ)*(qK K:ℝ)^((n:ℝ)/2+E) := by
  classical
  rw [liouville_convolution]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ range (n/2+1), (qK K:ℝ)^((n:ℝ)/2+E) := by
      apply sum_le_sum
      intro j hj
      have hjn : 2*j ≤ n := by have := mem_range.mp hj;omega
      rw [norm_mul]
      apply (mul_le_mul (monicSum_norm_le (Part46l.sqChar χ) j)
        (H _ (Nat.sub_le ..)) (norm_nonneg _) (by positivity)).trans_eq
      rw [←Real.rpow_natCast,←Real.rpow_add (qK_cast_pos (K:=K)), Nat.cast_sub hjn]
      push_cast
      congr 1; ring
    _ = _ := by simp [nsmul_eq_mul]

end SuperPolyChar2.Part47j

end Part47jCharacterWeights

-- Adapted for this bundle from SuperPolyChar2.Part46l3QuadraticEdge. See entry for licenses and changes.
section Part46l3QuadraticEdge
namespace SuperPolyChar2.Part46l

open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 Part47c
open scoped Classical
noncomputable local instance localFinite35x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private def convolution (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), q^(n-j)*a j

set_option maxHeartbeats 4000000 in
private theorem convolution_succ (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    convolution q a (n+1) = q * convolution q a n + a (n+1) := by
  unfold convolution
  rw [sum_range_succ,mul_sum]
  simp only [Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show n+1-j=(n-j)+1 by have := mem_range.mp hj; omega,pow_succ]; ring

set_option maxHeartbeats 4000000 in
private theorem geom_part (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Icc 1 (n+1), q^j*a (n+1-j)) = q * convolution q a n := by
  have hset : Icc 1 (n+1) = Ico 1 (n+2) := by ext i; simp; omega
  rw [hset,sum_Ico_eq_sum_range,convolution,mul_sum]
  simp only [show n+2-1=n+1 by omega]
  rw [←sum_range_reflect (fun j => q*(q^(n-j)*a j)) (n+1)]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  simp only [show n+1-1=n by omega,show n+1-(1+j)=n-j by omega,
    show n-(n-j)=j by omega,pow_add,pow_one]
  ring

set_option maxHeartbeats 4000000 in
private theorem zeta_recurrence (q : ℝ) (a t : ℕ → ℝ)
    (H : ∀ n : ℕ, (n:ℝ)*a n=∑ j ∈ Icc 1 n, t j*a (n-j)) (n : ℕ) :
    (n:ℝ)*convolution q a n =
      ∑ j ∈ Icc 1 n, (q^j+t j)*convolution q a (n-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ j ∈ Icc 1 (n+1), (q^j+t j)*convolution q a (n+1-j)) =
      q * (∑ j ∈ Icc 1 n, (q^j+t j)*convolution q a (n-j)) +
        ∑ j ∈ Icc 1 (n+1), (q^j+t j)*a (n+1-j) := by
      rw [sum_Icc_succ_top (by omega : 1≤ n+1),sum_Icc_succ_top (by omega : 1≤ n+1),
        mul_sum,←add_assoc,←sum_add_distrib]
      simp only [Nat.sub_self]
      have const : convolution q a 0 = a 0 := by simp [convolution]
      rw [const]
      congr 1
      apply sum_congr rfl
      intro j hj
      have := (mem_Icc.mp hj).2
      rw [show n+1-j=(n-j)+1 by omega,convolution_succ]
      ring
    rw [hsplit, ←ih]
    simp_rw [add_mul]
    rw [sum_add_distrib,geom_part,←H,convolution_succ,Nat.cast_succ]
    ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : K[X]}

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem real_values (χ : PolynomialCharacter m) (hχ : (sqChar χ).IsPrincipal) (f : K[X]) :
    χ.value f=0 ∨ χ.value f=1 ∨ χ.value f= -1 := by
  by_cases h : IsCoprime f m
  · exact Or.inr (sq_eq_one_iff.mp (hχ f h))
  · left
    exact norm_eq_zero.mp (by rw [χ.norm_eq,ite_eq_right h])

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem real_trace (χ : PolynomialCharacter m) (hχ : (sqChar χ).IsPrincipal) (n : ℕ) :
    (χ.eulerTrace n).im=0 := by
  classical
  unfold PolynomialCharacter.eulerTrace
  simp only [Complex.im_sum]
  apply sum_eq_zero
  intro d _
  apply sum_eq_zero
  intro P _
  rcases real_values χ hχ P with hv|hv|hv
  · by_cases hk : n/d=0 <;> simp [hv,hk]
  · simp [hv]
  · rw [hv,show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num, ←Complex.ofReal_pow,
      ←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.ofReal_im]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem base_one (χ : PolynomialCharacter m) : χ.monicSum 0=1 := by
  have hF (F : MonicDegK K 0) : F.1=1 := by
    have he := Polynomial.eq_C_of_natDegree_eq_zero F.2.2
    rw [he] at *
    simpa using congrArg Polynomial.C (show (F.1.coeff 0)=1 by
      have := F.2.1.coeff_natDegree; rwa [F.2.2] at this)
  simp [PolynomialCharacter.monicSum,hF,card_monicDegK]

set_option maxHeartbeats 4000000 in
private theorem even_trace_positive (χ : PolynomialCharacter m) (hχ : (sqChar χ).IsPrincipal)
    (k : ℕ) (hk : 0< k) : 0 < (qK K : ℝ)^(2*k)+(χ.eulerTrace (2*k)).re := by
  classical
  let n := 2*k
  have hn : 0< n := by dsimp [n]; omega
  let v (d : ℕ) (P : K[X]) := (d:ℝ)+((d:ℂ)*χ.value P^(n/d)).re
  have term (d : ℕ) (P : K[X]) : 0≤ v d P := by
    have h : ‖χ.value P‖ ≤ 1 := by rw [χ.norm_eq]; split <;> norm_num
    have hnorm : ‖(d:ℂ)*χ.value P^(n/d)‖ ≤ d := by
      rw [norm_mul,Complex.norm_natCast,norm_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg d) (pow_le_one₀ (norm_nonneg _) h)
    have low := (abs_le.mp (Complex.abs_re_le_norm ((d:ℂ)*χ.value P^(n/d)))).1
    dsimp [v]; linarith
  have one : 0 < v 1 X := by
    dsimp [v,n]
    rcases real_values χ hχ X with e|e|e
    · simp [e,show 2*k ≠ 0 by omega]
    · simp [e]
    · simp [e,pow_mul]
  have hpos : 0 < ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, v d P := by
    apply sum_pos' (fun d _ => sum_nonneg (fun P _ => term d P))
    refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,sum_pos' (fun P _ => term 1 P) ?_⟩
    exact ⟨X,mem_monicIrredFinsetK.mpr ⟨monic_X,natDegree_X,irreducible_X⟩,one⟩
  have total : (∑ d ∈ n.divisors, ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ)) = (qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change (∑ d ∈ n.divisors, (Iq K d:ℝ)*d) = _
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d = qK K^n)
  change 0 < (qK K:ℝ)^n+(χ.eulerTrace n).re
  rw [←total]
  simpa only [v,sum_add_distrib,PolynomialCharacter.eulerTrace,Complex.re_sum] using hpos

set_option maxHeartbeats 4000000 in
private theorem twist_edge_nonzero (χ : PolynomialCharacter m) (hm : m.Monic)
    (hprincipal : ¬χ.IsPrincipal) (hχ : (sqChar χ).IsPrincipal)
    (e : ℝ) (he : e^2=1) :
    χ.lPolynomial.eval ((e:ℂ)/(qK K:ℂ)) ≠ 0 := by
  classical
  let q : ℝ := qK K
  let a (n : ℕ) := e^n*(χ.monicSum n).re
  let t (n : ℕ) := e^n*(χ.eulerTrace n).re
  have qa : 0< q := qK_cast_pos (K:=K)
  have eabs : |e|=1 := by rcases sq_eq_one_iff.mp he with ee|ee <;> simp [ee]
  have a0 : a 0=1 := by simp [a,base_one]
  have recur (n : ℕ) : (n:ℝ)*a n=∑ j ∈ Icc 1 n,t j*a (n-j) := by
    have c := congrArg Complex.re (Part47i.monicSum_recurrence χ n)
    simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      real_trace χ hχ,zero_mul,sub_zero] at c
    calc
      _ = e^n*((n:ℝ)*(χ.monicSum n).re) := by dsimp [a]; ring
      _ = _ := by rw [c,mul_sum]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        dsimp [a,t]
        rw [show e^n = e^j*e^(n-j) by rw [←pow_add,Nat.add_sub_of_le (mem_Icc.mp hj).2]]
        ring
  have Dnonneg (j : ℕ) (hj : 0< j) : 0≤ q^j+t j := by
    have ht : |t j|≤ q^j := by
      rw [show |t j|=|(χ.eulerTrace j).re| by simp [t,abs_mul,abs_pow,eabs]]
      exact (Complex.abs_re_le_norm _).trans (χ.norm_eulerTrace_le hj)
    linarith [(abs_le.mp ht).1]
  have C0 : convolution q a 0=1 := by simp [convolution,a0]
  have Cnonneg (n : ℕ) : 0≤ convolution q a n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n=0
      · rw [hn,C0]; norm_num
      have pos : 0<(n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      apply nonneg_of_mul_nonneg_right _ pos
      rw [zeta_recurrence q a t recur]
      exact sum_nonneg fun j hj => mul_nonneg (Dnonneg j (mem_Icc.mp hj).1)
        (ih (n-j) (by have := mem_Icc.mp hj; omega))
  let N := 2*(m.natDegree+1)
  have large : m.natDegree≤ N := by dsimp [N]; omega
  have npos : 0< N := by dsimp [N]; omega
  have strict : 0< convolution q a N := by
    have even := even_trace_positive χ hχ (m.natDegree+1) (by omega)
    have eN : e^N=1 := by simp [N,pow_mul,he]
    have dN : 0< q^N+t N := by simpa [q,t,eN,N] using even
    have pos : 0 < (N:ℝ)*convolution q a N := by
      rw [zeta_recurrence q a t recur]
      apply sum_pos' (fun j hj => mul_nonneg (Dnonneg j (mem_Icc.mp hj).1) (Cnonneg _))
      refine ⟨N,mem_Icc.mpr ⟨npos,le_rfl⟩,?_⟩
      simpa [C0] using dN
    exact pos_of_mul_pos_right pos (by positivity)
  intro hroot
  have eL : (∑ j ∈ range m.natDegree, (χ.monicSum j).re * (e/q)^j) = 0 := by
    rw [PolynomialCharacter.lPolynomial, eval_finsetSum] at hroot
    have eq := congrArg Complex.re hroot
    simp only [Complex.re_sum,eval_monomial,Complex.zero_re] at eq
    convert eq using 1
    apply sum_congr rfl
    intro j _
    have hc : (((e/q)^j:ℝ):ℂ) = ((e:ℂ)/(qK K:ℂ))^j := by simp [q]
    rw [←hc]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have poly : convolution q a N = q^N * ∑ j ∈ range m.natDegree, (χ.monicSum j).re*(e/q)^j := by
    unfold convolution
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range m.natDegree, q^(N-j)*a j := by
        apply sum_subset_zero_on_sdiff (range_mono (by omega : m.natDegree ≤ N+1))
          ?_ (fun _ _ => rfl) |>.symm
        intro j hj
        have hd := mem_sdiff.mp hj
        have hj' : m.natDegree≤ j := by have := hd.2; simp at this; omega
        simp [a,monic_sum_zero hm χ hprincipal hj']
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have le : j≤ N := by have := mem_range.mp hj; omega
        rw [show q^N=q^(N-j)*q^j by rw [←pow_add,Nat.sub_add_cancel le],div_pow]
        dsimp [a]
        field_simp
  rw [poly,eL,mul_zero] at strict
  exact lt_irrefl _ strict

set_option maxHeartbeats 4000000 in
theorem quadratic_edge_nonzero (χ : PolynomialCharacter m) (hm : m.Monic)
    (hn : ¬χ.IsPrincipal) (hq : (sqChar χ).IsPrincipal) :
    χ.lPolynomial.eval ((qK K:ℂ)⁻¹) ≠ 0 ∧ χ.lPolynomial.eval (-((qK K:ℂ)⁻¹)) ≠ 0 := by
  constructor
  · simpa using twist_edge_nonzero χ hm hn hq 1 (by norm_num)
  · simpa [neg_div] using twist_edge_nonzero χ hm hn hq (-1) (by norm_num)

end SuperPolyChar2.Part46l

end Part46l3QuadraticEdge

-- Adapted for this bundle from SuperPolyChar2.Part46l4KornblumCharacter. See entry for licenses and changes.
section Part46l4KornblumCharacter
namespace SuperPolyChar2.Part46l

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 Part47c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem strict_reciprocal_roots {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) {d : ℕ} (α : Fin d→ℂ)
    (factor : χ.RootFactorization α) (i : Fin d) : ‖α i‖ < (qK K:ℝ) := by
  have tr := Part47i.hasEulerTraceIdentity hm χ hnp d α factor
  apply lt_of_le_of_ne (reciprocal_norm_le χ α tr i)
  intro boundary
  have sqData (hs : ¬(sqChar χ).IsPrincipal) :
      ∃ k : ℕ, ∃ β : Fin k→ℂ, ∀ n:ℕ, 0< n → (sqChar χ).eulerTrace n = -(∑ j,(β j)^n) := by
    obtain ⟨k,β,_,trace₂⟩ := Part47i.exists_reciprocal_traces hm (sqChar χ) hs
    exact ⟨k,β,trace₂⟩
  obtain ⟨hs,sign⟩ := peripheral_exception hm.ne_zero χ α tr sqData i boundary
  have edge := quadratic_edge_nonzero χ hm hnp hs
  have qnz : (qK K:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=K)
  have atRoot (v : ℂ) (hv : α i*v=1) : χ.lPolynomial.eval v=0 := by
    rw [factor,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (mem_univ i)
    simp [hv]
  rcases sign with he|he
  · exact edge.1 (atRoot _ (by rw [he,mul_inv_cancel₀ qnz]))
  · exact edge.2 (atRoot _ (by rw [he,neg_mul_neg,mul_inv_cancel₀ qnz]))

set_option maxHeartbeats 4000000 in
theorem nonprincipal_prime_mean {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) :
    Tendsto (fun n => (∑ P ∈ monicIrredFinsetK K n, χ.value P)/(Iq K n:ℂ)) atTop (𝓝 0) := by
  obtain ⟨d,α,fac,tr⟩ := Part47i.exists_reciprocal_traces hm χ hnp
  exact prime_mean_of_strict_roots χ α tr (strict_reciprocal_roots hm χ hnp α fac)

end SuperPolyChar2.Part46l

end Part46l4KornblumCharacter

-- Adapted for this bundle from SuperPolyChar2.Part46l4FourierAP. See entry for licenses and changes.
section Part46l4FourierAP
namespace SuperPolyChar2.Part46l4

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part47c
open scoped Classical Topology
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem unit_mk_iff (m f : K[X]) : IsUnit (AdjoinRoot.mk m f) ↔ IsCoprime f m := by
  constructor
  · intro hu
    obtain ⟨x,hx⟩ := isUnit_iff_dvd_one.mp hu
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective x
    have hm : AdjoinRoot.mk m (f*b) = AdjoinRoot.mk m 1 := by
      rw [map_mul,hb,map_one,hx]
    obtain ⟨v,hv⟩ := AdjoinRoot.mk_eq_mk.mp hm
    exact ⟨b,-v,by linear_combination hv⟩
  · rintro ⟨b,v,hv⟩
    have he := congrArg (AdjoinRoot.mk m) hv
    simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] at he
    exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk m b,by rw [mul_comm];exact he.symm⟩

set_option maxHeartbeats 4000000 in
noncomputable def liftCharacter (m : K[X]) [Fintype (AdjoinRoot m)]
    (χ : MulChar (AdjoinRoot m) ℂ) : PolynomialCharacter m where
  value := χ.toMonoidHom.comp (AdjoinRoot.mk m).toMonoidHom
  periodic f g hd := congrArg χ (AdjoinRoot.mk_eq_mk.mpr hd)
  norm_eq f := by
    classical
    change ‖χ (AdjoinRoot.mk m f)‖ = _
    by_cases hu : IsCoprime f m
    · rw [ite_eq_left hu]
      obtain ⟨u,h⟩ := (unit_mk_iff m f).mpr hu
      rw [← h]
      exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    · rw [ite_eq_right hu,χ.map_nonunit ((unit_mk_iff m f).not.mpr hu),norm_zero]

set_option maxHeartbeats 4000000 in
theorem lifted_nonprincipal {m : K[X]} [Fintype (AdjoinRoot m)]
    {χ : MulChar (AdjoinRoot m) ℂ} (hχ : χ≠1) : ¬(liftCharacter m χ).IsPrincipal := by
  intro H
  apply hχ (MulChar.eq_one_iff.mpr ?_)
  intro u
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot m)
  rw [← hf]
  exact H f ((unit_mk_iff m f).mp (hf ▸ u.isUnit))

set_option maxHeartbeats 4000000 in
theorem orthogonal {R : Type*} [CommMonoid R] [Fintype R] [Fintype (MulChar R ℂ)]
    (a : R) : (∑ χ : MulChar R ℂ, χ a) = if a=1 then (Nat.card Rˣ : ℂ) else 0 := by
  classical
  let : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  by_cases ha : a=1
  · subst a
    simp only [ite_true,map_one,sum_const,card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]
    exact_mod_cast MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
  · rw [ite_eq_right ha]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [mul_sum, ←MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

variable [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable abbrev residueFintype {m : K[X]} (hm : m.Monic) : Fintype (AdjoinRoot m) :=
  Fintype.ofEquiv (Fin m.natDegree → K) (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm

set_option maxHeartbeats 4000000 in
private theorem principal_average {m : K[X]} (hm : m.Monic)
    [Fintype (AdjoinRoot m)] :
    ∀ᶠ n : ℕ in atTop, (∑ P ∈ monicIrredFinsetK K n,
      (1 : MulChar (AdjoinRoot m) ℂ) (AdjoinRoot.mk m P))/(Iq K n:ℂ) = 1 := by
  classical
  filter_upwards [eventually_ge_atTop (m.natDegree+1)] with n hn
  have he (P) (hp : P ∈ monicIrredFinsetK K n) :
      (1 : MulChar (AdjoinRoot m) ℂ) (AdjoinRoot.mk m P) = 1 := by
    obtain ⟨_,hir,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    have hc := hir.coprime_iff_not_dvd.mpr (fun dvd => by
      have := natDegree_le_of_dvd dvd hm.ne_zero;omega)
    exact MulChar.one_apply ((unit_mk_iff m P).mpr hc)
  rw [sum_congr rfl he]
  have pos := Iq_lower_bound (K:=K) (show 1≤ n by omega)
  have hq : 0 < qK K ^ n := pow_pos (Fintype.card_pos (α:=K)) n
  have hi : Iq K n ≠ 0 := by intro hz; rw [hz,mul_zero,mul_zero] at pos;exact (by omega : False)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change ((Iq K n:ℕ):ℂ)/(Iq K n:ℂ)=1
  exact div_self (by exact_mod_cast hi)

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem class_fourier {m a : K[X]} [Fintype (AdjoinRoot m)]
    [Fintype (MulChar (AdjoinRoot m) ℂ)] (ha : IsCoprime a m) (p : K[X]) :
    let u := ((unit_mk_iff m a).mpr ha).unit
    ∑ χ : MulChar (AdjoinRoot m) ℂ, χ (↑(u⁻¹) : AdjoinRoot m) * χ (AdjoinRoot.mk m p) =
      if m ∣ p-a then (Nat.card (AdjoinRoot m)ˣ : ℂ) else 0 := by
  classical
  intro u
  have hua : (u : AdjoinRoot m) = AdjoinRoot.mk m a := ((unit_mk_iff m a).mpr ha).unit_spec
  have iff : (↑(u⁻¹) : AdjoinRoot m)*AdjoinRoot.mk m p = 1 ↔ m∣p-a := by
    rw [← AdjoinRoot.mk_eq_mk, ← hua]
    constructor
    · intro h
      have h' := congrArg (fun x : AdjoinRoot m => (u : AdjoinRoot m)*x) h
      simpa [←mul_assoc] using h'
    · rintro h
      rw [h];simp
  simp_rw [← map_mul]
  rw [orthogonal,propext iff]

set_option maxHeartbeats 4000000 in
theorem reduced_prime_class {m a : K[X]} (hm : m.Monic) (ha : IsCoprime a m) :
    Tendsto (fun n => Part46k.primeMass K n (fun p => m ∣ p-a)) atTop
      (𝓝 ((Nat.card (AdjoinRoot m)ˣ : ℝ)⁻¹)) := by
  classical
  let :=  residueFintype hm
  let :=  Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
  let u := ((unit_mk_iff m a).mpr ha).unit
  let w (χ : MulChar (AdjoinRoot m) ℂ) := χ (↑(u⁻¹) : AdjoinRoot m)
  let E (χ : MulChar (AdjoinRoot m) ℂ) (n : ℕ) :=
    (∑ P ∈ monicIrredFinsetK K n, χ (AdjoinRoot.mk m P))/(Iq K n:ℂ)
  let N := Nat.card (AdjoinRoot m)ˣ
  have hN : (N:ℂ)≠0 := by exact_mod_cast (Nat.card_pos (α:=(AdjoinRoot m)ˣ)).ne'
  have H (χ : MulChar (AdjoinRoot m) ℂ) :
      Tendsto (fun n => w χ * E χ n) atTop (𝓝 (if χ=1 then 1 else 0)) := by
    by_cases hχ : χ=1
    · subst χ
      rw [ite_eq_left rfl]
      have hw : w 1=1 := MulChar.one_apply (u⁻¹).isUnit
      apply tendsto_const_nhds.congr' ((principal_average hm).mono ?_)
      intro n h
      rw [hw,one_mul];exact h.symm
    · rw [ite_eq_right hχ]
      have hc := Part46l.nonprincipal_prime_mean hm (liftCharacter m χ) (lifted_nonprincipal hχ)
      have he : Tendsto (E χ) atTop (𝓝 0) := hc
      simpa only [mul_zero] using he.const_mul (w χ)
  have Hsum : Tendsto (fun n => ∑ χ, w χ * E χ n) atTop (𝓝 1) := by
    simpa using tendsto_finsetSum univ (fun χ _ => H χ)
  have exactSum (n : ℕ) : (∑ χ, w χ * E χ n) =
      (N:ℂ)*((Part46k.primeMass K n (fun p => m ∣ p-a) : ℝ):ℂ) := by
    unfold E
    simp only [←mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm]
    have hterm (P : K[X]) :
        (∑ χ, w χ * χ (AdjoinRoot.mk m P)) = if m∣P-a then (N:ℂ) else 0 := class_fourier ha P
    simp_rw [hterm]
    unfold Part46k.primeMass
    simp only [Complex.ofReal_div,Complex.ofReal_natCast,←sum_filter,sum_const,nsmul_eq_mul]
    ring
  apply Filter.tendsto_ofReal_iff.mp
  have hd := Hsum.div_const (N:ℂ)
  simp only [one_div,←Complex.ofReal_natCast,←Complex.ofReal_inv] at hd
  apply hd.congr'
  exact Eventually.of_forall fun n => by
    change (∑ χ, w χ * E χ n)/(N:ℂ) = _
    rw [exactSum,mul_div_cancel_left₀ _ hN]

set_option maxHeartbeats 4000000 in
theorem fixed_prime_AP (h : K[X]) : Part46k.FixedPrimeAP K h := by
  classical
  intro S hs
  let m := ∏ Q ∈ S, Q^2
  have hm : m.Monic := Polynomial.monic_prod_of_monic _ _ fun P hp => (hs P hp).1.pow 2
  have hc : IsCoprime (-h) m := by
    apply IsCoprime.prod_right
    intro Q hQ
    have hp := hs Q hQ
    exact ((hp.2.1.coprime_iff_not_dvd.mpr hp.2.2).symm.neg_left).pow_right
  have H := reduced_prime_class hm hc
  have he : ((Nat.card (AdjoinRoot m)ˣ:ℝ)⁻¹) = ∏ Q ∈ S, Part46k.localBad K Q := by
    rw [show Nat.card (AdjoinRoot m)ˣ = _ from
      Part46l5.adjoin_units_card_squares S (fun Q hQ => ⟨(hs Q hQ).1,(hs Q hQ).2.1⟩)]
    simp only [Nat.cast_prod, ←Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro Q _
    have hp : 1 ≤ qK K ^ Q.natDegree := Nat.one_le_pow _ _ (Fintype.card_pos (α:=K))
    simp [Part46k.localBad,Nat.cast_sub hp]
  rw [he] at H
  simpa only [sub_neg_eq_add] using H

end SuperPolyChar2.Part46l4

end Part46l4FourierAP

-- Adapted for this bundle from SuperPolyChar2.Part47kCharacterTypeI. See entry for licenses and changes.
section Part47kCharacterTypeI
namespace SuperPolyChar2.Part47k

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part29b
open SuperPolyChar2.Part47c SuperPolyChar2.Part47a SuperPolyChar2.Part47e SuperPolyChar2.Part46l4
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite35x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
noncomputable def twistedLayer {m : K[X]} (χ : PolynomialCharacter m)
    (n : ℕ) (f : K[X] → ℤ) : ℂ := ∑ F : MonicDegK K n, χ.value F.1 * (f F.1 : ℂ)

set_option maxHeartbeats 4000000 in
theorem fourier_class_bound {m h : K[X]} (hm : m.Monic) (hh : IsCoprime h m)
    (n : ℕ) (w : K[X] → ℂ) {L : ℝ}
    (H : ∀ χ : PolynomialCharacter m,
      ‖∑ F : MonicDegK K n, χ.value F.1 * w F.1‖ ≤ L) :
    ‖∑ F : MonicDegK K n, if m ∣ F.1-h then w F.1 else 0‖ ≤ L := by
  classical
  let _ : Fintype (AdjoinRoot m) := residueFintype hm
  let _ : Fintype (MulChar (AdjoinRoot m) ℂ) := Fintype.ofFinite _
  let U := Nat.card (AdjoinRoot m)ˣ
  have hcard : Fintype.card (MulChar (AdjoinRoot m) ℂ) = U := by
    have he := orthogonal (1 : AdjoinRoot m)
    simpa [U] using (show (Fintype.card (MulChar (AdjoinRoot m) ℂ):ℂ)=U by simpa [U] using he)
  have hU : 0 < (U:ℝ) := by exact_mod_cast (hcard ▸ Fintype.card_pos : 0< U)
  obtain ⟨u,hu⟩ := (unit_mk_iff m h).2 hh
  let v : AdjoinRoot m := (↑u⁻¹ : AdjoinRoot m)
  have key (F : K[X]) : v * AdjoinRoot.mk m F = 1 ↔ m ∣ F-h := by
    rw [←AdjoinRoot.mk_eq_mk, ←hu]
    constructor
    · intro hw
      have he := congrArg (fun z : AdjoinRoot m => (u : AdjoinRoot m)*z) hw
      simpa [v, ←mul_assoc] using he
    · intro hw
      simp [v,hw]
  have identity :
      (U : ℂ) * (∑ F : MonicDegK K n, if m ∣ F.1-h then w F.1 else 0) =
      ∑ χ : MulChar (AdjoinRoot m) ℂ, χ v *
        ∑ F : MonicDegK K n, (liftCharacter m χ).value F.1 * w F.1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro F _
    change _ = ∑ χ : MulChar (AdjoinRoot m) ℂ, χ v * (χ (AdjoinRoot.mk m F.1) * w F.1)
    simp_rw [←mul_assoc, ←map_mul]
    rw [←Finset.sum_mul, orthogonal, key]
    by_cases hf : m ∣ F.1-h <;> simp [hf,U]
  have hcoeff (χ : MulChar (AdjoinRoot m) ℂ) : ‖χ v‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u⁻¹)
  have hnorm := congrArg norm identity
  rw [norm_mul,Complex.norm_natCast] at hnorm
  apply (mul_le_mul_iff_right₀ hU).mp
  calc _ = _ := hnorm
       _ ≤ ∑ χ : MulChar (AdjoinRoot m) ℂ,
          ‖χ v * ∑ F : MonicDegK K n, (liftCharacter m χ).value F.1 * w F.1‖ := norm_sum_le _ _
       _ ≤ ∑ _χ : MulChar (AdjoinRoot m) ℂ, L := by
         apply sum_le_sum; intro χ _
         rw [norm_mul,hcoeff,one_mul]
         exact H _
       _ = _ := by simp [nsmul_eq_mul,hcard]

set_option maxHeartbeats 4000000 in
noncomputable def productCharacter {m g : K[X]} (χ : PolynomialCharacter m)
    (ψ : PolynomialCharacter g) : PolynomialCharacter (g*m) where
  value := χ.value * ψ.value
  periodic F G H := by
    change χ.value F*ψ.value F=χ.value G*ψ.value G
    rw [χ.periodic F G ((dvd_mul_left m g).trans H), ψ.periodic F G ((dvd_mul_right g m).trans H)]
  norm_eq F := by
    change ‖χ.value F*ψ.value F‖=_
    rw [norm_mul,χ.norm_eq,ψ.norm_eq,IsCoprime.mul_right_iff]
    by_cases h₁ : IsCoprime F m <;> by_cases h₂ : IsCoprime F g <;> simp [h₁,h₂]

set_option maxHeartbeats 4000000 in
private theorem sum_indicator_progression (d : ℕ) (m h : K[X]) (f : K[X] → ℤ) :
    (∑ F : MonicDegK K d, if m ∣ F.1-h then (f F.1 : ℂ) else 0) =
      (progressionSum d m h f : ℂ) := by
  classical
  unfold progressionSum
  rw [Int.cast_sum,←Finset.sum_filter]
  exact Finset.sum_subtype _ (p := fun F : MonicDegK K d => m ∣ F.1-h)
    (fun _ => by simp) (fun F : MonicDegK K d => (f F.1 : ℂ))

set_option maxHeartbeats 4000000 in
theorem reduced_progression_bound {m h : K[X]} (hm : m.Monic) (hh : IsCoprime h m)
    (d : ℕ) (f : K[X] → ℤ) {L : ℝ}
    (H : ∀ χ : PolynomialCharacter m, ‖twistedLayer χ d f‖ ≤ L) :
    |(progressionSum d m h f : ℝ)| ≤ L := by
  have bound := fourier_class_bound hm hh d (fun F => (f F:ℂ)) H
  rw [sum_indicator_progression] at bound
  simpa using bound

set_option maxHeartbeats 4000000 in
theorem masked_progression_bound {m g h : K[X]} (hm : m.Monic) (hg : g.Monic)
    (hh : IsCoprime h m) (d : ℕ) (f : K[X] → ℤ) {L : ℝ}
    (H : ∀ χ : PolynomialCharacter (g*m), ‖twistedLayer χ d f‖ ≤ L) :
    |(progressionSum d m h (fun F => if IsCoprime g F then f F else 0) : ℝ)| ≤ L := by
  classical
  let _ : Fintype (AdjoinRoot g) := residueFintype hg
  let ψ := liftCharacter g (1 : MulChar (AdjoinRoot g) ℂ)
  apply reduced_progression_bound hm hh d _
  intro χ
  have he (F : K[X]) : χ.value F * ((if IsCoprime g F then f F else 0 : ℤ):ℂ) =
      (productCharacter χ ψ).value F * (f F : ℂ) := by
    change _ = (χ.value F * (1 : MulChar (AdjoinRoot g) ℂ) (AdjoinRoot.mk g F)) * _
    by_cases hF : IsCoprime g F
    · rw [ite_eq_left hF,MulChar.one_apply ((unit_mk_iff g F).mpr hF.symm),mul_one]
    · rw [ite_eq_right hF,MulChar.map_nonunit _ (fun hu => hF ((unit_mk_iff g F).mp hu).symm)]
      simp
  simpa only [twistedLayer,he] using H (productCharacter χ ψ)

set_option maxHeartbeats 4000000 in
def TwistedLayerTypeI (K : Type*) [Field K] [Fintype K] : Prop :=
  ∃ C : ℝ, 0< C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : K[X], m.Monic → 2*m.natDegree≤ n →
    ∀ d : ℕ, d≤ n → n≤2*d → ∀ χ : PolynomialCharacter m,
    ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) → ‖twistedLayer χ d f‖ ≤ typeIRowCap K C n

set_option maxHeartbeats 4000000 in
theorem singleProgressionTypeI_of_twisted (input : TwistedLayerTypeI K) :
    SingleProgressionTypeI K := by
  classical
  obtain ⟨C,hC,H⟩ := input
  intro h hnz
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (2*h.natDegree)] with n twisted hn
  intro m hm dmod f hf
  let g := monicGcdK m h
  let M := m /ₘ g
  let a := h /ₘ g
  let d := n-g.natDegree
  obtain ⟨hg,hM,hmg,hhg,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=h) hm
  change g.Monic at hg
  change M.Monic at hM
  change m=g*M at hmg
  change h=g*a at hhg
  change IsCoprime M a at hcop
  have dm : m.natDegree = g.natDegree + M.natDegree := by rw [hmg,hg.natDegree_mul hM]
  have hgd : g.natDegree ≤ h.natDegree := natDegree_le_of_dvd ⟨a,hhg⟩ hnz
  have sizes : g.natDegree+d=n ∧ d≤ n ∧ n≤2*d ∧ 2*M.natDegree≤ n := by dsimp only [d]; omega
  rcases hf with rfl | rfl
  · have e := mobius_progression_common_factor hg d M a
    rw [←hmg,←hhg,sizes.1] at e
    have bound := masked_progression_bound hM hg hcop.symm d muK (fun χ =>
      twisted (g*M) (hg.mul hM) (by rw [←hmg]; exact dmod) d sizes.2.1 sizes.2.2.1 χ _ (Or.inl rfl))
    rw [e,Int.cast_mul,abs_mul]
    have hmu : |(muK g : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one g
    exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans bound
  · have e := liouville_progression_common_factor hg d M a
    rw [←hmg,←hhg,sizes.1] at e
    have bound := reduced_progression_bound hM hcop.symm d lambdaK (fun χ =>
      twisted M hM sizes.2.2.2 d sizes.2.1 sizes.2.2.1 χ _ (Or.inr rfl))
    rw [e,Int.cast_mul,abs_mul]
    have hlam : |lambdaK g|≤1 := by unfold lambdaK; split_ifs <;> simp [abs_pow]
    have hLI : |(lambdaK g : ℝ)| ≤ 1 := by exact_mod_cast hlam
    exact (mul_le_of_le_one_left (abs_nonneg _) hLI).trans bound

end SuperPolyChar2.Part47k

end Part47kCharacterTypeI

