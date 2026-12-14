import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
import Conjectures.Goldbach.KcOmegaSliceBound.MertensB
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part003
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part004
import Mathlib

/- WheelNormLog.  -/
section
open Finset Real

namespace PrimeHalfGap.Wheel

private theorem mertensPrimeSet (z : ℕ) :
    primes z = (Ioc 0 z).filter Nat.Prime := by
  ext p
  simp only [primes, mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨_,hu⟩, he⟩
    exact ⟨⟨he.pos,hu⟩,he⟩
  · rintro ⟨⟨_,hu⟩, he⟩
    exact ⟨⟨he.two_le,hu⟩,he⟩

theorem normalizer_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, normalizer z ≤ C * (1 + Real.log (z : ℝ)) := by
  obtain ⟨B, hB⟩ := Mertens.E₃.abs_le
  let K := |B| / Real.log 2
  let c := Real.exp (Real.eulerMascheroniConstant + K)
  refine ⟨max 1 c, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro z
  by_cases hz : 2 ≤ z
  · have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
    have hz1 : (1:ℝ) < z := by linarith
    have hl0 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hl : Real.log (2:ℝ) ≤ Real.log (z:ℝ) := Real.log_le_log (by norm_num) hz'
    have hE : -Mertens.E₃ z ≤ K := by
      calc
        _ ≤ |Mertens.E₃ z| := neg_le_abs _
        _ ≤ B / Real.log (z:ℝ) := hB _ hz'
        _ ≤ |B| / Real.log (z:ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) (hl0.le.trans hl)
        _ ≤ K := div_le_div_of_nonneg_left (abs_nonneg B) hl0 hl
    have hp := Mertens.prod_one_minus_div_prime_eq hz1
    rw [Nat.floor_natCast, ← mertensPrimeSet] at hp
    have hL : normalizer z = Real.log (z:ℝ) * Real.exp (Real.eulerMascheroniConstant - Mertens.E₃ z) := by
      rw [normalizer, Finset.prod_inv_distrib, hp, Real.exp_sub, Real.exp_neg]
      field_simp
    have hc : Real.exp (Real.eulerMascheroniConstant - Mertens.E₃ z) ≤ c := by
      apply Real.exp_le_exp.mpr
      linarith
    calc
      _ = _ := hL
      _ ≤ Real.log (z:ℝ) * c := mul_le_mul_of_nonneg_left hc (hl0.le.trans hl)
      _ ≤ (1 + Real.log (z:ℝ)) * max 1 c := by
        apply mul_le_mul _ (le_max_right _ _) (Real.exp_pos _).le _
        · linarith
        · positivity [hl0.le.trans hl]
      _ = _ := mul_comm _ _
  · have he : primes z = ∅ := by
      ext p
      simp only [primes, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
      omega
    rw [normalizer, he, prod_empty]
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> simp

end PrimeHalfGap.Wheel
end

/- SixSieveBudget.  -/
section
open Finset Real Filter BoundingSieve
open AnalyticNumberTheory.SieveMethods
namespace PrimeHalfGap.Dispersion.SixSieve

theorem prime_log_budget (z:ℕ) (hz:5≤z) (v:ℕ→ℝ)
    (hv : ∀ p∈rowPrimes z, v p≤6/(p:ℝ)) :
    ∑ p ∈ rowPrimes z, v p*Real.log p ≤ 6*(Real.log z+Real.log 4+4) := by
  let all := (Ioc 0 z).filter Nat.Prime
  have hsub : rowPrimes z ⊆ all := by
    intro p hp
    have h := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h.2⟩,(mem_filter.mp hp).2⟩
  have h := Mertens.sum_log_prime_div_eq (z:ℝ)
  rw [Nat.floor_natCast] at h
  have he := Mertens.E₁p.le (by exact_mod_cast (show 1≤z by omega) : (1:ℝ)≤z)
  calc
    _ ≤ ∑ p ∈ rowPrimes z, 6*(Real.log p/p) := sum_le_sum (fun p hp =>
      (mul_le_mul_of_nonneg_right (hv p hp) (Real.log_natCast_nonneg p)).trans_eq (by ring))
    _ ≤ ∑ p ∈ all, 6*(Real.log p/p) := sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => by positivity)
    _ = 6*(Real.log z+Mertens.E₁p z) := by rw [←mul_sum,h]
    _ ≤ _ := by linarith

theorem local_product_budget : ∃ C:ℝ, 0<C ∧ ∀ z:ℕ, 5≤z →
    ∀ v:ℕ→ℝ, (∀ p∈rowPrimes z, 0≤1-v p ∧ 1-v p≤(1-1/(p:ℝ))^6) →
    (Real.log z)^6 * ∏ p ∈ rowPrimes z,(1-v p) ≤ C := by
  obtain ⟨B,hB⟩ := Mertens.E₃.abs_le
  let K := |B| / Real.log 2
  let c := Real.exp (-(Real.eulerMascheroniConstant-K))
  refine ⟨(3*c)^6, by dsimp [c];positivity,?_⟩
  intro z hz v hv
  have hz₂ : (2:ℝ)≤z := by exact_mod_cast (show 2≤z by omega)
  have hl : 0<Real.log (z:ℝ) := Real.log_pos (by linarith)
  have he : Mertens.E₃ (z:ℝ)≤K := by
    apply (le_abs_self _).trans ((hB _ hz₂).trans ?_)
    apply (div_le_div_of_nonneg_right (le_abs_self B) hl.le).trans
    exact div_le_div_of_nonneg_left (abs_nonneg B) (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hz₂)
  have ps : Wheel.primes z=(Ioc 0 z).filter Nat.Prime := by
    ext p;simp only [Wheel.primes,mem_filter,mem_Icc,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩⟩
  have hp := Mertens.prod_one_minus_div_prime_eq (by linarith : 1<(z:ℝ))
  rw [Nat.floor_natCast,←ps] at hp
  have hW : Wheel.normalizer z = Real.log z*Real.exp (Real.eulerMascheroniConstant-Mertens.E₃ z) := by
    rw [Wheel.normalizer,prod_inv_distrib,hp,Real.exp_sub,Real.exp_neg];field_simp
  let V := ∏ p ∈ rowPrimes z,(1-1/(p:ℝ))
  have Vpos : 0<V := by
    apply prod_pos;intro p hp
    have hh : (5:ℝ)≤p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [sub_pos,div_lt_one (by linarith)];linarith
  have hWV : Wheel.normalizer z * V = 3 := by
    rw [row_primes_normalizer hz,prod_inv_distrib];change 3*V⁻¹*V=3;field_simp
  have hexp : 1/c ≤ Real.exp (Real.eulerMascheroniConstant-Mertens.E₃ z) := by
    dsimp [c];rw [Real.exp_neg,one_div,inv_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc : 0<c := Real.exp_pos _
  have hLV : Real.log z*V ≤ 3*c := by
    rw [hW] at hWV
    have hh := mul_le_mul_of_nonneg_left hexp hl.le
    have hh' := mul_le_mul_of_nonneg_right hh Vpos.le
    rw [hWV] at hh';field_simp at hh' ⊢; linarith
  apply (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p hp => (hv p hp).1) (fun p hp => (hv p hp).2)) (pow_nonneg hl.le 6)).trans
  rw [prod_pow,←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hl.le Vpos.le) hLV 6

end PrimeHalfGap.Dispersion.SixSieve
end

/- SixSelbergMajorant.  -/
section
open Finset Real Filter BoundingSieve
open AnalyticNumberTheory.SieveMethods
namespace PrimeHalfGap.Dispersion.SixSieve

theorem box_selberg_upper :
    ∃ C:ℝ, 0<C ∧ ∀ (z H : ℕ) (s : BoundingSieve), 5≤z →
    Real.log 4+4 ≤ Real.log z → s.totalMass=(H:ℝ)^3 →
    s.prodPrimes.primeFactors=rowPrimes z →
    (∀ p ∈ rowPrimes z,s.nu p=badDensity p) →
    (∀ d:ℕ,d∣s.prodPrimes → |s.rem d| ≤ 8*(H:ℝ)^2*d) →
    s.siftedSum ≤ C*(H:ℝ)^3/(Real.log z)^6 + 8*(H:ℝ)^2*(z:ℝ)^96 := by
  obtain ⟨K,hK,prodB⟩ := local_product_budget
  refine ⟨2*K,by positivity,?_⟩
  intro z H s hz hbig hmass hP hν hrem
  let R := z^24
  have hRnat : 1<R := one_lt_pow₀ (by omega : 1<z) (by decide : (24:ℕ)≠0)
  have hR : (1:ℝ)<R := by exact_mod_cast hRnat
  have hL : 0<Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have logR : Real.log (R:ℝ) = 24*Real.log z := by simp [R,Real.log_pow]
  let A := ∑ p ∈ s.prodPrimes.primeFactors, s.nu p*Real.log p
  have hA : A ≤ Real.log R/2 := by
    dsimp [A]
    rw [hP,logR]
    apply (prime_log_budget z hz s.nu fun p hp => (hν p hp).le.trans
      (badDensity_le_six_div (mem_Icc.mp (mem_filter.mp hp).1).1)).trans
    linarith
  have hLR : 0<Real.log R := Real.log_pos hR
  have hG := inv_selbergG_le_eulerProd_of_sum_log (s:=s) hR (show A<Real.log R by linarith)
  have hfac : (1-A/Real.log R)⁻¹ ≤ 2 := by
    have : A/Real.log R ≤ 1/2 := (div_le_iff₀ hLR).mpr (by linarith)
    rw [←one_div,div_le_iff₀ (by linarith)];linarith
  let V := selbergEulerProd s
  have hV : 0<V := selbergEulerProd_pos s
  have hGG : (selbergG s R)⁻¹ ≤ 2*V := hG.trans (mul_le_mul_of_nonneg_right hfac hV.le)
  have hVB : (Real.log z)^6*V≤K := by
    dsimp [V,selbergEulerProd];rw [hP]
    apply prodB z hz s.nu
    intro p hp
    have hp5 := (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [hν p hp]
    exact ⟨(sub_pos.mpr (badDensity_mem_Ioo hp5).2).le,goodDensity_le_sixth hp5⟩
  have main : s.totalMass / selbergG s R ≤ 2*K*(H:ℝ)^3/(Real.log z)^6 := by
    rw [hmass,div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hL 6)).mpr
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGG (by positivity : 0≤(H:ℝ)^3)) (pow_nonneg hL.le 6)
    nlinarith only [this,mul_le_mul_of_nonneg_left hVB (by positivity : 0≤2*(H:ℝ)^3)]
  let D := s.prodPrimes.divisors.filter (fun d:ℕ => (d:ℝ)≤R)
  have hcard : D.card ≤ R := by
    have hsub : D ⊆ Icc 1 R := by
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₁) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero), by exact_mod_cast hd₂⟩
    exact (card_le_card hsub).trans_eq (by simp)
  have hb (d:ℕ) (hd:d∈D) (e:ℕ) (he:e∈D) : |s.rem (d.lcm e)| ≤ 8*(H:ℝ)^2*R^2 := by
    have h₁ := mem_filter.mp hd
    have h₂ := mem_filter.mp he
    have hp := Nat.lcm_dvd (Nat.dvd_of_mem_divisors h₁.1) (Nat.dvd_of_mem_divisors h₂.1)
    apply (hrem _ hp).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (d:ℝ)*e := by exact_mod_cast Nat.lcm_le_mul (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h₁.1) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h₂.1) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero))
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul h₁.2 h₂.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (selberg_upper_bound_simple s hR.le).trans
  apply add_le_add main
  change (∑ d∈D,∑ e∈D,_)≤_
  apply (sum_le_sum (fun d hd => sum_le_sum (fun e he => hb d hd e he))).trans
  simp only [sum_const,nsmul_eq_mul]
  have ha : (D.card:ℝ)≤R := by exact_mod_cast hcard
  calc
    _ ≤ (R:ℝ)*(R*(8*(H:ℝ)^2*R^2)) := by gcongr
    _ = _ := by dsimp [R];push_cast; ring

end PrimeHalfGap.Dispersion.SixSieve
end

/- PrimeCubeSieveScale.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.PrimeCube

theorem level_bounds {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ N : ℕ in atTop, let R := ⌊(N:ℝ)^a⌋₊
      1 ≤ R ∧ 4*R < N ∧ a*Real.log (N:ℝ) ≤ Real.log 2 + Real.log (R:ℝ) := by
  have ht (b : ℝ) (hb : 0 < b) := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(ht a ha).eventually_ge_atTop 2,(ht (1-a) (by linarith)).eventually_gt_atTop 4,
      eventually_ge_atTop (1:ℕ)] with N hz h4 hn
  let R := ⌊(N:ℝ)^a⌋₊
  change 2 ≤ (N:ℝ)^a at hz
  change 4 < (N:ℝ)^(1-a) at h4
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx := Real.rpow_pos_of_pos hpos a
  have hf : (R:ℝ) ≤ (N:ℝ)^a := Nat.floor_le hx.le
  have hg : (N:ℝ)^a < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have hR : 1 ≤ R := by exact_mod_cast (show (1:ℝ) ≤ R by linarith)
  refine ⟨hR,?_,?_⟩
  · have h := mul_lt_mul_of_pos_right h4 hx
    rw [←Real.rpow_add hpos,sub_add_cancel,Real.rpow_one] at h
    exact_mod_cast (show 4*(R:ℝ) < N by linarith)
  · have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast hR
    have h := Real.log_le_log hx (show (N:ℝ)^a ≤ 2*(R:ℝ) by linarith)
    rwa [Real.log_rpow hpos,Real.log_mul (by norm_num) (by linarith)] at h

theorem positive_log_mass {a d C : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (G : ℕ → ℝ) (hG : ∀ R : ℕ, 1 ≤ R → |G R - d*Real.log (R:ℝ)| ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, let R := ⌊(N:ℝ)^a⌋₊
      4*R < N ∧ Real.log (N:ℝ) ≤ K*G R := by
  refine ⟨2/(d*a),by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [level_bounds ha ha',hl.eventually_ge_atTop ((2*(C+d*Real.log 2))/(d*a))] with N hf hN
  let R := ⌊(N:ℝ)^a⌋₊
  obtain ⟨hR,h4,hlog⟩ := hf
  have h := (abs_le.mp (hG R hR)).1
  have hda : 0 < d*a := mul_pos hd ha
  have hN' := (div_le_iff₀ hda).mp hN
  refine ⟨h4,?_⟩
  change Real.log (N:ℝ) ≤ 2/(d*a)*G R
  rw [div_mul_eq_mul_div,le_div_iff₀ hda]
  change a*Real.log (N:ℝ) ≤ _ + Real.log (R:ℝ) at hlog
  change 2*(C+d*Real.log 2) ≤ Real.log (N:ℝ)*(d*a) at hN'
  linarith only [hN',h,mul_le_mul_of_nonneg_left hlog hd.le]

end PrimeHalfGap.PrimeCube
end

/- SixSieveScales.  -/
section
open Real Filter
namespace PrimeHalfGap.Dispersion.SixSieve

noncomputable def zCut (X : ℕ) := ⌊(X:ℝ) ^ (1/1000:ℝ)⌋₊

theorem scales : ∀ᶠ X:ℕ in atTop, let z := zCut X; let H:=width X
    5≤z ∧ Real.log 4+4≤Real.log z ∧ z≤H ∧ 4*H<X ∧
    Real.log X≤2000*Real.log z ∧ (2*Real.log X)^6*(z:ℝ)^96≤H := by
  have hu := PrimeCube.level_bounds (a:=1/1000) (by norm_num) (by norm_num)
  have hH := PrimeCube.level_bounds (a:=11/20) (by norm_num) (by norm_num)
  have hzt : Tendsto zCut atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/1000:ℝ))).comp tendsto_natCast_atTop_atTop)
  have hlzt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hzt)
  let a : ℝ := 11/20-96/1000
  have ha : 0<a := by dsimp [a];norm_num
  have herr := (isLittleO_log_rpow_rpow_atTop (6:ℝ) ha).bound (by norm_num : (0:ℝ)<1/128)
  filter_upwards [hu,hH,hzt.eventually_ge_atTop 5,hlzt.eventually_ge_atTop (Real.log 4+4),
    tendsto_natCast_atTop_atTop.eventually herr,eventually_ge_atTop (1:ℕ)] with X hc hd h5 hlog hsmall hX
  intro z H
  have hR : (1:ℝ)≤X := by exact_mod_cast hX
  have hx : 0<(X:ℝ) := zero_lt_one.trans_le hR
  have hz : (z:ℝ) ≤ (X:ℝ)^(1/1000:ℝ) := Nat.floor_le (by positivity)
  have hl := Real.log_natCast_nonneg X
  have hl₂ : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤z by omega))
  obtain ⟨_,_,hclog⟩ := hc
  change (1/1000:ℝ)*Real.log X ≤ Real.log 2+Real.log z at hclog
  have hwidth := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))
  change (X:ℝ)^(11/20:ℝ) < (H:ℝ)+1 at hwidth
  have hHp : 1≤H := hd.1
  refine ⟨h5,hlog,Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1/1000:ℝ)≤11/20)),hd.2.1,by linarith,?_⟩
  change ‖(Real.log X)^(6:ℝ)‖ ≤ (1/128:ℝ)*‖(X:ℝ)^a‖ at hsmall
  rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hsmall
  have hz96 : (z:ℝ)^96 ≤ (X:ℝ)^(96/1000:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg z) hz 96).trans_eq
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le];norm_num
  calc
    _ ≤ 64*((1/128:ℝ)*(X:ℝ)^a)*(X:ℝ)^(96/1000:ℝ) := by
      rw [mul_pow,show (2:ℝ)^6=64 by norm_num]; exact mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by norm_num)) hz96 (by positivity) (by positivity)
    _ = (1/2:ℝ)*(X:ℝ)^(11/20:ℝ) := by
      rw [show (11/20:ℝ)=a+96/1000 by dsimp [a];ring,Real.rpow_add hx];ring
    _ ≤ _ := by have : (1:ℝ)≤H := by exact_mod_cast hHp
                linarith

end PrimeHalfGap.Dispersion.SixSieve
end

/- SingleRowSelberg.  -/
section
open Finset Real Filter BoundingSieve
open AnalyticNumberTheory.SieveMethods
namespace PrimeHalfGap.Dispersion.SingleRow
open SixSieve

theorem selberg_row (H z : ℕ) (s : BoundingSieve) (hz : 5≤z) (hbig : Real.log 4+4 ≤ Real.log z)
    (hmass : s.totalMass=(H:ℝ)) (hP : s.prodPrimes.primeFactors=rowPrimes z)
    (hν : ∀ p ∈ rowPrimes z,s.nu p ≤ 6/(p:ℝ))
    (hrem : ∀ d:ℕ,d∣s.prodPrimes → |s.rem d| ≤ 2*(d:ℝ)) :
    s.siftedSum ≤ 2*(H:ℝ)*selbergEulerProd s + 2*(z:ℝ)^96 := by
  let R := z^24
  have hRnat : 1<R := one_lt_pow₀ (by omega : 1<z) (by decide : (24:ℕ)≠0)
  have hR : (1:ℝ)<R := by exact_mod_cast hRnat
  have hL : 0<Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have logR : Real.log (R:ℝ) = 24*Real.log z := by simp [R,Real.log_pow]
  let A := ∑ p ∈ s.prodPrimes.primeFactors, s.nu p*Real.log p
  have hA : A ≤ Real.log R/2 := by
    dsimp [A]
    rw [hP,logR]
    exact (prime_log_budget z hz s.nu hν).trans (by linarith)
  have hLR : 0<Real.log R := Real.log_pos hR
  have hG := inv_selbergG_le_eulerProd_of_sum_log (s:=s) hR (show A<Real.log R by linarith)
  have hfac : (1-A/Real.log R)⁻¹ ≤ 2 := by
    have : A/Real.log R ≤ 1/2 := (div_le_iff₀ hLR).mpr (by linarith)
    rw [←one_div,div_le_iff₀ (by linarith)];linarith
  let V := selbergEulerProd s
  have hV : 0<V := selbergEulerProd_pos s
  have hGG : (selbergG s R)⁻¹ ≤ 2*V := hG.trans (mul_le_mul_of_nonneg_right hfac hV.le)
  have main : s.totalMass / selbergG s R ≤ 2*(H:ℝ)*V := by
    rw [hmass,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hGG (Nat.cast_nonneg _)).trans_eq (by ring)
  let D := s.prodPrimes.divisors.filter (fun d:ℕ => (d:ℝ)≤R)
  have hcard : D.card ≤ R := by
    have hsub : D ⊆ Icc 1 R := by
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₁) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero), by exact_mod_cast hd₂⟩
    exact (card_le_card hsub).trans_eq (by simp)
  have hb (d:ℕ) (hd:d∈D) (e:ℕ) (he:e∈D) : |s.rem (d.lcm e)| ≤ 2*R^2 := by
    have h₁ := mem_filter.mp hd
    have h₂ := mem_filter.mp he
    have hp := Nat.lcm_dvd (Nat.dvd_of_mem_divisors h₁.1) (Nat.dvd_of_mem_divisors h₂.1)
    apply (hrem _ hp).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (d:ℝ)*e := by exact_mod_cast Nat.lcm_le_mul (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h₁.1) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h₂.1) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero))
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul h₁.2 h₂.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (selberg_upper_bound_simple s hR.le).trans
  apply add_le_add main
  change (∑ d∈D,∑ e∈D,_)≤_
  apply (sum_le_sum (fun d hd => sum_le_sum (fun e he => hb d hd e he))).trans
  simp only [sum_const,nsmul_eq_mul]
  have ha : (D.card:ℝ)≤R := by exact_mod_cast hcard
  calc
    _ ≤ (R:ℝ)*(R*(2*R^2)) := by gcongr
    _ = _ := by dsimp [R];push_cast; ring

end PrimeHalfGap.Dispersion.SingleRow
end

/- SingleRowSieveInstance.  -/
section
open Filter Finset
open scoped Classical
namespace PrimeHalfGap.Dispersion.SingleRow
open SixSieve

def rowValue (m d : ℕ) : ℕ := d*(m-d)*(m+d)

noncomputable def rowRatio (m p : ℕ) : ℝ := (if p ∣ m then 1 else 3 : ℝ)/(p:ℝ)

private theorem rowRatio_prime (m : ℕ) {p : ℕ} (hp:p.Prime) :
    ArithmeticFunction.prodPrimeFactors (rowRatio m) p = rowRatio m p := by
  simp [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

noncomputable def rowSieve (m H z : ℕ) : BoundingSieve where
  __ := imageSieve (Ioc H (2*H)) (rowValue m) H z
  nu := ArithmeticFunction.prodPrimeFactors (rowRatio m)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hd
    change p ∣ rowModulus z at hd
    rw [rowRatio_prime _ hp]
    have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
    dsimp only [rowRatio]; split_ifs <;> positivity
  nu_lt_one_of_prime := by
    intro p hp hd
    change p ∣ rowModulus z at hd
    have b : (5:ℝ)≤p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp ((row_dvd_iff hp).mp hd)).1).1
    rw [rowRatio_prime _ hp]
    dsimp only [rowRatio]; split_ifs <;> apply (div_lt_one (by linarith)).mpr <;> linarith

theorem rowSieve_mult (m H z t : ℕ) :
    (rowSieve m H z).multSum t = (((Ioc H (2*H)).filter (fun d => t ∣ rowValue m d)).card:ℝ) :=
  pushforward_count (Ioc H (2*H)) (rowValue m) _

theorem rowSieve_sifted (m H z : ℕ) :
    (rowSieve m H z).siftedSum =
    (((Ioc H (2*H)).filter (fun d => ∀ p∈rowPrimes z, ¬p∣rowValue m d)).card:ℝ) :=
  image_siftedSum (Ioc H (2*H)) (rowValue m) H z

theorem rowSieve_primeFactors (m H z : ℕ) :
    (rowSieve m H z).prodPrimes.primeFactors = rowPrimes z := row_modulus_primeFactors z

theorem rowSieve_ratio (m H z : ℕ) {p : ℕ} (hp:p.Prime) :
    (rowSieve m H z).nu p = rowRatio m p := rowRatio_prime _ hp

theorem count_le_rowSieve {X m H z : ℕ} (hX : 5≤X) (hm : m ≤ 3*X)
    (hH : H ≤ X) (hz : z ≤ H) (hfit : 2*H+z < m) :
    count H m ≤ (2*Real.log X)^3 * (rowSieve m H z).siftedSum := by
  let I := Ioc H (2*H)
  let S := I.filter (fun d => ∀ p∈rowPrimes z, ¬p∣rowValue m d)
  have support (d:ℕ) (hd:d∈I) (hv:term m d ≠ 0) : d∈S := by
    refine mem_filter.mpr ⟨hd,?_⟩
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
    have hpw {n : ℕ} (hn : weight n ≠ 0) : n.Prime := by
      by_contra h;simp [weight,h] at hn
    change weight d * weight (m-d) * weight (m+d) ≠ 0 at hv
    simp only [mul_ne_zero_iff] at hv
    intro p hp hd'
    have hp0 := (mem_filter.mp hp).2
    have hpz := (mem_Icc.mp (mem_filter.mp hp).1).2
    have avoid {n:ℕ} (hn:z<n) (hwn:weight n ≠ 0) : ¬p∣n :=
      fun v => (by omega : p≠n) ((Nat.prime_dvd_prime_iff_eq hp0 (hpw hwn)).mp v)
    unfold rowValue at hd'
    simp only [hp0.dvd_mul] at hd'
    rcases hd' with (hd₁|hd₂)|hd₃
    · exact avoid (by omega : z<d) hv.1.1 hd₁
    · exact avoid (by omega : z < m-d) hv.1.2 hd₂
    · exact avoid (by omega : z < m+d) hv.2 hd₃
  have ht (d:ℕ) (hd:d∈S) : term m d ≤ (2*Real.log X)^3 := by
    have hh := (mem_Ioc.mp (mem_filter.mp hd).1).2
    obtain ⟨h1,h2⟩ := weight_bounds hX (show d ≤ 5*X by omega)
    obtain ⟨h3,h4⟩ := weight_bounds hX (show m-d ≤ 5*X by omega)
    obtain ⟨h5,h6⟩ := weight_bounds hX (show m+d ≤ 5*X by omega)
    dsimp [term];rw [pow_succ,pow_two];gcongr
  calc count H m = ∑ d∈S,term m d := by
         symm
         exact sum_subset (filter_subset ..) (fun d hd hn=>by by_contra hv;exact hn (support d hd hv))
       _ ≤ ∑ _d∈S,(2*Real.log X)^3 := sum_le_sum ht
       _ = _ := by rw [rowSieve_sifted];simp [S,I,mul_comm]

end PrimeHalfGap.Dispersion.SingleRow
end

/- SingleRowPointwise.  -/
section
open Finset Filter BoundingSieve
open AnalyticNumberTheory.SieveMethods
namespace PrimeHalfGap.Dispersion.SingleRow
open SixSieve

theorem pointwise_of_inputs
    (hcrt : ∀ m H z : ℕ, 1≤ H → 2*H≤ m → ∀ t:ℕ, t∣(rowSieve m H z).prodPrimes →
      |(rowSieve m H z).rem t| ≤ 2*(t:ℝ))
    (hproduct : ∃ K:ℝ, 0 < K ∧ ∀ z X m : ℕ, 5≤ z → z≤ X →
      (Real.log z)^3 * (∏ p ∈ rowPrimes z,(1-(if p∣m then 1 else 3:ℝ)/(p:ℝ))) ≤ K*localModel X m) :
    ∃ C:ℝ, 0 < C ∧ ∀ᶠ X:ℕ in atTop, ∀ m:ℕ, X≤ m → m≤3*X →
      count (width X) m ≤ C*(width X:ℝ)*localModel X m := by
  rcases hproduct with ⟨K,hK,hK'⟩
  refine ⟨2*4000^3*K+2, by positivity,?_⟩
  filter_upwards [scales,eventually_ge_atTop (5:ℕ)] with X hs hX
  let H := width X
  let z := zCut X
  change 5≤ z ∧ Real.log 4+4 ≤ Real.log z ∧ z≤ H ∧ 4*H<X ∧
      Real.log X≤2000*Real.log z ∧ (2*Real.log X)^6*(z:ℝ)^96≤ H at hs
  rcases hs with ⟨hz,hbig,hzh,hfit,hlog,hscale⟩
  intro m hm hm'
  let s := rowSieve m H z
  have hH : H≤ X := width_le (by omega)
  have lower : (1:ℝ) ≤ localModel X m := by
    have hmodel := HalfGapEuler.singular_series_lower X m (by omega)
    change (27/8:ℝ) ≤ localModel X m at hmodel
    linarith
  have hcount := count_le_rowSieve hX hm' hH hzh (by omega : 2*H+z < m)
  have hmain := selberg_row H z s hz hbig rfl (rowSieve_primeFactors m H z) (by
    intro p hp
    rw [rowSieve_ratio _ _ _ (mem_filter.mp hp).2]
    unfold rowRatio
    split_ifs <;> gcongr <;> norm_num)
    (hcrt m H z (by omega) (by omega))
  let V := selbergEulerProd s
  have hV : 0 ≤ V := (selbergEulerProd_pos s).le
  have eqv : V = ∏ p ∈ rowPrimes z,(1-(if p∣m then 1 else 3:ℝ)/(p:ℝ)) := by
    dsimp only [V,selbergEulerProd,s]
    rw [rowSieve_primeFactors]
    exact prod_congr rfl fun p hp => by rw [rowSieve_ratio _ _ _ (mem_filter.mp hp).2];rfl
  have hvmodel : (Real.log z)^3*V ≤ K*localModel X m :=
    eqv ▸ hK' z X m hz (hzh.trans hH)
  let A := (2*Real.log X)^3
  have hn : 0≤A := by dsimp [A];positivity
  have hzlog := Real.log_natCast_nonneg z
  have hA : A ≤ 4000^3*(Real.log z)^3 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith : 2*Real.log X≤4000*Real.log z) _
  have hAV : A*V ≤ 4000^3*(K*localModel X m) := calc
    _ ≤ (4000^3*(Real.log z)^3)*V := mul_le_mul_of_nonneg_right hA hV
    _ = 4000^3*((Real.log z)^3*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hvmodel (by positivity)
  have hlogtwo := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤(X:ℝ) by exact_mod_cast (by omega : 2≤ X))
  have hbase : 1≤2*Real.log X := by linarith [Real.log_two_gt_d9]
  have ha6 : A≤(2*Real.log X)^6 := pow_le_pow_right₀ hbase (by decide)
  have hAZ : A*(z:ℝ)^96 ≤ H := (mul_le_mul_of_nonneg_right ha6 (by positivity)).trans hscale
  change count H m ≤ (2*4000^3*K+2)*(H:ℝ)*localModel X m
  calc count H m ≤ A*(2*(H:ℝ)*V + 2*(z:ℝ)^96) :=
          hcount.trans (mul_le_mul_of_nonneg_left hmain hn)
       _ = 2*(H:ℝ)*(A*V)+2*(A*(z:ℝ)^96) := by ring
       _ ≤ 2*(H:ℝ)*(4000^3*(K*localModel X m))+2*(H:ℝ) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hAV (by positivity)) (mul_le_mul_of_nonneg_left hAZ (by norm_num))
       _ ≤ (2*4000^3*K+2)*(H:ℝ)*localModel X m := by
          nlinarith only [mul_le_mul_of_nonneg_left lower (by positivity : 0≤2*(H:ℝ))]

end PrimeHalfGap.Dispersion.SingleRow
end

/- SingleRowSieveCount.  -/
section
open Finset GreenTao
open scoped Classical
open private blk7_box blk7_box_crt from Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
namespace PrimeHalfGap.Dispersion.SingleRow

private def shiftEquiv {R:Type*} [AddCommGroup R] (a:R) : (Fin 1→R) ≃ R where
  toFun f:=a+f 0
  invFun x:=fun _=>x-a
  left_inv f:=by funext i; have he:i=0:=Subsingleton.elim ..; subst i; simp
  right_inv x:=by simp

private def residue (p m H:ℕ) (y:Fin 1→ZMod p) : Prop :=
  let d:=shiftEquiv ((H+1:ℕ):ZMod p) y
  d*((m:ZMod p)-d)*((m:ZMod p)+d)=0

private theorem local_sum {p:ℕ} [Fact p.Prime] (hp:5≤p) (m H:ℕ) :
    (∑z:Fin 1→ZMod p,if residue p m H z then (1:ℝ) else 0) =
      (if p∣m then 1 else 3:ℝ) := by
  let T:=shiftEquiv ((H+1:ℕ):ZMod p)
  let f (d:ZMod p):ℝ:=if d∈HalfGapEuler.forbidden p m then 1 else 0
  have eq (z:Fin 1→ZMod p) : (if residue p m H z then (1:ℝ) else 0)=f (T z) := by
    dsimp only [f,T,residue]
    simp [HalfGapEuler.forbidden,mul_eq_zero,or_assoc]
  simp_rw [eq]
  rw [T.sum_comp]
  simp only [f,sum_boole,filter_mem_eq_inter,univ_inter,HalfGapEuler.forbidden_count p m (by omega : 3<p)]
  split_ifs <;> norm_num

theorem row_remainder_count {m H t:ℕ} (hm:2*H≤ m) (ht:Squarefree t)
    (hfac:∀p∈t.primeFactors,5≤p) :
    |((((Ioc H (2*H)).filter (fun d=> t∣d*(m-d)*(m+d))).card:ℕ):ℝ) -
      (H:ℝ) * (∏p∈t.primeFactors,(if p∣m then 1 else 3:ℝ)/p)| ≤ 2*(t:ℝ) := by
  classical
  by_cases hH:H=0
  · subst H;simp
  have hH' : 1≤H := by omega
  let P:=t.primeFactors
  let F (p:ℕ) (z:Fin 1→ZMod p):ℝ:=if residue p m H z then 1 else 0
  let c (p:ℕ) : ℝ := if p∣m then 1 else 3
  have hc (p:ℕ) (hp:p∈P) [NeZero p] : (∑z:Fin 1→ZMod p,F p z)=c p := by
    let : Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hp⟩
    exact local_sum (hfac p hp) m H
  have crt := blk7_box_crt H hH' P (fun p hp=>Nat.prime_of_mem_primeFactors hp)
    F (fun p z=>by dsimp [F];split <;> norm_num) c hc
  simp only [Fintype.card_fin,pow_one] at crt
  let box:=blk7_box (Fin 1) H
  let val (z:Fin 1→ℕ) := H+1+z 0
  have hval (z:Fin 1→ℕ) (hz:z∈box) : val z∈Ioc H (2*H) := by
    have h := mem_range.mp (Fintype.mem_piFinset.mp hz 0)
    simpa only [mem_Ioc,val] using (show H<H+1+z 0 ∧ H+1+z 0≤2*H by omega)
  have cast (z:Fin 1→ℕ) (hz:z∈box) (p:ℕ) :
      residue p m H (fun i=>(z i:ZMod p)) ↔ p∣val z*(m-val z)*(m+val z) := by
    have vle : val z≤ m := (mem_Ioc.mp (hval z hz)).2.trans hm
    rw [←ZMod.natCast_eq_zero_iff]
    simp only [residue,shiftEquiv,Equiv.coe_fn_mk,Nat.cast_mul,Nat.cast_sub vle,Nat.cast_add,val,Nat.cast_one]
  have convertMask (z:Fin 1→ℕ) (hz:z∈box) :
      (∏ p∈P,F p (fun i=>(z i:ZMod p))) =
        if t∣val z*(m-val z)*(m+val z) then (1:ℝ) else 0 := by
    simp only [F,prod_boole]
    congr 1
    apply propext
    simp_rw [cast z hz]
    exact (HalfGapDivisors.prod_dvd_iff P _ (fun p h=>Nat.prime_of_mem_primeFactors h)).symm.trans
      (by rw [show (∏p∈P,p) = t from Nat.prod_primeFactors_of_squarefree ht])
  let S:=(Ioc H (2*H)).filter (fun d=>t∣d*(m-d)*(m+d))
  have count : (∑ z∈box,∏p∈P,F p (fun i=>(z i:ZMod p))) = (S.card:ℝ) := by
    rw [sum_congr rfl convertMask,show (S.card:ℝ)=∑ d∈Ioc H (2*H),if t∣d*(m-d)*(m+d) then 1 else 0 by simp [S]]
    apply sum_nbij' val (fun d _=>d-(H+1))
    · exact hval
    · intro d hd
      apply Fintype.mem_piFinset.mpr; intro i; apply mem_range.mpr
      obtain ⟨lo,hi⟩:=mem_Ioc.mp hd; omega
    · intro z _; funext i; have he:i=0:=Subsingleton.elim ..; subst i; simp [val]
    · intro d hd; have lo := (mem_Ioc.mp hd).1; dsimp [val];omega
    · intro _ _; rfl
  change |(∑z∈box,∏p∈P,F p (fun i=>(z i:ZMod p)))/(H:ℝ)-∏p∈P,c p/(p:ℝ)| ≤ 2*(∏p∈P,(p:ℝ))/(H:ℝ) at crt
  rw [count,←Nat.cast_prod,show (∏p∈P,p)=t from Nat.prod_primeFactors_of_squarefree ht] at crt
  let D:=∏p∈P,c p/(p:ℝ)
  have hpH : 0<(H:ℝ):=by exact_mod_cast hH'
  change |(S.card:ℝ)-(H:ℝ)*D|≤_
  calc
    _ = |((S.card:ℝ)/H-D)*(H:ℝ)| := by congr 1; field_simp
    _ = |(S.card:ℝ)/H-D| *H := by rw [abs_mul,abs_of_pos hpH]
    _ ≤ ((2*(t:ℝ))/(H:ℝ))*H := mul_le_mul_of_nonneg_right crt hpH.le
    _ = _ := by field_simp

end PrimeHalfGap.Dispersion.SingleRow
end

/- SingleRowModelBudget.  -/
section
open Finset HalfGapEuler
namespace PrimeHalfGap.Dispersion.SixSieve

private theorem model_ratio_le (z X m : ℕ) (hz:5≤z) (hzX:z≤X) :
    PrimeHalfGap.localModel z m / 9 ≤ PrimeHalfGap.localModel X m := by
  have hbase := singular_series_lower X 1 (by omega)
  change (27/8:ℝ) ≤ PrimeHalfGap.localModel X 1 at hbase
  rw [localModel_eq_Z] at hbase
  have hu : primeSupport X 1 = ∅ := by
    ext p
    simp only [mem_primeSupport,notMem_empty,iff_false]
    intro ⟨hp,_,_,hd⟩
    have := Nat.dvd_one.mp hd
    omega
  have hZ : Z X 1 = 1 := by simp [Z,hu]
  rw [hZ,mul_one] at hbase
  change (27/8:ℝ) ≤ 9 * B X at hbase
  rw [localModel_eq_Z,localModel_eq_Z]
  change 9*B z*Z z m / 9 ≤ 9*B X*Z X m
  have hp := one_le_Z z m
  have hp' := one_le_Z X m
  calc 9*B z*Z z m / 9 = B z*Z z m := by ring
    _ ≤ 1*Z z m := mul_le_mul_of_nonneg_right (B_bounds z).2 (by linarith)
    _ ≤ 9*B X*Z X m := mul_le_mul (by linarith) (Z_mono hzX m) (by linarith) (by linarith)

private theorem row_product_ratio (z m : ℕ) :
    (∏ p ∈ rowPrimes z,(1-(if p∣m then 1 else 3:ℝ)/(p:ℝ))) =
      (PrimeHalfGap.localModel z m / 9) * (∏ p ∈ rowPrimes z, (1-1/(p:ℝ)))^3 := by
  unfold PrimeHalfGap.localModel
  change _ = (9 * ∏ p ∈ rowPrimes z, _)/9 * _
  rw [mul_div_cancel_left₀ _ (by norm_num : (9:ℝ)≠0),←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : 5 ≤ (p:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  have hpp : 0 < 1-1/(p:ℝ) := by rw [sub_pos,div_lt_one (by linarith)];linarith
  exact (div_mul_cancel₀ _ (pow_ne_zero 3 hpp.ne')).symm

theorem single_row_local_product_budget : ∃ C:ℝ, 0 < C ∧
    ∀ z X m:ℕ, 5≤z → z≤X →
      (Real.log z)^3*(∏p∈rowPrimes z,(1-(if p∣m then 1 else 3:ℝ)/(p:ℝ))) ≤
        C*PrimeHalfGap.localModel X m := by
  obtain ⟨C,hC,hbound⟩ := local_product_budget
  refine ⟨C+1,by linarith,?_⟩
  intro z X m hz hzX
  let V := ∏ p ∈ rowPrimes z, (1-1/(p:ℝ))
  have hu := hbound z hz (fun p => 1-(1-1/(p:ℝ))^6) (fun p _ => by
    rw [sub_sub_cancel]
    exact ⟨by positivity,le_rfl⟩)
  simp only [sub_sub_cancel,Finset.prod_pow,←mul_pow] at hu
  change (Real.log z * V)^6 ≤ C at hu
  have hh : (Real.log z * V)^3 ≤ C + 1 := by
    nlinarith [sq_nonneg ((Real.log z*V)^3-1/2)]
  have hpos : 0 ≤ PrimeHalfGap.localModel z m / 9 := by
    rw [localModel_eq_Z]
    change 0 ≤ 9 * B z * Z z m / 9
    have hB := (B_bounds z).1
    have hZ := one_le_Z z m
    positivity
  rw [row_product_ratio]
  calc _ = (Real.log z * V)^3 * (PrimeHalfGap.localModel z m/9) := by dsimp only [V];ring
    _ ≤ _ := mul_le_mul hh (model_ratio_le z X m hz hzX) hpos (by linarith)

end PrimeHalfGap.Dispersion.SixSieve
end

/- SingleRowActualBound.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.SingleRow
open SixSieve

theorem actual_row_majorant :
    ∃ C:ℝ, 0 < C ∧ ∀ᶠ X:ℕ in atTop, ∀ m:ℕ, X ≤ m → m ≤ 3*X →
      count (width X) m ≤ C*(width X:ℝ)*localModel X m := by
  apply pointwise_of_inputs _ single_row_local_product_budget
  intro m H z _ hm t ht
  have hs := BoundingSieve.squarefree_of_dvd_prodPrimes ht
  have hfac (p:ℕ) (hp:p∈t.primeFactors) : 5≤p := by
    have h := Nat.dvd_of_mem_primeFactors hp
    change t ∣ rowModulus z at ht
    exact (mem_Icc.mp (mem_filter.mp ((row_dvd_iff (Nat.prime_of_mem_primeFactors hp)).mp (h.trans ht))).1).1
  have h := row_remainder_count hm hs hfac
  rw [BoundingSieve.rem,rowSieve_mult]
  change |(((Ioc H (2*H)).filter (fun d=>t∣rowValue m d)).card:ℝ) -
      ArithmeticFunction.prodPrimeFactors (rowRatio m) t * (H:ℝ)| ≤ _
  rw [ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero,mul_comm _ (H:ℝ)]
  exact h

end PrimeHalfGap.Dispersion.SingleRow
end

/- Dec12RowMoments.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.SingleRow
open HalfGapEuler

theorem localModel_nonneg (X m : ℕ) : 0 ≤ localModel X m := by
  rw [localModel_eq_Z]
  exact mul_nonneg (mul_nonneg (by norm_num) (B_bounds X).1) (zero_le_one.trans (one_le_Z X m))

theorem actual_count_nonneg (H m : ℕ) : 0 ≤ count H m := by
  have hw (x : ℕ) : 0 ≤ weight x := by unfold weight; split <;> positivity
  exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)

theorem localModel_window_moments (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X M H : ℕ, M ≤ 2*X → H ≤ X → (3*(X:ℝ))^(1/4:ℝ) ≤ H →
      ∑ m ∈ Ioc M (M+H), localModel X m ^ k ≤ C * H := by
  obtain ⟨C,hC,hz⟩ := Z_window_powers k
  refine ⟨9^k*C,by positivity,?_⟩
  intro X M H hM hH ht
  have hb (m : ℕ) : localModel X m ^ k ≤ 9^k * Z X m ^ k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (localModel_nonneg X m)
    rw [localModel_eq_Z]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (B_bounds X).2) (zero_le_one.trans (one_le_Z X m))
  apply (sum_le_sum (s:=Ioc M (M+H)) (fun m _ => hb m)).trans
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz X M H hM hH ht) (by positivity)

theorem actual_plus_model_moments (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      ∑ m ∈ Ioc M (M + width X),
        (count (width X) m + (width X:ℝ)*localModel X m)^k ≤ C*(width X:ℝ)^(k+1) := by
  obtain ⟨C,hC,hr⟩ := actual_row_majorant
  obtain ⟨D,hD,hm⟩ := localModel_window_moments k
  refine ⟨(C+1)^k*D,by positivity,?_⟩
  filter_upwards [hr,quarter_negligible 1 zero_lt_one,eventually_ge_atTop (1:ℕ)] with X hrow ht hx
  intro M hlo hhi
  let H := width X
  have hH : H ≤ X := width_le hx
  have hm' := hm X M H hhi hH (by simpa only [one_mul] using ht)
  calc
    _ ≤ ∑ m ∈ Ioc M (M+H), ((C+1)*(H:ℝ))^k * localModel X m ^ k := by
      apply sum_le_sum
      intro m hmem
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hmem
      have h := hrow m (by omega) (by omega)
      rw [← mul_pow]
      apply pow_le_pow_left₀ (add_nonneg (actual_count_nonneg H m)
        (mul_nonneg (Nat.cast_nonneg H) (localModel_nonneg X m)))
      change count H m + (H:ℝ)*localModel X m ≤ _
      change count H m ≤ C*(H:ℝ)*localModel X m at h
      linarith only [h]
    _ ≤ ((C+1)*(H:ℝ))^k * (D*H) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by dsimp only [H]; rw [mul_pow,pow_succ]; ring

theorem actual_count_moments (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      ∑ m ∈ centers M (width X), count (width X) m ^ k ≤ C*(width X:ℝ)^(k+1) := by
  obtain ⟨C,hC,h⟩ := actual_plus_model_moments k
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hx
  intro M hlo hhi
  let H := width X
  calc
    _ ≤ ∑ m ∈ Ioc M (M+H), count H m ^ k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun m _ _ => pow_nonneg (actual_count_nonneg H m) k)
    _ ≤ ∑ m ∈ Ioc M (M+H), (count H m + (H:ℝ)*localModel X m)^k :=
      sum_le_sum fun m _ => pow_le_pow_left₀ (actual_count_nonneg H m)
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg H) (localModel_nonneg X m))) _
    _ ≤ _ := hx M hlo hhi

theorem actual_error_moments (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      ∑ m ∈ centers M (width X),
        |count (width X) m - (width X:ℝ)*localModel X m|^k ≤ C*(width X:ℝ)^(k+1) := by
  obtain ⟨C,hC,h⟩ := actual_plus_model_moments k
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hx
  intro M hlo hhi
  let H := width X
  calc
    _ ≤ ∑ m ∈ Ioc M (M+H), |count H m - (H:ℝ)*localModel X m|^k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ m ∈ Ioc M (M+H), (count H m + (H:ℝ)*localModel X m)^k := by
      apply sum_le_sum
      intro m _
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith only [actual_count_nonneg H m,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (localModel_nonneg X m)]
    _ ≤ _ := hx M hlo hhi

end PrimeHalfGap.Dispersion.SingleRow
end
