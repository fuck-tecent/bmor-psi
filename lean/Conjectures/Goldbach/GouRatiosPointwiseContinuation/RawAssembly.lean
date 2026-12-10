import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Noncoprime
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DivisorBound
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouSmoothedBounds GouMellinSelector GouAveraging GouMainContours GouConductorProjection GouInductionError GouInductionIntegrated GouExactCharacter
namespace GouRawAssembly
noncomputable section

def A (N:ℕ) (q:ℕ):ℂ:=average (fun p=>pairs q (scaled N (freq p)))
def B (N:ℕ) (η:ℝ) (q:ℕ):ℂ:=(N:ℂ)*(count q:ℂ)*line ((N:ℝ)/q) (2*η) q

theorem average_sum (N:ℕ) (hN:32≤N):
    average (fun p=>∑q∈N.divisors,pairs q (scaled N (freq p)))=∑q∈N.divisors,A N q := by
  have hi (q:ℕ):Integrable (fun p=>phase p*pairs q (scaled N (freq p))) box:=
    continuous_box_integrable ((show Continuous phase by unfold phase freq; fun_prop).mul (pairs_continuous N q hN))
  unfold A GouAveraging.average
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun q _=>hi q),Finset.mul_sum]

theorem main_sum (N:ℕ) (hN:0<N) (he:Even N) {η:ℝ} (hη:0<η) (hη1:η≤1/16):
    (∑q∈N.divisors,B N η q)+(N:ℂ)^2*GouSelectorTransform.M 1=
      (N.totient:ℂ)*(N:ℂ)*(SS N:ℂ) := by
  have hh:=main_contour N hN he (by positivity : 0<2*η) (by linarith)
  unfold B
  rw [show (∑q∈N.divisors,(N:ℂ)*(count q:ℂ)*line ((N:ℝ)/q) (2*η) q)=
      (N:ℂ)*(∑q∈N.divisors,(count q:ℂ)*line ((N:ℝ)/q) (2*η) q) by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  linear_combination (N:ℂ)*hh

theorem primitive_sum_bound (hGRH:GouRatioBounds.GRH) {ω η ε:ℝ} (hω:ω≤1/2)
    (hη:0<η) (hη1:η≤1/16) (hε:0<ε) {Cq:ℝ} (hCq:0<Cq)
    (hqbound:∀(q:ℕ) [NeZero q],3≤q → ∀N:ℝ,32≤N →
      ‖average (fun p=>pairs q (scaled N (freq p)))-(N:ℂ)*(count q:ℂ)*line (N/(q:ℝ)) (2*η) q‖≤
        Cq*N^(1+2*η)*(q:ℝ)^(1-ω+105*η+ε)):
    ∃Cp Cl:ℝ,0<Cp ∧ 0<Cl ∧ ∀N:ℕ,32≤N → Even N →
      ‖(∑q∈N.divisors,A N q)-(N.totient:ℂ)*(N:ℂ)*(SS N:ℂ)‖≤
        Cp*(N:ℝ)^(3/2:ℝ)+Cl*(N:ℝ)^(1+2*η)+Cq*(N.divisors.card:ℝ)*(N:ℝ)^(2-ω+107*η+ε) := by
  obtain ⟨Cp,hCp,hp⟩:=GouPrincipal.principal_error hGRH
  obtain ⟨Cl,hCl,hl⟩:=GouPrincipal.principal_line_bound hη hη1
  refine ⟨Cp,Cl,hCp,hCl,?_⟩
  intro N hN he
  have hN0:0<N:=by omega
  have hNR:32≤(N:ℝ):=by exact_mod_cast hN
  have hNR0:0<(N:ℝ):=by exact_mod_cast hN0
  let d:ℕ→ℂ:=fun q=>A N q-B N η q-(if q=1 then (N:ℂ)^2*GouSelectorTransform.M 1 else 0)
  have hd:∑q∈N.divisors,d q=(∑q∈N.divisors,A N q)-(N.totient:ℂ)*(N:ℂ)*(SS N:ℂ):=by
    simp only [d,Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' _ _]
    simp only [Nat.one_mem_divisors.mpr hN0.ne',ite_true]
    linear_combination -(main_sum N hN0 he hη hη1)
  have hdq (q:ℕ) (hq:q∈N.divisors):‖d q‖≤
      (if q=1 then Cp*(N:ℝ)^(3/2:ℝ)+Cl*(N:ℝ)^(1+2*η) else 0)+Cq*(N:ℝ)^(2-ω+107*η+ε):=by
    have hq0:0<q:=Nat.pos_of_mem_divisors hq
    letI:NeZero q:=⟨hq0.ne'⟩
    have hqN:(q:ℝ)≤N:=by exact_mod_cast Nat.le_of_dvd hN0 (Nat.dvd_of_mem_divisors hq)
    by_cases hq1:q=1
    · subst q
      have hprincipal:=hp N hNR
      have hline:=hl N (by linarith)
      have hB:‖B N η 1‖≤Cl*(N:ℝ)^(1+2*η):=by
        simp only [B,count,one_ne_zero,dite_false,ite_false,ite_true,Nat.cast_one,div_one,mul_one]
        rw [norm_mul,Complex.norm_natCast]
        calc
          _ ≤ (N:ℝ)*(Cl*(N:ℝ)^(2*η)):=mul_le_mul_of_nonneg_left hline (by positivity)
          _ = _:=by rw [Real.rpow_add hNR0,Real.rpow_one]; ring
      have hnorm:‖d 1‖≤Cp*(N:ℝ)^(3/2:ℝ)+Cl*(N:ℝ)^(1+2*η):=by
        have hed:d 1=(A N 1-(N:ℂ)^2*GouSelectorTransform.M 1)-B N η 1:=by dsimp [d]; ring
        rw [hed]
        exact (norm_sub_le _ _).trans (add_le_add hprincipal hB)
      simp only [ite_true]
      exact hnorm.trans (le_add_of_nonneg_right (by positivity))
    · by_cases hq2:q=2
      · subst q
        have hd2:d 2=0:=by simp [d,A,B,GouPrincipal.pairs_two,GouPrincipal.count_two,GouAveraging.average]
        rw [hd2,norm_zero]
        positivity
      · have hh:=hqbound q (by omega) N hNR
        have hepow:(N:ℝ)^(1+2*η)*(N:ℝ)^(1-ω+105*η+ε)=(N:ℝ)^(2-ω+107*η+ε):=by
          rw [← Real.rpow_add hNR0]
          congr 1
          ring
        have hbn:‖d q‖≤Cq*(N:ℝ)^(2-ω+107*η+ε):=by
          dsimp [d]
          rw [if_neg hq1,sub_zero]
          calc
            _ ≤ Cq*(N:ℝ)^(1+2*η)*(q:ℝ)^(1-ω+105*η+ε):=hh
            _ ≤ Cq*(N:ℝ)^(1+2*η)*(N:ℝ)^(1-ω+105*η+ε):=by gcongr; linarith
            _ = _:=by rw [mul_assoc,hepow]
        simpa only [hq1,ite_false,zero_add] using hbn
  rw [← hd]
  calc
    _ ≤ ∑q∈N.divisors,‖d q‖:=norm_sum_le _ _
    _ ≤ ∑q∈N.divisors,((if q=1 then Cp*(N:ℝ)^(3/2:ℝ)+Cl*(N:ℝ)^(1+2*η) else 0)+Cq*(N:ℝ)^(2-ω+107*η+ε)):=Finset.sum_le_sum hdq
    _ = _:=by rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const]; simp only [Nat.one_mem_divisors.mpr hN0.ne',ite_true,nsmul_eq_mul]; ring

theorem raw_bound (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω≤1/2) (hRC:GouRatiosInput.RC ω):
    ∃η₀:ℝ,0<η₀ ∧ η₀≤1/16 ∧ ∀η:ℝ,0<η → η<η₀ → ∀ε:ℝ,0<ε →
      ∃K Cp Cl Cq:ℝ,0<K ∧ 0<Cp ∧ 0<Cl ∧ 0<Cq ∧ ∀N:ℕ,32≤N → Even N →
        (N.totient:ℝ)*|coprimeConvolution N-(N:ℝ)*SS N|≤
          Real.exp 20*((N.totient:ℝ)*omission N*(2*envelope K N+omission N)+2*omission N*N)+
          Cp*(N:ℝ)^(3/2:ℝ)+Cl*(N:ℝ)^(1+2*η)+Cq*(N.divisors.card:ℝ)*(N:ℝ)^(2-ω+107*η+ε) := by
  obtain ⟨a,ha,ha1,hb⟩:=GouPrimitiveApprox.uniform_difference hGRH hω hRC
  refine ⟨a,ha,ha1,?_⟩
  intro η hη hηa ε hε
  have hη1:η≤1/16:=(hηa.trans_le ha1).le
  obtain ⟨Cq,hCq,hq⟩:=hb η hη hηa ε hε
  obtain ⟨Cp,Cl,hCp,hCl,hp⟩:=primitive_sum_bound hGRH hω hη hη1 hε hCq hq
  obtain ⟨K,hK,hi⟩:=integrated_induction hGRH
  refine ⟨K,Cp,Cl,Cq,hK,hCp,hCl,hCq,?_⟩
  intro N hN he
  letI:NeZero N:=⟨by omega⟩
  have h1:=hi N hN
  rw [exact_character_average N hN,average_sum N hN] at h1
  have h2:=hp N hN he
  have heq:(N.totient:ℝ)*|coprimeConvolution N-(N:ℝ)*SS N|=
      ‖(N.totient:ℂ)*(coprimeConvolution N:ℂ)-(N.totient:ℂ)*(N:ℂ)*(SS N:ℂ)‖:=by
    rw [show (N.totient:ℂ)*(coprimeConvolution N:ℂ)-(N.totient:ℂ)*(N:ℂ)*(SS N:ℂ)=
        (N.totient:ℂ)*((coprimeConvolution N-(N:ℝ)*SS N:ℝ):ℂ) by push_cast; ring]
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  rw [heq]
  calc
    _ = ‖((N.totient:ℂ)*(coprimeConvolution N:ℂ)-(∑q∈N.divisors,A N q))+
        ((∑q∈N.divisors,A N q)-(N.totient:ℂ)*(N:ℂ)*(SS N:ℂ))‖:=by congr 1; ring
    _ ≤ ‖(N.totient:ℂ)*(coprimeConvolution N:ℂ)-(∑q∈N.divisors,A N q)‖+
        ‖(∑q∈N.divisors,A N q)-(N.totient:ℂ)*(N:ℂ)*(SS N:ℂ)‖:=norm_add_le _ _
    _ ≤ _:=by linarith [add_le_add h1 h2]

end
end GouRawAssembly
