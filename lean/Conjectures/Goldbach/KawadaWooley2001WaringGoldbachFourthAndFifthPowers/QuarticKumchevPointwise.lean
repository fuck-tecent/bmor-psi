import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTypeIIBudget
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanPrime
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorArcs
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorPositivity
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevEnvelope
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMinorPointwise

section
namespace KawadaWooley.Vaughan
open Finset KawadaWooley.Bilinear KawadaWooley.QuarticWeight KawadaWooley.QuarticShift
noncomputable section

/-- The Vaughan dyadic ranges and their coefficient energies convert the squared
Type II estimate to a saving of P^(1/32), with four logarithms on the rational term. -/
theorem quartic_vaughan_typeII {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P α : ℝ} {q a : ℕ}, 1024≤P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^2 → |(q:ℝ)*α-a|≤1/P^2 →
      dyadicBilinearBound P α (C*(P^(31/32+ε) +
        (q:ℝ)^ε*P*(1+Real.log (2*P))^4*Real.sqrt (typeIIRationalWeight P α a q))) := by
  obtain ⟨C,hC,H⟩ := quartic_typeII_square_sharp hε
  let γ := ε/5
  have hγ : 0<γ := by dsimp [γ]; positivity
  let D := 1+2^γ/γ
  have hD : 0<D := by dsimp [D]; positivity
  let c := 4*C*D^5+2*C
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨Real.sqrt c,Real.sqrt_pos.mpr hc,?_⟩
  intro P α q a hP hα hq hcop hqP he m u T lo hi A b hm _ hu hmhi hmP hmlo hbox hrow hcol
  let M : ℝ := m
  let N := P/(2*M)
  let L := 1+Real.log (2*P)
  let W := typeIIRationalWeight P α a q
  let U := M^(1/8:ℝ)
  let V := P^(31/32:ℝ)
  let Y := P^(31/32+ε)
  let Z := (q:ℝ)^ε*P*L^4*Real.sqrt W
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have hm0 : 0 < M := Nat.cast_pos.mpr hm
  have hn : 0<N := by dsimp [N]; positivity
  have hU : 0<U := Real.rpow_pos_of_pos hm0 _
  have hw : 0≤W := div_nonneg (w4_nonneg _) (by positivity)
  have hl : 1≤L := by dsimp [L]; linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hl0 := zero_lt_one.trans_le hl
  have hscale : 2*M*N=P := by dsimp [N]; field_simp
  have hNM : N≤M := (div_le_iff₀ (by positivity)).mpr (by linarith only [hmlo])
  have hY : 0≤Y := Real.rpow_nonneg hp0.le _
  have hz : 0≤Z := by dsimp [Z]; positivity
  have hV : 0≤V := Real.rpow_nonneg hp0.le _
  have hεP : 0≤P^ε := Real.rpow_nonneg hp0.le _
  have hF : 0≤typeIIEnvelope ε P M N q W := by dsimp [typeIIEnvelope]; positivity
  have hbnd := H T lo hi A b L hP hm hu hmP hn hNM hscale hα hq hcop hqP he hl0.le
    (fun n hn => ⟨(hbox n hn).1.le,(hbox n hn).2⟩) hcol
  have hrow' : (∑ r ∈ Ioc m u, ‖A r‖^2) ≤ 2*M*L^3 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hrow
  have hstart : ‖bilinear 4 α m u T lo hi A b‖^2 ≤ 2*C*L^5*M^2*typeIIEnvelope ε P M N q W := by
    apply hbnd.trans
    calc _ ≤ C*(2*M*L^3)*L^2*M*typeIIEnvelope ε P M N q W := by gcongr
         _ = _ := by ring
  have hlog : L≤D*P^γ := by
    have h := Real.log_le_rpow_div (by positivity : 0≤2*P) hγ
    rw [Real.mul_rpow (by norm_num) hp0.le] at h
    calc _ ≤ P^γ+2^γ*P^γ/γ := add_le_add (Real.one_le_rpow hp hγ.le) h
         _ = _ := by dsimp [D]; ring
  have hlogpow : L^5≤D^5*P^ε := by
    calc _ ≤ (D*P^γ)^5 := pow_le_pow_left₀ hl0.le hlog 5
         _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hp0.le,show γ*((5:ℕ):ℝ)=ε by dsimp [γ]; ring]
  obtain ⟨hs₁,hs₂⟩ := vaughan_scale_saving hp hm0 hmlo hmhi
  have h₁ : M^2*N ≤ V^2 := by
    change P/Real.sqrt N ≤ 2*V at hs₁
    have hs := (div_le_iff₀ (Real.sqrt_pos.mpr hn)).mp hs₁
    have heq : 2*M*N = 2*(M*Real.sqrt N)*Real.sqrt N := by
      rw [show 2*(M*Real.sqrt N)*Real.sqrt N=2*M*(Real.sqrt N)^2 by ring,Real.sq_sqrt hn.le]
    rw [←hscale,heq] at hs
    have hf : M*Real.sqrt N ≤ V := by
      linarith only [(le_of_mul_le_mul_right hs (Real.sqrt_pos.mpr hn))]
    have hf' := pow_le_pow_left₀ (mul_nonneg hm0.le (Real.sqrt_nonneg _)) hf 2
    rwa [mul_pow,Real.sq_sqrt hn.le] at hf'
  have h₂ : M^2*(N^2/U) ≤ V^2 := by
    change P/M^(1/16:ℝ) ≤ 2*V at hs₂
    have hs := (div_le_iff₀ (Real.rpow_pos_of_pos hm0 _)).mp hs₂
    rw [←hscale] at hs
    have hf : M*N ≤ V*M^(1/16:ℝ) := by linarith only [hs]
    have hf' := pow_le_pow_left₀ (mul_nonneg hm0.le hn.le) hf 2
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hm0.le,show (1/16:ℝ)*((2:ℕ):ℝ)=1/8 by norm_num] at hf'
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hU).mpr hf'
  have hsum : M^2*(N+N^2/U)≤2*V^2 := by linarith only [h₁,h₂]
  have hmain : 2*C*L^5*M^2*(P^ε*(N+N^2/U)) ≤ (4*C*D^5)*Y^2 := by
    have heq : Y = V*P^ε := Real.rpow_add hp0 _ _
    calc _ = (2*C)*L^5*P^ε*(M^2*(N+N^2/U)) := by ring
         _ ≤ (2*C)*(D^5*P^ε)*P^ε*(2*V^2) := by gcongr
         _ = _ := by rw [heq]; ring
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hqp : (q:ℝ)^(ε/4) ≤ ((q:ℝ)^ε)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; linarith)
  have hlp : L^7 ≤ (L^4)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hl (by decide)
  have hscale' : (M*N)^2 ≤ P^2 :=
    pow_le_pow_left₀ (mul_nonneg hm0.le hn.le) (by linarith only [hscale,mul_pos hm0 hn]) 2
  have hrat : 2*C*L^5*M^2*(N^2*(q:ℝ)^(ε/4)*L^2*W) ≤ (2*C)*Z^2 := by
    calc _ = (2*C)*(M*N)^2*(q:ℝ)^(ε/4)*L^7*W := by ring
         _ ≤ (2*C)*P^2*((q:ℝ)^ε)^2*(L^4)^2*W := by gcongr
         _ = _ := by dsimp [Z]; rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hw]; ring
  have hfinal : ‖bilinear 4 α m u T lo hi A b‖^2 ≤ (Real.sqrt c*(Y+Z))^2 := by
    apply hstart.trans
    change 2*C*L^5*M^2*(P^ε*(N+N^2/U)+N^2*(q:ℝ)^(ε/4)*L^2*W) ≤ _
    rw [mul_add,mul_pow,Real.sq_sqrt hc.le]
    have hy2 : Y^2≤(Y+Z)^2 := pow_le_pow_left₀ hY (le_add_of_nonneg_right hz) 2
    have hz2 : Z^2≤(Y+Z)^2 := pow_le_pow_left₀ hz (le_add_of_nonneg_left hY) 2
    have hy' := mul_le_mul_of_nonneg_left hy2 (by positivity : 0≤4*C*D^5)
    have hz' := mul_le_mul_of_nonneg_left hz2 (by positivity : 0≤2*C)
    dsimp only [c]
    linarith only [hmain,hrat,hy',hz']
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hY hz))).mp hfinal

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset Filter QuarticWeight KawadaQuarticMajorArcs
noncomputable section

set_option maxHeartbeats 700000 in
/-- The quartic prime Weyl estimate in the normalization used in §5, obtained from
the scalar bound for the long Vaughan blocks. -/
theorem prime_weyl_of_typeII {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 < K)
    (hII : ∀ {P x : ℝ} {a q : ℕ}, 1024 ≤ P → 0 ≤ x → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^2 → |(q:ℝ)*x-a| ≤ 1/P^2 → dyadicBilinearBound P x
      (K*(P^(31/32+δ/2)+(q:ℝ)^(δ/2)*P*(1+Real.log (2*P))^4*
        Real.sqrt (w4 q/(1+P^4*|x-(a:ℝ)/q|))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ {x : ℝ} {q a : ℕ}, 0 ≤ x → 0 < q →
      a.Coprime q → (q:ℝ) ≤ P^2 → |(q:ℝ)*x-a| ≤ 1/P^2 →
      ‖primeBlock P x‖ ≤ C*(P^(31/32+δ)+P*(Real.log P)^25*
        Real.sqrt ((q:ℝ)^δ*w4 q/(1+P^4*|x-(a:ℝ)/q|))) := by
  obtain ⟨A,hA,hprime⟩ := prime_quartic_dyadic_bound (half_pos hδ)
  let S := (4:ℝ)^256+1
  have hS : 1 ≤ S := le_add_of_nonneg_left (by positivity)
  refine ⟨A*(1+256*S)+24*K*257,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1024:ℝ)] with P hP₀
  have hP : 256 ≤ P := by linarith
  intro x q a hx hq hcop hqP he
  let D := 1+P^4*|x-(a:ℝ)/q|
  let R := w4 q/D
  let Z := (q:ℝ)^(δ/2)*Real.sqrt R
  let T := P*(Real.log P)^25*Z
  let B := P^(31/32+δ)
  have hp : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 ≤ R := div_nonneg (w4_nonneg _) (by linarith)
  have hr : R ≤ (4:ℝ)^256 := by
    apply (div_le_self (w4_nonneg _) hD).trans
    apply (w4_bounds hq).2.trans
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num))
  have hsqrt : Real.sqrt R ≤ S := (Real.sqrt_le_iff).mpr ⟨zero_le_one.trans hS,by
    apply hr.trans
    have hU : (4:ℝ)^256 ≤ S := by dsimp [S]; linarith
    exact hU.trans ((le_mul_of_one_le_right (zero_le_one.trans hS) hS).trans_eq (sq S).symm)⟩
  have hz : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  have hZ : Real.sqrt ((q:ℝ)^δ*w4 q/D)=Z := by
    rw [mul_div_assoc,Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),Real.sqrt_eq_rpow ((q:ℝ)^δ),
      ←Real.rpow_mul (Nat.cast_nonneg _),show δ*(1/2)=δ/2 by ring]
  have htlog : 1 ≤ Real.log P := by
    have h := Real.log_le_log (by norm_num) (by linarith : (4:ℝ) ≤ P)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  have hlog : (1+Real.log (2*P))^4 ≤ 256*(Real.log P)^25 := by
    have hl : 1+Real.log (2*P) ≤ 4*Real.log P := by
      rw [Real.log_mul (by norm_num) hp'.ne']
      linarith only [htlog,Real.log_two_lt_d9]
    have hl0 : 0 ≤ 1+Real.log (2*P) := by linarith only [Real.log_nonneg (by linarith : 1 ≤ 2*P)]
    calc _ ≤ (4*Real.log P)^4 := pow_le_pow_left₀ hl0 hl 4
         _ = 256*(Real.log P)^4 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htlog (by decide : 4 ≤ 25)) (by norm_num)
  have hb0 : 0 ≤ B := Real.rpow_nonneg hp'.le _
  have ht0 : 0 ≤ T := mul_nonneg (mul_nonneg hp'.le (pow_nonneg (zero_le_one.trans htlog) _)) hz
  have hb : P^(31/32+δ/2) ≤ B := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have hlogZ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hp'.le) hz
  have htII : (q:ℝ)^(δ/2)*P*(1+Real.log (2*P))^4*Real.sqrt R ≤ 256*T := by
    dsimp only [T,Z] at *; linarith only [hlogZ]
  have htI : (q:ℝ)^(δ/2)*w4 q*P*(1+Real.log (2*P))^4/(1+|x-(a:ℝ)/q| *P^4) ≤ 256*S*T := by
    have harea := mul_le_mul_of_nonneg_right htII (Real.sqrt_nonneg R)
    have hfinal := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) ht0)
    calc _ = ((q:ℝ)^(δ/2)*P*(1+Real.log (2*P))^4*Real.sqrt R)*Real.sqrt R := by
           rw [mul_assoc _ (Real.sqrt R),Real.mul_self_sqrt hr0]
           dsimp [R,D]; ring
         _ ≤ _ := by linarith only [harea,hfinal]
  let E := K*(P^(31/32+δ/2)+(q:ℝ)^(δ/2)*P*(1+Real.log (2*P))^4*Real.sqrt R)
  have ha : dyadicBilinearBound P x E := hII hP₀ hx hq hcop hqP he
  have h := hprime hP (by linarith : P ≤ 2*P) le_rfl hx hq hcop hqP he
    (by dsimp only [E]; positivity : 0 ≤ E) ha
  have hf : primeBlock P x = ∑ n ∈ (Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter Nat.Prime, KawadaWooley.oscillation 3 x n := by
    simp [primeBlock,AnalyticNumberTheory.AdditiveNumberTheory.genExpSum,oscillation_eq,
      AnalyticNumberTheory.AdditiveNumberTheory.e,AnalyticNumberTheory.ExponentialSums.e]
  rw [hf]
  change _ ≤ _*(B+P*(Real.log P)^25*Real.sqrt ((q:ℝ)^δ*w4 q/D))
  rw [hZ]
  change _ ≤ _*(B+T)
  apply h.trans
  have hI := mul_le_mul_of_nonneg_left (add_le_add hb htI) hA.le
  have hT := mul_le_mul_of_nonneg_left (add_le_add hb htII) hK.le
  dsimp only [E] at *
  nlinarith only [hI,hT,mul_nonneg (mul_nonneg hA.le (by linarith : 0 ≤ S)) hb0,
    mul_nonneg hA.le ht0,mul_nonneg hK.le hb0,mul_nonneg hK.le ht0]

/-- Kawada–Wooley's quartic exponential sum over primes, with a power saving
on the non-rational contribution and a logarithmic loss on the rational contribution. -/
theorem quartic_prime_weyl {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ {x : ℝ} {q a : ℕ}, 0 ≤ x → 0 < q →
      a.Coprime q → (q:ℝ) ≤ P^2 → |(q:ℝ)*x-a| ≤ 1/P^2 →
      ‖primeBlock P x‖ ≤ C*(P^(31/32+δ)+P*(Real.log P)^25*
        Real.sqrt ((q:ℝ)^δ*w4 q/(1+P^4*|x-(a:ℝ)/q|))) := by
  obtain ⟨K,hK,hII⟩ := quartic_vaughan_typeII (half_pos hδ)
  exact prime_weyl_of_typeII hδ hK (fun hP hx hq hcop hqP he => hII hP hx hq hcop hqP he)

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter KawadaQuarticMajorArcs KawadaQuarticTail QuarticWeight
noncomputable section

def rawMass (P : ℝ) := P^4 * ∏ j : Fin 10, shortScale P j

theorem norm_fourteen (P : ℝ) (n : ℕ) (x : ℝ) : ‖primeIntegrand P n x‖ =
    ‖primeBlock P x‖^4 * ∏ j : Fin 10, ‖primeBlock (shortScale P j) x‖ := by
  simp only [primeIntegrand,norm_mul,AnalyticNumberTheory.AdditiveNumberTheory.norm_e,mul_one,norm_prod]
  norm_num [fourteenScales,KawadaQuarticIntegral.scales,KawadaQuarticIntegral.exponent,shortScale,Fin.prod_univ_succ]
  ring

theorem mass_vs_main {P : ℝ} (hP : 1<P) (hp : 1<Real.log P) :
    rawMass P ≤ P^4*(Real.log P)^14*mainScale P := by
  have hp0 : 0<P := zero_lt_one.trans hP
  have hshort (j : Fin 10) : 1<shortScale P j ∧ shortScale P j ≤ P := by
    have h := exponent_bounds j.succ.succ.succ.succ
    have he : 0 < indexExponent j.succ.succ.succ.succ := by linarith [h.1]
    change 1<fourteenScales P j.succ.succ.succ.succ ∧ fourteenScales P j.succ.succ.succ.succ≤P
    rw [scales_eq]
    exact ⟨Real.one_lt_rpow hP he,by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP.le h.2⟩
  have hprod := prod_le_prod₀ (s := (univ : Finset (Fin 10)))
    (fun j _ => zero_le_one.trans (hshort j).1.le)
    (fun j _ => (show shortScale P j ≤ Real.log P*(shortScale P j/Real.log (shortScale P j)) from by
      have hlog := Real.log_pos (hshort j).1
      have hle := Real.log_le_log (zero_lt_one.trans (hshort j).1) (hshort j).2
      rw [mul_div_assoc' (Real.log P)]
      exact (le_div_iff₀ hlog).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hle (zero_le_one.trans (hshort j).1.le)])))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hprod
  unfold rawMass mainScale
  apply (mul_le_mul_of_nonneg_left hprod (pow_nonneg hp0.le 4)).trans_eq
  change P^4*((Real.log P)^10*shortMass P)=_
  field_simp

/-- On the innermost polynomial arcs every scale's Weyl error is absorbed by the
denominator term, including the oscillatory damping of the four full-length factors. -/
theorem small_block {P e δ q w d D C z : ℝ} (hP : 1≤P) (he : 1/4≤e) (he' : e≤1)
    (hδ : 0≤δ) (hδ' : δ≤1/1000) (hq : 1≤q) (hw : q^(-(1/2):ℝ)≤w)
    (hd : 1≤d) (hD : d≤D) (hH : q*D≤P^(1/128:ℝ)) (hC : 0≤C) (hl : 1≤Real.log P)
    (hz : z≤C*((P^e)^(31/32+δ)+(P^e)*(Real.log (P^e))^25*Real.sqrt (q^δ*w/d))) :
    z≤(2*C)*(P^e)*(Real.log P)^25*Real.sqrt (q^δ*w/d) := by
  have hp := zero_lt_one.trans_le hP
  have hqr := zero_lt_one.trans_le hq
  have hd0 := zero_lt_one.trans_le hd
  have hD0 := hd0.trans_le hD
  have hH0 := mul_pos hqr hD0
  have hE := Real.rpow_pos_of_pos hp e
  have hw0 := (Real.rpow_pos_of_pos hqr _).le.trans hw
  have hW : w≤q^δ*w := le_mul_of_one_le_left hw0 (Real.one_le_rpow hq hδ)
  have hdec : (P^e)^(-1/32+δ) ≤ (q*D)^(-(1/2):ℝ) := by
    calc
      _ = P^(e*(-1/32+δ)) := (Real.rpow_mul hp.le ..).symm
      _ ≤ P^((1/128:ℝ)*(-(1/2))) := Real.rpow_le_rpow_of_exponent_le hP (by
        nlinarith only [mul_le_mul_of_nonneg_left hδ' (show 0≤e by linarith),
          mul_le_mul_of_nonpos_right he (show (-1/32+1/1000:ℝ)≤0 by norm_num)])
      _ = (P^(1/128:ℝ))^(-(1/2):ℝ) := Real.rpow_mul hp.le ..
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hH0 hH (by norm_num)
  have hlow : 1/q≤w := by
    apply le_trans _ hw
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hfrac : 1/(q*D) ≤ q^δ*w/d := by
    calc _ = (1/q)/D := by ring
         _ ≤ (q^δ*w)/D := div_le_div_of_nonneg_right (hlow.trans hW) hD0.le
         _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hqr.le _) hw0) hd0 hD
  have hs : (q*D)^(-(1/2):ℝ) ≤ Real.sqrt (q^δ*w/d) := by
    apply le_trans _ (Real.sqrt_le_sqrt hfrac)
    rw [one_div (q*D),Real.sqrt_inv,Real.sqrt_eq_rpow,Real.rpow_neg hH0.le]
  have hlogP := zero_le_one.trans hl
  have hlog : 0≤Real.log (P^e) := Real.log_nonneg (Real.one_le_rpow hP (by linarith))
  have hL : (Real.log (P^e))^25 ≤ (Real.log P)^25 := pow_le_pow_left₀ hlog
    (by rw [Real.log_rpow hp]; exact mul_le_of_le_one_left hlogP he') _
  have hbase : (P^e)^(31/32+δ) ≤ (P^e)*(Real.log P)^25*Real.sqrt (q^δ*w/d) := by
    rw [show (31/32+δ:ℝ)=1+(-1/32+δ) by ring,Real.rpow_add hE,Real.rpow_one]
    exact mul_le_mul (le_mul_of_one_le_right hE.le (one_le_pow₀ hl)) (hdec.trans hs)
      (Real.rpow_nonneg hE.le _) (by positivity)
  calc
    _ ≤ _ := hz
    _ ≤ C*((P^e)*(Real.log P)^25*Real.sqrt (q^δ*w/d)+(P^e)*(Real.log P)^25*Real.sqrt (q^δ*w/d)) := by gcongr
    _ = _ := by ring

/-- The ten shorter scales still contribute a negative power of the intermediate denominator. -/
theorem medium_short {P e δ q w d C z : ℝ} (hP : 1≤P) (he : 1/4≤e) (he' : e≤1)
    (_hδ : 0≤δ) (hδ' : δ≤1/1000) (hq : 1≤q) (hQ : q≤P^(1/12:ℝ))
    (hw : w≤4^256*q^(-(1/4):ℝ)) (hw0 : 0≤w)
    (hd : 1≤d) (hC : 0≤C) (hl : 1≤Real.log P)
    (hz : z≤C*((P^e)^(31/32+δ)+(P^e)*(Real.log (P^e))^25*Real.sqrt (q^δ*w/d))) :
    z≤(C*(1+4^128))*(P^e)*(Real.log P)^25*q^(-(1/16):ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hq0 := zero_lt_one.trans_le hq
  have hE := Real.rpow_pos_of_pos hp e
  have hd0 := zero_lt_one.trans_le hd
  have hδq : q^δ*w/d ≤ (4^128*q^(-(1/16):ℝ))^2 := by
    calc
      _ ≤ q^δ*w := div_le_self (mul_nonneg (Real.rpow_nonneg hq0.le _) hw0) hd
      _ ≤ q^δ*(4^256*q^(-(1/4):ℝ)) := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hq0.le _)
      _ = 4^256*q^(δ+(-(1/4):ℝ)) := by rw [Real.rpow_add hq0]; ring
      _ ≤ (4:ℝ)^256*q^(-(1/8):ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity)
      _ = _ := by
        rw [mul_pow,←pow_mul,←Real.rpow_mul_natCast hq0.le]
        norm_num
  have hs := Real.sqrt_le_sqrt hδq
  rw [Real.sqrt_sq (by positivity)] at hs
  have herr : (P^e)^(-1/32+δ) ≤ q^(-(1/16):ℝ) := by
    calc
      _ = P^(e*(-1/32+δ)) := (Real.rpow_mul hp.le ..).symm
      _ ≤ P^((1/12:ℝ)*(-(1/16))) := Real.rpow_le_rpow_of_exponent_le hP (by
        nlinarith only [mul_le_mul_of_nonneg_left hδ' (show 0≤e by linarith),
          mul_le_mul_of_nonpos_right he (show (-1/32+1/1000:ℝ)≤0 by norm_num)])
      _ = (P^(1/12:ℝ))^(-(1/16):ℝ) := Real.rpow_mul hp.le ..
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hq0 hQ (by norm_num)
  have hlog : 0≤Real.log (P^e) := Real.log_nonneg (Real.one_le_rpow hP (by linarith))
  have hL : (Real.log (P^e))^25 ≤ (Real.log P)^25 := pow_le_pow_left₀ hlog
    (by rw [Real.log_rpow hp]; exact mul_le_of_le_one_left (zero_le_one.trans hl) he') _
  have hbase : (P^e)^(31/32+δ) ≤ (P^e)*(Real.log P)^25*q^(-(1/16):ℝ) := by
    rw [show (31/32+δ:ℝ)=1+(-1/32+δ) by ring,Real.rpow_add hE,Real.rpow_one]
    exact mul_le_mul (le_mul_of_one_le_right hE.le (one_le_pow₀ hl)) herr
      (Real.rpow_nonneg hE.le _) (by positivity)
  calc
    _ ≤ _ := hz
    _ ≤ C*((P^e)*(Real.log P)^25*q^(-(1/16):ℝ)+(P^e)*(Real.log P)^25*(4^128*q^(-(1/16):ℝ))) := by gcongr
    _ = _ := by ring
/-- The improved full-length power and denominator correction can be written
with a single factor in front of the inverse square root of the rational height. -/
theorem full_block_cases {P q H δ C z ℓ : ℝ} (hP : 1≤P) (hq : 1≤q) (hqP : q≤P^3)
    (hH : 0<H) (hδ : 0≤δ) (hC : 0≤C) (hℓ : ℓ≤P^δ)
    (h : z≤C*(P^(23/24+δ)+q^δ*P*ℓ/Real.sqrt H)) :
    (P^(1/12:ℝ)≤H → z≤2*C*P^(23/24+4*δ)) ∧
    (H≤P^(1/12:ℝ) → z≤2*C*P^(1+4*δ)/Real.sqrt H) := by
  have hp := zero_lt_one.trans_le hP
  have hsr := Real.sqrt_pos.mpr hH
  have heq : Real.sqrt (P^(1/12:ℝ))=P^(1/24:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le];norm_num
  have hqδ : q^δ≤P^(3*δ) := by
    apply (Real.rpow_le_rpow (zero_le_one.trans hq) hqP hδ).trans_eq
    rw [←Real.rpow_natCast_mul hp.le];norm_num
  have hnum : q^δ*P*ℓ ≤ P^(1+4*δ) := by
    calc _ ≤ q^δ*P*P^δ := mul_le_mul_of_nonneg_left hℓ (by positivity)
         _ ≤ P^(3*δ)*P*P^δ := by gcongr
         _ = _ := by
           rw [show 1+4*δ=3*δ+1+δ by ring,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
  have hshape : P^(23/24+4*δ)*P^(1/24:ℝ)=P^(1+4*δ) := by rw [←Real.rpow_add hp];congr 1;ring
  have hs := Real.rpow_le_rpow_of_exponent_le hP (by linarith : 23/24+δ≤23/24+4*δ)
  constructor
  · intro hab
    have ha := Real.sqrt_le_sqrt hab
    rw [heq] at ha
    have hx : q^δ*P*ℓ/Real.sqrt H≤P^(23/24+4*δ) :=
      (div_le_iff₀ hsr).mpr (hnum.trans ((hshape.symm.le).trans (mul_le_mul_of_nonneg_left ha (by positivity))))
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hs hx) hC])
  · intro hab
    have ha := Real.sqrt_le_sqrt hab
    rw [heq] at ha
    have hx : P^(23/24+δ)≤P^(1+4*δ)/Real.sqrt H := (le_div_iff₀ hsr).mpr
      ((mul_le_mul hs ha hsr.le (by positivity)).trans_eq hshape)
    have hy := div_le_div_of_nonneg_right hnum hsr.le
    rw [show 2*C*P^(1+4*δ)/Real.sqrt H = (2*C)*(P^(1+4*δ)/Real.sqrt H) by ring]
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx hy) hC])

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter KawadaQuarticMajorArcs KawadaQuarticTail QuarticWeight
noncomputable section

private theorem factor_product {P x u v : ℝ} (n : ℕ) (hu : 0≤u) (_hv : 0≤v)
    (hP : 0≤P) (h : ‖primeBlock P x‖≤u*P)
    (hs : ∀ j, ‖primeBlock (shortScale P j) x‖≤v*shortScale P j) :
    ‖primeIntegrand P n x‖ ≤ rawMass P*u^4*v^10 := by
  rw [norm_fourteen]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h 4)
    (prod_le_prod₀ (s := (univ : Finset (Fin 10))) (fun j _ => norm_nonneg _) (fun j _ => hs j))
    (prod_nonneg (fun j _ => norm_nonneg _)) (pow_nonneg (mul_nonneg hu hP) _)).trans_eq
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow]
  unfold rawMass
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem deep_decay {P δ D : ℝ} {q : ℕ} (hL : 1≤Real.log P) (hq : 0<q)
    (hD : 1≤D) (hδ : δ≤1/1000) (hoff : (Real.log P)^2000 ≤ (q:ℝ)*D) :
    (Real.log P)^350*((q:ℝ)^δ*w4 q)^7/D^2 ≤
      (Real.log P)^(-(16):ℝ)*pruneWeight q*D^(-(7/4):ℝ) := by
  let r := (q:ℝ)
  let l := Real.log P
  have hl : 0<l := zero_lt_one.trans_le hL
  have hr : 0<r := Nat.cast_pos.mpr hq
  have hr1 : 1≤r := by change 1≤(q:ℝ);exact_mod_cast (show 1≤q from hq)
  have hd := zero_lt_one.trans_le hD
  have hlogpow : l^(2000:ℝ) ≤ r*D := by simpa only [Real.rpow_ofNat,l,r] using hoff
  have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl (2000:ℝ)) hlogpow
    (by norm_num : (-(1/4):ℝ)≤0)
  rw [←Real.rpow_mul hl.le,show (2000:ℝ)*(-(1/4)) = -500 by norm_num] at hh
  have hrb : r^(7*δ+1/4)≤r^(3/10:ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ])
  have hqb : r^(7*δ+1/4)*w4 q^7 ≤ pruneWeight q :=
    (mul_le_mul_of_nonneg_right hrb (pow_nonneg (w4_nonneg _) _)).trans (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
  have he : r^(7*δ+1/4)*w4 q^7*(r*D)^(-(1/4):ℝ)*D^(-(7/4):ℝ) =
      ((q:ℝ)^δ*w4 q)^7/D^2 := by
    change _=(r^δ*w4 q)^7/D^2
    rw [Real.mul_rpow hr.le hd.le,mul_pow,←Real.rpow_mul_natCast hr.le,
      show δ*((7:ℕ):ℝ)=7*δ by ring,Real.rpow_add hr (7*δ) (1/4)]
    calc _ = r^(7*δ)*w4 q^7*(r^(1/4:ℝ)*r^(-(1/4):ℝ))*(D^(-(1/4):ℝ)*D^(-(7/4):ℝ)) := by ring
         _ = _ := by rw [←Real.rpow_add hr,←Real.rpow_add hd];norm_num [Real.rpow_neg hd.le,div_eq_mul_inv]
  calc
    _ = l^350*(r^(7*δ+1/4)*w4 q^7*(r*D)^(-(1/4):ℝ)*D^(-(7/4):ℝ)) := by rw [he,mul_div_assoc]
    _ ≤ l^350*(pruneWeight q*l^(-(500):ℝ)*D^(-(7/4):ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl.le _)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.le _)
          exact mul_le_mul hqb hh (Real.rpow_nonneg (mul_pos hr hd).le _) (weight_nonneg _)
    _ = (l^(350:ℝ)*l^(-(500):ℝ))*pruneWeight q*D^(-(7/4):ℝ) := by rw [Real.rpow_ofNat];ring
    _ ≤ _ := by
          rw [←Real.rpow_add hl]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.le _)
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (weight_nonneg _)

private theorem middle_decay {P δ D : ℝ} {q : ℕ} (hp : 1≤P) (hl : 1≤Real.log P)
    (hq : 0<q) (hD : 1≤D) (hδ : δ≤1/20000) (hcut : P^(1/128:ℝ)≤(q:ℝ)*D)
    (hlog : (Real.log P)^266 ≤ P^(1/1024:ℝ)) :
    P^(16*δ)*(Real.log P)^250*(q:ℝ)^(-(5/8):ℝ)/((q:ℝ)*D)^2 ≤
      (Real.log P)^(-(16):ℝ)*pruneWeight q*D^(-(7/4):ℝ) := by
  let r := (q:ℝ)
  let l := Real.log P
  have hp0 := zero_lt_one.trans_le hp
  have hL : 0<l := zero_lt_one.trans_le hl
  have hr : 0<r := Nat.cast_pos.mpr hq
  have hr1 : 1≤r := by change 1≤(q:ℝ);exact_mod_cast (show 1≤q from hq)
  have hd := zero_lt_one.trans_le hD
  have ht := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp0 _) hcut (by norm_num : (-(1/4):ℝ)≤0)
  rw [←Real.rpow_mul hp0.le,show (1/128:ℝ)*(-(1/4))= -(1/512) by norm_num] at ht
  have hden : r^(-(19/8):ℝ)*((r*D)^(-(1/4):ℝ))*D^(-(7/4):ℝ) = r^(-(5/8):ℝ)/(r*D)^2 := by
    rw [Real.mul_rpow hr.le hd.le,mul_pow]
    calc _ = (r^(-(19/8):ℝ)*r^(-(1/4):ℝ))*(D^(-(1/4):ℝ)*D^(-(7/4):ℝ)) := by ring
         _ = _ := by
            rw [←Real.rpow_add hr,←Real.rpow_add hd,show -(19/8:ℝ)+(-(1/4)) = (-(5/8))+(-2) by norm_num,
              Real.rpow_add hr];norm_num [Real.rpow_neg hr.le,Real.rpow_neg hd.le,div_eq_mul_inv];ring
  have hweight : r^(-(19/8):ℝ) ≤ pruneWeight q :=
    (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : -(19/8:ℝ)≤ -(9/4))).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hr.le _) (pow_nonneg (w4_nonneg _) _)))
  have hcoef : P^(16*δ)*l^250*P^(-(1/512):ℝ) ≤ l^(-(16):ℝ) := by
    rw [Real.rpow_neg hL.le,Real.rpow_ofNat,←one_div,le_div_iff₀ (pow_pos hL 16)]
    calc
      _ = P^(16*δ)*l^266*P^(-(1/512):ℝ) := by ring
      _ ≤ P^(16*δ)*P^(1/1024:ℝ)*P^(-(1/512):ℝ) := by gcongr
      _ = P^((16*δ+1/1024)+(-(1/512):ℝ)) := by rw [←Real.rpow_add hp0,←Real.rpow_add hp0]
      _ ≤ P^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
      _ = 1 := Real.rpow_zero _
  calc
    _ = P^(16*δ)*l^250*(r^(-(19/8):ℝ)*(r*D)^(-(1/4):ℝ)*D^(-(7/4):ℝ)) := by rw [hden];ring
    _ ≤ P^(16*δ)*l^250*(pruneWeight q*P^(-(1/512):ℝ)*D^(-(7/4):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.le _)
      exact mul_le_mul hweight ht (Real.rpow_nonneg (mul_pos hr hd).le _) (weight_nonneg _)
    _ = (P^(16*δ)*l^250*P^(-(1/512):ℝ))*pruneWeight q*D^(-(7/4):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (weight_nonneg _)) (Real.rpow_nonneg hd.le _)

theorem deep_product {P x C δ D : ℝ} {q : ℕ} (n : ℕ) (hp : 0<P) (hl : 1≤Real.log P)
    (hq : 0<q) (hC : 0≤C) (hD : 1≤D) (hδ : δ≤1/1000)
    (hoff : (Real.log P)^2000≤(q:ℝ)*D)
    (hbig : ‖primeBlock P x‖ ≤ C*P*(Real.log P)^25*Real.sqrt ((q:ℝ)^δ*w4 q/D))
    (hshort : ∀ j, ‖primeBlock (shortScale P j) x‖ ≤
      C*shortScale P j*(Real.log P)^25*Real.sqrt ((q:ℝ)^δ*w4 q)) :
    ‖primeIntegrand P n x‖ ≤ C^14*rawMass P*(Real.log P)^(-(16):ℝ)*pruneWeight q*D^(-(7/4):ℝ) := by
  let A := C*(Real.log P)^25
  let U := (q:ℝ)^δ*w4 q
  let u := A*Real.sqrt U/Real.sqrt D
  let v := A*Real.sqrt U
  have hlog := zero_le_one.trans hl
  have hw : 0≤U := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg _)
  have hA : 0≤A := mul_nonneg hC (pow_nonneg hlog _)
  have hraw : 0≤rawMass P := by
    unfold rawMass
    exact mul_nonneg (pow_nonneg hp.le _) (prod_nonneg (fun _ _ => Real.rpow_nonneg hp.le _))
  have hd := zero_lt_one.trans_le hD
  have hs := factor_product n (u := u) (v := v) (by dsimp [u];positivity) (by dsimp [v];positivity)
    hp.le (hbig.trans_eq (by dsimp [u,A,U];rw [Real.sqrt_div hw];ring))
    (fun j => (hshort j).trans_eq (by dsimp [v,A,U];ring))
  have hu : u^4*v^10 = C^14*((Real.log P)^350*U^7/D^2) := by
    dsimp [u,v,A]
    rw [div_pow,mul_pow,mul_pow,mul_pow,mul_pow]
    have h₁ : (Real.sqrt U)^4=U^2 := by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hw]
    have h₂ : (Real.sqrt U)^10=U^5 := by rw [show 10=2*5 by decide,pow_mul,Real.sq_sqrt hw]
    have h₃ : (Real.sqrt D)^4=D^2 := by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hd.le]
    rw [h₁,h₂,h₃];ring
  apply hs.trans
  rw [mul_assoc (rawMass P),hu]
  have hs' := mul_le_mul_of_nonneg_left (deep_decay hl hq hD hδ hoff) (mul_nonneg (pow_nonneg hC 14) hraw)
  dsimp [U]
  linarith only [hs']

theorem middle_product {P x C B δ D : ℝ} {q : ℕ} (n : ℕ) (hp : 1≤P) (hl : 1≤Real.log P)
    (hq : 0<q) (hC : 0≤C) (hB : 0≤B) (hD : 1≤D) (hδ : δ≤1/20000)
    (hcut : P^(1/128:ℝ)≤(q:ℝ)*D) (hlog : (Real.log P)^266 ≤ P^(1/1024:ℝ))
    (hbig : ‖primeBlock P x‖ ≤ C*P^(1+4*δ)/Real.sqrt ((q:ℝ)*D))
    (hshort : ∀ j, ‖primeBlock (shortScale P j) x‖ ≤
      B*shortScale P j*(Real.log P)^25*(q:ℝ)^(-(1/16):ℝ)) :
    ‖primeIntegrand P n x‖ ≤ (C^4*B^10)*rawMass P*(Real.log P)^(-(16):ℝ)*pruneWeight q*D^(-(7/4):ℝ) := by
  let r := (q:ℝ)
  let l := Real.log P
  let u := C*P^(4*δ)/Real.sqrt (r*D)
  let v := B*l^25*r^(-(1/16):ℝ)
  have hp0 := zero_lt_one.trans_le hp
  have hr : 0<r := Nat.cast_pos.mpr hq
  have hL : 0<l := zero_lt_one.trans_le hl
  have hd := zero_lt_one.trans_le hD
  have hraw : 0≤rawMass P := by
    unfold rawMass
    exact mul_nonneg (pow_nonneg hp0.le _) (prod_nonneg (fun _ _ => Real.rpow_nonneg hp0.le _))
  have hs := factor_product n (u := u) (v := v) (by dsimp [u];positivity) (by dsimp [v];positivity)
    hp0.le (hbig.trans_eq (by dsimp [u,r];rw [Real.rpow_add hp0,Real.rpow_one];ring))
    (fun j => (hshort j).trans_eq (by dsimp [v,l,r];ring))
  have he : u^4*v^10 = (C^4*B^10)*(P^(16*δ)*l^250*r^(-(5/8):ℝ)/(r*D)^2) := by
    dsimp [u,v]
    rw [div_pow,mul_pow,mul_pow,mul_pow,mul_pow,←Real.rpow_mul_natCast hp0.le,
      ←Real.rpow_mul_natCast hr.le,show 4*δ*((4:ℕ):ℝ)=16*δ by push_cast;ring,
      show -(1/16:ℝ)*((10:ℕ):ℝ)= -(5/8) by norm_num]
    rw [show (Real.sqrt (r*D))^4 = (r*D)^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (mul_pos hr hd).le]]
    ring
  apply hs.trans
  rw [mul_assoc (rawMass P),he]
  have hs' := mul_le_mul_of_nonneg_left (middle_decay hp hl hq hD hδ hcut hlog) (mul_nonneg (mul_nonneg (pow_nonneg hC 4) (pow_nonneg hB 10)) hraw)
  dsimp [l,r]
  linarith only [hs']

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter MeasureTheory QuarticRanges QuarticPrimeMinor KawadaQuarticMajorArcs KawadaQuarticTail
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def standardMinor (P : ℝ) := minorArcsFixed ((Real.log P)^2000) (P^4/(Real.log P)^2000)

def minorControl (ε C P : ℝ) : Prop := ∀ n : ℕ, ∀ x ∈ standardMinor P,
  ‖primeIntegrand P n x‖ ≤ C*(P^(23/12+ε)*‖G P x‖^2+
    rawMass P*(Real.log P)^(-(16):ℝ)*pruneEnvelope P ⌊P^(1/12:ℝ)⌋₊ x)

/-- Integrate the rational envelope and the outer six-factor mean to obtain the
fourteen-prime conclusion. The admissible power loss in the integer mean is
37271/1776000 before the arbitrarily small Weyl loss. -/
theorem quartic_of_control {δ ε C D : ℝ} (hlim : δ+ε<37271/1776000) (hC : 0≤C)
    (hD : 0≤D) (hw : ∀ᶠ P : ℝ in atTop, minorControl ε C P)
    (hm : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^δ*mass P) :
    ∃ N₄ : ℕ, 240≤N₄ ∧ ∀ N : ℕ, N₄≤N → N % 240=14 →
      ∃ p : Fin 14 → ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N := by
  have h₁ := first_error_from_mean (κ := ε-1/48) hD (by linarith) hm
  obtain ⟨J,hJ,hj⟩ := env_integral
  apply fourth_powers_of_minor_estimate
  intro d hd
  have hA : 0≤C*(D*(64*8^12)) := by positivity
  have hsmall := minor_errors_small _ 0 hA le_rfl (half_pos hd)
  have ht := Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2*C*J/d))
  filter_upwards [hw,h₁,hsmall,ht,eventually_gt_atTop (1:ℝ),KawadaQuarticTail.paper_truncated_lower] with P hw h₁ hsmall hlog hP hM
  intro n _ _
  have hp := zero_lt_one.trans hP
  have hl : 1<Real.log P := (by norm_num : (1:ℝ)<2).trans_le ((le_max_left ..).trans hlog)
  let U := standardMinor P
  let K := ⌊P^(1/12:ℝ)⌋₊
  let f := fun x : ℝ => ‖G P x‖^2
  let g := pruneEnvelope P K
  let A := C*P^(23/12+ε)
  let B := C*rawMass P*(Real.log P)^(-(16):ℝ)
  have hraw : 0≤rawMass P := by
    unfold rawMass
    exact mul_nonneg (pow_nonneg hp.le _) (prod_nonneg (fun _ _ => Real.rpow_nonneg hp.le _))
  have hA' : 0≤A := by dsimp [A];positivity
  have hB' : 0≤B := by dsimp [B];positivity
  have hu : MeasurableSet U := measurableSet_minorArcsFixed _ _
  have hsub : U ⊆ Set.Icc 0 1 := by
    intro x hx
    have hL : 1≤(Real.log P)^2000 := one_le_pow₀ hl.le
    have hr := fixed_minor_interval hL (by positivity : 0<P^4/(Real.log P)^2000) hx
    refine ⟨hr.1.le,hr.2.trans (sub_le_self _ (by positivity))⟩
  have hcG : Continuous (G P) := continuous_finsetProd _ fun _ _ => continuous_genExpSum _ _ _
  have hcf : Continuous f := hcG.norm.pow 2
  have hcg : Continuous g := env_cont ..
  have hci : Continuous (fun x => ‖primeIntegrand P n x‖) := by
    simp_rw [norm_integrand];exact (((continuous_genExpSum _ _ _ : Continuous (primeBlock P)).norm.pow 2).mul hcf)
  have htop : (∫ x in U, ‖primeIntegrand P n x‖) ≤ ∫ x in Set.Icc (0:ℝ) 1, A*f x+B*g x := by
    have hct : Continuous (fun x => A*f x+B*g x) := (hcf.const_mul A).add (hcg.const_mul B)
    apply (setIntegral_mono_on (hci.integrableOn_Icc.mono_set hsub)
      (hct.integrableOn_Icc.mono_set hsub) hu (fun x hx => (hw n x hx).trans_eq (by dsimp [A,B,f,g,K];ring))).trans
    exact setIntegral_mono_set hct.integrableOn_Icc
      (Eventually.of_forall (fun x => add_nonneg (mul_nonneg hA' (sq_nonneg _)) (mul_nonneg hB' (env_nonneg ..))))
      (Eventually.of_forall hsub)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_add ((hcf.const_mul A).intervalIntegrable ..) ((hcg.const_mul B).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at htop
  have hfirst : A*(∫ x in (0:ℝ)..1,f x)≤(d/2)*mainScale P := by
    dsimp [A,f]
    rw [mul_assoc,show 23/12+ε=31/16+(ε-1/48) by ring]
    apply (mul_le_mul_of_nonneg_left h₁ hC).trans
    simpa only [zero_mul,zero_div,add_zero,mul_assoc] using hsmall
  have hsecond : B*(∫ x in (0:ℝ)..1,g x)≤(d/2)*mainScale P := by
    apply (mul_le_mul_of_nonneg_left (hj P hp K) hB').trans
    have hr := mass_vs_main hP hl
    have hl0 := zero_lt_one.trans hl
    have hcoef : C*J ≤ d/2*(Real.log P)^2 := by
      have h2 := (div_le_iff₀ hd).mp ((le_max_right ..).trans hlog)
      nlinarith only [h2,mul_le_mul_of_nonneg_left (le_self_pow₀ hl.le (by decide : 2≠0)) hd.le]
    calc B*(J/P^4) ≤ (C*(P^4*(Real.log P)^14*mainScale P)*(Real.log P)^(-(16):ℝ))*(J/P^4) := by dsimp [B];gcongr
         _ = (C*J)*mainScale P/(Real.log P)^2 := by
              rw [Real.rpow_neg hl0.le,Real.rpow_ofNat];field_simp
         _ ≤ _ := by apply (div_le_iff₀ (sq_pos_of_pos hl0)).mpr; nlinarith only [mul_le_mul_of_nonneg_right hcoef hM.1.le]
  exact (norm_integral_le_integral_norm (μ := volume.restrict U) (primeIntegrand P n)).trans
    (htop.trans ((add_le_add hfirst hsecond).trans_eq (by ring)))

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter MeasureTheory QuarticRanges QuarticPrimeMinor KawadaQuarticMajorArcs KawadaQuarticTail QuarticWeight
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- Kumchev (2006), Theorem 3, specialized to the unweighted dyadic sum of fourth powers of primes. -/
def kumchevInput (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, ∀ᶠ P : ℝ in atTop, ∀ (x : ℝ) (a q : ℕ),
    0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
    |(q:ℝ)*x-a| < 1/P^(47/21:ℝ) →
    ‖primeBlock P x‖ ≤ C*(P^(23/24+δ)+(q:ℝ)^δ*P*(Real.log P)^c/
      Real.sqrt ((q:ℝ)+P^4*|(q:ℝ)*x-a|))

/-- Only heights above P^(1/128) require the improved prime estimate.
The innermost rational arcs can be pruned with the older quartic Weyl bound. -/
def neededInput (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, ∀ᶠ P : ℝ in atTop, ∀ (x : ℝ) (a q : ℕ),
    0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
    |(q:ℝ)*x-a| < 1/P^(47/21:ℝ) → P^(1/128:ℝ)≤height P x a q →
    ‖primeBlock P x‖ ≤ C*(P^(23/24+δ)+(q:ℝ)^δ*P*(Real.log P)^c/
      Real.sqrt ((q:ℝ)+P^4*|(q:ℝ)*x-a|))

theorem needed_of_kumchev {δ : ℝ} (h : kumchevInput δ) : neededInput δ := by
  obtain ⟨C,hC,c,h⟩ := h
  refine ⟨C,hC,c,?_⟩
  filter_upwards [h] with P h x a q hx hq hc hqP he _
  exact h x a q hx hq hc hqP he

private theorem strict_approximant {θ J : ℝ} (ht : 0 ≤ θ) (hJ : 1 ≤ J) :
    ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ J ∧ |(s:ℝ)*θ-c| < 1/J := by
  have hJ' : 0 < J := zero_lt_one.trans_le hJ
  have hR : 0 < ⌊J⌋₊ := Nat.floor_pos.mpr hJ
  obtain ⟨r,he,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR
  have hs : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have hval : abs (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def,abs_div,abs_of_pos hs,Nat.cast_natAbs,Int.cast_abs]
  refine ⟨r.num.natAbs,r.den,r.pos,r.reduced,(Nat.cast_le.mpr hd).trans (Nat.floor_le hJ'.le),?_⟩
  calc |(r.den:ℝ)*θ-r.num.natAbs| = (r.den:ℝ)*abs (θ-abs (r:ℝ)) := by
         rw [hval,←abs_of_pos hs,←abs_mul]
         congr 1
         rw [abs_of_pos hs]
         field_simp
       _ ≤ (r.den:ℝ)*abs (θ-(r:ℝ)) := by
         apply mul_le_mul_of_nonneg_left _ hs.le
         simpa only [abs_of_nonneg ht] using abs_abs_sub_abs_le_abs_sub θ (r:ℝ)
       _ ≤ (r.den:ℝ)*(1/(((⌊J⌋₊:ℕ):ℝ)+1)/r.den) :=
         mul_le_mul_of_nonneg_left (by simpa only [div_div] using he) hs.le
       _ = 1/(((⌊J⌋₊:ℕ):ℝ)+1) := by field_simp
       _ < _ := one_div_lt_one_div_of_lt hJ' (Nat.lt_floor_add_one J)

private theorem small_or_middle {P x δ C B : ℝ} {a q : ℕ} (n : ℕ) (hp : 1<P) (hl : 1≤Real.log P)
    (hx : 0≤x) (hq : 0<q) (hc : a.Coprime q) (hδ : 0≤δ) (hδ' : δ≤1/20000)
    (hC : 0≤C) (hB : 0≤B) (hQ : height P x a q ≤ P^(1/12:ℝ))
    (he : |(q:ℝ)*x-a| ≤ 1/P^2) (hoff : (Real.log P)^2000 ≤ height P x a q)
    (hlog : (Real.log P)^266 ≤ P^(1/1024:ℝ))
    (hfull : P^(1/128:ℝ)≤height P x a q → ‖primeBlock P x‖ ≤ B*P^(1+4*δ)/Real.sqrt (height P x a q))
    (hw : ∀ i : Fin 14, ∀ {x : ℝ} {q a : ℕ}, 0≤x → 0<q → a.Coprime q →
      (q:ℝ) ≤ (P^indexExponent i)^2 → |(q:ℝ)*x-a| ≤ 1/(P^indexExponent i)^2 →
      ‖primeBlock (P^indexExponent i) x‖ ≤ C*((P^indexExponent i)^(31/32+δ)+
        (P^indexExponent i)*(Real.log (P^indexExponent i))^25*
        Real.sqrt ((q:ℝ)^δ*w4 q/(1+(P^indexExponent i)^4*|x-(a:ℝ)/q|)))) :
    let E := ((2*C)^14+B^4*(C*(1+4^128))^10)
    ‖primeIntegrand P n x‖ ≤ E*rawMass P*(Real.log P)^(-(16):ℝ)*pruneWeight q*damping P ((a:ℝ)/q) x := by
  dsimp only
  let r := (q:ℝ)
  let D := 1+P^4*|x-(a:ℝ)/q|
  let d (i : Fin 14) := 1+(P^indexExponent i)^4*|x-(a:ℝ)/q|
  have hdamp : damping P ((a:ℝ)/q) x = D^(-(7/4):ℝ) := by
    simp only [damping,D,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hp).le _)]
  rw [hdamp]
  have hr : 1≤r := by change 1≤(q:ℝ);exact_mod_cast (show 1≤q from hq)
  have hp0 := zero_lt_one.trans hp
  have HD : 1≤D := by dsimp [D];exact le_add_of_nonneg_right (by positivity)
  have Hd (i : Fin 14) : 1≤d i := by dsimp [d];exact le_add_of_nonneg_right (by positivity)
  have hR (i : Fin 14) : P^indexExponent i ≤ P := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le (exponent_bounds i).2
  have hDD (i : Fin 14) : d i≤D := by dsimp [d,D];gcongr;exact hR _
  have hQq : r≤ P^(1/12:ℝ) := (le_mul_of_one_le_right (zero_le_one.trans hr) HD).trans hQ
  have hbase (i : Fin 14) := hw i hx hq hc
    (hQq.trans (show P^(1/12:ℝ)≤(P^indexExponent i)^2 by
      rw [←Real.rpow_mul_natCast hp0.le]
      apply Real.rpow_le_rpow_of_exponent_le hp.le
      push_cast;linarith [(exponent_bounds i).1]))
    (he.trans (one_div_le_one_div_of_le (pow_pos (Real.rpow_pos_of_pos hp0 _) 2)
      (pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) (hR i) 2)))
  have hraw : 0≤rawMass P := by
    unfold rawMass
    exact mul_nonneg (pow_nonneg hp0.le _) (prod_nonneg (fun _ _ => Real.rpow_nonneg hp0.le _))
  have hs (j : Fin 10) : P^indexExponent j.succ.succ.succ.succ = shortScale P j := (scales_eq _ _).symm
  have h₀ : P^indexExponent 0=P := by simp [indexExponent]
  have hbig0 : d 0=D := by dsimp only [d,D];rw [h₀]
  have hcoef (b c : ℝ) (h : b≤c) : b*rawMass P*(Real.log P)^(-(16):ℝ)*pruneWeight q*D^(-(7/4):ℝ) ≤
      c*rawMass P*(Real.log P)^(-(16):ℝ)*pruneWeight q*D^(-(7/4):ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans HD) _)
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hl) _)
    exact mul_le_mul_of_nonneg_right h hraw
  by_cases H : r*D≤P^(1/128:ℝ)
  · have hh (i : Fin 14) := small_block hp.le (exponent_bounds i).1 (exponent_bounds i).2 hδ
      (by linarith : δ≤1/1000) hr (w4_bounds hq).1 (Hd i) (hDD i) H hC hl (hbase i)
    have hb := hh 0
    rw [h₀,hbig0] at hb
    have hshort (j : Fin 10) : ‖primeBlock (shortScale P j) x‖ ≤
        (2*C)*shortScale P j*(Real.log P)^25*Real.sqrt ((q:ℝ)^δ*w4 q) := by
      have hj := hh j.succ.succ.succ.succ
      rw [hs] at hj
      have hsj : 0 ≤ shortScale P j := by rw [←hs];exact Real.rpow_nonneg hp0.le _
      exact hj.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg _)) (Hd _))) (by positivity))
    apply (deep_product n hp0 hl hq (by positivity) HD (by linarith) hoff hb hshort).trans
    exact hcoef _ _ (le_add_of_nonneg_right (by positivity))
  · have hh (i : Fin 14) := medium_short hp.le (exponent_bounds i).1 (exponent_bounds i).2 hδ
      (by linarith : δ≤1/1000) hr hQq (w4_bounds hq).2 (w4_nonneg _) (Hd i) hC hl (hbase i)
    have hs' (j : Fin 10) := hh j.succ.succ.succ.succ
    simp only [hs] at hs'
    apply (middle_product n hp.le hl hq hB (by positivity) HD hδ' (le_of_not_ge H) hlog (hfull (le_of_not_ge H)) hs').trans
    exact hcoef _ _ (le_add_of_nonneg_left (by positivity))

set_option maxRecDepth 6000 in
theorem minor_control_of_needed {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/20000) (hin : neededInput δ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℝ in atTop, minorControl (8*δ) C P := by
  obtain ⟨A,hA,c,himp⟩ := hin
  obtain ⟨B,hB,hold⟩ := Vaughan.quartic_prime_weyl hδ
  have ht (i : Fin 14) : Tendsto (fun P : ℝ => P^indexExponent i) atTop atTop :=
    tendsto_rpow_atTop (by linarith [(exponent_bounds i).1])
  have hforall := Filter.eventually_all.mpr (fun i : Fin 14 => (ht i).eventually hold)
  have hlog₁ := (isLittleO_log_rpow_rpow_atTop c hδ).bound zero_lt_one
  have hlog₂ := (isLittleO_log_rpow_rpow_atTop (266:ℝ) (by norm_num : (0:ℝ)<1/1024)).bound zero_lt_one
  let E := (2*B)^14+(2*A)^4*(B*(1+4^128))^10
  let C := (2*A)^2+E
  have hE : 0≤E := by dsimp [E];positivity
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [himp,hforall,hlog₁,hlog₂,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with P hkum hw hlog₁ hlog₂ hp hl
  have hp0 := zero_lt_one.trans hp
  have hL0 := zero_lt_one.trans_le hl
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL0 _),Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp0 _),one_mul] at hlog₁
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL0 _),Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp0 _),one_mul,Real.rpow_ofNat] at hlog₂
  intro n x hx
  have hxi := fixed_minor_interval (one_le_pow₀ hl : 1≤(Real.log P)^2000)
    (by positivity : 0<P^4/(Real.log P)^2000) hx
  have hx1 : x≤1 := hxi.2.trans (sub_le_self _ (by positivity))
  have hJ : 1≤P^(47/21:ℝ) := Real.one_le_rpow hp.le (by norm_num)
  obtain ⟨a,q,hq,hcop,hqJ,he⟩ := strict_approximant hxi.1.le hJ
  have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hr : 1≤(q:ℝ) := by exact_mod_cast (show 1≤q from hq)
  have hphase : |(q:ℝ)*x-a|=(q:ℝ)*|x-(a:ℝ)/q| := by
    calc _=|(q:ℝ)*(x-(a:ℝ)/q)| := by congr 1;field_simp
         _=_ := by rw [abs_mul,abs_of_pos hq0]
  have hheight : (q:ℝ)+P^4*|(q:ℝ)*x-a|=height P x a q := by rw [hphase];unfold height;ring
  have hqH : (q:ℝ)≤height P x a q := le_mul_of_one_le_right hq0.le (le_add_of_nonneg_right (by positivity))
  have hpt := hkum x a q hxi.1.le hq hcop hqJ he
  rw [hheight] at hpt
  have hqP3 : (q:ℝ)≤P^3 := hqJ.trans (by
    rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le hp.le;norm_num)
  have hh (h : P^(1/128:ℝ)≤height P x a q) := full_block_cases hp.le hr hqP3
    (hq0.trans_le hqH) hδ.le hA.le hlog₁ (hpt h)
  have hraw : 0≤rawMass P := by
    unfold rawMass
    exact mul_nonneg (pow_nonneg hp0.le _) (prod_nonneg (fun _ _ => Real.rpow_nonneg hp0.le _))
  let u := P^(23/12+8*δ)*‖G P x‖^2
  let v := rawMass P*(Real.log P)^(-(16):ℝ)*pruneEnvelope P ⌊P^(1/12:ℝ)⌋₊ x
  change ‖primeIntegrand P n x‖≤C*(u+v)
  have hu : 0≤u := by dsimp [u];positivity
  have hv : 0≤v := mul_nonneg (mul_nonneg hraw (Real.rpow_nonneg hL0.le _)) (env_nonneg ..)
  by_cases hnear : height P x a q≤P^(1/12:ℝ)
  · have harg : |(q:ℝ)*x-a|≤1/P^2 := he.le.trans (one_div_le_one_div_of_le (pow_pos hp0 _) (by
      rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le hp.le;norm_num))
    have hn := small_or_middle n hp hl hxi.1.le hq hcop hδ.le hδ' hB.le (by positivity : 0≤2*A)
      hnear harg (fixed_minor_height (by positivity) (by positivity) hx hq hcop) hlog₂ (fun h => (hh h).2 hnear) hw
    have ha : a≤2*q := by
      have he1 := he.trans_le (one_div_le_one_div_of_le zero_lt_one hJ)
      have hh' := (abs_lt.mp he1).1
      have hqx := mul_le_mul_of_nonneg_left hx1 hq0.le
      have ha' : (a:ℝ)≤2*(q:ℝ) := by linarith
      exact_mod_cast ha'
    have hk := env_term (mem_Icc.mpr ⟨hq,Nat.le_floor (hqH.trans hnear)⟩) ha P x
    have hbound : ‖primeIntegrand P n x‖≤E*v := by
      apply hn.trans
      dsimp only [v,E]
      have hf := mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg hE hraw) (Real.rpow_nonneg hL0.le (-(16):ℝ)))
      convert hf using 1 <;> ring
    exact hbound.trans (mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) (le_add_of_nonneg_left hu) hv hC.le)
  · have hfar := le_of_not_ge hnear
    have hcut := (Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num : (1/128:ℝ)≤1/12)).trans hfar
    have hg := (hh hcut).1 hfar
    have hg2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
    rw [mul_pow,←Real.rpow_mul_natCast hp0.le,
      show (23/24+4*δ)*((2:ℕ):ℝ)=23/12+8*δ by push_cast;ring] at hg2
    rw [norm_integrand]
    apply (mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)).trans
    change ((2*A)^2*P^(23/12+8*δ))*‖G P x‖^2≤_
    rw [mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right hE) (le_add_of_nonneg_right hv) hu hC.le

/-- The quartic prime representation follows from Kumchev's full-length estimate and
a six-factor integer mean with a power loss below 37271/1776000. -/
theorem quartic_of_needed_and_mean {Δ D : ℝ} (hΔ : Δ<37271/1776000) (hD : 0≤D)
    (hkum : ∀ δ : ℝ,0<δ → neededInput δ)
    (hm : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^Δ*mass P) :
    ∃ N₄ : ℕ, 240≤N₄ ∧ ∀ N : ℕ, N₄≤N → N % 240=14 →
      ∃ p : Fin 14 → ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N := by
  let δ := min (1/20000) ((37271/1776000-Δ)/16)
  have hδ : 0<δ := lt_min (by norm_num) (by linarith)
  have h₁ : δ≤1/20000 := min_le_left ..
  have h₂ : δ≤(37271/1776000-Δ)/16 := min_le_right ..
  obtain ⟨C,hC,hcontrol⟩ := minor_control_of_needed hδ h₁ (hkum δ hδ)
  exact quartic_of_control (by linarith : Δ+8*δ<37271/1776000) hC.le hD hcontrol hm

theorem quartic_of_kumchev_and_mean {Δ D : ℝ} (hΔ : Δ<37271/1776000) (hD : 0≤D)
    (hkum : ∀ δ : ℝ,0<δ → kumchevInput δ)
    (hm : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^Δ*mass P) :
    ∃ N₄ : ℕ, 240≤N₄ ∧ ∀ N : ℕ, N₄≤N → N % 240=14 →
      ∃ p : Fin 14 → ℕ,(∀ i,p i∈Icc 7 N ∧ (p i).Prime) ∧ (∑ i,p i^4)=N :=
  quartic_of_needed_and_mean hΔ hD (fun δ h => needed_of_kumchev (hkum δ h)) hm

end
end KawadaWooley.QuarticKumchev
end
