import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.IntegratedGoodMajor
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AnalyticErrorScales
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenCandidates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter
namespace SignedArcs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem eventual_good_major_error_budget
    (P c A B C D J ε : ℝ) (hP : 0<P) (hc : 0<c)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D) (hJ : 0≤J) (hε : 0<ε) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ K : ℝ,
      Real.exp ((Real.log X)^(1/5:ℝ)/2)≤K →
      K≤Real.exp ((Real.log X)^(1/5:ℝ)) →
      let Q := frozenQ X
      let U := max (7*Real.sqrt X) (P*X*Real.exp (-c*Real.sqrt (Real.log (Real.sqrt X))))
      let E := smoothPageError X K U A B
      let H := 32*Real.exp 1*(⌊K^(1/4:ℝ)⌋₊:ℝ)^(-(1/2:ℝ)) + 34*Real.exp 1/(K-1)
      3≤K^(3/20:ℝ) ∧
      2*(E*(2*(X*C)+E)*(4*K^2/X))+
        X*((68*Real.exp 1)*(D/Real.sqrt K+D/(Q:ℝ))+H*(D+J)) ≤
        ε*X/(Real.log (Real.log X))^k := by
  let a := c/2
  let Z := A+4*Real.pi*B
  let G := Z*(2*max 7 P+7)+1
  let G₁ := 8*G*(2*C+1)
  let G₂ := (68*Real.exp 1)*D+132*Real.exp 1*(D+J)
  let G₃ := 2*(68*Real.exp 1)*D
  have ha : 0<a := by dsimp [a]; positivity
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hG : 0<G := by have : 0≤max 7 P := (by norm_num : (0:ℝ)≤7).trans (le_max_left ..); dsimp [G]; positivity
  have hG₁ : 0<G₁ := by dsimp [G₁]; positivity
  have hG₂ : 0≤G₂ := by dsimp [G₂]; positivity
  have hG₃ : 0≤G₃ := by dsimp [G₃]; positivity
  have hquarter := eventually_stretched_exp_lt_power (1/2) a (1/4) 1
    (by norm_num) (by norm_num) (by norm_num)
  have hlogquarter := Real.tendsto_log_atTop.eventually
    (eventual_power_le_stretched_exp 1 1 (1/4) 1 (by norm_num) (by norm_num) (by norm_num))
  have hlarge := (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp
    Real.tendsto_log_atTop).const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  have hminK := (Real.tendsto_exp_atTop.comp hlarge).eventually_ge_atTop (Real.exp 16)
  have hEs := Real.tendsto_log_atTop.eventually
    (eventual_exp_dominates_mixed_cutoff G a 2 0 1 hG ha (by norm_num))
  have hEbudget := Real.tendsto_log_atTop.eventually
    (eventual_exp_dominates_mixed_cutoff G₁ a 4 (k:ℝ) (ε/3) hG₁ ha (by positivity))
  have hKbudget := Real.tendsto_log_atTop.eventually
    (eventual_power_le_stretched_exp k (1/5) (1/16) ((G₂+1)/(ε/3))
      (by norm_num) (by norm_num) (by positivity))
  have hQbudget := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1000)).def
      (show 0<(ε/3)/(G₃+1) by positivity))
  filter_upwards [eventually_ge_atTop (4:ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1,
    hquarter,hlogquarter,hminK,hEs,hEbudget,hKbudget,hQbudget,
    eventual_nat_floor_log_power_lower 1000 (by decide)] with
    X hX hLX hquarter hlogquarter hminK hEs hEbudget hKbudget hQbudget hQ
  intro K hKlo hKhi
  let L := Real.log X
  change 1<L at hLX
  let q := frozenQ X
  let u := max (7*Real.sqrt X) (P*X*Real.exp (-c*Real.sqrt (Real.log (Real.sqrt X))))
  let e := smoothPageError X K u A B
  let R := ⌊K^(1/4:ℝ)⌋₊
  let H := 32*Real.exp 1*(R:ℝ)^(-(1/2:ℝ)) + 34*Real.exp 1/(K-1)
  let W := (Real.log L)^k
  have hW : 0<W := pow_pos (Real.log_pos hLX) _
  have hWup : W≤L^k := pow_le_pow_left₀ (Real.log_pos hLX).le (Real.log_le_self (by linarith)) _
  have hX0 : 0<X := by linarith
  have hXL : 1≤X := by linarith
  have hL0 : 0<L := by linarith
  have hKbig : Real.exp 16≤K := by
    apply le_trans _ hKlo
    simpa [Function.comp_def, div_eq_mul_inv,mul_comm] using hminK
  have hKlog : 16≤Real.log K := by
    apply (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hKbig)).2 hKbig
  have hK2 : 2≤K := (show (2:ℝ)≤Real.exp 16 by linarith [Real.add_one_le_exp (16:ℝ)]).trans hKbig
  have hK0 : 0<K := by linarith
  have hK1 : 1≤K := by linarith
  have hK3 : 3≤K^(3/20:ℝ) := by
    rw [Real.rpow_def_of_pos hK0]
    linarith only [Real.add_one_le_exp (Real.log K*(3/20:ℝ)),hKlog]
  have hlogXX : Real.log (Real.sqrt X)=L/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hX0]; unfold L; ring
  have hsqrtlog : Real.sqrt L/2≤Real.sqrt (Real.log (Real.sqrt X)) := by
    rw [hlogXX,Real.sqrt_div hL0.le]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  let F := Real.exp (-a*Real.sqrt L)
  have hF : 0<F := Real.exp_pos _
  have hFX : Real.sqrt X*L≤X*F := by
    have hx : X^(1/4:ℝ)*X^(1/4:ℝ)=Real.sqrt X := by
      rw [← Real.rpow_add hX0,Real.sqrt_eq_rpow]; norm_num
    have hh₁ : Real.exp (a*Real.sqrt L)≤X^(1/4:ℝ) := by
      simpa only [one_mul,← Real.sqrt_eq_rpow, L] using hquarter.le
    have hh₂ : L≤X^(1/4:ℝ) := by
      rw [show X^(1/4:ℝ)=Real.exp ((1/4:ℝ)*L) by rw [Real.rpow_def_of_pos hX0,mul_comm]]
      simpa only [Real.rpow_one,one_mul,L] using hlogquarter.le
    have hh := mul_le_mul hh₂ hh₁ (Real.exp_pos _).le (by positivity)
    rw [hx] at hh
    have hfin := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh hF.le) (Real.sqrt_nonneg X)
    rw [mul_assoc L,show Real.exp (a*Real.sqrt L)*F=1 by
      dsimp [F]; rw [← Real.exp_add]; ring_nf; simp] at hfin
    rw [mul_one,← mul_assoc,Real.mul_self_sqrt hX0.le] at hfin
    exact hfin
  have hXFs : Real.sqrt X≤X*F :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) hLX.le).trans hFX
  have hU : u≤max 7 P*(X*F) := by
    apply max_le
    · exact (mul_le_mul_of_nonneg_left hXFs (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · have h := Real.exp_le_exp.mpr (show -c*Real.sqrt (Real.log (Real.sqrt X)) ≤ -a*Real.sqrt L by
        dsimp [a]; nlinarith only [mul_le_mul_of_nonpos_left hsqrtlog (show -c≤0 by linarith)])
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤P*X)).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hLXF : L≤X*F := (le_mul_of_one_le_left hL0.le
    (Real.one_le_sqrt.mpr hXL)).trans hFX
  have h1XF : 1≤X*F := hLX.le.trans hLXF
  have hEnn : 0≤e := by
    have hu : 0≤u := le_trans (by positivity : 0≤7*Real.sqrt X) (le_max_left ..)
    dsimp [e,smoothPageError]; positivity
  have heU : e≤G*X*K^2*F := by
    unfold e smoothPageError
    have hu₀ := mul_le_mul_of_nonneg_right hU (by norm_num : (0:ℝ)≤2)
    have hm := mul_le_mul_of_nonneg_right (show 0≤Z*K^2 by positivity)
      (show 0≤X*F by positivity)
    have hprod : 2*u+4*Real.log X+2*Real.sqrt X*Real.log X+1 ≤ (2*max 7 P+7)*(X*F) := by
      change 2*u+4*L+2*Real.sqrt X*L+1≤_
      nlinarith only [hu₀,hLXF,hFX,h1XF]
    have he₀ := mul_le_mul_of_nonneg_left hprod (show 0≤Z*K^2 by positivity)
    have hpos : 0≤X*K^2*F := by positivity
    dsimp [G]
    nlinarith only [he₀,hpos]
  have hKpow (j : ℕ) : K^j≤Real.exp ((j:ℝ)*L^(1/5:ℝ)) := by
    have hh := pow_le_pow_left₀ hK0.le hKhi j
    simpa only [← Real.exp_nat_mul,L] using hh
  have heX : e≤X := by
    have hh : G*K^2*F<1 := by
      calc _ ≤ G*Real.exp ((2:ℝ)*L^(1/5:ℝ))*F :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using hKpow 2) hG.le) hF.le
        _ < _ := by
          rw [mul_assoc,← Real.exp_add]
          simpa only [Real.rpow_zero,mul_one,sub_eq_add_neg,neg_mul,L,F] using hEs
    have h := mul_le_mul_of_nonneg_right hh.le hX0.le
    nlinarith only [heU,h]
  have hEterm : 2*(e*(2*(X*C)+e)*(4*K^2/X))≤ε/3*X/W := by
    have hh : G₁*K^4*F*W<ε/3 := by
      calc _ ≤ G₁*Real.exp ((4:ℝ)*L^(1/5:ℝ))*F*L^k := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right
                 (mul_le_mul_of_nonneg_left (by simpa using hKpow 4) hG₁.le) hF.le
            · exact hWup
            · exact hW.le
            · positivity
        _ < _ := by
          rw [show G₁*Real.exp ((4:ℝ)*L^(1/5:ℝ))*F*L^k =
            G₁*L^k*(Real.exp (4*L^(1/5:ℝ))*F) by ring]
          rw [← Real.exp_add]
          simpa only [Real.rpow_natCast,sub_eq_add_neg,neg_mul,L,F] using hEbudget
    have heT : 2*(e*(2*(X*C)+e)*(4*K^2/X))≤G₁*X*K^4*F := by
      calc _ ≤ 2*((G*X*K^2*F)*(2*(X*C)+X)*(4*K^2/X)) := by
              have hb₀ : 0≤2*(X*C)+e := by positivity
              have hb₁ : 0≤G*X*K^2*F := by positivity
              have h := mul_le_mul heU (add_le_add_right heX _) hb₀ hb₁
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (by norm_num)
           _ = _ := by dsimp [G₁]; field_simp <;> ring
    apply heT.trans
    apply (le_div_iff₀ hW).2
    nlinarith only [mul_le_mul_of_nonneg_right hh.le hX0.le]
  have hkhalf : K^(-(1/8:ℝ)) ≤ Real.exp (-(1/16:ℝ)*L^(1/5:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hKlo
      (by norm_num : (-(1/8:ℝ))≤0)
    rw [← Real.exp_mul] at h
    convert h using 2 <;> ring
  have hH : H≤132*Real.exp 1*K^(-(1/8:ℝ)) := by
    have hR₂ : 2≤K^(1/4:ℝ) := by
      rw [Real.rpow_def_of_pos hK0]
      linarith only [Real.add_one_le_exp (Real.log K*(1/4:ℝ)),hKlog]
    have hf : K^(1/4:ℝ)/2 ≤ (R:ℝ) := by
      have ht := Nat.lt_floor_add_one (K^(1/4:ℝ))
      change K^(1/4:ℝ)<(R:ℝ)+1 at ht
      linarith only [hR₂,ht]
    have hR : (R:ℝ)^(-(1/2:ℝ))≤2*K^(-(1/8:ℝ)) := by
      have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0<K^(1/4:ℝ)/2) hf
        (by norm_num : (-(1/2:ℝ))≤0)
      rw [Real.div_rpow (by positivity : 0≤K^(1/4:ℝ)) (by norm_num : (0:ℝ)≤2),← Real.rpow_mul hK0.le] at hl
      norm_num only [show (1/4:ℝ)*(-(1/2))= -(1/8) by norm_num] at hl
      apply hl.trans
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
      have hh : (2:ℝ)^(1/2:ℝ)≤2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
          (by norm_num : (1/2:ℝ)≤1)
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hKinv : 1/(K-1)≤2*K^(-(1/8:ℝ)) := by
      have hh : 1/(K-1)≤2/K := (div_le_div_iff₀ (by linarith) hK0).2 (by linarith)
      refine hh.trans ?_
      rw [div_eq_mul_inv,← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (-1:ℝ)≤ -(1/8))) (by norm_num)
    dsimp [H]
    rw [div_eq_mul_one_div (34*Real.exp 1)]
    have h₁ := mul_le_mul_of_nonneg_left hR (by positivity : 0≤32*Real.exp 1)
    have h₂ := mul_le_mul_of_nonneg_left hKinv (by positivity : 0≤34*Real.exp 1)
    nlinarith only [h₁,h₂]
  have hroot : D/Real.sqrt K≤D*K^(-(1/8:ℝ)) := by
    rw [div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_neg hK0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (-(1/2:ℝ))≤ -(1/8))) hD
  have hKterm : X*((68*Real.exp 1)*(D/Real.sqrt K)+H*(D+J))≤(ε/3)*X/W := by
    have hh : G₂*K^(-(1/8:ℝ))*W<ε/3 := by
      have hS : (G₂+1)*L^k < (ε/3)*Real.exp ((1/16:ℝ)*L^(1/5:ℝ)) := by
        have hh : (G₂+1)*L^k/(ε/3)<Real.exp ((1/16:ℝ)*L^(1/5:ℝ)) := by
          simpa only [Real.rpow_natCast, L,← mul_div_right_comm] using hKbudget
        simpa only [mul_comm (ε/3)] using (div_lt_iff₀ (by positivity : 0<ε/3)).1 hh
      have hG₀ : G₂*W ≤ (G₂+1)*L^k := mul_le_mul (by linarith) hWup hW.le (by linarith)
      have he := mul_lt_mul_of_pos_right (hG₀.trans_lt hS)
        (Real.exp_pos (-(1/16:ℝ)*L^(1/5:ℝ)))
      rw [mul_assoc (ε/3),← Real.exp_add,show (1/16:ℝ)*L^(1/5:ℝ)+(-(1/16:ℝ))*L^(1/5:ℝ)=0 by ring,
        Real.exp_zero,mul_one] at he
      calc _ = (G₂*W)*K^(-(1/8:ℝ)) := by ring
           _ ≤ (G₂*W)*Real.exp (-(1/16:ℝ)*L^(1/5:ℝ)) := mul_le_mul_of_nonneg_left hkhalf (by positivity)
           _ < _ := by simpa only [mul_assoc] using he
    apply (le_div_iff₀ hW).2
    have ha₁ := mul_le_mul_of_nonneg_left hroot (by positivity : 0≤68*Real.exp 1)
    have ha₂ := mul_le_mul_of_nonneg_right hH (by positivity : 0≤D+J)
    have hsum := add_le_add ha₁ ha₂
    have hc' : (68*Real.exp 1)*(D/Real.sqrt K)+H*(D+J)≤G₂*K^(-(1/8:ℝ)) :=
      hsum.trans_eq (by dsimp [G₂]; ring)
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hX0.le) hW.le
    nlinarith only [hx,mul_le_mul_of_nonneg_right hh.le hX0.le]
  have hQterm : X*((68*Real.exp 1)*(D/(q:ℝ)))≤(ε/3)*X/W := by
    have hq : L^1000/2≤(q:ℝ) := hQ.1
    have hq0 : 0<(q:ℝ) := (by positivity : 0<L^1000/2).trans_le hq
    have hqq := div_le_div_of_nonneg_left hD (show 0<L^1000/2 by positivity) hq
    have hr : (68*Real.exp 1)*(D/(q:ℝ))≤G₃/L^1000 := by
      apply (mul_le_mul_of_nonneg_left hqq (by positivity : 0≤68*Real.exp 1)).trans_eq
      dsimp [G₃]; ring
    have hQlog : W ≤ ((ε/3)/(G₃+1))*L^1000 := by
      have hp : 0≤Real.log L := (Real.log_pos hLX).le
      simpa only [Real.rpow_natCast, Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hp _),
        Real.norm_of_nonneg (pow_nonneg hL0.le _), L,W] using hQbudget
    have hh : G₃/L^1000*W≤ε/3 := by
      have he := mul_le_mul_of_nonneg_left hQlog (div_nonneg hG₃ (by positivity : 0≤L^1000))
      have hm : G₃/L^1000*((ε/3)/(G₃+1)*L^1000) ≤ ε/3 := by
        have hEq : G₃/L^1000*((ε/3)/(G₃+1)*L^1000)=(ε/3)*(G₃/(G₃+1)) := by
          field_simp [pow_ne_zero 1000 hL0.ne']
          <;> ring
        rw [hEq]
        have h1 : G₃/(G₃+1)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
      exact he.trans hm
    apply (le_div_iff₀ hW).2
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hX0.le) hW.le
    nlinarith only [hx,mul_le_mul_of_nonneg_right hh hX0.le]
  refine ⟨hK3,?_⟩
  change 2*(e*(2*(X*C)+e)*(4*K^2/X))+X*((68*Real.exp 1)*(D/Real.sqrt K+D/(q:ℝ))+H*(D+J)) ≤ ε*X/W
  calc
    _ = (2*(e*(2*(X*C)+e)*(4*K^2/X)))+
        (X*((68*Real.exp 1)*(D/Real.sqrt K)+H*(D+J)))+
        X*((68*Real.exp 1)*(D/(q:ℝ))) := by ring
    _ ≤ ε/3*X/W+ε/3*X/W+ε/3*X/W := add_le_add (add_le_add hEterm hKterm) hQterm
    _ = _ := by ring

end SignedArcs
