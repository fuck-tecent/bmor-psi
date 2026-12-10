import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ScanData

noncomputable section

namespace AnalyticTail64
open Real Finset ScanData64
open Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem znE {δ:ℝ} (h0:0 ≤ δ) (h1:δ ≤ 420/894427) :
    Real.exp (δ/2)*(1+δ^2/8) ≤ 100024/100000:=by
  have he:=Real.exp_bound' (x:=δ/2) (n:=2) (by linarith) (by linarith) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have h1':Real.exp (δ/2) ≤ 1000236/1000000:=by nlinarith [sq_nonneg δ]
  have h2':1+δ^2/8 ≤ 1000001/1000000:=by nlinarith [sq_nonneg δ]
  have hnn:0 ≤ 1+δ^2/8:=by positivity
  nlinarith [mul_le_mul h1' h2' hnn (by norm_num)]
theorem znD {δ:ℝ} (h0:0 ≤ δ) (h1:δ ≤ 420/894427) :
    Real.exp δ ≤ 100047/100000:=by
  have he:=Real.exp_bound' (x:=δ) (n:=2) h0 (by linarith) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  nlinarith [sq_nonneg δ]
theorem Y3:(693147180:ℝ)/1000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147181:ℝ)/1000000000:=by
  constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
theorem Y8:(1098612288:ℝ)/1000000000 ≤ Real.log 3 ∧
    Real.log 3 ≤ (1098612289:ℝ)/1000000000:=by
  constructor <;> linarith only [Real.log_three_gt_d9,Real.log_three_lt_d9]
theorem Y5:(1609437912:ℝ)/1000000000 ≤ Real.log 5 ∧
    Real.log 5 ≤ (1609437913:ℝ)/1000000000:=by
  constructor <;> linarith only [Real.log_five_gt_d9,Real.log_five_lt_d9]
theorem Zi {r s:ℝ} (hr:0 < r) (hs:0 < s) :
    1 - s/r ≤ Real.log r - Real.log s ∧ Real.log r - Real.log s ≤ r/s - 1:=by
  rw [← Real.log_div hr.ne' hs.ne']
  constructor
  · have h:=Real.log_le_sub_one_of_pos (div_pos hs hr)
    rw [Real.log_div hs.ne' hr.ne',← neg_sub,← Real.log_div hr.ne' hs.ne'] at h
    linarith
  · exact Real.log_le_sub_one_of_pos (div_pos hr hs)
theorem Zj (a b c:ℤ) (s:ℝ)
    (hs:s = (2:ℝ)^a*(3:ℝ)^b*(5:ℝ)^c) :
    Real.log s = (a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3+(c:ℝ)*Real.log 5:=by
  rw [hs,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_zpow,Real.log_zpow,Real.log_zpow]
theorem QN:(3141592:ℝ)/1000000 < Real.pi ∧
    Real.pi < (3141593:ℝ)/1000000:=by
  constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
theorem zrG (n d a:ℕ) :
    psiAP (n:ℝ) d a = ∑ m ∈ Finset.range (n+1) with m % d = a % d,ArithmeticFunction.vonMangoldt m:=by
  unfold psiAP
  rw [Nat.floor_natCast]
  refine Finset.sum_subset ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range] at hm ⊢
    exact ⟨by omega,hm.2⟩
  · intro m hm hnot
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range] at hm hnot
    have hm0:m = 0:=by
      by_contra h
      exact hnot ⟨⟨by omega,by omega⟩,hm.2⟩
    subst hm0
    simp
theorem zrF (Pn:GRHHyp) {q:ℕ} [NeZero q] (hq2:2 ≤ q)
    (χq:DirichletCharacter ℂ q) (hχq:χq.IsPrimitive) {x y δ:ℝ}
    (hx:340000 ≤ x) (hq_lt:(q:ℝ) < Real.sqrt x)
    (hδ_lo:2/Real.sqrt x ≤ δ) (hδ18:δ ≤ 1/18)
    (hy_lo:x*Real.exp (-δ) ≤ y) (hy_hi:y ≤ x*Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)‖ ≤
      Real.sqrt y*(1+δ^2/8) *
        ((1/Real.pi)*((Real.log (2/δ))^2/2+Real.log (q:ℝ)*Real.log (2/δ)) -
          0.416*Real.log (2/δ)+1.922*Real.log (q:ℝ)+11.232) +
      ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012 +
        5*(Real.log x+2*δ)):=by
  have hx0:0 < x:=by linarith only [hx]
  have hδ0:0 < δ:=lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12:δ ≤ 1/2:=hδ18.trans (by norm_num)
  have Ek:36 ≤ 2/δ:=by rw [le_div_iff₀ hδ0]; linarith only [hδ18]
  have hy_pos:0 < y:=lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg:1 - δ ≤ Real.exp (-δ):=by linarith only [Real.add_one_le_exp (-δ)]
  have hy2:2 ≤ y:=by
    have:17/18 ≤ Real.exp (-δ):=by linarith only [hexp_neg,hδ18]
    nlinarith only [this,hy_lo,hx]
  have hq_mod4:q % 4 ≠ 2:=by
    intro Ye
    have hq3:3 ≤ q:=by
      by_contra hlt
      have hq2':q = 2:=by omega
      subst hq2'
      have h1:χq = 1:=by
        ext u
        have hu:(u:ZMod 2) = 1:=by
          have hmul:(u:ZMod 2)*u.inv = 1:=u.val_inv
          have hval:=ZMod.val_lt (u:ZMod 2)
          have hcases:(u:ZMod 2) = 0 ∨ (u:ZMod 2) = 1:=by
            have h01:(u:ZMod 2).val = 0 ∨ (u:ZMod 2).val = 1:=by omega
            rcases h01 with h0 | h1'
            · left; exact (ZMod.val_eq_zero _).mp h0
            · right; rw [← ZMod.natCast_zmod_val (u:ZMod 2),h1']; rfl
          rcases hcases with h0 | h1'
          · rw [h0,zero_mul] at hmul; exact absurd hmul (by decide)
          · exact h1'
        rw [hu,map_one,map_one]
      have hcond1:χq.conductor = 1:=by rw [h1]; exact DirichletCharacter.conductor_one
      have hprim:χq.conductor = 2:=hχq
      omega
    have hle:=conductor_le_half_of_mod_four_eq_two hq3 Ye χq
    have hprim:χq.conductor = q:=hχq
    omega
  have hqm_eq:qmaxNat q = q:=by unfold qmaxNat; simp [hq_mod4]
  let T:ℝ:=x^2
  have hT2:2 ≤ T:=by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z,ziR,zpX⟩:=smoothed_explicit_sharp Pn hq2 le_rfl χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub:Real.log y+δ - 1/8 ≤ Real.log x+2*δ:=by
    have:Real.log y ≤ Real.log x+δ:=by
      calc Real.log y ≤ Real.log (x*Real.exp δ):=Real.log_le_log hy_pos hy_hi
        _ = Real.log x+δ:=by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith only [this,hδ0]
  have hlow_ub:=zeroSum_bound_8 hq2
  have hq_le_x:(q:ℝ) ≤ x:=by
    have hsx_le_x:Real.sqrt x ≤ x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only [hx]⟩
    linarith only [hq_lt,hsx_le_x]
  have hgm_tail:=primitiveCharacter_gm_tail (by omega:1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U:=2/δ
  have zpM:U ≤ Real.sqrt x:=by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have:=(div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT:U ≤ T:=by
    have hsx_le_x:Real.sqrt x ≤ x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only [hx]⟩
    have hx_le_T:x ≤ T:=by dsimp [T]; nlinarith only [hx]
    exact zpM.trans (hsx_le_x.trans hx_le_T)
  let w:ℂ → ℝ:=fun z =>
    ‖((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z‖
  have hre_Z:∀ ρ ∈ Z,ρ.re = 1/2:=fun ρ hρ =>by
    rcases (ziR ρ).mp hρ with ⟨h0,h1,_,JD⟩
    exact GoldbachR581.Triangular.re_eq_half_of_grh Pn hχq h0 h1 JD
  have hw_eq:∀ ρ ∈ Z,w ρ =
      Real.sqrt y*((analyticOrderNatAt χq.LFunction ρ:ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖):=by
    intro ρ hρ
    have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz]; ring
  let w0:ℂ → ℝ:=fun ρ =>(analyticOrderNatAt χq.LFunction ρ:ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1:∀ ρ ∈ Z,|ρ.im| ≤ 2 →
      w0 ρ ≤ (1+δ^2/32)*(2*(analyticOrderNatAt χq.LFunction ρ:ℝ)):=by
    intro ρ hρ _
    have hre:=hre_Z ρ hρ
    have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm:=half_le_norm_of_re_eq_half hre
    have hinv:1 / ‖ρ‖ ≤ 2:=by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ:ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1 / ‖ρ‖)):=by ring
      _ ≤ (1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)*2):=by gcongr
      _ = (1+δ^2/32)*(2*(analyticOrderNatAt χq.LFunction ρ:ℝ)):=by ring
  have hw2:∀ ρ ∈ Z,2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ) / |ρ.im|):=by
    intro ρ hρ h2 _
    have hre:=hre_Z ρ hρ
    have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm:|ρ.im| ≤ ‖ρ‖:=Complex.abs_im_le_norm ρ
    have hinv:1 / ‖ρ‖ ≤ 1 / |ρ.im|:=one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ:ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1 / ‖ρ‖)):=by ring
      _ ≤ (1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1 / |ρ.im|)):=by gcongr
      _ = (1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ) / |ρ.im|):=by ring
  have hw3:∀ ρ ∈ Z,U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ) / |ρ.im| ^ 3):=by
    intro ρ hρ hU' _
    have hre:=hre_Z ρ hρ
    have him:0 < |ρ.im|:=by linarith only [hU',Ek]
    have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm:|ρ.im| ≤ ‖ρ‖:=Complex.abs_im_le_norm ρ
    have zpN:4/δ^2 = U^2:=by dsimp [U]; ring
    have h_ub:4*(1+δ^2/8)/(δ^2 * ‖ρ‖ ^ 2) ≤ (1+δ^2/8)*U^2 / |ρ.im| ^ 2:=by
      have h1:4*(1+δ^2/8)/(δ^2 * ‖ρ‖ ^ 2) = (1+δ^2/8)*U^2 / ‖ρ‖ ^ 2:=by rw [← zpN]; ring
      rw [h1]; gcongr
    have hm':‖mellinKernel δ ρ‖ ≤ (1+δ^2/8)*U^2 / |ρ.im| ^ 2:=hm.trans h_ub
    have hinv:1 / ‖ρ‖ ≤ 1 / |ρ.im|:=one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ:ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖)*(analyticOrderNatAt χq.LFunction ρ:ℝ):=by ring
      _ ≤ ((1+δ^2/8)*U^2 / |ρ.im| ^ 2)*(1 / |ρ.im|)*(analyticOrderNatAt χq.LFunction ρ:ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ) / |ρ.im| ^ 3):=by ring
  have zo7:1+δ^2/32 ≤ 1+δ^2/8:=by linarith only [sq_nonneg δ]
  have hzsum:=zero_sum_weight_bound hq2 le_rfl χq hχq (U:=U) (T:=T)
    (Cm:=1+δ^2/32) (Ct:=1+δ^2/8) (by linarith only [Ek]) hUT (by positivity) zo7 Z ziR w0 hw1 hw2 hw3
  have hztail:=primitiveCharacter_zero_tail (d:=q) (by rw [hqm_eq]; omega) (by rw [hqm_eq]) hx hq_lt hδ0 hδ_lo
  have hzs_ub:=primitiveCharacter_zero_sum_le (q:=q) (d:=q) hq2 (by rw [hqm_eq]) (by rw [hqm_eq]; exact hq2) hδ0 Ek (by positivity) hztail
  rw [hqm_eq] at hzs_ub
  have hzero_le:‖∑ z ∈ Z,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z‖ ≤
      Real.sqrt y*(1+δ^2/8) *
        ((1/Real.pi)*((Real.log (2/δ))^2/2+Real.log (q:ℝ)*Real.log (2/δ)) -
          0.416*Real.log (2/δ)+1.922*Real.log (q:ℝ)+11.232):=by
    calc ‖∑ z ∈ Z,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z‖
        ≤ ∑ z ∈ Z,w z:=norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z,w0 z:=by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ =>hw_eq ρ hρ
      _ ≤ Real.sqrt y*((1+δ^2/32)*zeroSumPart12 q U+(1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q T/T^3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y*((1+δ^2/8)*((1/Real.pi)*((Real.log U)^2/2+Real.log (q:ℝ)*Real.log U) -
            0.416*Real.log U+1.922*Real.log (q:ℝ)+11.232)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _:=by ring
  let S_prim:=∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
    ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)
  let Zs:=∑ z ∈ Z,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z
  calc ‖S_prim‖
      = ‖(S_prim+Zs) - Zs‖:=by congr 1; ring
    _ ≤ ‖S_prim+Zs‖ + ‖Zs‖:=norm_sub_le _ _
    _ ≤ (0.002+((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.01+5*(Real.log x+2*δ))) +
          Real.sqrt y*(1+δ^2/8) *
            ((1/Real.pi)*((Real.log (2/δ))^2/2+Real.log (q:ℝ)*Real.log (2/δ)) -
              0.416*Real.log (2/δ)+1.922*Real.log (q:ℝ)+11.232):=by
        have h2:‖S_prim+Zs‖ ≤ 0.002+((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.01+5*(Real.log x+2*δ)):=by
          linarith only [zpX,hgm_tail,hlow_ub,hlog_y_ub]
        linarith only [h2,hzero_le]
    _ = _:=by ring
theorem zrk (Pn:GRHHyp) {d:ℕ} [NeZero d] (hd:3 ≤ d)
    (χ:DirichletCharacter ℂ d) (hχ1:χ ≠ 1) {x y δ:ℝ}
    (hx:340000 ≤ x) (hd_lt:(d:ℝ) < Real.sqrt x)
    (hδ_lo:2/Real.sqrt x ≤ δ) (hδ18:δ ≤ 1/18)
    (hy_lo:x*Real.exp (-δ) ≤ y) (hy_hi:y ≤ x*Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤
      Real.sqrt y*(1+δ^2/8) *
        ((1/Real.pi)*((Real.log (2/δ))^2/2+Real.log (χ.conductor:ℝ)*Real.log (2/δ)) -
          0.416*Real.log (2/δ)+1.922*Real.log (χ.conductor:ℝ)+11.232) +
      ((3/2:ℝ)*(2.62*Real.log (χ.conductor:ℝ)+11.78)+0.012 +
        5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ)):=by
  have hx0:0 < x:=by linarith only [hx]
  have hδ0:0 < δ:=lt_of_lt_of_le (by positivity) hδ_lo
  have hexp_neg:1 - δ ≤ Real.exp (-δ):=by linarith only [Real.add_one_le_exp (-δ)]
  have hy2:2 ≤ y:=by
    have:17/18 ≤ Real.exp (-δ):=by linarith only [hexp_neg,hδ18]
    nlinarith only [this,hy_lo,hx]
  set q:=χ.conductor
  have hq2:2 ≤ q:=two_le_conductor_of_ne_one χ hχ1
  have:NeZero q:=⟨by omega⟩
  have hq_le_d:q ≤ d:=Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
  have hq_lt:(q:ℝ) < Real.sqrt x:=lt_of_le_of_lt (by exact_mod_cast hq_le_d) hd_lt
  let χq:=χ.primitiveCharacter
  have hχq:χq.IsPrimitive:=χ.primitiveCharacter_isPrimitive
  have hagree:∀ n:ℕ,Nat.Coprime n d → χ (n:ZMod d) = χq (n:ZMod q):=fun n hn =>by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler:=smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub:(d.primeFactors.card:ℝ)*Real.log (Real.exp δ*y) ≤
      (Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ):=by
    have hcard:=card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y:Real.log (Real.exp δ*y) ≤ Real.log x+2*δ:=by
      have hle:Real.exp δ*y ≤ x*Real.exp (2*δ):=by
        calc Real.exp δ*y ≤ Real.exp δ*(x*Real.exp δ):=mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x*(Real.exp δ*Real.exp δ):=by ring
          _ = x*Real.exp (2*δ):=by rw [← Real.exp_add,two_mul]
      calc Real.log (Real.exp δ*y) ≤ Real.log (x*Real.exp (2*δ)):=Real.log_le_log (by positivity) hle
        _ = Real.log x+2*δ:=by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
    have hlog_nn:0 ≤ Real.log (Real.exp δ*y):=Real.log_nonneg (by
      have:1 ≤ Real.exp δ:=Real.one_le_exp hδ0.le
      nlinarith only [this,hy2])
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega:1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim:=zrF Pn hq2 χq hχq hx hq_lt hδ_lo hδ18 hy_lo hy_hi
  let S_χ:=∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)
  let S_prim:=∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)
  have htri:‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖:=by
    calc ‖S_χ‖ = ‖(S_χ - S_prim)+S_prim‖:=by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖:=norm_add_le _ _
  have h1:‖S_χ - S_prim‖ ≤ (Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ):=heuler.trans heuler_ub
  linarith only [htri,h1,hprim]
theorem zmr {d m:ℕ} [NeZero d] [NeZero m] (hm:m ∣ d) :
    (Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ.conductor ∣ m)).card = m.totient:=by
  classical
  have himg:Finset.univ.image (DirichletCharacter.changeLevel (R:=ℂ) hm) =
      Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ.conductor ∣ m):=by
    ext χ
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨ψ,rfl⟩
      rw [DirichletCharacter.conductor_changeLevel ψ hm]
      exact DirichletCharacter.conductor_dvd_level ψ
    · intro hdvd
      have hft:χ.FactorsThrough m:=(DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hm).mpr hdvd
      obtain ⟨_,ψ,hψ⟩:=hft
      exact ⟨ψ,hψ.symm⟩
  rw [← himg,Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm),
    Finset.card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
theorem zms {d m:ℕ} [NeZero d] [NeZero m] (hm:m ∣ d) :
    (Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>¬ χ.conductor ∣ m)).card = d.totient - m.totient:=by
  classical
  have htot:(Finset.univ:Finset (DirichletCharacter ℂ d)).card = d.totient:=by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hsp:=Finset.card_filter_add_card_filter_not (fun χ:DirichletCharacter ℂ d =>χ.conductor ∣ m) (s:=Finset.univ)
  rw [zmr hm,htot] at hsp
  omega
theorem zki (Pn:GRHHyp) {d a:ℕ} (hd:3 ≤ d) (ha:Nat.Coprime a d)
    {x y c L_avg:ℝ} (hx:340000 ≤ x) (hd_lt:(d:ℝ) < Real.sqrt x)
    (hc2:2 ≤ c) (hδ18:c/Real.sqrt x ≤ 1/18)
    (Z7:(∑ χ:DirichletCharacter ℂ d,Real.log (χ.conductor:ℝ)) ≤
      ((d.totient:ℝ) - 1)*L_avg)
    (hyl:x*Real.exp (-(c/Real.sqrt x)) ≤ y)
    (hyh:y ≤ x*Real.exp (c/Real.sqrt x)) :
    let δ:ℝ:=c/Real.sqrt x
    let p123:ℝ:=(1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
      0.416*Real.log (2/δ)+1.922*L_avg+11.232
    let extra:ℝ:=(3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
      5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ)
    let φ:ℝ:=(d.totient:ℝ)
    let S_ap:=∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else (0:ℝ)
    let S_princ:=(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) *
        (1:DirichletCharacter ℂ d) (n:ZMod d)).re
    |φ*S_ap - S_princ| ≤ (φ - 1)*(Real.sqrt y*(1+δ^2/8)*p123+extra):=by
  have:NeZero d:=⟨by omega⟩
  classical
  intro δ p123 extra φ S_ap S_princ
  have zpq:(∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),Real.log (χ.conductor:ℝ)) ≤
      (φ - 1)*L_avg:=by
    have ha':=Finset.add_sum_erase Finset.univ (fun χ:DirichletCharacter ℂ d =>Real.log (χ.conductor:ℝ)) (Finset.mem_univ 1)
    have h1c:Real.log ((1:DirichletCharacter ℂ d).conductor:ℝ) = 0:=by
      rw [DirichletCharacter.conductor_one]; simp
    have heq:Finset.univ.erase (1:DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1):=by ext χ; simp
    rw [heq] at ha'
    dsimp [φ]; linarith only [ha',h1c,Z7]
  have hx0:0 < x:=by linarith only [hx]
  have hsx_pos:0 < Real.sqrt x:=Real.sqrt_pos.mpr hx0
  have hδ0:0 < δ:=by dsimp [δ]; positivity
  have hδ_lo:2/Real.sqrt x ≤ δ:=by dsimp [δ]; gcongr
  have Ek:36 ≤ 2/δ:=by rw [le_div_iff₀ hδ0]; linarith only [hδ18]
  have hlU0:0 ≤ Real.log (2/δ):=Real.log_nonneg (by linarith only [Ek])
  have hcards:((Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1)).card:ℝ) = φ - 1:=by
    classical
    have hc1:=Finset.card_filter_add_card_filter_not (fun χ:DirichletCharacter ℂ d =>χ ≠ 1) (s:=Finset.univ)
    have heq1:(Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>¬ χ ≠ 1)) = {1}:=by ext χ; simp
    rw [heq1,Finset.card_singleton] at hc1
    have hcard_univ:(Finset.univ:Finset (DirichletCharacter ℂ d)).card = d.totient:=by
      rw [Finset.card_univ,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have Qm:((Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1)).card:ℕ)+1 = d.totient:=by
      have:=totient_ge_two_of_three_le hd; omega
    have hsubR:((Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1)).card:ℝ)+1 = φ:=by
      dsimp [φ]; exact_mod_cast Qm
    linarith only [hsubR]
  have horth:=smooth_orthogonality (d:=d) ha y δ
  have zpI:(φ*S_ap:ℝ) = ((d.totient:ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
        else 0)).re:=by
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ =>?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ:DirichletCharacter ℂ d,χ (a:ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
        ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) *
          (1:DirichletCharacter ℂ d) (n:ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),χ (a:ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d):=by
    have ha1:(1:DirichletCharacter ℂ d) (a:ZMod d)⁻¹ = 1:=by
      have hu:IsUnit (a:ZMod d)⁻¹:=by
        obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu,ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1:=Finset.add_sum_erase Finset.univ (fun χ:DirichletCharacter ℂ d =>χ (a:ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
        ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d))
      (Finset.mem_univ 1)
    have heq_f:Finset.univ.erase (1:DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1):=by ext χ; simp
    rw [← h1,ha1,one_mul,heq_f]
  have hdiff_eq:|φ*S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),χ (a:ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)).re|:=by
    rw [zpI,horth,hsplit_char,Complex.add_re]; congr 1; dsimp [S_princ]; ring
  set A_c:ℝ:=Real.sqrt y*(1+δ^2/8)*((1/Real.pi)*Real.log (2/δ)+1.922)+(3/2:ℝ)*2.62
  set B_c:ℝ:=Real.sqrt y*(1+δ^2/8)*((1/Real.pi)*((Real.log (2/δ))^2/2) - 0.416*Real.log (2/δ)+11.232) +
    ((3/2:ℝ)*11.78+0.012+5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ))
  have zoY:0 ≤ A_c:=by
    dsimp [A_c]
    have h1:0 ≤ (1/Real.pi)*Real.log (2/δ)+1.922:=by
      have:=mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le) hlU0
      linarith only [this]
    have h2:0 ≤ Real.sqrt y*(1+δ^2/8):=mul_nonneg (Real.sqrt_nonneg y) (by positivity)
    have:=mul_nonneg h2 h1
    linarith only [this]
  rw [hdiff_eq]
  calc |(∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),χ (a:ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)).re|
      ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),χ (a:ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
            ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),
          ‖χ (a:ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
            ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),
          (A_c*Real.log (χ.conductor:ℝ)+B_c):=by
        refine Finset.sum_le_sum fun χ hχ =>?_
        have hχ1:χ ≠ 1:=(Finset.mem_filter.mp hχ).2
        rw [norm_mul]
        have h1:‖χ (a:ZMod d)⁻¹‖ *
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
              ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
              ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a:ZMod d)⁻¹)
        have h2:=zrk Pn hd χ hχ1 hx hd_lt hδ_lo hδ18 hyl hyh
        have h3:Real.sqrt y*(1+δ^2/8) *
            ((1/Real.pi)*((Real.log (2/δ))^2/2+Real.log (χ.conductor:ℝ)*Real.log (2/δ)) -
              0.416*Real.log (2/δ)+1.922*Real.log (χ.conductor:ℝ)+11.232) +
            ((3/2:ℝ)*(2.62*Real.log (χ.conductor:ℝ)+11.78)+0.012 +
              5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ)) =
            A_c*Real.log (χ.conductor:ℝ)+B_c:=by dsimp [A_c,B_c]; ring
        linarith only [h1,h2,h3]
    _ = A_c*(∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ d =>χ ≠ 1),Real.log (χ.conductor:ℝ)) +
          (φ - 1)*B_c:=by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hcards]
    _ ≤ A_c*((φ - 1)*L_avg)+(φ - 1)*B_c:=by
        have:=mul_le_mul_of_nonneg_left zpq zoY
        linarith only [this]
    _ = (φ - 1)*(Real.sqrt y*(1+δ^2/8)*p123+extra):=by
        dsimp [A_c,B_c,p123,extra]; ring
theorem zrv (Pn:GRHHyp) {d a:ℕ} (hd:3 ≤ d) (ha:Nat.Coprime a d)
    {x c L_avg:ℝ} (hx:340000 ≤ x) (hd_lt:(d:ℝ) < Real.sqrt x)
    (hc2:2 ≤ c) (hδ18:c/Real.sqrt x ≤ 1/18) (Eg:0 ≤ L_avg)
    (Z7:(∑ χ:DirichletCharacter ℂ d,Real.log (χ.conductor:ℝ)) ≤
      ((d.totient:ℝ) - 1)*L_avg) :
    let δ:ℝ:=c/Real.sqrt x
    let p123:ℝ:=(1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
      0.416*Real.log (2/δ)+1.922*L_avg+11.232
    let extra:ℝ:=(3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
      5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ)
    let φ:ℝ:=(d.totient:ℝ)
    let err_lo:ℝ:=((φ - 1)/φ)*((1+δ^2/8)*p123+extra/Real.sqrt x) +
      (1/φ)*(Real.log x)^2/(8*Real.pi) +
      (1/φ)*(Real.log (d:ℝ)/Real.log 2)*Real.log x/Real.sqrt x+c/φ
    let err_hi:ℝ:=((φ - 1)/φ)*(Real.exp (δ/2)*(1+δ^2/8)*p123+extra/Real.sqrt x) +
      (1/φ)*Real.exp δ*(Real.log x+2*δ)^2/(8*Real.pi) +
      (c/φ)*(1+1.2*δ)
    x/φ - Real.sqrt x*err_lo ≤ psiAP x d a ∧ psiAP x d a ≤ x/φ+Real.sqrt x*err_hi:=by
  have:NeZero d:=⟨by omega⟩
  intro δ p123 extra φ err_lo err_hi
  have hx0:0 < x:=by linarith only [hx]
  have hsx_pos:0 < Real.sqrt x:=Real.sqrt_pos.mpr hx0
  have hφ2:(2:ℝ) ≤ φ:=by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos:0 < φ:=by linarith only [hφ2]
  have hδ0:0 < δ:=by dsimp [δ]; positivity
  have Ek:36 ≤ 2/δ:=by rw [le_div_iff₀ hδ0]; linarith only [hδ18]
  have hlU0:0 ≤ Real.log (2/δ):=Real.log_nonneg (by linarith only [Ek])
  have hp123_pos:0 ≤ (1+δ^2/8)*p123:=by
    have hp_nn:0 ≤ p123:=by
      dsimp [p123]
      have hpi4:Real.pi ≤ 4:=Real.pi_lt_d4.le.trans (by norm_num)
      have hinv4:(1/4:ℝ) ≤ 1/Real.pi:=one_div_le_one_div_of_le Real.pi_pos hpi4
      have hquad:(Real.log (2/δ))^2/8 ≤ (1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)):=by
        have h1:(Real.log (2/δ))^2/2 ≤ (Real.log (2/δ))^2/2+L_avg*Real.log (2/δ):=by
          linarith only [mul_nonneg Eg hlU0]
        calc (Real.log (2/δ))^2/8 = (1/4:ℝ)*((Real.log (2/δ))^2/2):=by ring
          _ ≤ (1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) :=
              mul_le_mul hinv4 h1 (by positivity) (by positivity)
      have hlin_u:0 ≤ (Real.log (2/δ))^2/8 - 0.416*Real.log (2/δ)+11.232:=by
        have:0 ≤ (Real.log (2/δ) - 1.664)^2:=sq_nonneg _; linarith only [this]
      linarith only [hquad,hlin_u,Eg]
    positivity
  constructor
  ·
    have hsw_lo:=(smoothPhi_ap_sandwich (by linarith only [hx]:2 ≤ x) hδ0 d a).1
    have hx_ge100:(300000:ℝ) ≤ x*Real.exp (-2*δ):=by
      have h1:1 - 2*δ ≤ Real.exp (-2*δ):=by linarith only [Real.add_one_le_exp (-2*δ)]
      nlinarith only [h1,hδ0,hδ18,hx]
    obtain ⟨y,hy_def⟩:∃ y:ℝ,y = x*Real.exp (-δ):=⟨_,rfl⟩
    have hy_pos:0 < y:=by rw [hy_def]; positivity
    have hyl:x*Real.exp (-δ) ≤ y:=hy_def.symm.le
    have hyh:y ≤ x*Real.exp δ:=by rw [hy_def]; gcongr; linarith only [hδ0]
    have hsy_sq:Real.sqrt y = Real.sqrt x*Real.exp (-δ/2):=by
      rw [hy_def,Real.sqrt_mul hx0.le]; congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    have hsy_le:Real.sqrt y ≤ Real.sqrt x:=by
      rw [hsy_sq]; exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
    have ho_raw:=zki Pn hd ha hx hd_lt hc2 hδ18 Z7 hyl hyh
    have ho:-((φ - 1)*(Real.sqrt y*(1+δ^2/8)*p123+extra)) ≤
        φ*(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else (0:ℝ)) -
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) *
            (1:DirichletCharacter ℂ d) (n:ZMod d)).re:=(abs_le.mp ho_raw).1
    have hylo:73.2 ≤ y*Real.exp (-δ):=by
      have:y*Real.exp (-δ) = x*Real.exp (-2*δ):=by rw [hy_def,mul_assoc,← Real.exp_add]; ring_nf
      linarith only [this,hx_ge100]
    have hprinc:=(smooth_principal_avg_bounds Pn hd hylo hδ0).1
    have hyexp_x:y*Real.exp δ = x:=by
      rw [hy_def,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    have hlog_ey:Real.log (Real.exp δ*y) = Real.log x:=by rw [mul_comm,hyexp_x]
    conv at hprinc =>lhs; rw [hyexp_x,hlog_ey]
    have hsinh1:1 ≤ ((Real.exp (δ/2) - Real.exp (-(δ/2)))/δ)^2:=by
      have heq:(Real.exp (δ/2) - Real.exp (-(δ/2)))/δ =
          (Real.exp (δ/2) - Real.exp (-(δ/2)))/(2*(δ/2)):=by ring
      rw [heq]; exact sinh_div_sq_ge_one (by positivity)
    have hmain_lo:y ≤ y*((Real.exp (δ/2) - Real.exp (-(δ/2)))/δ)^2 :=
      le_mul_of_one_le_right hy_pos.le hsinh1
    have hx_sub_y:x - y ≤ Real.sqrt x*c:=by
      have h1:1 - Real.exp (-δ) ≤ δ:=one_sub_exp_neg_le_of_nonneg
      calc x - y = x*(1 - Real.exp (-δ)):=by rw [hy_def]; ring
        _ ≤ x*δ:=mul_le_mul_of_nonneg_left h1 hx0.le
        _ = (Real.sqrt x*Real.sqrt x)*(c/Real.sqrt x):=by rw [Real.mul_self_sqrt hx0.le]
        _ = Real.sqrt x*c:=by field_simp [hsx_pos.ne']
    have hcard_le:(d.primeFactors.card:ℝ)*Real.log x ≤ (Real.log (d:ℝ)/Real.log 2)*Real.log x :=
      mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega)) (Real.log_nonneg (by linarith only [hx]))
    have hnonp_le:Real.sqrt y*(1+δ^2/8)*p123 ≤ Real.sqrt x*(1+δ^2/8)*p123:=by
      calc Real.sqrt y*(1+δ^2/8)*p123 = Real.sqrt y*((1+δ^2/8)*p123):=by ring
        _ ≤ Real.sqrt x*((1+δ^2/8)*p123):=mul_le_mul_of_nonneg_right hsy_le hp123_pos
        _ = Real.sqrt x*(1+δ^2/8)*p123:=by ring
    have hsw':(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
        if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else (0:ℝ)) ≤ psiAP x d a:=by
      simpa only [← hy_def] using hsw_lo
    have hmul_phi:=mul_le_mul_of_nonneg_left hsw' hφpos.le
    have hnonp_mul:(φ - 1)*(Real.sqrt y*(1+δ^2/8)*p123+extra) ≤
        (φ - 1)*(Real.sqrt x*(1+δ^2/8)*p123+extra) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
    have h1:φ*psiAP x d a ≥ x - Real.sqrt x*(Real.log x)^2/(8*Real.pi) -
        (Real.log (d:ℝ)/Real.log 2)*Real.log x - Real.sqrt x*c -
        (φ - 1)*(Real.sqrt x*(1+δ^2/8)*p123+extra):=by
      linarith only [hmul_phi,ho,hprinc,hmain_lo,hx_sub_y,hcard_le,hnonp_mul]
    have halg:Real.sqrt x*(φ*err_lo) =
        (φ - 1)*(Real.sqrt x*(1+δ^2/8)*p123+extra) +
        Real.sqrt x*(Real.log x)^2/(8*Real.pi) +
        (Real.log (d:ℝ)/Real.log 2)*Real.log x+Real.sqrt x*c:=by
      dsimp [err_lo]; field_simp [hφpos.ne',hsx_pos.ne']
    have hcombine:x - φ*psiAP x d a ≤ Real.sqrt x*(φ*err_lo):=by linarith only [h1,halg]
    rw [sub_le_iff_le_add]
    have YW:x/φ ≤ psiAP x d a+Real.sqrt x*err_lo:=by
      refine (div_le_iff₀ hφpos).mpr ?_
      calc x = (x - φ*psiAP x d a)+φ*psiAP x d a:=by ring
        _ ≤ Real.sqrt x*(φ*err_lo)+φ*psiAP x d a:=add_le_add hcombine le_rfl
        _ = (psiAP x d a+Real.sqrt x*err_lo)*φ:=by ring
    linarith only [YW]
  ·
    have hsw_hi:=(smoothPhi_ap_sandwich (by linarith only [hx]:2 ≤ x) hδ0 d a).2
    obtain ⟨y,hy_def⟩:∃ y:ℝ,y = x*Real.exp δ:=⟨_,rfl⟩
    have hy_pos:0 < y:=by rw [hy_def]; positivity
    have hyl:x*Real.exp (-δ) ≤ y:=by rw [hy_def]; gcongr; linarith only [hδ0]
    have hyh:y ≤ x*Real.exp δ:=hy_def.le
    have hsy_sq:Real.sqrt y = Real.sqrt x*Real.exp (δ/2):=by
      rw [hy_def,Real.sqrt_mul hx0.le]; congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    have ho_raw:=zki Pn hd ha hx hd_lt hc2 hδ18 Z7 hyl hyh
    have ho:φ*(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else (0:ℝ)) -
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) *
            (1:DirichletCharacter ℂ d) (n:ZMod d)).re ≤
        (φ - 1)*(Real.sqrt y*(1+δ^2/8)*p123+extra):=(abs_le.mp ho_raw).2
    have hylo:73.2 ≤ y*Real.exp (-δ):=by
      have:y*Real.exp (-δ) = x:=by rw [hy_def,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      linarith only [this,hx]
    have hprinc:=(smooth_principal_avg_bounds Pn hd hylo hδ0).2
    have hyexp_x:y*Real.exp δ = x*Real.exp (2*δ):=by rw [hy_def,mul_assoc,← Real.exp_add,two_mul]
    have hsqrt_x2:Real.sqrt (x*Real.exp (2*δ)) = Real.sqrt x*Real.exp δ:=by
      rw [Real.sqrt_mul hx0.le]; congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    have hlog_x2:Real.log (x*Real.exp (2*δ)) = Real.log x+2*δ:=by
      rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
    conv at hprinc =>rhs; rw [hyexp_x,hsqrt_x2,hlog_x2]
    have hsinh2:((Real.exp (δ/2) - Real.exp (-(δ/2)))/δ)^2 ≤ 1+δ^2/8:=by
      have heq:(Real.exp (δ/2) - Real.exp (-(δ/2)))/δ =
          (Real.exp (δ/2) - Real.exp (-(δ/2)))/(2*(δ/2)):=by ring
      rw [heq]
      have hs:=sinh_div_sq_le (by positivity:0 < δ/2) (by linarith only [hδ18])
      linarith only [hs]
    have hexp_12:Real.exp δ*(1+δ^2/8) - 1 ≤ δ*(1+1.2*δ):=by
      have he1:Real.exp δ - 1 ≤ δ+δ^2:=exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
      have h18_sq:δ^2 ≤ 1/324:=by nlinarith only [hδ0,hδ18]
      have Pw:Real.exp δ*(1+δ^2/8) ≤ (1+δ+δ^2)*(1+δ^2/8) :=
        mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
      have hexp_ring:(1+δ+δ^2)*(1+δ^2/8) - 1 =
          δ+(9/8:ℝ)*δ^2+(δ^2*(δ+δ^2))/8:=by ring
      have hdeg:δ^2*(δ+δ^2) ≤ δ^2*(1/18+1/324) :=
        mul_le_mul_of_nonneg_left (by linarith only [hδ18,h18_sq]) (sq_nonneg δ)
      linarith only [Pw,hexp_ring,hdeg,sq_nonneg δ]
    have hsh_hi:y*((Real.exp (δ/2) - Real.exp (-(δ/2)))/δ)^2 - x ≤ Real.sqrt x*c*(1+1.2*δ):=by
      calc y*((Real.exp (δ/2) - Real.exp (-(δ/2)))/δ)^2 - x
          ≤ y*(1+δ^2/8) - x:=by gcongr
        _ = x*(Real.exp δ*(1+δ^2/8) - 1):=by rw [hy_def]; ring
        _ ≤ x*(δ*(1+1.2*δ)):=mul_le_mul_of_nonneg_left hexp_12 hx0.le
        _ = (Real.sqrt x*Real.sqrt x)*(c/Real.sqrt x*(1+1.2*δ)):=by rw [Real.mul_self_sqrt hx0.le]
        _ = Real.sqrt x*c*(1+1.2*δ):=by field_simp [hsx_pos.ne']
    have hsw':psiAP x d a ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
        if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else (0:ℝ):=by
      simpa only [← hy_def] using hsw_hi
    have h1:φ*psiAP x d a - x ≤
        Real.sqrt x*c*(1+1.2*δ) +
        Real.sqrt x*Real.exp δ*(Real.log x+2*δ)^2/(8*Real.pi) +
        (φ - 1)*(Real.sqrt x*Real.exp (δ/2)*(1+δ^2/8)*p123+extra):=by
      have hmul_sy:Real.sqrt y*(1+δ^2/8)*p123 =
          Real.sqrt x*Real.exp (δ/2)*(1+δ^2/8)*p123:=by rw [hsy_sq]
      rw [hmul_sy] at ho
      have hmul_phi:=mul_le_mul_of_nonneg_left hsw' hφpos.le
      linarith only [hmul_phi,ho,hprinc,hsh_hi]
    have halg:Real.sqrt x*(φ*err_hi) =
        (φ - 1)*(Real.sqrt x*Real.exp (δ/2)*(1+δ^2/8)*p123+extra) +
        Real.sqrt x*Real.exp δ*(Real.log x+2*δ)^2/(8*Real.pi) +
        Real.sqrt x*c*(1+1.2*δ):=by
      dsimp [err_hi]; field_simp [hφpos.ne',hsx_pos.ne']
    have hdiv_eq:x/φ+Real.sqrt x*err_hi = (x+φ*(Real.sqrt x*err_hi))/φ:=by
      field_simp [hφpos.ne']
    rw [hdiv_eq]
    refine (le_div_iff₀' hφpos).mpr ?_
    calc φ*psiAP x d a = (φ*psiAP x d a - x)+x:=by ring
      _ ≤ Real.sqrt x*(φ*err_hi)+x:=add_le_add (by linarith only [h1,halg]) le_rfl
      _ = x+φ*(Real.sqrt x*err_hi):=by ring
theorem Q1 {d:ℕ} [NeZero d] (l:List (ℕ × ℕ))
    (hl_dvd:∀ pm ∈ l,0 < pm.2 ∧ pm.2 ∣ d)
    (hlog:∀ q:ℕ,0 < q → q ∣ d →
      Real.log (q:ℝ) = (l.map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum) :
    (∑ χ:DirichletCharacter ℂ d,Real.log (χ.conductor:ℝ)) =
      (l.map (fun pm =>((d.totient - pm.2.totient:ℕ):ℝ)*Real.log (pm.1:ℝ))).sum:=by
  classical
  have h2:∀ χ:DirichletCharacter ℂ d,
      Real.log (χ.conductor:ℝ) =
        (l.map (fun pm =>if ¬ χ.conductor ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=fun χ =>
    hlog χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero) (DirichletCharacter.conductor_dvd_level χ)
  simp_rw [h2]
  clear hlog h2
  induction l with
  | nil =>simp
  | cons pm rest ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    congr 1
    · have hpm:=hl_dvd pm (List.mem_cons_self ..)
      have:NeZero pm.2:=⟨by omega⟩
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
        zms hpm.2]
    · exact ih (fun x hx =>hl_dvd x (List.mem_cons_of_mem _ hx))
theorem zmH {A2 A1 A0:ℝ}
    (hA2:0 < A2) (_hA0:0 < A0)
    (hd1:-(A2/2)*27+(3*A2 - A1/2) ≤ 0)
    (hd2:(-(A2/2)*27+(3*A2 - A1/2))*27+(2*A1 - A0/2) ≤ 0)
    (hd3:((-(A2/2)*27+(3*A2 - A1/2))*27+(2*A1 - A0/2))*27+A0 ≤ 0) :
    AntitoneOn (fun u:ℝ =>(A2*u^3+A1*u^2+A0*u)*Real.exp (-(1/2:ℝ)*u))
      (Set.Ici (27:ℝ)):=by
  set f:ℝ → ℝ:=fun u =>(A2*u^3+A1*u^2+A0*u)*Real.exp (-(1/2:ℝ)*u)
  have hderiv:∀ u:ℝ,HasDerivAt f
      ((-(A2/2)*u^3+(3*A2 - A1/2)*u^2+(2*A1 - A0/2)*u+A0) *
        Real.exp (-(1/2:ℝ)*u)) u:=by
    intro u
    have h1:HasDerivAt (fun t:ℝ =>A2*t^3+A1*t^2+A0*t)
        (A2*(3*u^2)+A1*(2*u)+A0) u:=by
      have hp3:HasDerivAt (fun t:ℝ =>t^3) (3*u^2) u:=by simpa using hasDerivAt_pow 3 u
      have hp2:HasDerivAt (fun t:ℝ =>t^2) (2*u) u:=by simpa using hasDerivAt_pow 2 u
      exact (((hp3.const_mul A2).add (hp2.const_mul A1)).add ((hasDerivAt_id u).const_mul A0)).congr_deriv (by ring)
    have h2:HasDerivAt (fun t:ℝ =>Real.exp (-(1/2:ℝ)*t))
        (-(1/2:ℝ)*Real.exp (-(1/2:ℝ)*u)) u:=by
      have hl:HasDerivAt (fun t:ℝ =>-(1/2:ℝ)*t) (-(1/2:ℝ)) u:=by
        simpa using (hasDerivAt_id u).const_mul (-(1/2:ℝ))
      exact ((Real.hasDerivAt_exp _).comp u hl).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 27) ?_ ?_ ?_
  · fun_prop
  · intro u _; exact (hderiv u).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu27:(27:ℝ) ≤ u:=interior_subset hu
    rw [(hderiv u).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hstep1:-(A2/2)*u+(3*A2 - A1/2) ≤ -(A2/2)*27+(3*A2 - A1/2):=by nlinarith only [hA2,hu27]
    have hstep1':-(A2/2)*u+(3*A2 - A1/2) ≤ 0:=hstep1.trans hd1
    have hstep2:(-(A2/2)*u+(3*A2 - A1/2))*u+(2*A1 - A0/2) ≤
        (-(A2/2)*27+(3*A2 - A1/2))*27+(2*A1 - A0/2):=by nlinarith only [hstep1,hstep1',hd1,hu27]
    have hstep2':(-(A2/2)*u+(3*A2 - A1/2))*u+(2*A1 - A0/2) ≤ 0:=hstep2.trans hd2
    have hstep3:((-(A2/2)*u+(3*A2 - A1/2))*u+(2*A1 - A0/2))*u+A0 ≤
        ((-(A2/2)*27+(3*A2 - A1/2))*27+(2*A1 - A0/2))*27+A0:=by nlinarith only [hstep2,hstep2',hd2,hu27]
    have hstep3':=hstep3.trans hd3
    linarith only [hstep3']
theorem Q2 {d a X:ℕ} {c L_avg A2 A1 A0 u_hi s_lo:ℝ}
    (hd3:3 ≤ d) (hd67:d ≤ 105) (ha:a.Coprime d)
    (hX:800000000000 ≤ X) (hc2:2 ≤ c) (hc240:c ≤ 420)
    (Eg:0 ≤ L_avg)
    (Z7:(∑ χ:DirichletCharacter ℂ d,Real.log (χ.conductor:ℝ)) ≤
      ((d.totient:ℝ) - 1)*L_avg)
    (hs_lo:0 < s_lo) (hs_sq:s_lo^2 ≤ (X:ℝ))
    (hu_hi:Real.log (X:ℝ) ≤ u_hi)
    (hA2:0 < A2) (hA0:0 < A0)
    (hd1:-(A2/2)*27+(3*A2 - A1/2) ≤ 0)
    (hd2:(-(A2/2)*27+(3*A2 - A1/2))*27+(2*A1 - A0/2) ≤ 0)
    (hd3':((-(A2/2)*27+(3*A2 - A1/2))*27+(2*A1 - A0/2))*27+A0 ≤ 0)
    (zpz:∀ u:ℝ,27 ≤ u → u ≤ u_hi →
      A2*u^3+A1*u^2+A0*u ≤ A2*u_hi^3+A1*u_hi^2+A0*u_hi)
    (zpB:862*(A2*u_hi^3+A1*u_hi^2+A0*u_hi) ≤ s_lo)
    (herr:∀ x:ℝ,(800000000000:ℝ) ≤ x →
      let δ:ℝ:=c/Real.sqrt x
      let p123:ℝ:=(1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
        0.416*Real.log (2/δ)+1.922*L_avg+11.232
      let extra:ℝ:=(3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
        5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ)
      let φ:ℝ:=(d.totient:ℝ)
      let err_lo:ℝ:=((φ - 1)/φ)*((1+δ^2/8)*p123+extra/Real.sqrt x) +
        (1/φ)*(Real.log x)^2/(8*Real.pi) +
        (1/φ)*(Real.log (d:ℝ)/Real.log 2)*Real.log x/Real.sqrt x+c/φ
      let err_hi:ℝ:=((φ - 1)/φ)*(Real.exp (δ/2)*(1+δ^2/8)*p123+extra/Real.sqrt x) +
        (1/φ)*Real.exp δ*(Real.log x+2*δ)^2/(8*Real.pi) +
        (c/φ)*(1+1.2*δ)
      err_lo ≤ A2*(Real.log x)^2+A1*Real.log x+A0 ∧
      err_hi ≤ A2*(Real.log x)^2+A1*Real.log x+A0) :
    ∀ n:ℕ,X ≤ n →
      |∑ m ∈ Finset.range (n+1) with m % d = a % d,ArithmeticFunction.vonMangoldt m -
        (n:ℝ)/(d.totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)):=by
  intro n hn
  have h8e11:(800000000000:ℝ) ≤ (n:ℝ):=by exact_mod_cast hX.trans hn
  have zpV:(X:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
  have ziP:(800000000000:ℝ) ≤ (X:ℝ):=by exact_mod_cast hX
  have hx0:(0:ℝ) < (n:ℝ):=by linarith only [h8e11]
  have hX0:(0:ℝ) < (X:ℝ):=by linarith only [ziP]
  have h340:(340000:ℝ) ≤ (n:ℝ):=by linarith only [h8e11]
  have hsx_ge:(894427:ℝ) ≤ Real.sqrt (n:ℝ):=Real.le_sqrt_of_sq_le (by linarith only [h8e11])
  have hd_lt:(d:ℝ) < Real.sqrt (n:ℝ):=by
    have hdR:(d:ℝ) ≤ 105:=by exact_mod_cast hd67
    linarith only [hdR,hsx_ge]
  have hδ18:c/Real.sqrt (n:ℝ) ≤ 1/18:=by
    rw [div_le_iff₀ (by linarith only [hsx_ge])]; linarith only [hc240,hsx_ge]
  have hb:=zrv LFunction_ne_zero_of_half_lt_re hd3 ha h340 hd_lt hc2 hδ18 Eg Z7
  have he:=herr (n:ℝ) h8e11
  have habs:|psiAP (n:ℝ) d a - (n:ℝ)/(d.totient:ℝ)| ≤
      Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^2+A1*Real.log (n:ℝ)+A0):=by
    rw [abs_le]
    have h1:=mul_le_mul_of_nonneg_left he.1 (Real.sqrt_nonneg (n:ℝ))
    have h2:=mul_le_mul_of_nonneg_left he.2 (Real.sqrt_nonneg (n:ℝ))
    exact ⟨by linarith only [hb.1,h1],by linarith only [hb.2,h2]⟩
  rw [← zrG]
  have hlogX_ge27:(27:ℝ) ≤ Real.log (X:ℝ):=by
    have h2:=Y3.1
    have h5:=Y5.1
    have h8e11_eq:(800000000000:ℝ) = (2:ℝ)^(14:ℕ)*(5:ℝ)^(11:ℕ):=by norm_num
    have hlog8:Real.log (800000000000:ℝ) ≤ Real.log (X:ℝ):=Real.log_le_log (by positivity) ziP
    rw [h8e11_eq,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog8
    norm_num only [Nat.cast_ofNat] at hlog8
    linarith only [h2,h5,hlog8]
  have hlogn_ge:Real.log (X:ℝ) ≤ Real.log (n:ℝ):=Real.log_le_log hX0 zpV
  have hlogn_pos:0 < Real.log (n:ℝ):=by linarith only [hlogX_ge27,hlogn_ge]
  have hanti:=zmH hA2 hA0 hd1 hd2 hd3' hlogX_ge27 (hlogX_ge27.trans hlogn_ge) hlogn_ge
  dsimp only at hanti
  have hexp_eq:∀ y:ℝ,0 < y → Real.exp (-(1/2:ℝ)*Real.log y) = (Real.sqrt y)⁻¹:=by
    intro y hy; rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy,← Real.exp_neg]; congr 1; ring
  rw [hexp_eq (n:ℝ) hx0,hexp_eq (X:ℝ) hX0] at hanti
  have hsX:s_lo ≤ Real.sqrt (X:ℝ):=Real.le_sqrt_of_sq_le hs_sq
  have ziM:(A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ) ≤
      1/862:=by
    have hnum:=zpz (Real.log (X:ℝ)) hlogX_ge27 hu_hi
    have zpA:0 ≤ A2*u_hi^3+A1*u_hi^2+A0*u_hi:=by
      by_contra hnn; push Not at hnn
      have hneg:A2*(Real.log (X:ℝ))^3+A1*(Real.log (X:ℝ))^2+A0*Real.log (X:ℝ) < 0:=by linarith only [hnum,hnn]
      have zpC:(A2*(Real.log (X:ℝ))^3+A1*(Real.log (X:ℝ))^2+A0*Real.log (X:ℝ))*(Real.sqrt (X:ℝ))⁻¹ < 0 :=
        mul_neg_of_neg_of_pos hneg (inv_pos.mpr (Real.sqrt_pos.mpr hX0))
      have zpp:(A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))*(Real.sqrt (n:ℝ))⁻¹ < 0 :=
        lt_of_le_of_lt hanti zpC
      have hnn2:0 ≤ Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^2+A1*Real.log (n:ℝ)+A0):=(abs_nonneg _).trans habs
      have hnn3:0 ≤ A2*(Real.log (n:ℝ))^2+A1*Real.log (n:ℝ)+A0:=nonneg_of_mul_nonneg_right hnn2 (Real.sqrt_pos.mpr hx0)
      have hnn4:0 ≤ (A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ)):=by
        have:=mul_nonneg hnn3 hlogn_pos.le; linarith only [this]
      have hnn5:=mul_nonneg hnn4 (inv_nonneg.mpr (Real.sqrt_nonneg (n:ℝ)))
      linarith only [zpp,hnn5]
    calc (A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ)
        = (A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))*(Real.sqrt (n:ℝ))⁻¹:=by rw [div_eq_mul_inv]
      _ ≤ (A2*(Real.log (X:ℝ))^3+A1*(Real.log (X:ℝ))^2+A0*Real.log (X:ℝ))*(Real.sqrt (X:ℝ))⁻¹:=hanti
      _ = (A2*(Real.log (X:ℝ))^3+A1*(Real.log (X:ℝ))^2+A0*Real.log (X:ℝ))/Real.sqrt (X:ℝ):=by rw [div_eq_mul_inv]
      _ ≤ (A2*u_hi^3+A1*u_hi^2+A0*u_hi)/Real.sqrt (X:ℝ):=div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ (A2*u_hi^3+A1*u_hi^2+A0*u_hi)/s_lo:=div_le_div_of_nonneg_left zpA hs_lo hsX
      _ ≤ 1/862:=by rw [div_le_div_iff₀ hs_lo (by norm_num)]; linarith only [zpB]
  have hfinal:Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^2+A1*Real.log (n:ℝ)+A0) ≤
      (n:ℝ)/(862*Real.log (n:ℝ)):=by
    have hden:0 < 862*Real.log (n:ℝ):=by positivity
    rw [le_div_iff₀ hden]
    have hmul:=mul_le_mul_of_nonneg_left ziM (Real.sqrt_nonneg (n:ℝ))
    have hsq:Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) = (n:ℝ):=Real.mul_self_sqrt hx0.le
    have hlhs:Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^2+A1*Real.log (n:ℝ)+A0)*(862*Real.log (n:ℝ)) =
        862*(Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))):=by ring
    have hrhs_step:Real.sqrt (n:ℝ)*((A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ)) =
        A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ) :=
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hx0).ne'
    have hmul2:=mul_le_mul_of_nonneg_left ziM hx0.le
    have hrhs2:(n:ℝ)*((A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ)) =
        Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ)):=by
      calc (n:ℝ)*((A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ))
          = (Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ))*((A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ)) :=
              congrArg (· * _) hsq.symm
        _ = Real.sqrt (n:ℝ)*(Real.sqrt (n:ℝ)*((A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ))/Real.sqrt (n:ℝ))):=by ring
        _ = Real.sqrt (n:ℝ)*(A2*(Real.log (n:ℝ))^3+A1*(Real.log (n:ℝ))^2+A0*Real.log (n:ℝ)):=by rw [hrhs_step]
    rw [hrhs2] at hmul2
    rw [hlhs]; linarith only [hmul2]
  exact habs.trans hfinal
theorem QS {d:ℕ} {φ c L_avg βlo βhi ldhi A2 A1 A0 P2 P1 P0 ex0 ex1:ℝ}
    (hφ:(d.totient:ℝ) = φ) (hφ2:2 ≤ φ)
    (hc2:2 ≤ c) (hc240:c ≤ 420)
    (Eg:0 ≤ L_avg)
    (hβ:βlo ≤ Real.log (c/2) ∧ Real.log (c/2) ≤ βhi) (hβ0:0 < βlo) (_hβ5:βhi ≤ 6)
    (hld:Real.log (d:ℝ) ≤ ldhi) (hld0:0 ≤ ldhi)
    (hP2:1/(8*Real.pi) ≤ P2)
    (hP1:(L_avg - βlo)/(2*Real.pi) - 0.208 ≤ P1)
    (hP0:(βhi^2/2 - L_avg*βlo)/Real.pi+0.416*βhi+1.922*L_avg+11.232 ≤ P0)
    (hex0:((3/2:ℝ)*(2.62*L_avg+11.78)+0.012+(5+ldhi/(693147/1000000))*(94/100000))/894427 ≤ ex0)
    (hex1:(5+ldhi/(693147/1000000))/894427 ≤ ex1)
    (hA2:(100024/100000)*((φ - 1)/φ)*P2+(100047/100000)/(8*(3141592/1000000)*φ) ≤ A2)
    (hA1:(100024/100000)*((φ - 1)/φ)*P1+((φ - 1)/φ)*ex1 +
      (1/φ)*(ldhi/(693147/1000000))/894427 +
      (100047/100000)*(188/100000)/(8*(3141592/1000000)*φ) ≤ A1)
    (hA0:(100024/100000)*((φ - 1)/φ)*P0+((φ - 1)/φ)*ex0 +
      (100047/100000)*(1/1000000)/(8*(3141592/1000000)*φ)+(c/φ)*(100057/100000) ≤ A0)
    (zpx:∀ u:ℝ,27 ≤ u → 0 ≤ P2*u^2+P1*u+P0) :
    ∀ x:ℝ,(800000000000:ℝ) ≤ x →
      let δ:ℝ:=c/Real.sqrt x
      let p123:ℝ:=(1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
        0.416*Real.log (2/δ)+1.922*L_avg+11.232
      let extra:ℝ:=(3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
        5*(Real.log x+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(Real.log x+2*δ)
      let err_lo:ℝ:=(((d.totient:ℝ) - 1)/(d.totient:ℝ))*((1+δ^2/8)*p123+extra/Real.sqrt x) +
        (1/(d.totient:ℝ))*(Real.log x)^2/(8*Real.pi) +
        (1/(d.totient:ℝ))*(Real.log (d:ℝ)/Real.log 2)*Real.log x/Real.sqrt x+c/(d.totient:ℝ)
      let err_hi:ℝ:=(((d.totient:ℝ) - 1)/(d.totient:ℝ))*(Real.exp (δ/2)*(1+δ^2/8)*p123+extra/Real.sqrt x) +
        (1/(d.totient:ℝ))*Real.exp δ*(Real.log x+2*δ)^2/(8*Real.pi) +
        (c/(d.totient:ℝ))*(1+1.2*δ)
      err_lo ≤ A2*(Real.log x)^2+A1*Real.log x+A0 ∧
      err_hi ≤ A2*(Real.log x)^2+A1*Real.log x+A0:=by
  intro x hx
  have hx0:0 < x:=by linarith only [hx]
  have hsx_ge:(894427:ℝ) ≤ Real.sqrt x:=Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_pos:0 < Real.sqrt x:=by linarith only [hsx_ge]
  set u:ℝ:=Real.log x
  have hu27:(27:ℝ) ≤ u:=by
    have h2:=Y3.1
    have h5:=Y5.1
    have h8e11_eq:(800000000000:ℝ) = (2:ℝ)^(14:ℕ)*(5:ℝ)^(11:ℕ):=by norm_num
    have hlog8:Real.log (800000000000:ℝ) ≤ u:=Real.log_le_log (by positivity) hx
    rw [h8e11_eq,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog8
    norm_num only [Nat.cast_ofNat] at hlog8
    linarith only [h2,h5,hlog8]
  set δ:ℝ:=c/Real.sqrt x
  have hδ0:0 < δ:=by dsimp [δ]; positivity
  have hδ_le:δ ≤ 420/894427:=by
    dsimp [δ]
    calc c/Real.sqrt x ≤ 420/Real.sqrt x:=div_le_div_of_nonneg_right hc240 hsx_pos.le
      _ ≤ 420/894427:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  have h2δ:2*δ ≤ 94/100000:=by linarith only [hδ_le]
  have h4δ2:4*δ^2 ≤ 1/1000000:=by nlinarith only [hδ0,hδ_le]
  have h12δ:1+1.2*δ ≤ 100057/100000:=by linarith only [hδ_le]
  have hexp_h:=znE hδ0.le hδ_le
  have hexp_f:=znD hδ0.le hδ_le
  have h2d:Real.log (2/δ) = u/2 - Real.log (c/2):=part2_p123_bound_eq (by linarith only [hc2]) hx0
  have hpi_lo:(3141592:ℝ)/1000000 ≤ Real.pi:=QN.1.le
  have hpi_pos:0 < Real.pi:=Real.pi_pos
  have hinv_pi_pos:0 < 1/Real.pi:=by positivity
  set β:ℝ:=Real.log (c/2)
  have hβ_pos:0 < β:=lt_of_lt_of_le hβ0 hβ.1
  have hsq_b:β^2 ≤ βhi^2:=by nlinarith only [hβ_pos,hβ.2]
  have hp123_le:(1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
      0.416*Real.log (2/δ)+1.922*L_avg+11.232 ≤ P2*u^2+P1*u+P0:=by
    rw [h2d]
    have hnum:(u/2 - β)^2/2+L_avg*(u/2 - β) ≤
        u^2/8+((L_avg - βlo)/2)*u+(βhi^2/2 - L_avg*βlo):=by
      have h1:βlo*u ≤ β*u:=mul_le_mul_of_nonneg_right hβ.1 (by linarith only [hu27])
      have h2:L_avg*βlo ≤ L_avg*β:=mul_le_mul_of_nonneg_left hβ.1 Eg
      linarith only [h1,h2,hsq_b,show (u/2 - β)^2/2+L_avg*(u/2 - β) =
        u^2/8 - (β/2)*u+β^2/2+(L_avg/2)*u - L_avg*β by ring]
    have YW:=mul_le_mul_of_nonneg_left hnum hinv_pi_pos.le
    have hrew:(1/Real.pi)*(u^2/8+((L_avg - βlo)/2)*u+(βhi^2/2 - L_avg*βlo)) =
        (1/(8*Real.pi))*u^2+((L_avg - βlo)/(2*Real.pi))*u+(βhi^2/2 - L_avg*βlo)/Real.pi:=by ring
    rw [hrew] at YW
    have zpv:(1/(8*Real.pi))*u^2 ≤ P2*u^2:=mul_le_mul_of_nonneg_right hP2 (sq_nonneg u)
    have zpu:((L_avg - βlo)/(2*Real.pi) - 0.208)*u ≤ P1*u:=mul_le_mul_of_nonneg_right hP1 (by linarith only [hu27])
    linarith only [YW,zpv,zpu,hP0,hβ.2]
  have hln2_lo:(693147:ℝ)/1000000 ≤ Real.log 2:=by linarith only [Y3.1]
  have hld_div:Real.log (d:ℝ)/Real.log 2 ≤ ldhi/(693147/1000000):=by
    calc Real.log (d:ℝ)/Real.log 2 ≤ ldhi/Real.log 2:=div_le_div_of_nonneg_right hld (by linarith only [hln2_lo])
      _ ≤ ldhi/(693147/1000000):=div_le_div_of_nonneg_left hld0 (by norm_num) hln2_lo
  have hld_div_nn:0 ≤ Real.log (d:ℝ)/Real.log 2 :=
    div_nonneg (Real.log_nonneg (by
      have:1 ≤ d:=by
        by_contra h0; push Not at h0
        have:d = 0:=by omega
        subst this; simp at hφ; linarith only [hφ,hφ2]
      exact_mod_cast this)) (by linarith only [hln2_lo])
  have hextra_le:((3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
      5*(u+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(u+2*δ))/Real.sqrt x ≤ ex1*u+ex0:=by
    have h1:(5+Real.log (d:ℝ)/Real.log 2)*(u+2*δ) ≤
        (5+ldhi/(693147/1000000))*(u+94/100000):=by
      have ha':5+Real.log (d:ℝ)/Real.log 2 ≤ 5+ldhi/(693147/1000000):=by linarith only [hld_div]
      have hb':u+2*δ ≤ u+94/100000:=by linarith only [h2δ]
      exact mul_le_mul ha' hb' (by linarith only [hu27,hδ0]) (by linarith only [hld0])
    have hnum_nn:0 ≤ (3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
        (5+ldhi/(693147/1000000))*(u+94/100000):=by
      have:0 ≤ (5+ldhi/(693147/1000000))*(u+94/100000):=by positivity
      linarith only [this,Eg]
    have h2:((3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
        5*(u+2*δ)+(Real.log (d:ℝ)/Real.log 2)*(u+2*δ))/Real.sqrt x ≤
        ((3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
          (5+ldhi/(693147/1000000))*(u+94/100000))/894427:=by
      calc _ ≤ ((3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
              (5+ldhi/(693147/1000000))*(u+94/100000))/Real.sqrt x :=
            div_le_div_of_nonneg_right (by linarith only [h1]) hsx_pos.le
        _ ≤ _:=div_le_div_of_nonneg_left hnum_nn (by norm_num) hsx_ge
    have hsplit:((3/2:ℝ)*(2.62*L_avg+11.78)+0.012 +
        (5+ldhi/(693147/1000000))*(u+94/100000))/894427 =
        ((5+ldhi/(693147/1000000))/894427)*u +
        ((3/2:ℝ)*(2.62*L_avg+11.78)+0.012+(5+ldhi/(693147/1000000))*(94/100000))/894427:=by ring
    rw [hsplit] at h2
    have hex1u:=mul_le_mul_of_nonneg_right hex1 (by linarith only [hu27])
    linarith only [h2,hex1u,hex0]
  have hφ_pos:0 < φ:=by linarith only [hφ2]
  have hφ1_nn:0 ≤ (φ - 1)/φ:=div_nonneg (by linarith only [hφ2]) hφ_pos.le
  have h1φ_nn:0 ≤ 1/φ:=div_nonneg (by norm_num) hφ_pos.le
  have h1_le_exp:1+δ^2/8 ≤ 100024/100000:=by
    have:1 ≤ Real.exp (δ/2):=Real.one_le_exp (by linarith only [hδ0])
    nlinarith only [this,hexp_h,sq_nonneg δ]
  have ziL:=zpx u hu27
  have hterm1_lo:(1+δ^2/8)*((1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
      0.416*Real.log (2/δ)+1.922*L_avg+11.232) ≤ (100024/100000)*(P2*u^2+P1*u+P0):=by
    have h1:=mul_le_mul_of_nonneg_left hp123_le (by positivity:0 ≤ 1+δ^2/8)
    have h2:=mul_le_mul_of_nonneg_right h1_le_exp ziL
    linarith only [h1,h2]
  have hterm1_hi:Real.exp (δ/2)*(1+δ^2/8)*((1/Real.pi)*((Real.log (2/δ))^2/2+L_avg*Real.log (2/δ)) -
      0.416*Real.log (2/δ)+1.922*L_avg+11.232) ≤ (100024/100000)*(P2*u^2+P1*u+P0):=by
    have h1:=mul_le_mul_of_nonneg_left hp123_le (by positivity:0 ≤ Real.exp (δ/2)*(1+δ^2/8))
    have h2:=mul_le_mul_of_nonneg_right hexp_h ziL
    linarith only [h1,h2]
  have hinv_8pi:1/(8*Real.pi) ≤ 1/(8*(3141592/1000000)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hpi_lo])
  have hterm2_lo:(1/φ)*u^2/(8*Real.pi) ≤ ((100047/100000)/(8*(3141592/1000000)*φ))*u^2:=by
    have h1:(1/φ)*u^2/(8*Real.pi) = (1/φ)*((1/(8*Real.pi))*u^2):=by ring
    have h2:((100047/100000)/(8*(3141592/1000000)*φ))*u^2 =
        (1/φ)*((100047/100000)*((1/(8*(3141592/1000000)))*u^2)):=by ring
    rw [h1,h2]
    refine mul_le_mul_of_nonneg_left ?_ h1φ_nn
    have ha':=mul_le_mul_of_nonneg_right hinv_8pi (sq_nonneg u)
    have hb':0 ≤ (1/(8*(3141592/1000000)))*u^2:=by positivity
    linarith only [ha',hb']
  have hterm2_hi:(1/φ)*Real.exp δ*(u+2*δ)^2/(8*Real.pi) ≤
      ((100047/100000)/(8*(3141592/1000000)*φ))*u^2 +
      ((100047/100000)*(188/100000)/(8*(3141592/1000000)*φ))*u +
      (100047/100000)*(1/1000000)/(8*(3141592/1000000)*φ):=by
    have hsq_u:(u+2*δ)^2 ≤ u^2+(188/100000)*u+1/1000000:=by
      have:4*δ*u ≤ (188/100000)*u:=mul_le_mul_of_nonneg_right (by linarith only [h2δ]) (by linarith only [hu27])
      linarith only [this,h4δ2,show (u+2*δ)^2 = u^2+4*δ*u+4*δ^2 by ring]
    have h1:Real.exp δ*(u+2*δ)^2 ≤ (100047/100000)*(u^2+(188/100000)*u+1/1000000) :=
      mul_le_mul hexp_f hsq_u (sq_nonneg _) (by norm_num)
    have h2:(1/φ)*Real.exp δ*(u+2*δ)^2/(8*Real.pi) =
        (1/φ)*((1/(8*Real.pi))*(Real.exp δ*(u+2*δ)^2)):=by ring
    rw [h2]
    have h3:(1/(8*Real.pi))*(Real.exp δ*(u+2*δ)^2) ≤
        (1/(8*(3141592/1000000)))*((100047/100000)*(u^2+(188/100000)*u+1/1000000)) :=
      mul_le_mul hinv_8pi h1 (by positivity) (by norm_num)
    have h4:=mul_le_mul_of_nonneg_left h3 h1φ_nn
    linarith only [h4,show (1/φ)*((1/(8*(3141592/1000000)))*((100047/100000)*(u^2+(188/100000)*u+1/1000000))) =
      ((100047/100000)/(8*(3141592/1000000)*φ))*u^2 +
      ((100047/100000)*(188/100000)/(8*(3141592/1000000)*φ))*u +
      (100047/100000)*(1/1000000)/(8*(3141592/1000000)*φ) by ring]
  have hterm3_lo:(1/φ)*(Real.log (d:ℝ)/Real.log 2)*u/Real.sqrt x ≤
      ((1/φ)*(ldhi/(693147/1000000))/894427)*u:=by
    have h1:(Real.log (d:ℝ)/Real.log 2)*u/Real.sqrt x ≤ ((ldhi/(693147/1000000))/894427)*u:=by
      have ha':=mul_le_mul_of_nonneg_right hld_div (by linarith only [hu27])
      have hb':=div_le_div_of_nonneg_right ha' hsx_pos.le
      have hc':=div_le_div_of_nonneg_left (by positivity:0 ≤ ldhi/(693147/1000000)*u) (by norm_num) hsx_ge
      have hd':ldhi/(693147/1000000)*u/894427 = ((ldhi/(693147/1000000))/894427)*u:=by ring
      linarith only [hb',hc',hd']
    have h2:=mul_le_mul_of_nonneg_left h1 h1φ_nn
    linarith only [h2,show (1/φ)*(Real.log (d:ℝ)/Real.log 2)*u/Real.sqrt x =
      (1/φ)*((Real.log (d:ℝ)/Real.log 2)*u/Real.sqrt x) by ring,
      show (1/φ)*(((ldhi/(693147/1000000))/894427)*u) =
      ((1/φ)*(ldhi/(693147/1000000))/894427)*u by ring]
  have hterm4_hi:(c/φ)*(1+1.2*δ) ≤ (c/φ)*(100057/100000) :=
    mul_le_mul_of_nonneg_left h12δ (by positivity)
  have hterm4_lo:c/φ ≤ (c/φ)*(100057/100000):=by
    have:0 ≤ c/φ:=by positivity
    linarith only [this]
  have ziG:=mul_le_mul_of_nonneg_right hA2 (sq_nonneg u)
  have ziF:=mul_le_mul_of_nonneg_right hA1 (by linarith only [hu27])
  have hpos_m1:0 ≤ (100047/100000)*(188/100000)/(8*(3141592/1000000)*φ)*u:=by positivity
  have hpos_m2:0 ≤ (100047/100000)*(1/1000000)/(8*(3141592/1000000)*φ):=by positivity
  have hpos_m3:0 ≤ ((1/φ)*(ldhi/(693147/1000000))/894427)*u:=by positivity
  rw [hφ]
  constructor
  · have hmul1:=mul_le_mul_of_nonneg_left (add_le_add hterm1_lo hextra_le) hφ1_nn
    linarith only [hmul1,hterm2_lo,hterm3_lo,hterm4_lo,ziG,ziF,hA0,hpos_m1,hpos_m2]
  · have hmul1:=mul_le_mul_of_nonneg_left (add_le_add hterm1_hi hextra_le) hφ1_nn
    linarith only [hmul1,hterm2_hi,hterm4_hi,ziG,ziF,hA0,hpos_m3]
theorem plog_2 : Real.log (2:ℝ) ≤ ((13863:ℝ)/20000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (1) (0) (0) (((2:ℝ)/1)) (by norm_num)
  have hr:=(Zi (r:=(2:ℝ)) (s:=((2:ℝ)/1)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_3 : Real.log (3:ℝ) ≤ ((54931:ℝ)/50000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (0) (1) (0) (((3:ℝ)/1)) (by norm_num)
  have hr:=(Zi (r:=(3:ℝ)) (s:=((3:ℝ)/1)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_5 : Real.log (5:ℝ) ≤ ((10059:ℝ)/6250) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (0) (0) (1) (((5:ℝ)/1)) (by norm_num)
  have hr:=(Zi (r:=(5:ℝ)) (s:=((5:ℝ)/1)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_7 : Real.log (7:ℝ) ≤ ((6081:ℝ)/3125) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (1) (7) (-4) (((4374:ℝ)/625)) (by norm_num)
  have hr:=(Zi (r:=(7:ℝ)) (s:=((4374:ℝ)/625)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_11 : Real.log (11:ℝ) ≤ ((23979:ℝ)/10000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-24) (10) (5) (((184528125:ℝ)/16777216)) (by norm_num)
  have hr:=(Zi (r:=(11:ℝ)) (s:=((184528125:ℝ)/16777216)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_13 : Real.log (13:ℝ) ≤ ((51299:ℝ)/20000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (11) (-9) (3) (((256000:ℝ)/19683)) (by norm_num)
  have hr:=(Zi (r:=(13:ℝ)) (s:=((256000:ℝ)/19683)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_17 : Real.log (17:ℝ) ≤ ((141661:ℝ)/50000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-1) (12) (-6) (((531441:ℝ)/31250)) (by norm_num)
  have hr:=(Zi (r:=(17:ℝ)) (s:=((531441:ℝ)/31250)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_19 : Real.log (19:ℝ) ≤ ((73611:ℝ)/25000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-6) (5) (1) (((1215:ℝ)/64)) (by norm_num)
  have hr:=(Zi (r:=(19:ℝ)) (s:=((1215:ℝ)/64)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_23 : Real.log (23:ℝ) ≤ ((6271:ℝ)/2000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (21) (-6) (-3) (((2097152:ℝ)/91125)) (by norm_num)
  have hr:=(Zi (r:=(23:ℝ)) (s:=((2097152:ℝ)/91125)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_29 : Real.log (29:ℝ) ≤ ((33673:ℝ)/10000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (21) (3) (-9) (((56623104:ℝ)/1953125)) (by norm_num)
  have hr:=(Zi (r:=(29:ℝ)) (s:=((56623104:ℝ)/1953125)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_31 : Real.log (31:ℝ) ≤ ((343399:ℝ)/100000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-4) (-9) (10) (((9765625:ℝ)/314928)) (by norm_num)
  have hr:=(Zi (r:=(31:ℝ)) (s:=((9765625:ℝ)/314928)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_37 : Real.log (37:ℝ) ≤ ((90273:ℝ)/25000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (18) (-11) (2) (((6553600:ℝ)/177147)) (by norm_num)
  have hr:=(Zi (r:=(37:ℝ)) (s:=((6553600:ℝ)/177147)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_41 : Real.log (41:ℝ) ≤ ((185679:ℝ)/50000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-5) (8) (-1) (((6561:ℝ)/160)) (by norm_num)
  have hr:=(Zi (r:=(41:ℝ)) (s:=((6561:ℝ)/160)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_43 : Real.log (43:ℝ) ≤ ((376121:ℝ)/100000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (9) (8) (-7) (((3359232:ℝ)/78125)) (by norm_num)
  have hr:=(Zi (r:=(43:ℝ)) (s:=((3359232:ℝ)/78125)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_47 : Real.log (47:ℝ) ≤ ((77003:ℝ)/20000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (6) (-12) (8) (((25000000:ℝ)/531441)) (by norm_num)
  have hr:=(Zi (r:=(47:ℝ)) (s:=((25000000:ℝ)/531441)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_53 : Real.log (53:ℝ) ≤ ((39703:ℝ)/10000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-12) (-2) (9) (((1953125:ℝ)/36864)) (by norm_num)
  have hr:=(Zi (r:=(53:ℝ)) (s:=((1953125:ℝ)/36864)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_59 : Real.log (59:ℝ) ≤ ((203877:ℝ)/50000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (12) (2) (-4) (((36864:ℝ)/625)) (by norm_num)
  have hr:=(Zi (r:=(59:ℝ)) (s:=((36864:ℝ)/625)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_61 : Real.log (61:ℝ) ≤ ((25693:ℝ)/6250) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (7) (-8) (5) (((400000:ℝ)/6561)) (by norm_num)
  have hr:=(Zi (r:=(61:ℝ)) (s:=((400000:ℝ)/6561)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_67 : Real.log (67:ℝ) ≤ ((42047:ℝ)/10000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-3) (-6) (8) (((390625:ℝ)/5832)) (by norm_num)
  have hr:=(Zi (r:=(67:ℝ)) (s:=((390625:ℝ)/5832)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_71 : Real.log (71:ℝ) ≤ ((106567:ℝ)/25000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (22) (-10) (0) (((4194304:ℝ)/59049)) (by norm_num)
  have hr:=(Zi (r:=(71:ℝ)) (s:=((4194304:ℝ)/59049)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_73 : Real.log (73:ℝ) ≤ ((429047:ℝ)/100000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-1) (6) (-1) (((729:ℝ)/10)) (by norm_num)
  have hr:=(Zi (r:=(73:ℝ)) (s:=((729:ℝ)/10)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_79 : Real.log (79:ℝ) ≤ ((87389:ℝ)/20000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (8) (-4) (2) (((6400:ℝ)/81)) (by norm_num)
  have hr:=(Zi (r:=(79:ℝ)) (s:=((6400:ℝ)/81)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_83 : Real.log (83:ℝ) ≤ ((88377:ℝ)/20000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-8) (12) (-2) (((531441:ℝ)/6400)) (by norm_num)
  have hr:=(Zi (r:=(83:ℝ)) (s:=((531441:ℝ)/6400)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_89 : Real.log (89:ℝ) ≤ ((14027:ℝ)/3125) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-10) (6) (3) (((91125:ℝ)/1024)) (by norm_num)
  have hr:=(Zi (r:=(89:ℝ)) (s:=((91125:ℝ)/1024)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_97 : Real.log (97:ℝ) ≤ ((14296:ℝ)/3125) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (16) (-3) (-2) (((65536:ℝ)/675)) (by norm_num)
  have hr:=(Zi (r:=(97:ℝ)) (s:=((65536:ℝ)/675)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_101 : Real.log (101:ℝ) ≤ ((461513:ℝ)/100000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (13) (-4) (0) (((8192:ℝ)/81)) (by norm_num)
  have hr:=(Zi (r:=(101:ℝ)) (s:=((8192:ℝ)/81)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
theorem plog_103 : Real.log (103:ℝ) ≤ ((463473:ℝ)/100000) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5
  have hs:=Zj (-12) (3) (6) (((421875:ℝ)/4096)) (by norm_num)
  have hr:=(Zi (r:=(103:ℝ)) (s:=((421875:ℝ)/4096)) (by norm_num) (by norm_num)).2
  linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
def Xcut64 (d:ℕ):ℕ :=
  match d with
  | 17 => 1014000000000
  | 19 => 1025000000000
  | 21 => 933000000000
  | 23 => 1043000000000
  | 25 => 1011000000000
  | 27 => 1014000000000
  | 29 => 1063000000000
  | 31 => 1068000000000
  | 32 => 1049000000000
  | 33 => 979000000000
  | 35 => 975000000000
  | 36 => 983000000000
  | 37 => 1082000000000
  | 39 => 995000000000
  | 40 => 995000000000
  | 41 => 1090000000000
  | 43 => 1094000000000
  | 44 => 1022000000000
  | 45 => 982000000000
  | 47 => 1100000000000
  | 48 => 1006000000000
  | 49 => 1063000000000
  | 51 => 1020000000000
  | 52 => 1038000000000
  | 53 => 1109000000000
  | 55 => 1016000000000
  | 56 => 1027000000000
  | 57 => 1030000000000
  | 59 => 1116000000000
  | 60 => 953000000000
  | 61 => 1119000000000
  | 63 => 1012000000000
  | 64 => 1097000000000
  | 65 => 1031000000000
  | 67 => 1125000000000
  | 68 => 1062000000000
  | 69 => 1046000000000
  | 71 => 1129000000000
  | 72 => 1035000000000
  | 73 => 1130000000000
  | 75 => 1017000000000
  | 76 => 1071000000000
  | 77 => 1044000000000
  | 79 => 1135000000000
  | 80 => 1044000000000
  | 81 => 1086000000000
  | 83 => 1138000000000
  | 84 => 985000000000
  | 85 => 1053000000000
  | 87 => 1064000000000
  | 88 => 1068000000000
  | 89 => 1143000000000
  | 91 => 1057000000000
  | 92 => 1087000000000
  | 93 => 1069000000000
  | 95 => 1062000000000
  | 96 => 1054000000000
  | 97 => 1148000000000
  | 99 => 1051000000000
  | 100 => 1058000000000
  | 101 => 1150000000000
  | 103 => 1151000000000
  | 104 => 1082000000000
  | 105 => 980000000000
  | _ => 1200000000000

theorem bound_862_to_840_2n1 {d a n:ℕ} (hn:800000000000 ≤ n)
    (h862:|∑ m ∈ Finset.range (n+1) with m % d = a % d, ArithmeticFunction.vonMangoldt m -
      (n:ℝ)/(d.totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ))) :
    ∑ m ∈ Finset.range (n+1) with m % d = a % d, ArithmeticFunction.vonMangoldt m -
      (n:ℝ)/(d.totient:ℝ) ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) := by
  have hnR:(800000000000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0:(0:ℝ) < (n:ℝ) := by linarith only [hnR]
  have h2n1_pos:(0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
  have hlogn_ge27:(27:ℝ) ≤ Real.log (n:ℝ) := by
    have h2:=Y3.1; have h5:=Y5.1
    have h8eq:(800000000000:ℝ) = (2:ℝ)^(14:ℕ)*(5:ℝ)^(11:ℕ) := by norm_num
    have hlog8:Real.log (800000000000:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log (by positivity) hnR
    rw [h8eq,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog8
    norm_num only [Nat.cast_ofNat] at hlog8
    linarith only [h2,h5,hlog8]
  have hlog2n1:Real.log ((2*n+1:ℕ):ℝ) ≤ Real.log (n:ℝ) + (69315:ℝ)/100000 := by
    have h2n1_le:((2*n+1:ℕ):ℝ) ≤ (2000001:ℝ)/1000000 * (n:ℝ) := by push_cast; linarith only [hnR]
    have hle:Real.log ((2*n+1:ℕ):ℝ) ≤ Real.log (((2000001:ℝ)/1000000) * (n:ℝ)) :=
      Real.log_le_log h2n1_pos h2n1_le
    rw [Real.log_mul (by norm_num) hn0.ne'] at hle
    have hr:=(Zi (r:=((2000001:ℝ)/1000000)) (s:=(2:ℝ)) (by norm_num) (by norm_num)).2
    have h2:=Y3.2
    linarith only [hle,hr,h2]
  have hden:840*Real.log ((2*n+1:ℕ):ℝ) ≤ 862*Real.log (n:ℝ) := by linarith only [hlog2n1,hlogn_ge27]
  have hden0:0 < 840*Real.log ((2*n+1:ℕ):ℝ) := by
    have:Real.log (n:ℝ) ≤ Real.log ((2*n+1:ℕ):ℝ) := Real.log_le_log hn0 (by push_cast; linarith only [hnR])
    linarith only [this,hlogn_ge27]
  have hfrac:(n:ℝ)/(862*Real.log (n:ℝ)) ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) :=
    div_le_div_of_nonneg_left hn0.le hden0 hden
  exact (abs_le.mp h862).2.trans hfrac

theorem tail_17 (a n:ℕ) (ha:a.Coprime 17) (hn:Xcut64 17 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 17 = a % 17, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((17:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 17 = 16:=by decide
  have hφ:((17:ℕ).totient:ℝ) = 16:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 17,Real.log (χ.conductor:ℝ)) ≤ (((17:ℕ).totient:ℝ) - 1)*((28333:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(17,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 17:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 17 → Real.log (q:ℝ) = (([(17,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 17:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 17:=by
        have:∀ k ∈ Finset.Icc 1 17,k ∣ 17 → k = 1 ∨ k = 17:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=17) [(17,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp17:=plog_17
    norm_num; linarith only [hp17]
  have hbeta:((16661:ℝ)/5000) ≤ Real.log ((56:ℝ)/2) ∧ Real.log ((56:ℝ)/2) ≤ ((33323:ℝ)/10000):=by
    rw [show (56:ℝ)/2 = (28:ℝ) by norm_num]
    have hs:=Zj (3) (7) (-4) (((17496:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(28:ℝ)) (s:=((17496:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (17:ℝ) ≤ ((28333:ℝ)/10000):=by
    have hs:=Zj (-1) (12) (-6) (((531441:ℝ)/31250)) (by norm_num)
    have hr:=(Zi (r:=(17:ℝ)) (s:=((531441:ℝ)/31250)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1014000000000:ℕ):ℝ) ≤ ((5529:ℝ)/200):=by
    have Ya:((1014000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1014:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-16) (12) (3) (((66430125:ℝ)/65536)) (by norm_num)
    have hr:=(Zi (r:=(1014:ℝ)) (s:=((66430125:ℝ)/65536)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((28333:ℝ)/10000) - ((16661:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(143701:ℝ)/500000):=by
    have h1:(((28333:ℝ)/10000) - ((16661:ℝ)/5000))/(2*Real.pi) ≤ (((28333:ℝ)/10000) - ((16661:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((33323:ℝ)/10000)^2/2 - ((28333:ℝ)/10000)*((16661:ℝ)/5000))/Real.pi + 0.416*((33323:ℝ)/10000) + 1.922*((28333:ℝ)/10000) + 11.232 ≤ ((1682593:ℝ)/100000):=by
    have h1:(((33323:ℝ)/10000)^2/2 - ((28333:ℝ)/10000)*((16661:ℝ)/5000))/Real.pi ≤ (((33323:ℝ)/10000)^2/2 - ((28333:ℝ)/10000)*((16661:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=17) (a:=a) (X:=1014000000000) (c:=56) (L_avg:=((28333:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(6737:ℝ)/25000)) (A0:=((96401:ℝ)/5000))
    (u_hi:=((5529:ℝ)/200)) (s_lo:=1006975)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((323:ℝ)/10000000)) (ex1:=((51:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_19 (a n:ℕ) (ha:a.Coprime 19) (hn:Xcut64 19 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 19 = a % 19, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((19:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 19 = 18:=by decide
  have hφ:((19:ℕ).totient:ℝ) = 18:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 19,Real.log (χ.conductor:ℝ)) ≤ (((19:ℕ).totient:ℝ) - 1)*((5889:ℝ)/2000):=by
    have hl_dvd:∀ pm ∈ ([(19,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 19:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 19 → Real.log (q:ℝ) = (([(19,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 19:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 19:=by
        have:∀ k ∈ Finset.Icc 1 19,k ∣ 19 → k = 1 ∨ k = 19:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=19) [(19,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp19:=plog_19
    norm_num; linarith only [hp19]
  have hbeta:((34657:ℝ)/10000) ≤ Real.log ((64:ℝ)/2) ∧ Real.log ((64:ℝ)/2) ≤ ((17329:ℝ)/5000):=by
    rw [show (64:ℝ)/2 = (32:ℝ) by norm_num]
    have hs:=Zj (5) (0) (0) (((32:ℝ)/1)) (by norm_num)
    have hr:=Zi (r:=(32:ℝ)) (s:=((32:ℝ)/1)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (19:ℝ) ≤ ((5889:ℝ)/2000):=by
    have hs:=Zj (-6) (5) (1) (((1215:ℝ)/64)) (by norm_num)
    have hr:=(Zi (r:=(19:ℝ)) (s:=((1215:ℝ)/64)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1025000000000:ℕ):ℝ) ≤ ((138279:ℝ)/5000):=by
    have Ya:((1025000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1025:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-5) (8) (1) (((32805:ℝ)/32)) (by norm_num)
    have hr:=(Zi (r:=(1025:ℝ)) (s:=((32805:ℝ)/32)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((5889:ℝ)/2000) - ((34657:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(290951:ℝ)/1000000):=by
    have h1:(((5889:ℝ)/2000) - ((34657:ℝ)/10000))/(2*Real.pi) ≤ (((5889:ℝ)/2000) - ((34657:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((17329:ℝ)/5000)^2/2 - ((5889:ℝ)/2000)*((34657:ℝ)/10000))/Real.pi + 0.416*((17329:ℝ)/5000) + 1.922*((5889:ℝ)/2000) + 11.232 ≤ ((1699657:ℝ)/100000):=by
    have h1:(((17329:ℝ)/5000)^2/2 - ((5889:ℝ)/2000)*((34657:ℝ)/10000))/Real.pi ≤ (((17329:ℝ)/5000)^2/2 - ((5889:ℝ)/2000)*((34657:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=19) (a:=a) (X:=1025000000000) (c:=64) (L_avg:=((5889:ℝ)/2000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(27483:ℝ)/100000)) (A0:=((98069:ℝ)/5000))
    (u_hi:=((138279:ℝ)/5000)) (s_lo:=1012422)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((41:ℝ)/1250000)) (ex1:=((13:ℝ)/1250000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_21 (a n:ℕ) (ha:a.Coprime 21) (hn:Xcut64 21 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 21 = a % 21, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((21:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 21 = 12:=by decide
  have hφ:((21:ℕ).totient:ℝ) = 12:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 21,Real.log (χ.conductor:ℝ)) ≤ (((21:ℕ).totient:ℝ) - 1)*((23683:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(3,7),(7,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 21:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 21 → Real.log (q:ℝ) = (([(3,7),(7,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 21:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 7 ∨ q = 21:=by
        have:∀ k ∈ Finset.Icc 1 21,k ∣ 21 → k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 21:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(21:ℝ) = (3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=21) [(3,7),(7,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot7:Nat.totient 7 = 6:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot7]
    have hp3:=plog_3; have hp7:=plog_7
    norm_num; linarith only [hp3,hp7]
  have hbeta:((7361:ℝ)/2500) ≤ Real.log ((38:ℝ)/2) ∧ Real.log ((38:ℝ)/2) ≤ ((5889:ℝ)/2000):=by
    rw [show (38:ℝ)/2 = (19:ℝ) by norm_num]
    have hs:=Zj (-6) (5) (1) (((1215:ℝ)/64)) (by norm_num)
    have hr:=Zi (r:=(19:ℝ)) (s:=((1215:ℝ)/64)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (21:ℝ) ≤ ((15223:ℝ)/5000):=by
    have hs:=Zj (1) (8) (-4) (((13122:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(21:ℝ)) (s:=((13122:ℝ)/625)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((933000000000:ℕ):ℝ) ≤ ((275617:ℝ)/10000):=by
    have Ya:((933000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(933:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (5) (6) (-2) (((23328:ℝ)/25)) (by norm_num)
    have hr:=(Zi (r:=(933:ℝ)) (s:=((23328:ℝ)/25)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((23683:ℝ)/10000) - ((7361:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(299689:ℝ)/1000000):=by
    have h1:(((23683:ℝ)/10000) - ((7361:ℝ)/2500))/(2*Real.pi) ≤ (((23683:ℝ)/10000) - ((7361:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((5889:ℝ)/2000)^2/2 - ((23683:ℝ)/10000)*((7361:ℝ)/2500))/Real.pi + 0.416*((5889:ℝ)/2000) + 1.922*((23683:ℝ)/10000) + 11.232 ≤ ((1616903:ℝ)/100000):=by
    have h1:(((5889:ℝ)/2000)^2/2 - ((23683:ℝ)/10000)*((7361:ℝ)/2500))/Real.pi ≤ (((5889:ℝ)/2000)^2/2 - ((23683:ℝ)/10000)*((7361:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=21) (a:=a) (X:=933000000000) (c:=38) (L_avg:=((23683:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(6869:ℝ)/25000)) (A0:=((179937:ℝ)/10000))
    (u_hi:=((275617:ℝ)/10000)) (s_lo:=965919)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((151:ℝ)/5000000)) (ex1:=((53:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_23 (a n:ℕ) (ha:a.Coprime 23) (hn:Xcut64 23 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 23 = a % 23, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((23:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 23 = 22:=by decide
  have hφ:((23:ℕ).totient:ℝ) = 22:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 23,Real.log (χ.conductor:ℝ)) ≤ (((23:ℕ).totient:ℝ) - 1)*((6271:ℝ)/2000):=by
    have hl_dvd:∀ pm ∈ ([(23,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 23:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 23 → Real.log (q:ℝ) = (([(23,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 23:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 23:=by
        have:∀ k ∈ Finset.Icc 1 23,k ∣ 23 → k = 1 ∨ k = 23:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=23) [(23,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp23:=plog_23
    norm_num; linarith only [hp23]
  have hbeta:((291:ℝ)/80) ≤ Real.log ((76:ℝ)/2) ∧ Real.log ((76:ℝ)/2) ≤ ((4547:ℝ)/1250):=by
    rw [show (76:ℝ)/2 = (38:ℝ) by norm_num]
    have hs:=Zj (-5) (5) (1) (((1215:ℝ)/32)) (by norm_num)
    have hr:=Zi (r:=(38:ℝ)) (s:=((1215:ℝ)/32)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (23:ℝ) ≤ ((6271:ℝ)/2000):=by
    have hs:=Zj (21) (-6) (-3) (((2097152:ℝ)/91125)) (by norm_num)
    have hr:=(Zi (r:=(23:ℝ)) (s:=((2097152:ℝ)/91125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1043000000000:ℕ):ℝ) ≤ ((69183:ℝ)/2500):=by
    have Ya:((1043000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1043:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-15) (7) (6) (((34171875:ℝ)/32768)) (by norm_num)
    have hr:=(Zi (r:=(1043:ℝ)) (s:=((34171875:ℝ)/32768)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((6271:ℝ)/2000) - ((291:ℝ)/80))/(2*Real.pi) - 0.208 ≤ (-(57579:ℝ)/200000):=by
    have h1:(((6271:ℝ)/2000) - ((291:ℝ)/80))/(2*Real.pi) ≤ (((6271:ℝ)/2000) - ((291:ℝ)/80))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((4547:ℝ)/1250)^2/2 - ((6271:ℝ)/2000)*((291:ℝ)/80))/Real.pi + 0.416*((4547:ℝ)/1250) + 1.922*((6271:ℝ)/2000) + 11.232 ≤ ((1724719:ℝ)/100000):=by
    have h1:(((4547:ℝ)/1250)^2/2 - ((6271:ℝ)/2000)*((291:ℝ)/80))/Real.pi ≤ (((4547:ℝ)/1250)^2/2 - ((6271:ℝ)/2000)*((291:ℝ)/80))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=23) (a:=a) (X:=1043000000000) (c:=76) (L_avg:=((6271:ℝ)/2000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(13743:ℝ)/50000)) (A0:=((99619:ℝ)/5000))
    (u_hi:=((69183:ℝ)/2500)) (s_lo:=1021273)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((21:ℝ)/625000)) (ex1:=((107:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_25 (a n:ℕ) (ha:a.Coprime 25) (hn:Xcut64 25 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 25 = a % 25, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((25:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 25 = 20:=by decide
  have hφ:((25:ℕ).totient:ℝ) = 20:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 25,Real.log (χ.conductor:ℝ)) ≤ (((25:ℕ).totient:ℝ) - 1)*((1853:ℝ)/625):=by
    have hl_dvd:∀ pm ∈ ([(5,5),(5,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 25:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 25 → Real.log (q:ℝ) = (([(5,5),(5,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 25:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 5 ∨ q = 25:=by
        have:∀ k ∈ Finset.Icc 1 25,k ∣ 25 → k = 1 ∨ k = 5 ∨ k = 25:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(25:ℝ) = (5:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=25) [(5,5),(5,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    have htot5:Nat.totient 5 = 4:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1,htot5]
    have hp5:=plog_5
    norm_num; linarith only [hp5]
  have hbeta:((35553:ℝ)/10000) ≤ Real.log ((70:ℝ)/2) ∧ Real.log ((70:ℝ)/2) ≤ ((17777:ℝ)/5000):=by
    rw [show (70:ℝ)/2 = (35:ℝ) by norm_num]
    have hs:=Zj (1) (7) (-3) (((4374:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(35:ℝ)) (s:=((4374:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (25:ℝ) ≤ ((32189:ℝ)/10000):=by
    have hs:=Zj (0) (0) (2) (((25:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(25:ℝ)) (s:=((25:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1011000000000:ℕ):ℝ) ≤ ((13821:ℝ)/500):=by
    have Ya:((1011000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1011:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (14) (-4) (1) (((81920:ℝ)/81)) (by norm_num)
    have hr:=(Zi (r:=(1011:ℝ)) (s:=((81920:ℝ)/81)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((1853:ℝ)/625) - ((35553:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(15099:ℝ)/50000):=by
    have h1:(((1853:ℝ)/625) - ((35553:ℝ)/10000))/(2*Real.pi) ≤ (((1853:ℝ)/625) - ((35553:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((17777:ℝ)/5000)^2/2 - ((1853:ℝ)/625)*((35553:ℝ)/10000))/Real.pi + 0.416*((17777:ℝ)/5000) + 1.922*((1853:ℝ)/625) + 11.232 ≤ ((1706603:ℝ)/100000):=by
    have h1:(((17777:ℝ)/5000)^2/2 - ((1853:ℝ)/625)*((35553:ℝ)/10000))/Real.pi ≤ (((17777:ℝ)/5000)^2/2 - ((1853:ℝ)/625)*((35553:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=25) (a:=a) (X:=1011000000000) (c:=70) (L_avg:=((1853:ℝ)/625))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28693:ℝ)/100000)) (A0:=((197187:ℝ)/10000))
    (u_hi:=((13821:ℝ)/500)) (s_lo:=1005484)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((329:ℝ)/10000000)) (ex1:=((27:ℝ)/2500000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_27 (a n:ℕ) (ha:a.Coprime 27) (hn:Xcut64 27 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 27 = a % 27, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((27:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 27 = 18:=by decide
  have hφ:((27:ℕ).totient:ℝ) = 18:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 27,Real.log (χ.conductor:ℝ)) ≤ (((27:ℕ).totient:ℝ) - 1)*((14541:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(3,9),(3,3),(3,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 27:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 27 → Real.log (q:ℝ) = (([(3,9),(3,3),(3,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 27:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 9 ∨ q = 27:=by
        have:∀ k ∈ Finset.Icc 1 27,k ∣ 27 → k = 1 ∨ k = 3 ∨ k = 9 ∨ k = 27:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(9:ℝ) = (3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(27:ℝ) = (3:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=27) [(3,9),(3,3),(3,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    have htot3:Nat.totient 3 = 2:=by decide
    have htot9:Nat.totient 9 = 6:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1,htot3,htot9]
    have hp3:=plog_3
    norm_num; linarith only [hp3]
  have hbeta:((34657:ℝ)/10000) ≤ Real.log ((64:ℝ)/2) ∧ Real.log ((64:ℝ)/2) ≤ ((17329:ℝ)/5000):=by
    rw [show (64:ℝ)/2 = (32:ℝ) by norm_num]
    have hs:=Zj (5) (0) (0) (((32:ℝ)/1)) (by norm_num)
    have hr:=Zi (r:=(32:ℝ)) (s:=((32:ℝ)/1)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (27:ℝ) ≤ ((32959:ℝ)/10000):=by
    have hs:=Zj (0) (3) (0) (((27:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(27:ℝ)) (s:=((27:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1014000000000:ℕ):ℝ) ≤ ((5529:ℝ)/200):=by
    have Ya:((1014000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1014:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-16) (12) (3) (((66430125:ℝ)/65536)) (by norm_num)
    have hr:=(Zi (r:=(1014:ℝ)) (s:=((66430125:ℝ)/65536)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((14541:ℝ)/5000) - ((34657:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(37091:ℝ)/125000):=by
    have h1:(((14541:ℝ)/5000) - ((34657:ℝ)/10000))/(2*Real.pi) ≤ (((14541:ℝ)/5000) - ((34657:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((17329:ℝ)/5000)^2/2 - ((14541:ℝ)/5000)*((34657:ℝ)/10000))/Real.pi + 0.416*((17329:ℝ)/5000) + 1.922*((14541:ℝ)/5000) + 11.232 ≤ ((424171:ℝ)/25000):=by
    have h1:(((17329:ℝ)/5000)^2/2 - ((14541:ℝ)/5000)*((34657:ℝ)/10000))/Real.pi ≤ (((17329:ℝ)/5000)^2/2 - ((14541:ℝ)/5000)*((34657:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=27) (a:=a) (X:=1014000000000) (c:=64) (L_avg:=((14541:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28029:ℝ)/100000)) (A0:=((195857:ℝ)/10000))
    (u_hi:=((5529:ℝ)/200)) (s_lo:=1006975)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((163:ℝ)/5000000)) (ex1:=((11:ℝ)/1000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_29 (a n:ℕ) (ha:a.Coprime 29) (hn:Xcut64 29 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 29 = a % 29, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((29:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 29 = 28:=by decide
  have hφ:((29:ℕ).totient:ℝ) = 28:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 29,Real.log (χ.conductor:ℝ)) ≤ (((29:ℕ).totient:ℝ) - 1)*((33673:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(29,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 29:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 29 → Real.log (q:ℝ) = (([(29,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 29:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 29:=by
        have:∀ k ∈ Finset.Icc 1 29,k ∣ 29 → k = 1 ∨ k = 29:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=29) [(29,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp29:=plog_29
    norm_num; linarith only [hp29]
  have hbeta:((19459:ℝ)/5000) ≤ Real.log ((98:ℝ)/2) ∧ Real.log ((98:ℝ)/2) ≤ ((38919:ℝ)/10000):=by
    rw [show (98:ℝ)/2 = (49:ℝ) by norm_num]
    have hs:=Zj (17) (6) (-9) (((95551488:ℝ)/1953125)) (by norm_num)
    have hr:=Zi (r:=(49:ℝ)) (s:=((95551488:ℝ)/1953125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (29:ℝ) ≤ ((33673:ℝ)/10000):=by
    have hs:=Zj (21) (3) (-9) (((56623104:ℝ)/1953125)) (by norm_num)
    have hr:=(Zi (r:=(29:ℝ)) (s:=((56623104:ℝ)/1953125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1063000000000:ℕ):ℝ) ≤ ((138461:ℝ)/5000):=by
    have Ya:((1063000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1063:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-2) (12) (-3) (((531441:ℝ)/500)) (by norm_num)
    have hr:=(Zi (r:=(1063:ℝ)) (s:=((531441:ℝ)/500)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((33673:ℝ)/10000) - ((19459:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(72869:ℝ)/250000):=by
    have h1:(((33673:ℝ)/10000) - ((19459:ℝ)/5000))/(2*Real.pi) ≤ (((33673:ℝ)/10000) - ((19459:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((38919:ℝ)/10000)^2/2 - ((33673:ℝ)/10000)*((19459:ℝ)/5000))/Real.pi + 0.416*((38919:ℝ)/10000) + 1.922*((33673:ℝ)/10000) + 11.232 ≤ ((439057:ℝ)/25000):=by
    have h1:(((38919:ℝ)/10000)^2/2 - ((33673:ℝ)/10000)*((19459:ℝ)/5000))/Real.pi ≤ (((38919:ℝ)/10000)^2/2 - ((33673:ℝ)/10000)*((19459:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=29) (a:=a) (X:=1063000000000) (c:=98) (L_avg:=((33673:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(1757:ℝ)/6250)) (A0:=((51103:ℝ)/2500))
    (u_hi:=((138461:ℝ)/5000)) (s_lo:=1031018)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((173:ℝ)/5000000)) (ex1:=((111:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_31 (a n:ℕ) (ha:a.Coprime 31) (hn:Xcut64 31 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 31 = a % 31, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((31:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 31 = 30:=by decide
  have hφ:((31:ℕ).totient:ℝ) = 30:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 31,Real.log (χ.conductor:ℝ)) ≤ (((31:ℕ).totient:ℝ) - 1)*((1717:ℝ)/500):=by
    have hl_dvd:∀ pm ∈ ([(31,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 31:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 31 → Real.log (q:ℝ) = (([(31,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 31:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 31:=by
        have:∀ k ∈ Finset.Icc 1 31,k ∣ 31 → k = 1 ∨ k = 31:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=31) [(31,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp31:=plog_31
    norm_num; linarith only [hp31]
  have hbeta:((4939:ℝ)/1250) ≤ Real.log ((104:ℝ)/2) ∧ Real.log ((104:ℝ)/2) ≤ ((39513:ℝ)/10000):=by
    rw [show (104:ℝ)/2 = (52:ℝ) by norm_num]
    have hs:=Zj (13) (-9) (3) (((1024000:ℝ)/19683)) (by norm_num)
    have hr:=Zi (r:=(52:ℝ)) (s:=((1024000:ℝ)/19683)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (31:ℝ) ≤ ((1717:ℝ)/500):=by
    have hs:=Zj (-4) (-9) (10) (((9765625:ℝ)/314928)) (by norm_num)
    have hr:=(Zi (r:=(31:ℝ)) (s:=((9765625:ℝ)/314928)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1068000000000:ℕ):ℝ) ≤ ((276969:ℝ)/10000):=by
    have Ya:((1068000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1068:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-8) (7) (3) (((273375:ℝ)/256)) (by norm_num)
    have hr:=(Zi (r:=(1068:ℝ)) (s:=((273375:ℝ)/256)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((1717:ℝ)/500) - ((4939:ℝ)/1250))/(2*Real.pi) - 0.208 ≤ (-(145157:ℝ)/500000):=by
    have h1:(((1717:ℝ)/500) - ((4939:ℝ)/1250))/(2*Real.pi) ≤ (((1717:ℝ)/500) - ((4939:ℝ)/1250))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((39513:ℝ)/10000)^2/2 - ((1717:ℝ)/500)*((4939:ℝ)/1250))/Real.pi + 0.416*((39513:ℝ)/10000) + 1.922*((1717:ℝ)/500) + 11.232 ≤ ((882089:ℝ)/50000):=by
    have h1:(((39513:ℝ)/10000)^2/2 - ((1717:ℝ)/500)*((4939:ℝ)/1250))/Real.pi ≤ (((39513:ℝ)/10000)^2/2 - ((1717:ℝ)/500)*((4939:ℝ)/1250))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=31) (a:=a) (X:=1068000000000) (c:=104) (L_avg:=((1717:ℝ)/500))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28069:ℝ)/100000)) (A0:=((41053:ℝ)/2000))
    (u_hi:=((276969:ℝ)/10000)) (s_lo:=1033440)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((349:ℝ)/10000000)) (ex1:=((7:ℝ)/625000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_32 (a n:ℕ) (ha:a.Coprime 32) (hn:Xcut64 32 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 32 = a % 32, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((32:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 32 = 16:=by decide
  have hφ:((32:ℕ).totient:ℝ) = 16:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 32,Real.log (χ.conductor:ℝ)) ≤ (((32:ℕ).totient:ℝ) - 1)*((1183:ℝ)/400):=by
    have hl_dvd:∀ pm ∈ ([(2,16),(2,8),(2,4),(2,2),(2,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 32:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 32 → Real.log (q:ℝ) = (([(2,16),(2,8),(2,4),(2,2),(2,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 32:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32:=by
        have:∀ k ∈ Finset.Icc 1 32,k ∣ 32 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 32:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(8:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(16:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(32:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=32) [(2,16),(2,8),(2,4),(2,2),(2,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    have htot2:Nat.totient 2 = 1:=by decide
    have htot4:Nat.totient 4 = 2:=by decide
    have htot8:Nat.totient 8 = 4:=by decide
    have htot16:Nat.totient 16 = 8:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1,htot2,htot4,htot8,htot16]
    have hp2:=plog_2
    norm_num; linarith only [hp2]
  have hbeta:((16661:ℝ)/5000) ≤ Real.log ((56:ℝ)/2) ∧ Real.log ((56:ℝ)/2) ≤ ((33323:ℝ)/10000):=by
    rw [show (56:ℝ)/2 = (28:ℝ) by norm_num]
    have hs:=Zj (3) (7) (-4) (((17496:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(28:ℝ)) (s:=((17496:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (32:ℝ) ≤ ((17329:ℝ)/5000):=by
    have hs:=Zj (5) (0) (0) (((32:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(32:ℝ)) (s:=((32:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1049000000000:ℕ):ℝ) ≤ ((276789:ℝ)/10000):=by
    have Ya:((1049000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1049:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (17) (0) (-3) (((131072:ℝ)/125)) (by norm_num)
    have hr:=(Zi (r:=(1049:ℝ)) (s:=((131072:ℝ)/125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((1183:ℝ)/400) - ((16661:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(53527:ℝ)/200000):=by
    have h1:(((1183:ℝ)/400) - ((16661:ℝ)/5000))/(2*Real.pi) ≤ (((1183:ℝ)/400) - ((16661:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((33323:ℝ)/10000)^2/2 - ((1183:ℝ)/400)*((16661:ℝ)/5000))/Real.pi + 0.416*((33323:ℝ)/10000) + 1.922*((1183:ℝ)/400) + 11.232 ≤ ((1693291:ℝ)/100000):=by
    have h1:(((33323:ℝ)/10000)^2/2 - ((1183:ℝ)/400)*((16661:ℝ)/5000))/Real.pi ≤ (((33323:ℝ)/10000)^2/2 - ((1183:ℝ)/400)*((16661:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=32) (a:=a) (X:=1049000000000) (c:=56) (L_avg:=((1183:ℝ)/400))
    (A2:=((199:ℝ)/5000)) (A1:=(-(5019:ℝ)/20000)) (A0:=((38761:ℝ)/2000))
    (u_hi:=((276789:ℝ)/10000)) (s_lo:=1024207)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((41:ℝ)/1250000)) (ex1:=((7:ℝ)/625000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn

end AnalyticTail64

end
