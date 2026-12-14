import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Lambda
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part040
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.SignedBoxes

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/PrimeBoxes.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
namespace Zsqrt3Chen.HinzScalarPrimeInputs

open HinzVaughan GoldenTypeI HinzDivisorMoment HinzDivisorEnergy HinzMitsuiUnweightedSector
open HinzPrimePsiBridge HinzHigherPrimePowers HinzHighPrimeMean ZS3Mitsui Filter
open scoped Classical BigOperators

private def Box (o : Bool) (r s U V : ℝ) (S : Finset GI) : Prop :=
  ∀ n, n ∈ S ↔ 0 < σ r n ∧ σ r n ≤ U ∧ 0 < axis o s n ∧ axis o s n ≤ V

private theorem clip_iff {x W Z : ℝ} (hx : 0 < x) :
    x ≤ max 0 (min W Z) ↔ x ≤ W ∧ x ≤ Z := by
  rw [le_max_iff,le_min_iff,or_iff_right (not_le.mpr hx)]

private theorem box_cutoff (o : Bool) {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2)
    (hw : 0< W) (hh : 0< H) (z : ℝ×ℝ) :
    Box o r s (max 0 (min W z.1)) (max 0 (min H z.2))
      (oriented_cutoffPoints o tr nm 0 0 hw hh z.1 z.2) := by
  intro n
  simp only [oriented_cutoffPoints, Finset.mem_filter, mem_oriented_cellPoints,
    oriented_inCell,zero_add]
  constructor
  · rintro ⟨⟨ha,hb,hc,hd⟩,he,hf⟩
    exact ⟨ha,(clip_iff ha).mpr ⟨hb,he⟩,hc,(clip_iff hc).mpr ⟨hd,hf⟩⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨⟨ha,((clip_iff ha).mp hb).1,hc,((clip_iff hc).mp hd).1⟩,
      ((clip_iff ha).mp hb).2,((clip_iff hc).mp hd).2⟩

private theorem roots {r s : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3< r) :
    r = 3 + Real.sqrt 11 ∧ s = 3 - Real.sqrt 11 ∧ Real.log ((1+3*r)^2) = 2*Real.log etaR := by
  have hh : (r-3)^2 = 11 := by linear_combination r*tr - nm
  have he : r-3 = Real.sqrt 11 := by rw [←hh,Real.sqrt_sq (sub_nonneg.mpr hr.le)]
  have he' : 1+3*r = etaR := by unfold etaR; linarith
  exact ⟨by linarith,by linarith,by rw [he',Real.log_pow]; norm_num⟩

private theorem signed_spec (o : Bool) {r s U V : ℝ} (tr : r+s=6) (nm : r*s= -2)
    (hr : 3< r) {S : Finset GI} (hS : Box o r s U V S) :
    SignedBoxSpec o U V (S.image toOrder.symm) := by
  intro z
  have hmem : z ∈ S.image toOrder.symm ↔ toOrder z ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨n,hn,rfl⟩
      rwa [RingEquiv.apply_symm_apply]
    · exact fun h => ⟨toOrder z,h,RingEquiv.symm_apply_apply toOrder z⟩
  obtain ⟨hr',hs',_⟩ := roots tr nm hr
  have e1 : σ r (toOrder z) = emb1 z := by simp [σ,toOrder,emb1,hr']; ring
  have e2 : σ s (toOrder z) = emb2 z := by simp [σ,toOrder,emb2,hs']; ring
  rw [hmem, hS (toOrder z), e1]
  have habs : |axis o s (toOrder z)| = |emb2 z| := by cases o <;> simp [axis,e2]
  have hsign (h1 : 0 < emb1 z) :
      0 < axis o s (toOrder z) ↔ (if o then z.norm < 0 else 0 < z.norm) := by
    cases o
    · change 0 < σ s (toOrder z) ↔ 0 < z.norm
      rw [e2, ←mul_pos_iff_of_pos_left h1, emb1_mul_emb2]
      norm_cast
    · change 0 < -σ s (toOrder z) ↔ z.norm < 0
      rw [e2, ←mul_pos_iff_of_pos_left h1, mul_neg, emb1_mul_emb2, neg_pos]
      norm_cast
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨ha,(hsign ha).mp hc,hb,by rwa [←habs,abs_of_pos hc]⟩
  · rintro ⟨ha,hb,hc,hd⟩
    have he := (hsign ha).mpr hb
    exact ⟨ha,hc,he,by rwa [←habs,abs_of_pos he] at hd⟩

private theorem transport_char {d : Ideal GI} (hd : d ≠ ⊥)
    (ψ : MulChar (GI ⧸ d) ℂ) (hψ : ψ ≠ 1) :
    ∃ a : ZS3, a ≠ 0 ∧ (qnorm a : ℝ) = normI d ∧ ∃ χ : QChar a, χ ≠ 1 ∧
      ∀ z, qCharEval χ z = ψ (Ideal.Quotient.mk d (toOrder z)) := by
  obtain ⟨b,hb⟩ := (inferInstance : d.IsPrincipal).principal
  let a := toOrder.symm b
  have e : toOrder a = b := RingEquiv.apply_symm_apply toOrder b
  have ha : d = prin (toOrder a) := by rw [e]; exact hb
  have ha0 : a ≠ 0 := by
    intro h
    exact hd (by rw [ha,h,map_zero,prin,Ideal.span_singleton_zero])
  have hmap : d = Ideal.map (toOrder : ZS3 →+* GI) (Ideal.span ({a} : Set ZS3)) := by
    rw [Ideal.map_span,Set.image_singleton]
    exact ha
  let f : QMod a ≃+* GI ⧸ d := Ideal.quotientEquiv _ _ toOrder hmap
  let χ : QChar a := {
    toFun := fun u => ψ (f u)
    map_one' := by simp
    map_mul' := by intros; simp
    map_nonunit' := fun u hu => MulChar.map_nonunit ψ (by
      intro h
      apply hu
      simpa only [RingEquiv.symm_apply_apply] using h.map f.symm) }
  have hχ : χ ≠ 1 := by
    intro h
    apply hψ
    apply MulChar.ext
    intro u
    have eχ : ψ (f (f.symm u)) = (1 : QChar a) (f.symm u) :=
      DFunLike.congr_fun h (f.symm u)
    rw [RingEquiv.apply_symm_apply,MulChar.one_apply (u.isUnit.map f.symm)] at eχ
    rw [eχ,MulChar.one_apply_coe]
  exact ⟨a,ha0,by rw [ha,normI_prin_toOrder],χ,hχ,fun _ => rfl⟩

private noncomputable def center {d : Ideal GI} (ψ : MulChar (GI ⧸ d) ℂ) (X : ℝ) : ℂ :=
  if ψ = 1 then ((X/(2*Real.log etaR) : ℝ):ℂ) else 0

private noncomputable def psiSum (S : Finset GI) (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ) : ℂ :=
  ∑ n∈S,(lambdaI (prin n):ℂ)*ψ (Ideal.Quotient.mk d n)

set_option maxHeartbeats 600000 in
private theorem signed_full (o : Bool) (hSiegel : QuadraticSiegelProp) (B C : ℕ) :
    ∃ K : ℝ, 0< K ∧ ∀ᶠ X : ℝ in atTop, ∀ {r s U V : ℝ} (tr : r+s=6) (nm : r*s= -2),
      3< r → 0< U → 0< V → U*V=X → ∀ S : Finset GI, Box o r s U V S →
      ∀ (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ), d≠⊥ → normI d≤(1+Real.log X)^B →
        (ψ=1 → d=⊤) → ‖psiSum S d ψ-center ψ X‖ ≤ K*X/(1+Real.log X)^C := by
  obtain ⟨K,hK,hS⟩ := zs3_signed_box_character_sw o hSiegel B C
  obtain ⟨M,hM,hP⟩ := zs3_signed_box_pnt o hSiegel C
  refine ⟨K+M,add_pos hK hM,?_⟩
  filter_upwards [hS,hP,eventually_ge_atTop (1:ℝ)] with X hSW hPNT hx
  intro r s U V tr nm hr hu hv he S hbox d ψ hd hn hchar
  have ht := signed_spec o tr nm hr hbox
  have hx' := zero_le_one.trans hx
  have hl := Real.log_nonneg hx
  have hΛ (n : GI) : qLambda (toOrder.symm n) = lambdaI (prin n) := by
    rw [←lambdaI_prin_toOrder,RingEquiv.apply_symm_apply]
  by_cases hp : ψ=1
  · have htop := hchar hp
    subst ψ
    letI : Subsingleton (GI ⧸ d) := Ideal.Quotient.subsingleton_iff.mpr htop
    have hone (n : GI) : (1 : MulChar (GI ⧸ d) ℂ) (Ideal.Quotient.mk d n) = 1 := by
      rw [Subsingleton.elim (Ideal.Quotient.mk d n) 1,map_one]
    have h := hPNT U V hu hv he _ ht
    rw [Finset.sum_image toOrder.symm.injective.injOn] at h
    simp only [hΛ] at h
    rw [center,if_pos rfl]
    simp only [psiSum,hone,mul_one,←Complex.ofReal_sum,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hK] : M ≤ K+M) hx') (by positivity))
  · obtain ⟨a,ha,heq,χ,hχ,heval⟩ := transport_char hd ψ hp
    have h := hSW U V hu hv he _ ht a ha (heq.le.trans hn) χ hχ
    rw [Finset.sum_image toOrder.symm.injective.injOn] at h
    simp only [heval,hΛ,RingEquiv.apply_symm_apply] at h
    rw [center,if_neg hp,sub_zero]
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hM] : K ≤ K+M) hx') (by positivity))

private theorem log_power_sqrt (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x)^N ≤ Real.sqrt x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^N)),
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow ((N+1:ℕ):ℝ)
      (by norm_num : (0:ℝ)<1/2)] with x hx hp
  rw [Real.rpow_natCast,←Real.sqrt_eq_rpow,pow_succ] at hp
  have hl : 1 ≤ Real.log x := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hx
  calc
    _ ≤ (2 * Real.log x)^N :=
      pow_le_pow_left₀ (by linarith only [hl]) (by linarith only [hl]) _
    _ ≤ Real.sqrt x := by
      rw [mul_pow,mul_comm]
      exact (mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_one.trans hl) N)).trans hp

set_option maxHeartbeats 600000 in
private theorem signed_small {o : Bool} {r s U V x : ℝ} (tr : r+s=6) (nm : r*s= -2)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hxy : U*V ≤ x) (hsmall : U*V ≤ Real.sqrt x)
    {S : Finset GI} (hS : Box o r s U V S) {d : Ideal GI} (hd : d≠⊥)
    (ψ : MulChar (GI ⧸ d) ℂ) (C : ℕ) (hx : 1 ≤ x)
    (hp : (1+Real.log x)^(C+1) ≤ Real.sqrt x) :
    ‖psiSum S d ψ - center ψ (U*V)‖ ≤ 3*x/(1+Real.log x)^C := by
  letI : Finite (GI ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hx0 := zero_le_one.trans hx
  have hl := Real.log_nonneg hx
  have hcard : (S.card:ℝ) ≤ 2 * Real.sqrt x := by
    rcases S.eq_empty_or_nonempty with h | ⟨n,hn⟩
    · rw [h,Finset.card_empty,Nat.cast_zero]
      positivity
    have hv' : 0< V := ((hS n).mp hn).2.2.1.trans_le ((hS n).mp hn).2.2.2
    have h := oriented_rectangle_pack o (L:=0) (V:=0) tr nm hu hv' S (by
      intro m hm
      obtain ⟨a,b,c,e⟩ := (hS m).mp hm
      simpa only [zero_add] using And.intro a.le (And.intro b (And.intro c.le e)))
    have h' : (S.card:ℝ) ≤ (⌊U*V⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith only [h',Nat.floor_le (mul_nonneg hu hv),hsmall,hs]
  have hsum : ‖psiSum S d ψ‖ ≤ 2*Real.sqrt x * Real.log x := by
    unfold psiSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n∈S,Real.log x := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        obtain ⟨a,b,c,e⟩ := (hS n).mp hn
        have hn0 : n≠0 := by rintro rfl; simpa [σ] using a
        have hn1 := normI_ge_one (prin_ne hn0)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (abs_nonneg _)
          (HinzImprimitiveError.norm_char_le_one ψ _)).trans ?_
        refine (abs_lambdaI_le_log (prin_ne hn0)).trans
          (Real.log_le_log (zero_lt_one.trans_le hn1) ?_)
        rw [norm_prin_axis o tr nm a.le c.le]
        exact (mul_le_mul b e c.le hu).trans hxy
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hl
  have hc : ‖center ψ (U*V)‖ ≤ Real.sqrt x := by
    unfold center
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]
      change |U * V / SignedBoxes.P| ≤ Real.sqrt x
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hu hv) SignedBoxes.P_pos.le)]
      exact (div_le_self (mul_nonneg hu hv) SignedBoxes.one_le_P).trans hsmall
    · rw [norm_zero]
      exact Real.sqrt_nonneg _
  refine (norm_sub_le _ _).trans ((add_le_add hsum hc).trans ?_)
  calc
    _ ≤ 3*Real.sqrt x*(1+Real.log x) := by nlinarith only [hs,hl]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity),mul_assoc,←pow_succ']
      have h := mul_le_mul_of_nonneg_left hp (by positivity : 0≤3*Real.sqrt x)
      simpa only [mul_assoc,Real.mul_self_sqrt hx0] using h

set_option maxHeartbeats 900000 in
private theorem signed_clipped (o : Bool) (hSiegel : QuadraticSiegelProp) (B C : ℕ) :
    ∃ K X₀ : ℝ, 0< K ∧ 1≤ X₀ ∧
    ∀ {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2), 3< r →
      ∀ (hw : 0< W) (hh : 0< H), X₀≤ W*H →
      ∀ (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ), d≠⊥ → normI d≤(1+Real.log (W*H))^B →
        (ψ=1 → d=⊤) → ∀ z : ℝ×ℝ,
        ‖psiSum (oriented_cutoffPoints o tr nm 0 0 hw hh z.1 z.2) d ψ -
          center ψ (clippedArea W H z)‖ ≤ K*(W*H)/(1+Real.log (W*H))^C := by
  obtain ⟨K,hK,hS⟩ := signed_full o hSiegel (2*B) C
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hS
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((log_power_sqrt (C+1)).and
    (Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop Y)))
  refine ⟨max 3 (K*2^C),max 1 T,lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (le_max_left _ _),
    le_max_left _ _,?_⟩
  intro r s W H tr nm hr hw hh hx d ψ hd hn hchar z
  let x := W*H
  let U := max 0 (min W z.1)
  let V := max 0 (min H z.2)
  let S := oriented_cutoffPoints o tr nm 0 0 hw hh z.1 z.2
  have hS : Box o r s U V S := box_cutoff o tr nm hw hh z
  have hu : 0 ≤ U := le_max_left _ _
  have hv : 0 ≤ V := le_max_left _ _
  have hxy : U*V ≤ x := mul_le_mul (max_le hw.le (min_le_left _ _))
    (max_le hh.le (min_le_left _ _)) hv hw.le
  have hx1 : 1≤ x := (le_max_left _ _).trans hx
  have hx0 := zero_lt_one.trans_le hx1
  have hl := Real.log_nonneg hx1
  obtain ⟨hpow,hT'⟩ := hT x ((le_max_right _ _).trans hx)
  change ‖psiSum S d ψ-center ψ (U*V)‖ ≤ max 3 (K*2^C)*x/(1+Real.log x)^C
  rcases le_total (U*V) (Real.sqrt x) with hs | hs
  · exact (signed_small tr nm hu hv hxy hs hS hd ψ C hx1 hpow).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le)
        (by positivity))
  have hy := (Real.sqrt_pos.mpr hx0).trans_le hs
  have hu' := pos_of_mul_pos_left hy hv
  have hv' := pos_of_mul_pos_right hy hu
  have hlog : 1+Real.log x ≤ (1+Real.log (U*V))^2 := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hx0) hs
    rw [Real.log_sqrt hx0.le] at h
    linarith only [h,sq_nonneg (Real.log (U*V))]
  have hn' : normI d ≤ (1+Real.log (U*V))^(2*B) := by
    rw [pow_mul]
    exact hn.trans (pow_le_pow_left₀ (by positivity) hlog B)
  have h := hY (U*V) (hT'.trans hs) tr nm hr hu' hv' rfl S hS d ψ hd hn' hchar
  have hlog' : 1+Real.log x ≤ 2*(1+Real.log (U*V)) := by
    have h' := Real.log_le_log (Real.sqrt_pos.mpr hx0) hs
    rw [Real.log_sqrt hx0.le] at h'
    linarith only [h']
  have hl' : 0 < 1+Real.log (U*V) := by linarith only [hl,hlog']
  refine h.trans ?_
  calc
    _ ≤ K*x/(1+Real.log (U*V))^C := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxy hK.le) (by positivity)
    _ ≤ (K*2^C)*x/(1+Real.log x)^C := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have he := pow_le_pow_left₀ (by positivity) hlog' C
      rw [mul_pow] at he
      exact (mul_le_mul_of_nonneg_left he (mul_pos hK hx0).le).trans_eq (by ring)
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      hx0.le) (by positivity)

theorem signed_lambda_sw (hSiegel : QuadraticSiegelProp) (B C : ℕ) :
    ∃ K X₀ : ℝ, 0< K ∧ 1≤ X₀ ∧
    ∀ (o : Bool) {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2), 3< r →
      ∀ (hw : 0< W) (hh : 0< H), X₀≤ W*H →
      ∀ (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ), d≠⊥ → normI d≤(1+Real.log (W*H))^B →
        ψ≠1 → ∀ z : ℝ×ℝ,
        ‖∑ n∈oriented_cutoffPoints o tr nm 0 0 hw hh z.1 z.2,
          (lambdaI (prin n):ℂ)*ψ (Ideal.Quotient.mk d n)‖ ≤ K*(W*H)/(1+Real.log (W*H))^C := by
  choose K X hK hX hS using fun o => signed_clipped o hSiegel B C
  refine ⟨max (K false) (K true),max (X false) (X true),
    (hK false).trans_le (le_max_left _ _),(hX false).trans (le_max_left _ _),?_⟩
  intro o r s W H tr nm hr hw hh hx d ψ hd hn hψ z
  have hX' : X o ≤ W*H := (show X o ≤ max (X false) (X true) by
    cases o; exact le_max_left _ _; exact le_max_right _ _).trans hx
  have hl := Real.log_nonneg ((hX o).trans hX')
  have h := hS o tr nm hr hw hh hX' d ψ hd hn (fun hp => (hψ hp).elim) z
  rw [center,if_neg hψ,sub_zero] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by cases o; exact le_max_left _ _; exact le_max_right _ _)
      (mul_pos hw hh).le) (by positivity))

private theorem top_norm : normI ⊤ = 1 := by
  rw [normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]

private theorem signed_lambda_upper_aux (o : Bool) (hSiegel : QuadraticSiegelProp)
    {r s ε : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3< r) (hε : 0<ε) :
    ∃ X : ℝ, 1≤ X ∧ ∀ {W H : ℝ} (hw : 0< W) (hh : 0< H), X≤ W*H →
      ∀ S : Finset GI, (∀ n∈S, 0<σ r n ∧ σ r n≤ W ∧ 0< axis o s n ∧ axis o s n≤ H) →
      (∑ n ∈ S,lambdaI (prin n)) ≤ (1/Real.log ((1+3*r)^2)+ε)*(W*H) := by
  obtain ⟨K,hK,hS⟩ := signed_full o hSiegel 0 1
  obtain ⟨X,hX⟩ := eventually_atTop.mp hS
  refine ⟨max 1 (max X (Real.exp (K/ε))),le_max_left _ _,?_⟩
  intro W H hw hh hx S hbox
  obtain ⟨hx1,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hxT,hxE⟩ := max_le_iff.mp hx'
  let T := oriented_cellPoints o tr nm 0 0 hw hh
  have ht : Box o r s W H T := by
    intro n
    simp only [T,mem_oriented_cellPoints,oriented_inCell,zero_add]
  have hs : S ⊆ T := fun n hn => (ht n).mpr (hbox n hn)
  have hsub : (∑ n ∈ S,lambdaI (prin n)) ≤ ∑ n ∈ T,lambdaI (prin n) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hs
    intro n _ _
    have hh' := lambdaI_prin_toOrder (toOrder.symm n)
    rw [RingEquiv.apply_symm_apply] at hh'
    rw [hh']
    exact qLambda_nonneg _
  have h := hX _ hxT tr nm hr hw hh rfl T ht ⊤ 1 top_ne_bot
    (by rw [top_norm,pow_zero]) (fun _ => rfl)
  letI : Subsingleton (GI ⧸ (⊤ : Ideal GI)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  have hone (n : GI) :
      (1 : MulChar (GI ⧸ (⊤ : Ideal GI)) ℂ) (Ideal.Quotient.mk ⊤ n) = 1 := by
    rw [Subsingleton.elim (Ideal.Quotient.mk (⊤ : Ideal GI) n) 1,map_one]
  rw [center,if_pos rfl] at h
  simp only [psiSum,hone,mul_one,←Complex.ofReal_sum,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,pow_one] at h
  have hl := Real.log_nonneg hx1
  have he : K/ε ≤ Real.log (W*H) := by
    have hh' := Real.log_le_log (Real.exp_pos _) hxE
    rwa [Real.log_exp] at hh'
  have hk : K*(W*H)/(1+Real.log (W*H)) ≤ ε*(W*H) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp he) (mul_pos hw hh).le,
      mul_pos hε (mul_pos hw hh)]
  rw [(roots tr nm hr).2.2]
  refine hsub.trans ?_
  have h' := (abs_le.mp h).2.trans hk
  rw [add_mul,one_div,inv_mul_eq_div]
  linarith only [h']

theorem signed_lambda_upper (hSiegel : QuadraticSiegelProp)
    {r s ε : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3< r) (hε : 0<ε) :
    ∃ X : ℝ, 1≤ X ∧ ∀ (o : Bool) {W H : ℝ} (hw : 0< W) (hh : 0< H), X≤ W*H →
      ∀ S : Finset GI, (∀ n∈S, 0<σ r n ∧ σ r n≤ W ∧ 0< axis o s n ∧ axis o s n≤ H) →
      (∑ n ∈ S,lambdaI (prin n)) ≤ (1/Real.log ((1+3*r)^2)+ε)*(W*H) := by
  choose X hX hS using fun o => signed_lambda_upper_aux o hSiegel tr nm hr hε
  refine ⟨max (X false) (X true),(hX false).trans (le_max_left _ _),?_⟩
  intro o W H hw hh hx
  apply hS o hw hh
  cases o
  · exact (le_max_left _ _).trans hx
  · exact (le_max_right _ _).trans hx

set_option maxHeartbeats 700000 in
private theorem prime_clipped (hSiegel : QuadraticSiegelProp) (B C : ℕ) :
    ∃ K X₀ : ℝ, 0< K ∧ 1≤ X₀ ∧
    ∀ {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2), 3< r →
      ∀ (hw : 0< W) (hh : 0< H), X₀≤ W*H →
      ∀ (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ), d≠⊥ → normI d≤(1+Real.log (W*H))^B →
        (ψ=1 → d=⊤) → ∀ z : ℝ×ℝ, ‖primeSum tr nm hw hh d ψ z -
          center ψ (clippedArea W H z)‖ ≤ K*(W*H)/(1+Real.log (W*H))^C := by
  obtain ⟨K,X₀,hK,hX,hS⟩ := signed_clipped false hSiegel B C
  obtain ⟨T,hT⟩ := eventually_atTop.mp (log_power_sqrt (C+3))
  have hc : 0 ≤ c₀ := sq_nonneg _
  refine ⟨K+16*c₀,max X₀ T,by positivity,hX.trans (le_max_left _ _),?_⟩
  intro r s W H tr nm hr hw hh hx d ψ hd hn hψ z
  letI : Finite (GI ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let x := W*H
  let S := cutoffPoints tr nm 0 0 hw hh z.1 z.2
  have hx' := (le_max_left _ _).trans hx
  have hx1 := hX.trans hx'
  have hl := Real.log_nonneg hx1
  have hΛ := hS tr nm hr hw hh hx' d ψ hd hn hψ z
  change ‖psiSum S d ψ - center ψ (clippedArea W H z)‖ ≤ K*x/(1+Real.log x)^C at hΛ
  obtain ⟨j,hj,hj'⟩ := choose_dyadic_depth x hx1
  have hpow := remove_higher_powers tr nm hr hw hh hx1 j hj S (by
    intro n hn'
    have hmem := (mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp hn').1
    simpa only [inCell,zero_add] using hmem)
    (fun n => ψ (Ideal.Quotient.mk d n)) (fun _ _ => HinzImprimitiveError.norm_char_le_one ψ _)
  have hbudget := error_budget hx1 (le_refl (1:ℝ)) j C hj'
    ((one_le_div (by positivity)).mpr (hT x ((le_max_right _ _).trans hx)))
  have hE : ‖psiSum S d ψ - primeSum tr nm hw hh d ψ z‖ ≤ 16*c₀*x/(1+Real.log x)^C := by
    exact hpow.trans ((le_mul_of_one_le_left (norm_nonneg _ |>.trans hpow)
      (by norm_num : (1:ℝ)≤3*1+1)).trans hbudget)
  have ht := norm_sub_le (psiSum S d ψ-center ψ (clippedArea W H z))
    (psiSum S d ψ-primeSum tr nm hw hh d ψ z)
  rw [sub_sub_sub_cancel_left] at ht
  exact (ht.trans (add_le_add hΛ hE)).trans_eq (by dsimp [x]; ring)

theorem nonprincipalPrimeSW_verified (hSiegel : QuadraticSiegelProp) : NonprincipalPrimeSW := by
  intro B C
  obtain ⟨K,X,hK,hX,h⟩ := prime_clipped hSiegel B C
  refine ⟨K,X,hK,hX,?_⟩
  intro r s W H tr nm hr hw hh hx d ψ hd _ hn hψ _ z
  have hh' := h tr nm hr hw hh hx d ψ hd hn (fun hp => (hψ hp).elim) z
  rwa [center,if_neg hψ,sub_zero] at hh'

theorem unitPrimePNT_verified (hSiegel : QuadraticSiegelProp) : UnitPrimePNT := by
  intro C
  obtain ⟨K,X,hK,hX,h⟩ := prime_clipped hSiegel 0 C
  refine ⟨K,X,hK,hX,?_⟩
  intro r s W H tr nm hr hw hh hx z
  have hh' := h tr nm hr hw hh hx ⊤ 1 top_ne_bot
    (by rw [top_norm,pow_zero]) (fun _ => rfl) z
  rw [(roots tr nm hr).2.2]
  rwa [center,if_pos rfl] at hh'

end Zsqrt3Chen.HinzScalarPrimeInputs
