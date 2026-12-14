import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle013
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle027
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle028
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle030
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle032

section
namespace SmoothPred.L5Box
open Filter Finset
open scoped BigOperators Classical

theorem mark_log_bounds {κ : ℝ} {x N : ℕ} (hx : 1 < x) {T : Finset ℕ}
    (hT : T ⊆ range N) {d : ℕ} (hd : d ∈ markingProducts (localBands κ x) T) :
    (d:ℝ) ≤ Real.exp ((N:ℝ)*(2*16^N)*bandWidth κ x) := by
  let w := bandWidth κ x
  let A := (2*(16:ℝ)^N)*w
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hw : 0 < w := Real.rpow_pos_of_pos hlog _
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hd
  have hf (i : ↥T) := mem_canonicalBand.mp
    (show (f i : ℕ) ∈ canonicalBand w i from (f i).property)
  have hparam (i : ↥T) : 2 * canonicalBandScale w i ≤ A := by
    have hiN := Finset.mem_range.mp (hT i.property)
    have hpow : (16 : ℝ) ^ (i : ℕ) ≤ (16 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hiN.le
    unfold A canonicalBandScale
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hw.le) (by norm_num)
  have hcard : (T.card : ℝ) ≤ N := by
    have hcard := Finset.card_le_card hT
    rw [Finset.card_range] at hcard
    exact_mod_cast hcard
  calc
    _ = ∏ i : ↥T, ((f i : ℕ) : ℝ) := by simp only [markedProduct, Nat.cast_prod]
    _ ≤ ∏ _i : ↥T, Real.exp A := by
      apply Finset.prod_le_prod₀
      · intro i _; exact Nat.cast_nonneg _
      · intro i _; exact (hf i).2.2.trans (Real.exp_le_exp.mpr (hparam i))
    _ = Real.exp (∑ _i : ↥T, A) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,mul_assoc (N:ℝ)]
      exact mul_le_mul_of_nonneg_right hcard hA

theorem eventually_band_dominates {κ σ : ℝ} (hκσ : κ < σ) (C : ℝ) :
    ∀ᶠ x : ℕ in atTop, C*bandWidth κ x ≤ bandWidth σ x := by
  filter_upwards [(tendsto_bandWidth_atTop (sub_pos.mpr hκσ)).eventually_ge_atTop C,
    eventually_gt_atTop (1:ℕ)] with x hc hx
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  unfold bandWidth at *
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Real.log (x:ℝ)^κ)).trans_eq ?_
  rw [← Real.rpow_add hl,sub_add_cancel]

theorem eventually_rough_power_exp {σ ρ : ℝ} (hρ : 1-ρ < σ) :
    ∀ᶠ x : ℕ in atTop, ((roughCut ρ x:ℝ)^roughOrder x) ≤ Real.exp (bandWidth σ x/8) := by
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (sub_pos.mpr hρ)).bound (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [ht.eventually hu,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually_gt_atTop 0] with x hx h1 h0
  let L := Real.log (x:ℝ)
  have hl : 0 < L := h0
  have hq : 1 ≤ Real.log L := h1
  have hz : (roughCut ρ x:ℝ) ≤ Real.exp (L^(1-ρ)) := Nat.floor_le (by positivity)
  have ho : (roughOrder x:ℝ) ≤ 2*(Real.log L)^2 := by
    have hh : (roughOrder x:ℝ) < (Real.log L)^2+1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change _ ≤ L^σ/8
  have hsmall : (Real.log L)^2 ≤ (1/16:ℝ)*L^(σ-(1-ρ)) := by
    change ‖Real.log L ^ (2:ℝ)‖ ≤ (1/16:ℝ)*‖L^(σ-(1-ρ))‖ at hx
    rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hl.le _)] at hx
    exact hx
  refine (mul_le_mul_of_nonneg_right (ho.trans
    (mul_le_mul_of_nonneg_left hsmall zero_le_two)) (by positivity : 0 ≤ L^(1-ρ))).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hl, sub_add_cancel]
  ring
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset
open scoped BigOperators Classical

theorem eventually_atom_farey {κ σ ρ : ℝ} (hκ : 0 < κ) (hκσ : κ < σ)
    (hρ : 1-ρ < σ) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ T ⊆ range N, ∀ M : ℕ, 0 < M →
      (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      let Q := M * (roughCut ρ x)^roughOrder x
      ∀ l H : ℕ, 1 ≤ l → x ≤ l*H →
        (dyadicBandSlice (markingProducts (localBands κ x) T) l).Nonempty →
        Q ≤ x ∧ (Q:ℝ)^2*(1+2*Real.log Q) ≤ H := by
  have hs := hκ.trans hκσ
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_rough_power_exp hρ,
    eventually_band_dominates hκσ (8*((N:ℝ)*(2*16^N))),
    eventually_exp_lower (show 0<σ/2 by linarith) (show (2:ℝ) ≤ 2 from le_rfl) 1,
    eventually_band_dominates (show σ/2<σ by linarith) 4,
    ht.eventually_ge_atTop 24,eventually_gt_atTop (1:ℕ)]
    with x hz hd he he' hl hx T hT M _ hM Q l H hl1 hxH hS
  obtain ⟨d,hmem⟩ := hS
  obtain ⟨hdT,hdI⟩ := mem_inter.mp hmem
  have hld : (l:ℝ) ≤ 2*d := by
    have := (mem_Ioc.mp hdI).1
    exact_mod_cast (show l ≤ 2*d by omega)
  let W := bandWidth σ x
  have hw : 0 ≤ W := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hlw : (l:ℝ) ≤ 2*Real.exp (W/8) := by
    refine hld.trans (mul_le_mul_of_nonneg_left ((mark_log_bounds hx hT hdT).trans
      (Real.exp_le_exp.mpr ?_)) zero_le_two)
    unfold W; linarith
  have hfactor : 32*(1+2*Real.log (x:ℝ)) ≤ Real.exp (W/4) := by
    rw [pow_one, Real.rpow_two] at he
    refine le_trans ?_ (he.trans (Real.exp_le_exp.mpr (by unfold W; linarith)))
    nlinarith
  have hQ : (Q:ℝ) ≤ (M:ℝ)*Real.exp (W/8) := by
    dsimp [Q]
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
  have hb : (l:ℝ)*((Q:ℝ)^2*(1+2*Real.log (x:ℝ))) ≤ x := by
    have hlog : 0 ≤ Real.log (x:ℝ) := by linarith
    calc
      _ ≤ (2*Real.exp (W/8))*(((M:ℝ)*Real.exp (W/8))^2*(Real.exp (W/4)/32)) := by
        exact mul_le_mul hlw (mul_le_mul (pow_le_pow_left₀ (by positivity) hQ 2)
          (by linarith) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (M:ℝ)^2*Real.exp (W/8 + W/8 + W/8 + W/4)/16 := by
        simp only [Real.exp_add]; ring
      _ ≤ (M:ℝ)^2*Real.exp W/16 := by
        gcongr; linarith
      _ ≤ _ := by change (M:ℝ)^2 * Real.exp W ≤ 16*(x:ℝ) at hM; linarith
  have hl0 : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hq : Q ≤ x := by
    have hq2 : (Q:ℝ)^2 ≤ x := by
      have hh : (1:ℝ) ≤ 1+2*Real.log (x:ℝ) := by linarith
      exact (le_mul_of_one_le_right (sq_nonneg (Q:ℝ)) hh).trans
        ((le_mul_of_one_le_left (by positivity) hl0).trans hb)
    have hsq : Q^2 ≤ x := by exact_mod_cast hq2
    nlinarith [Nat.zero_le Q]
  refine ⟨hq,?_⟩
  have hlog : Real.log (Q:ℝ) ≤ Real.log (x:ℝ) := by
    by_cases h : Q = 0
    · simp [h,Real.log_natCast_nonneg]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hq)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hl0)
  exact le_trans (by gcongr) (hb.trans (by exact_mod_cast hxH : (x:ℝ) ≤ (l:ℝ)*H))

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset
open scoped BigOperators Classical

theorem eventually_atom_price {s K : ℝ} (hs : 2 ≤ s) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ x →
      K * (4 * (x:ℝ) / (Real.log (x:ℝ)^s)^6) * (1+Real.log (M:ℝ)/Real.log 2) ≤
        (x:ℝ)/(Real.log (x:ℝ))^s := by
  have hl2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4*K*(1+1/Real.log 2)), ht.eventually_ge_atTop 1]
    with x hc h1 M hm hmX
  let L := Real.log (x:ℝ)
  have hL : 1 ≤ L := h1
  have h0 := zero_lt_one.trans_le hL
  have hlog : Real.log (M:ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast hm : (0:ℝ)<M) (by exact_mod_cast hmX)
  have hu : 1+Real.log (M:ℝ)/Real.log 2 ≤ (1+1/Real.log 2)*L := by
    have h := div_le_div_of_nonneg_right hlog hl2.le
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add hL h
  have hBudget : 4*K*(1+1/Real.log 2) ≤ L := hc
  have h3 : L^2 ≤ (L^s)^5 := by
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast; linarith
  calc
    _ ≤ K*(4*(x:ℝ)/(L^s)^6)*((1+1/Real.log 2)*L) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (x:ℝ)*(4*K*(1+1/Real.log 2)*L)/(L^s)^6 := by ring
    _ ≤ (x:ℝ)*(L^s)^5/(L^s)^6 := by
      have hh := (mul_le_mul_of_nonneg_right hBudget h0.le).trans
        (by rw [← pow_two]; exact h3 : L * L ≤ (L^s)^5)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
    _ = (x:ℝ)/L^s := by field_simp

set_option maxHeartbeats 1200000 in
theorem eventually_atom_truncated {κ η s σ ρ Dmax : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, T.Nonempty →
      let B := Real.log (x:ℝ)^s
      ∀ (L U M r : ℕ), x ≤ L → L ≤ U → U ≤ X → 0 < M →
      (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      0 < r → (r:ℝ) ≤ B →
      ∀ (b : ℤ) (δ v : ℝ), |v| ≤ (Y:ℝ)^Dmax →
        1+4*Real.pi*|(Y:ℝ)*δ|+2*|v|/x ≤ B →
      ∀ (S : Finset ℕ), S ⊆ Icc 1 M → ∀ (c χ : ℕ → ℂ),
      (∀ l k, χ (l*k) = χ l * χ k) → (∀ n, χ (n % r)=χ n) → (∀ n, ‖χ n‖ ≤ 1) →
      (∀ m ∈ S, ‖χ m‖ = 1) → (∀ m ∈ S, ‖c m‖ ≤ B) →
      ‖atomProductBlock S L U c χ
        (markedBandPhase (localBands κ x) (range N) T Y η ((b:ℝ)/r+δ))
        (roughTrunc (roughCut ρ x) (roughOrder x)) v‖ ≤ (x:ℝ)/B := by
  obtain ⟨K,hK,hco⟩ := eventually_frozen_atom (Dmax:=Dmax) hκ hκ₁ hη hη₁ hs N 2 6
  have he : 0 < η/10 := by positivity
  filter_upwards [eventually_block_start hco, eventually_block_start
    (eventually_typeIScales hκ hκ₁ N), eventually_block_start
    (eventually_markingProducts_bounds hκ hκ₁ N he),
    eventually_block_start (eventually_exp_lower hκ hs (cutoffPower 2 (6+1+2))),
    eventually_block_start (eventually_atom_farey hκ hκσ hρσ N), eventually_cap_lower hη,
    eventually_block_start (eventually_roughCut_bounds hρ hρ₁),
    eventually_block_start (eventually_atom_price hs hK)]
    with Y hco' hsc hpr hex hfa hcap hro hprice
  intro x X hx T hT hne B L U M r hxL hLU hUX hM hfar hr hrB b δ v hv hδ S hS c χ hmul hper hχ hunit hc
  have hxY := hx.le.trans hx.end_le
  have hUY := hUX.trans hx.end_le
  have hxU := hxL.trans hLU
  let D := typeIProductCut x
  let Z := roughCut ρ x
  let j := roughOrder x
  let Q := M * Z^j
  let F := markingProducts (localBands κ x) T
  have hb : 0 < B := (show 0 < (r:ℝ) by positivity).trans_le hrB
  have hZ : 0 < Z := by have := hro x X hx; unfold Z; omega
  have hQ : 0 < Q := Nat.mul_pos hM (pow_pos hZ _)
  obtain ⟨_,hD,hDx,hF,_⟩ := hsc x X hx
  let price := K * (4 * (x:ℝ)/B^6)
  have hprice0 : 0 ≤ price := by unfold price; positivity
  have hm (m : ℕ) (h : m ∈ S) : 0 < m := (mem_Icc.mp (hS h)).1
  refine (atomProduct_dyadic S L U Z j Y c χ v η _ _ _ _ (by have := hx.two; omega)
    hLU hUY hm hD (hF T hT hne) hprice0 ?_).trans (hprice x X hx D hD hDx)
  intro l hl hlD hSlice
  let H := dyadicCofactorCap U l
  let J := l/2+1
  have hlx := hlD.trans hDx
  have hJ : J ≤ l := by unfold J; omega
  have hlH : x ≤ l*H := cap_mul_lower hl hlx hxU
  have hHY : H ≤ Y := (min_le_right _ _).trans hUY
  have hHx : H ≤ 4*x := (min_le_right _ U).trans (by have := hx.upper; omega)
  obtain ⟨hQx,hfarey⟩ := hfa x X hx T hT M hM hfar l H hl hlH hSlice
  obtain ⟨a,ha⟩ := hSlice
  obtain ⟨haF,haI⟩ := mem_inter.mp ha
  obtain ⟨hal,har⟩ := mem_Ioc.mp haI
  obtain ⟨ha0,ha1⟩ := hpr x X hx T hT hne a haF
  have hupper : (l:ℝ) ≤ 2*(x:ℝ)^(η/10) := by
    have ha2 : (l:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast (show l ≤ 2*a by omega)
    exact ha2.trans (mul_le_mul_of_nonneg_left ha1 zero_le_two)
  have hH := hcap x X hx l H hupper hlH
  have hJlo : 2*B^cutoffPower 2 (6+1+2) ≤ (J:ℝ) := by
    have he' : 4*B^cutoffPower 2 (6+1+2) ≤ Real.exp (bandWidth κ x) := hex x X hx
    have har' : (a:ℝ) ≤ l := by exact_mod_cast har
    have hJ' : (l:ℝ) ≤ 2*(J:ℝ) := by exact_mod_cast (show l ≤ 2*J by unfold J; omega)
    linarith only [he',ha0,har',hJ']
  refine (hco' x X hx Y hxY (range N) T (Subset.refl _) hT H r J Q hHx hHY hH
    hr hrB hJlo hQ hQx hfarey b δ v hv hδ (dyadicBandSlice F l) (dyadicA_range hl F)
    (fun a => (L-1)/a) (fun a => (U-1)/a)
    (fun a ha => div_pred_le_dyadicCofactorCap_of_mem ha)
    (fun a _ => (Nat.div_mul_le_self _ _).trans ((Nat.sub_le U 1).trans hUY)) ?_
    (S ×ˢ roughTruncModuli Z j) (fun i => i.1*i.2) Prod.fst (atomPairWeight c)
    χ hmul hper hχ (fun i hi => hunit _ (mem_product.mp hi).1) ?_
    (fun i _ => dvd_mul_right _ _) (atomPair_fiber S Z j c B hb.le hc)).trans ?_
  · intro a ha _
    have ha0 := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_inter.mp ha).2).1
    have h := (Nat.div_lt_iff_lt_mul ha0).mp (Nat.lt_succ_self ((L-1)/a))
    rw [Nat.mul_comm,Nat.succ_eq_add_one] at h
    omega
  · intro i hi
    obtain ⟨hm',he'⟩ := mem_product.mp hi
    exact ⟨Nat.mul_pos (hm _ hm') (roughTruncModuli_pos he'),
      Nat.mul_le_mul (mem_Icc.mp (hS hm')).2 (roughTruncModuli_le_pow hZ he')⟩
  · have hmul' : J*H ≤ 4*x := (Nat.mul_le_mul_right H hJ).trans
      ((mul_dyadicCofactorCap_le U l).trans (by have := hx.upper; omega))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast hmul' : (J:ℝ)*H ≤ 4*(x:ℝ)) (by positivity)) hK.le

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical

theorem atomProduct_tail {S : Finset ℕ} {L U M Z j : ℕ} {c χ G : ℕ → ℂ} (v : ℝ)
    {B C E : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hM : 0 < M)
    (hS : S ⊆ Ioc (M/2) M) (hc : ∀ m ∈ S, ‖c m‖ ≤ B) (hχ : ∀ n, ‖χ n‖ ≤ 1)
    (hG : ∀ n ∈ Ioc L U, ‖G n‖ ≤ C)
    (htail : ∀ N : ℕ, (∑ n ∈ Icc 1 N, ‖rough Z n - roughTrunc Z j n‖) ≤ (N:ℝ)/E) :
    ‖atomProductBlock S L U c χ G (rough Z) v -
      atomProductBlock S L U c χ G (roughTrunc Z j) v‖ ≤
      B*C*(2*(U:ℝ))/E := by
  have hcard : S.card ≤ M := (card_le_card hS).trans (by rw [Nat.card_Ioc]; omega)
  unfold atomProductBlock
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => B*C*((2*(U:ℝ)/M)/E)) ?_).trans ?_
  · intro m hm
    have hm0 := Nat.zero_lt_of_lt (mem_Ioc.mp (hS hm)).1
    have hratio : ((U/m:ℕ):ℝ) ≤ 2*(U:ℝ)/M := by
      apply (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr
      have h : (U/m)*M ≤ 2*U := by
        have h1 : M ≤ m*2 := by have := (mem_Ioc.mp (hS hm)).1; omega
        calc
          _ ≤ (U/m)*(m*2) := Nat.mul_le_mul_left _ h1
          _ = (U/m*m)*2 := (Nat.mul_assoc _ _ _).symm
          _ ≤ U*2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self U m)
          _ = _ := Nat.mul_comm _ _
      exact_mod_cast h
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hsub : Ioc (L/m) (U/m) ⊆ Icc 1 (U/m) := by
      intro n hn
      exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
    have he := (sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun n => ‖rough Z n - roughTrunc Z j n‖) (fun _ _ _ => norm_nonneg _)).trans
      ((htail _).trans (div_le_div_of_nonneg_right hratio hE))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B*C))
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' : m*n ∈ Ioc L U := by
      simpa only [mem_Ioc,Nat.div_lt_iff_lt_mul hm0,Nat.le_div_iff_mul_le hm0,
        Nat.mul_comm n m] using hn
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_mul,norm_mul,mellinPhase_norm,mul_one,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((mul_le_of_le_one_right (norm_nonneg _) (hχ n)).trans (hc m hm))
      (hG _ hn') (norm_nonneg _) hB) (norm_nonneg _)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans_eq ?_
    have hm : (M:ℝ) ≠ 0 := by positivity
    rw [div_eq_mul_inv _ E, div_eq_mul_inv _ E]
    field_simp

theorem eventually_atom_tail {κ η ρ s : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hρ : 0 < ρ) (hs : 2 ≤ s) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N,
      let B := Real.log (x:ℝ)^s
      ∀ (L U M : ℕ), x ≤ L → U ≤ X → 0 < M →
      ∀ (v α : ℝ) (S : Finset ℕ), S ⊆ Ioc (M/2) M → ∀ (c χ : ℕ → ℂ),
      (∀ n, ‖χ n‖ ≤ 1) → (∀ m ∈ S, ‖c m‖ ≤ B) →
      let G := markedBandPhase (localBands κ x) (range N) T Y η α
      ‖atomProductBlock S L U c χ G (rough (roughCut ρ x)) v -
        atomProductBlock S L U c χ G (roughTrunc (roughCut ρ x) (roughOrder x)) v‖ ≤
        (x:ℝ)/B := by
  obtain ⟨C,hC,hc⟩ := center_factor_bounded η
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),
    eventually_block_start (eventually_sum_norm_roughTrunc_le hρ
      (show 0 < s+s+1 by linarith)),
    eventually_block_start (ht.eventually_ge_atTop (4*C)),eventually_ge_atTop (4:ℕ)]
    with Y hb ht' hlog hy x X hx T hT B L U M hxL hUX hM v α S hS c χ hχ hcc G
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx.two)
  have hB : 0 < B := Real.rpow_pos_of_pos hl _
  obtain ⟨hprime,hsmall⟩ := hb x X hx
  have hG (n : ℕ) (hn : n ∈ Ioc L U) : ‖G n‖ ≤ C := by
    obtain ⟨hn,hu⟩ := mem_Ioc.mp hn
    refine (norm_markedBandPhase_le hprime hT (by have := hx.two; omega)
      ((Nat.sub_le n 1).trans (hu.trans (hUX.trans hx.end_le))) η α ?_).trans (hc Y hy)
    exact fun i hi p hp => (hsmall i hi p hp).2.2.trans (hx.le.trans hx.end_le)
  refine (atomProduct_tail v hB.le hC.le (by positivity : 0 ≤ Real.log (x:ℝ)^(s+s+1))
    hM hS hcc hχ hG (ht' x X hx)).trans ?_
  rw [Real.rpow_add hl, Real.rpow_add hl,Real.rpow_one]
  change B*C*(2*(U:ℝ))/(B*B*Real.log (x:ℝ)) ≤ _
  have hu : (U:ℝ) ≤ 2*x := by exact_mod_cast hUX.trans hx.upper
  have hc' := hlog x X hx
  have hh : C*(2*(U:ℝ)) ≤ (x:ℝ)*Real.log (x:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg x)]
  field_simp
  nlinarith

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical

theorem prefix_cost {M m V U w : ℕ} (hm : m ∈ Ioc (M/2) M) (hu : U ≤ V+w)
    (hM : 0 < M) :
    ((U/m - V/m : ℕ):ℝ) ≤ 2*(w:ℝ)/M+1 := by
  have hm0 := Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  have hM2 : M ≤ 2*m := by have := (mem_Ioc.mp hm).1; omega
  have h1 : U/m ≤ V/m + w/m + 1 := by
    have hU := Nat.div_mul_le_self U m
    have hV := Nat.div_add_mod V m
    have hw := Nat.div_add_mod w m
    rw [Nat.mul_comm m] at hV hw
    have hv' := Nat.mod_lt V hm0
    have hw' := Nat.mod_lt w hm0
    have h2 : U/m*m < (V/m+w/m+2)*m := by
      rw [add_mul,add_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)
  have hh0 := Nat.zero_le (w/m)
  refine (Nat.cast_le.mpr (show U/m - V/m ≤ w/m+1 by omega)).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add _ le_rfl
  apply (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr
  have h : (w/m)*M ≤ 2*w := by
    calc
      _ ≤ (w/m)*(2*m) := Nat.mul_le_mul_left _ hM2
      _ = 2*(w/m*m) := by ring
      _ ≤ 2*w := Nat.mul_le_mul_left _ (Nat.div_mul_le_self w m)
  exact_mod_cast h

theorem prefix_sub {x V U m : ℕ} (hxV : x ≤ V) (hVU : V ≤ U) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc (x/m) (U/m), f n) - (∑ n ∈ Ioc (x/m) (V/m), f n) =
      ∑ n ∈ Ioc (V/m) (U/m), f n := by
  have h₁ := Nat.div_le_div_right (c:=m) hxV
  have h₂ := Nat.div_le_div_right (c:=m) hVU
  have hd : Disjoint (Ioc (x/m) (V/m)) (Ioc (V/m) (U/m)) := by
    exact disjoint_left.mpr (fun _ h k => (not_lt_of_ge (mem_Ioc.mp h).2) (mem_Ioc.mp k).1)
  have hu : Ioc (x/m) (U/m) = Ioc (x/m) (V/m) ∪ Ioc (V/m) (U/m) := by
    ext n
    simp only [mem_Ioc,mem_union]; omega
  rw [hu,sum_union hd,add_sub_cancel_left]

set_option maxHeartbeats 650000 in
theorem moving_prefix {x X M J : ℕ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 < M) (hJ : 0 < J) (hX : X ≤ 2*x)
    (S : Finset ℕ) (hS : S ⊆ Ioc (M/2) M) (f : ℕ → ℕ → ℂ)
    (hf : ∀ m ∈ S, ∀ n ∈ Ioc (x/m) (X/m), ‖f m n‖ ≤ B)
    (hblock : ∀ T ⊆ S, ∀ U ∈ Icc x X, ‖∑ m ∈ T, ∑ n ∈ Ioc (x/m) (U/m), f m n‖ ≤ C)
    (U : ℕ → ℕ) (hU : ∀ m ∈ S, U m ∈ Icc x X) :
    ‖∑ m ∈ S, ∑ n ∈ Ioc (x/m) (U m/m), f m n‖ ≤
      ((J:ℝ)+1)*C + (2*((x:ℝ)/J+1)+M)*B := by
  let w := x/J+1
  have hw : 0 < w := by unfold w; positivity
  let q (m : ℕ) := (U m-x)/w
  let V (t : ℕ) := x+t*w
  have hq (m : ℕ) (hm : m ∈ S) : q m ∈ range (J+1) := by
    have hux := (mem_Icc.mp (hU m hm)).2
    have h1 : x < J*w := by
      have h2 := (Nat.div_lt_iff_lt_mul hJ).mp (Nat.lt_succ_self (x/J))
      rw [Nat.mul_comm J w]; exact h2
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.add_mul,one_mul]; omega)
  have hV (m : ℕ) (hm : m ∈ S) : x ≤ V (q m) ∧ V (q m) ≤ U m ∧ U m ≤ V (q m)+w := by
    have hux := (mem_Icc.mp (hU m hm)).1
    have h1 := Nat.div_mul_le_self (U m-x) w
    have h2 := Nat.div_add_mod (U m-x) w
    have h3 := Nat.mod_lt (U m-x) hw
    rw [Nat.mul_comm w] at h2
    unfold V q
    omega
  let A (m : ℕ) := ∑ n ∈ Ioc (x/m) (U m/m), f m n
  let F (m : ℕ) := ∑ n ∈ Ioc (x/m) (V (q m)/m), f m n
  have hmain : ‖∑ m ∈ S, F m‖ ≤ ((J:ℝ)+1)*C := by
    rw [← sum_fiberwise_of_maps_to hq F]
    refine (norm_sum_le_of_le _ (n:=fun _ => C) ?_).trans ?_
    · intro t _
      by_cases hne : (S.filter (fun m => q m=t)).Nonempty
      · obtain ⟨m,hmf⟩ := hne
        obtain ⟨hm,he⟩ := mem_filter.mp hmf
        subst t
        have hu := hV m hm
        refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
          (hblock _ (filter_subset _ _) (V (q m))
            (mem_Icc.mpr ⟨hu.1,hu.2.1.trans (mem_Icc.mp (hU m hm)).2⟩))
        intro k hk
        unfold F
        rw [(mem_filter.mp hk).2]
      · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty,norm_zero]
        exact hC
    · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  have herr : ‖∑ m ∈ S, (A m - F m)‖ ≤ (2*((x:ℝ)/J+1)+M)*B := by
    refine (norm_sum_le_of_le _ (n:=fun _ => (2*(w:ℝ)/M+1)*B) ?_).trans ?_
    · intro m hm
      obtain ⟨h1,h2,h3⟩ := hV m hm
      unfold A F
      rw [prefix_sub h1 h2]
      refine (norm_sum_le_of_le _ (n:=fun _ => B) ?_).trans ?_
      · intro n hn
        obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
        exact hf m hm n (mem_Ioc.mpr ⟨(Nat.div_le_div_right h1).trans_lt hn1,
          hn2.trans (Nat.div_le_div_right (mem_Icc.mp (hU m hm)).2)⟩)
      · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (prefix_cost (hS hm) h3 hM) hB
    · rw [sum_const,nsmul_eq_mul]
      have hc : S.card ≤ M := (card_le_card hS).trans (by rw [Nat.card_Ioc]; omega)
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
      have hw' : (w:ℝ) ≤ (x:ℝ)/J+1 := by
        unfold w; rw [Nat.cast_add,Nat.cast_one]; exact add_le_add Nat.cast_div_le le_rfl
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hB
      rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
      gcongr
  rw [sum_sub_distrib,norm_sub_rev] at herr
  change ‖∑ m ∈ S, A m‖ ≤ _
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hmain herr)
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical

theorem atom_prefix_price {B x M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hMx : M*B^4 ≤ x) :
    let J := ⌈B^4⌉₊
    ((J:ℝ)+1)*(x/B^6 + x/B^6) + (2*(x/J+1)+M)*(B*B) ≤ 11*x/B^2 := by
  intro J
  have hb : 0 < B := zero_lt_one.trans_le hB
  have h₁ : B^4 ≤ (J:ℝ) := Nat.le_ceil _
  have h₂ : (J:ℝ) < B^4+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : M ≤ x/B^4 := (le_div_iff₀ (by positivity)).mpr hMx
  have h₄ : (J:ℝ)+1 ≤ 3*B^4 := by linarith [one_le_pow₀ hB (n:=4)]
  have hx : 0 < x := lt_of_lt_of_le (by have := zero_lt_one.trans_le hM; positivity) hMx
  have h₅ : 2*(x/J+1)+M ≤ 5*(x/B^4) := by
    linarith [div_le_div_of_nonneg_left hx.le (by positivity : 0<B^4) h₁]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ x/B^6 + x/B^6))
    (mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ B*B))).trans_eq ?_
  field_simp
  ring

theorem eventually_atom_price_scale {s : ℝ} (hs : 2 ≤ s) (C σ : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ, 0 < M →
      (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      let B := Real.log (x:ℝ)^s
      2 ≤ B ∧ C ≤ B ∧ B ≤ x ∧ (M:ℝ)*B^4 ≤ x := by
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (isLittleO_log_rpow_rpow_atTop (s*(↑(8:ℕ):ℝ)) zero_lt_one).bound
    (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hu,ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop C] with x hu' h2 hc M hM hfar B
  have hl : 0 < Real.log (x:ℝ) := by linarith
  have hB : Real.log (x:ℝ) ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Real.log (x:ℝ) by linarith) (show 1 ≤ s by linarith)
  have hb : 1 ≤ B := by linarith
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (M:ℝ)^2 ≤ 16*(x:ℝ) :=
    (le_mul_of_one_le_right (sq_nonneg _)
      (Real.one_le_exp (Real.rpow_nonneg hl.le _))).trans hfar
  change ‖Real.log (x:ℝ)^(s*(↑(8:ℕ):ℝ))‖ ≤ 1/16 * ‖(x:ℝ)^(1:ℝ)‖ at hu'
  rw [Real.rpow_one,Real.rpow_mul_natCast hl.le,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hu'
  have h8 : B^8 ≤ 1/16*(x:ℝ) := hu'
  have hm : (M:ℝ)*B^4 ≤ x := by
    have hh := mul_le_mul h1 h8 (by positivity : 0 ≤ B^8) (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) x]
  have hbx : B ≤ (x:ℝ) := by
    calc
      _ ≤ B^4 := by simpa using pow_le_pow_right₀ hb (show 1 ≤ 4 by norm_num)
      _ ≤ (M:ℝ)*B^4 := le_mul_of_one_le_left (by positivity) hM'
      _ ≤ _ := hm
  exact ⟨h2.trans hB,hc.trans hB,hbx,hm⟩
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical

noncomputable def atomSummand (c χ G : ℕ → ℂ) (Z : ℕ) (v : ℝ) (m n : ℕ) :=
  c m * χ n * mellinPhase v n * rough Z n * G (m*n)

set_option maxHeartbeats 1200000 in
theorem eventually_atom_moving {κ η s σ ρ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, T.Nonempty →
      let B := Real.log (x:ℝ)^s
      ∀ (M r : ℕ), 0 < M → (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      0 < r → (r:ℝ) ≤ B →
      ∀ (b : ℤ) (δ v : ℝ), |v| ≤ (x:ℝ)*B → 1+4*Real.pi*|(Y:ℝ)*δ| ≤ B →
      ∀ (S : Finset ℕ), S ⊆ Ioc (M/2) M → ∀ (c χ : ℕ → ℂ),
      (∀ l k, χ (l*k) = χ l * χ k) → (∀ n, χ (n % r)=χ n) → (∀ n, ‖χ n‖ ≤ 1) →
      (∀ m ∈ S, ‖χ m‖ = 1) → (∀ m ∈ S, ‖c m‖ ≤ B) →
      let G := markedBandPhase (localBands κ x) (range N) T Y η ((b:ℝ)/r+δ)
      ∀ U : ℕ → ℕ, (∀ m ∈ S, U m ∈ Icc x X) →
      ‖∑ m ∈ S, ∑ n ∈ Ioc (x/m) (U m/m),
        atomSummand c χ G (roughCut ρ x) v m n‖ ≤ 11*(x:ℝ)/B^2 := by
  obtain ⟨C,hC,hg⟩ := center_factor_bounded η
  have hs' : 2 ≤ s*(↑(6:ℕ):ℝ) := by push_cast; linarith
  filter_upwards [eventually_atom_truncated (Dmax:=2) hκ hκ₁ hη hη₁ hs' hκσ hρ hρ₁ hρσ N,
    eventually_atom_tail (η:=η) hκ hκ₁ hρ hs' N,
    eventually_block_start (eventually_atom_price_scale hs C σ),
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),eventually_ge_atTop (4:ℕ)]
    with Y htr htail hsc hb hy x X hx T hT hne B M r hM hfar hr hrB b δ v hv hδ
      S hS c χ hmul hper hχ hunit hc G U hU
  obtain ⟨h2,hCB,hBx,hmx⟩ := hsc x X hx M hM hfar
  have hB : 1 ≤ B := le_trans (by norm_num) h2
  have hb0 := zero_lt_one.trans_le hB
  have hB6 : B ≤ B^6 := by simpa using pow_le_pow_right₀ hB (show 1 ≤ 6 by norm_num)
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx.two)
  have hxY : (x:ℝ) ≤ Y := by exact_mod_cast hx.le.trans hx.end_le
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by have := hx.two; omega)
  have hvY : |v| ≤ (Y:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two,pow_two]
    exact hv.trans (mul_le_mul hxY (hBx.trans hxY) hb0.le (by positivity))
  have hcost : 1+4*Real.pi*|(Y:ℝ)*δ|+2*|v|/x ≤ B^6 := by
    have h1 : 2*|v|/x ≤ 2*B := (div_le_iff₀ hx0).mpr (by linarith)
    have hh : B^3 ≤ B^6 := pow_le_pow_right₀ hB (by norm_num)
    have h3 : 3*B ≤ B^3 := by nlinarith [mul_nonneg hb0.le (show 0 ≤ B^2-3 by nlinarith)]
    linarith only [hδ,h1,hh,h3]
  let f := atomSummand c χ G (roughCut ρ x) v
  have hf (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ Ioc (x/m) (X/m)) : ‖f m n‖ ≤ B*B := by
    have hm0 := Nat.zero_lt_of_lt (mem_Ioc.mp (hS hm)).1
    have hn' : m*n ∈ Ioc x X := by
      simpa only [mem_Ioc,Nat.div_lt_iff_lt_mul hm0,Nat.le_div_iff_mul_le hm0,
        Nat.mul_comm n m] using hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn'
    obtain ⟨hp,hsmall⟩ := hb x X hx
    have hG : ‖G (m*n)‖ ≤ B := by
      refine (norm_markedBandPhase_le hp hT (by have := hx.two; omega)
        ((Nat.sub_le _ _).trans (hhi.trans hx.end_le)) η _ ?_).trans ((hg Y hy).trans hCB)
      exact fun i hi p h => (hsmall i hi p h).2.2.trans (hx.le.trans hx.end_le)
    have hrough : ‖rough (roughCut ρ x) n‖ ≤ 1 := by unfold rough; split <;> simp
    unfold f atomSummand
    rw [norm_mul,norm_mul,norm_mul,norm_mul,mellinPhase_norm,mul_one]
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hrough).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hχ n)).trans (hc m hm))) hG
        (norm_nonneg _) hb0.le
  let J := ⌈B^4⌉₊
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  refine (moving_prefix (by positivity : 0 ≤ B*B)
    (by positivity : 0 ≤ (x:ℝ)/B^6 + (x:ℝ)/B^6) hM hJ hx.upper S hS f hf ?_ U hU).trans
      (atom_prefix_price hB (by exact_mod_cast hM) hmx)
  intro D hD E hE
  obtain ⟨hxE,hEX⟩ := mem_Icc.mp hE
  have hD' : D ⊆ Icc 1 M := by
    intro m hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (hS (hD hm))
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt hl,hr⟩
  have hdc : ∀ m ∈ D, ‖c m‖ ≤ B^6 := fun m hm => (hc m (hD hm)).trans hB6
  have h1 := htr x X hx T hT hne
  have h2' := htail x X hx T hT
  rw [Real.rpow_mul_natCast hlog.le] at h1 h2'
  have hmain := h1 x E M r le_rfl hxE hEX hM hfar hr (hrB.trans hB6) b δ v hvY hcost
    D hD' c χ hmul hper hχ (fun m hm => hunit m (hD hm)) hdc
  have he := h2' x E M le_rfl hEX hM v ((b:ℝ)/r+δ) D (hD.trans hS) c χ hχ hdc
  dsimp only at he
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hmain he)
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical

theorem atom_interval_reduce {x X m l u : ℕ} (hm : 0 < m) (_hx : x ≤ X)
    (f : ℕ → ℂ) :
    (∑ n ∈ Ioc l u, if x < m*n ∧ m*n ≤ X then f n else 0) =
    (∑ n ∈ Ioc (x/m) ((max x (min X (m*u)))/m), f n) -
      ∑ n ∈ Ioc (x/m) ((max x (min X (m*(min l u))))/m), f n := by
  rw [prefix_sub (le_max_left _ _) (max_le_max le_rfl (min_le_min le_rfl
    (Nat.mul_le_mul_left _ (min_le_right _ _))))]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,
    Nat.mul_comm n m,max_lt_iff,min_lt_iff,le_max_iff,le_min_iff,
    Nat.mul_lt_mul_left hm,Nat.mul_le_mul_left_iff hm]
  omega

theorem eventually_atom_interval {κ η s σ ρ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, T.Nonempty →
      let B := Real.log (x:ℝ)^s
      ∀ (M r : ℕ), 0 < M → (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      0 < r → (r:ℝ) ≤ B →
      ∀ (b : ℤ) (δ v : ℝ), |v| ≤ (x:ℝ)*B → 1+4*Real.pi*|(Y:ℝ)*δ| ≤ B →
      ∀ (S : Finset ℕ), S ⊆ Ioc (M/2) M → ∀ (c χ : ℕ → ℂ),
      (∀ l k, χ (l*k) = χ l * χ k) → (∀ n, χ (n % r)=χ n) → (∀ n, ‖χ n‖ ≤ 1) →
      (∀ m ∈ S, ‖χ m‖ = 1) → (∀ m ∈ S, ‖c m‖ ≤ B) →
      let G := markedBandPhase (localBands κ x) (range N) T Y η ((b:ℝ)/r+δ)
      ∀ l u : ℕ → ℕ, ‖∑ m ∈ S, ∑ n ∈ Ioc (l m) (u m),
        if x < m*n ∧ m*n ≤ X then atomSummand c χ G (roughCut ρ x) v m n else 0‖ ≤
        22*(x:ℝ)/B^2 := by
  filter_upwards [eventually_atom_moving hκ hκ₁ hη hη₁ hs hκσ hρ hρ₁ hρσ N]
    with Y hY x X hx T hT hne B M r hM hfar hr hrB b δ v hv hδ S hS c χ
      hmul hper hχ hunit hc G l u
  have h := hY x X hx T hT hne M r hM hfar hr hrB b δ v hv hδ S hS c χ hmul hper hχ hunit hc
  rw [sum_congr rfl (fun m hm => atom_interval_reduce (Nat.zero_lt_of_lt
    (mem_Ioc.mp (hS hm)).1) hx.le (l:=l m) (u:=u m) (atomSummand c χ G (roughCut ρ x) v m)),
    sum_sub_distrib]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (h _ ?_) (h _ ?_)) ?_)
  · intro m _; exact mem_Icc.mpr ⟨le_max_left _ _,max_le hx.le (min_le_left _ _)⟩
  · intro m _; exact mem_Icc.mpr ⟨le_max_left _ _,max_le hx.le (min_le_left _ _)⟩
  · ring_nf; exact le_rfl
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical

theorem char_rough_unit {d m Z : ℕ} (hd : 0 < d) (hdZ : d ≤ Z)
    (hm : Rough Z m) (χ : DirichletCharacter ℂ d) : ‖χ (m:ZMod d)‖=1 := by
  have hu : IsUnit (m:ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr
    (Nat.coprime_of_dvd fun p hp hpm hpd =>
      (not_lt_of_ge ((Nat.le_of_dvd hd hpd).trans hdZ)) (hm p hp hpm))
  exact χ.unit_norm_eq_one hu.unit

set_option maxHeartbeats 1150000 in
theorem eventually_true_atom_interval {A κ η s σ ρ : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, T.Nonempty →
      let B := Real.log (x:ℝ)^s
      ∀ α : ℝ, MajorZone A Y x α →
      ∀ M : ℕ, 0 < M → (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ B → ∀ (χ : DirichletCharacter ℂ d) (v : ℝ),
      |v| ≤ (x:ℝ)*B → ∀ c : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ B) →
      let G := markedBandPhase (localBands κ x) (range N) T Y η α
      ∀ l u : ℕ → ℕ, ‖∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (l m) (u m),
        if x < m*n ∧ m*n ≤ X then
          c m * rough (roughCut κ x) m * χ (n:ZMod d) * mellinPhase v n *
            rough (roughCut ρ x) n * G (m*n)
        else 0‖ ≤ 22*(x:ℝ)/B^2 := by
  let s' := A+5+s
  have hs' : 2 ≤ s' := by unfold s'; linarith
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_atom_interval hκ hκ₁ hη hη₁ hs' hκσ hρ hρ₁ hρσ N,
    eventually_phase_budget hA, eventually_block_start (ht.eventually_ge_atTop 1),
    eventually_block_start (eventually_exp_lower (sub_pos.mpr hκ₁) hs 1)]
    with Y hbox hmajor hlog hrough x X hx T hT hne B α hα M hM hfar d hd hdB χ v hv c hc G l u
  obtain ⟨b,q,δ,hα',hq,hqB,hδ⟩ := hmajor x X hx α hα
  let L := Real.log (x:ℝ)
  have hL : 1 ≤ L := hlog x X hx
  have hl := zero_lt_one.trans_le hL
  have hb : 0 < B := Real.rpow_pos_of_pos hl _
  have hB : B ≤ L^s' := Real.rpow_le_rpow_of_exponent_le hL (by unfold s'; linarith)
  have hr : ((q*d:ℕ):ℝ) ≤ L^s' := by
    rw [Nat.cast_mul,show s'=A+5+s by rfl,Real.rpow_add hl]
    exact mul_le_mul hqB hdB (Nat.cast_nonneg _) (Real.rpow_nonneg hl.le _)
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  have hδ' := hδ.trans (Real.rpow_le_rpow_of_exponent_le hL (show A+5 ≤ s' by unfold s'; linarith))
  have hrough' : d ≤ roughCut κ x := by
    apply Nat.le_floor
    have he := hrough x X hx
    rw [pow_one] at he
    exact hdB.trans ((show B ≤ 4*B by linarith).trans he)
  let S := (Ioc (M/2) M).filter (Rough (roughCut κ x))
  let χ' (n : ℕ) := χ (n:ZMod d)
  have hper (n : ℕ) : χ' (n % (q*d)) = χ' n := by
    unfold χ'
    rw [← ZMod.natCast_mod (n % (q*d)) d,Nat.mod_mul_left_mod,ZMod.natCast_mod]
  have hmul (k n : ℕ) : χ' (k*n) = χ' k * χ' n := by
    unfold χ'; rw [Nat.cast_mul,map_mul]
  have hu (m : ℕ) (hm : m ∈ S) : ‖χ' m‖ = 1 :=
    char_rough_unit hd hrough' (mem_filter.mp hm).2 χ
  have h := hbox x X hx T hT hne M (q*d) hM hfar (Nat.mul_pos hq hd) hr
    (b*(d:ℤ)) δ v hv' hδ' S (filter_subset _ _) c χ' hmul hper (fun _ => χ.norm_le_one _)
      hu (fun m hm => (hc m (mem_filter.mp hm).1).trans hB) l u
  have hp : ((↑(b * (d:ℤ)) : ℝ)/(↑(q*d:ℕ):ℝ)+δ) = α := by
    rw [hα']; push_cast; field_simp
  rw [hp] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hb.le hB 2)))
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hm : Rough (roughCut κ x) m
  · simp only [rough,ite_eq_left hm,mul_one,atomSummand,G,χ']
  · simp [rough,hm]

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Mellin
open scoped BigOperators Classical

theorem residue_char_bound {d a : ℕ} (hd : 0 < d) (ha : a < d)
    (S : Finset ℕ) (F : ℕ → ℂ) (hunit : ∀ n ∈ S, IsUnit (n:ZMod d))
    {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ χ : DirichletCharacter ℂ d, ‖∑ n ∈ S, F n * χ (n:ZMod d)‖ ≤ B) :
    ‖∑ n ∈ S, if n % d=a then F n else 0‖ ≤ B := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have he (n : ℕ) : (a:ZMod d) = (n:ZMod d) ↔ n % d = a := by
    constructor
    · intro h
      have h' := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast] at h'
      exact h'.symm
    · intro h; rw [← h,ZMod.natCast_mod]
  by_cases hu : IsUnit (a:ZMod d)
  · have hid :
        (d.totient:ℂ) * (∑ n ∈ S, if n % d=a then F n else 0) =
        ∑ χ : DirichletCharacter ℂ d, χ ((a:ZMod d)⁻¹) * ∑ n ∈ S, F n * χ (n:ZMod d) := by
      simp only [mul_sum]
      rw [sum_comm (s:=univ)]
      apply sum_congr rfl
      intro n _
      have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n:ZMod d)
      simp only [he] at hs
      conv_rhs =>
        arg 2; ext χ
        rw [mul_left_comm]
      rw [← mul_sum,hs]
      split <;> ring
    have hn : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    apply le_of_mul_le_mul_left _ hn
    rw [← Complex.norm_natCast d.totient,←norm_mul,hid]
    refine (norm_sum_le_of_le _ (n:=fun _ => B) ?_).trans ?_
    · intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hχ χ)
    · rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Complex.norm_natCast]
  · rw [sum_eq_zero,norm_zero]
    · exact hB
    · intro n hn
      exact ite_eq_right fun h => hu ((he n).mpr h ▸ hunit n hn)

theorem residue_packet_bound {R : ℕ} {T : ℝ} (i : Index R T)
    (N Z : ℕ) (hZ : i.d ≤ Z) (W : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ χ : DirichletCharacter ℂ i.d, ‖∑ n ∈ longSet N Z,
      W n * mellinPhase i.u n * χ (n:ZMod i.d)‖ ≤ B) :
    ‖∑ n ∈ longSet N Z, W n * CResidual.packet i n‖ ≤ B := by
  have hu (n : ℕ) (hn : n ∈ longSet N Z) : IsUnit (n:ZMod i.d) :=
    (ZMod.isUnit_iff_coprime n i.d).mpr
      (Nat.coprime_of_dvd fun p hp hpn hpd => (not_lt_of_ge ((Nat.le_of_dvd i.hd hpd).trans hZ))
        ((mem_filter.mp hn).2 p hp hpn))
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
    (residue_char_bound i.hd i.ha _ (fun n => W n * mellinPhase i.u n) hu hB hχ)
  intro n _
  have he : wave (Real.log n) i.u = mellinPhase i.u n := by
    unfold wave mellinPhase; congr 1; push_cast; ring
  simp only [CResidual.packet,he,mul_ite,mul_zero]
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual
open scoped BigOperators Classical

noncomputable def p2Weight (x X M Z : ℕ) (c G : ℕ → ℂ) (l u : ℕ → ℕ) (n : ℕ) :=
  ∑ m ∈ Ioc (M/2) M, if x < m*n ∧ m*n ≤ X ∧ n ∈ Ioc (l m) (u m)
    then c m * rough Z m * G (m*n) else 0

theorem p2Weight_chars (x X M N Z Z₀ : ℕ) (c G : ℕ → ℂ) (l u : ℕ → ℕ)
    {d : ℕ} (χ : DirichletCharacter ℂ d) (v : ℝ) :
    (∑ n ∈ longSet N Z₀, p2Weight x X M Z c G l u n * mellinPhase v n * χ (n:ZMod d)) =
      ∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (max (N/2) (l m)) (min N (u m)),
        if x < m*n ∧ m*n ≤ X then
          c m * rough Z m * χ (n:ZMod d) * mellinPhase v n * rough Z₀ n * G (m*n)
        else 0 := by
  simp only [p2Weight,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  have hi : Ioc (max (N/2) (l m)) (min N (u m)) =
      (Ioc (N/2) N).filter (fun n => n ∈ Ioc (l m) (u m)) := by
    ext n
    simp only [mem_filter,mem_Ioc,max_lt_iff,le_min_iff]
    tauto
  rw [hi,longSet,sum_filter,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hr : Rough Z₀ n
  · by_cases hcut : n ∈ Ioc (l m) (u m)
    · simp only [hr,rough,ite_true,hcut,and_true]
      split <;> ring
    · simp [hcut]
  · simp [hr,rough]

set_option maxHeartbeats 850000 in
theorem eventually_p2_packet {A κ η s σ ρ : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, T.Nonempty →
      let B := Real.log (x:ℝ)^s
      ∀ α : ℝ, MajorZone A Y x α →
      ∀ M : ℕ, 0 < M → (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      ∀ c : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ B) →
      let G := markedBandPhase (localBands κ x) (range N) T Y η α
      ∀ (l u : ℕ → ℕ) (Nbox R : ℕ) (L : ℝ), (R:ℝ) ≤ B → L ≤ (x:ℝ)*B →
      ∀ i : Index R L,
      ‖∑ n ∈ longSet Nbox (roughCut ρ x),
        p2Weight x X M (roughCut κ x) c G l u n * CResidual.packet i n‖ ≤ 22*(x:ℝ)/B^2 := by
  filter_upwards [eventually_true_atom_interval hA hκ hκ₁ hη hη₁ hs hκσ hρ hρ₁ hρσ N,
    eventually_block_start (eventually_exp_lower (sub_pos.mpr hρ₁) hs 1)]
    with Y ht hz x X hx T hT hne B α hα M hM hfar c hc G l u Nbox R L hR hL i
  have hd : (i.d:ℝ) ≤ B := (Nat.cast_le.mpr i.hR).trans hR
  have hdz : i.d ≤ roughCut ρ x := by
    apply Nat.le_floor
    have he := hz x X hx
    rw [pow_one] at he
    have hb : 0 < B := (by exact_mod_cast i.hd : (0:ℝ) < i.d).trans_le hd
    exact hd.trans ((show B ≤ 4*B by linarith).trans he)
  apply residue_packet_bound i _ _ hdz _ (by positivity)
  intro χ
  rw [p2Weight_chars]
  exact ht x X hx T hT hne α hα M hM hfar i.d i.hd hd χ i.u (i.hu.trans hL) c hc
    (fun m => max (Nbox/2) (l m)) (fun m => min Nbox (u m))

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real
open scoped BigOperators Classical

theorem eventually_p2_global {A κ η σ ρ F P : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (hF : 0 ≤ F) (hP : 0 ≤ P) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, T.Nonempty →
      ∀ α : ℝ, MajorZone A Y x α →
      ∀ M : ℕ, 0 < M → (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      ∀ c : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ (log Y)^F) →
      let G := markedBandPhase (localBands κ x) (range N) T Y η α
      ∀ (l u : ℕ → ℕ) (Nbox R : ℕ) (L : ℝ), (R:ℝ) ≤ (log Y)^F → L ≤ (Y:ℝ)*(log Y)^F →
      ∀ i : Index R L,
      ‖∑ n ∈ longSet Nbox (roughCut ρ x),
        p2Weight x X M (roughCut κ x) c G l u n * CResidual.packet i n‖ ≤ (x:ℝ)/(log Y)^P := by
  let D := P+F+2
  let s := 2*D
  have hs : 2 ≤ s := by unfold s D; linarith
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_p2_packet hA hκ hκ₁ hη hη₁ hs hκσ hρ hρ₁ hρσ N,
    tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    eventually_block_start (ht.eventually_ge_atTop 22)]
    with Y hp hy hxlog x X hx T hT hne α hα M hM hfar c hc G l u Nbox R L hR hL i
  have hxY : (x:ℝ) ≤ Y := by exact_mod_cast hx.le.trans hx.end_le
  obtain ⟨hx0,hx1,hxy,hyx,hydiv⟩ := hy x hx.lower hxY
  have hl := hxlog x X hx
  have h1 := hx1.trans hxy
  have h0 := zero_lt_one.trans_le h1
  let B := (log x)^s
  have hB : (log Y)^D ≤ B := by
    have hh : log Y ≤ (log x)^(2:ℝ) := by rw [Real.rpow_two]; nlinarith
    refine (Real.rpow_le_rpow h0.le hh (by unfold D; positivity : 0 ≤ D)).trans_eq ?_
    rw [← Real.rpow_mul (zero_le_one.trans hx1)]
  have hb : (log Y)^F ≤ B :=
    (Real.rpow_le_rpow_of_exponent_le h1 (by unfold D;linarith : F ≤ D)).trans hB
  have hL' : L ≤ (x:ℝ)*B := by
    calc
      _ ≤ (Y:ℝ)*(log Y)^F := hL
      _ ≤ ((x:ℝ)*(log Y)^2)*(log Y)^F := mul_le_mul_of_nonneg_right
        (by simpa [mul_comm] using (div_le_iff₀ hx0).mp hydiv) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← Real.rpow_two,← Real.rpow_add h0]
        exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le h1
          (by unfold D;linarith : 2+F ≤ D)).trans hB) hx0.le
  have hh := hp x X hx T hT hne α hα M hM hfar c (fun m hm => (hc m hm).trans hb)
    l u Nbox R L (hR.trans hb) hL' i
  refine hh.trans ?_
  have hcost : 22*(log Y)^P ≤ B^2 := by
    have hlarge : 22 ≤ log Y := hl.trans hxy
    have hbig : 1 ≤ B := (Real.one_le_rpow h1 (by unfold D; positivity : 0 ≤ D)).trans hB
    refine (mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (log Y)^P)).trans ?_
    have he : log Y * (log Y)^P = (log Y)^(1+P) := by rw [Real.rpow_add h0,Real.rpow_one]
    rw [he]
    exact ((Real.rpow_le_rpow_of_exponent_le h1 (by unfold D;linarith : 1+P ≤ D)).trans hB).trans
      (by simpa using pow_le_pow_right₀ hbig (show 1 ≤ 2 by norm_num))
  have hb0 : 0 < B := (by positivity : 0 < (log Y)^D).trans_le hB
  change 22*(x:ℝ)/B^2 ≤ _
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    ((by ring : 22*(x:ℝ)*(log Y)^P = x*(22*(log Y)^P)).le.trans
      (mul_le_mul_of_nonneg_left hcost hx0.le))
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real Mellin SparseEnergy MeasureTheory
open scoped BigOperators Classical Topology

variable {ι : Type*}





set_option maxHeartbeats 1400000 in
theorem eventual_p1_p2_marked {A κ η σ ρ F P₂ : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (hF : 0 ≤ F) (hP₂ : 0 ≤ P₂) (Nbands : ℕ)
    {δ C G P B : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hJ : 2 ≤ δ*((J+1:ℕ):ℝ))
    (hC : 0 ≤ C) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let Z := roughCut ρ x
      ∀ (N R : ℕ) (L : ℝ) (β : ℕ → ℂ),
      0 < N → N ≤ Y → (R:ℝ) ≤ (log Y)^F → L ≤ (Y:ℝ)*(log Y)^F →
      (∀ n ∈ longSet N Z, ‖β n‖ ≤ (log Y)^C) →
      ∃ r : ℕ → ℂ,
        (∀ n ∉ longSet N Z, r n = 0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ) * ((log Y)^C)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(2*C+B+1)) ∧
        (∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
         ∀ M : ℕ, 0 < M → (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
         ∀ c : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ (log Y)^F) →
         ∀ l u : ℕ → ℕ,
         let W := p2Weight x X M (roughCut κ x) c
           (markedBandPhase (localBands κ x) (range Nbands) T Y η α) l u
         ‖(∑ n ∈ longSet N Z, W n * β n) - ∑ n ∈ longSet N Z, W n * r n‖ ≤
           (x:ℝ)/(log Y)^P₂) ∧
        ∀ {M d b K : ℕ} {B₀ : ℝ} (a : ℝ) (S : Finset ι) (m : ι → ℕ)
          (s : ι → Finset ℕ) (v : ι → ℕ → ℂ) (c : ℕ → ℂ),
          (Y:ℝ)^δ ≤ M → M ≤ Y → 0<d → d≤R → b<d →
          (K:ℝ) ≤ (Y:ℝ)^2 → (K:ℝ)/((M*N:ℕ):ℝ) ≤ (log Y)^G →
          (∀ t ∈ Set.Icc a (a+K), |t| ≤ L) →
          (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C) →
          0<B₀ → (∀ i ∈ S, 0 < m i) →
          (∀ i ∈ S, ∀ p ∈ s i, Nat.Prime p) →
          (∀ i ∈ S, ∀ p ∈ s i, (m i:ℝ)*p ≤ 4*B₀) →
          (∀ i ∈ S, ∀ p ∈ s i, (log Y)^((1:ℝ)/10)/2 ≤ log p) →
          (∀ i ∈ S, ∀ p ∈ s i, log p ≤ (log Y)^((1:ℝ)/5)) →
          (∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) →
          (∫ u in a..(a+K), ‖markedPoly S m s v u *
            poly (Ioc (M/2) M) c u * poly (longClass N Z d b) r u‖^2) ≤
            (4*B₀*(∑ i ∈ S, (m i:ℝ)⁻¹))^2 * (((M*N:ℕ):ℝ)^2 * (log Y)^(-P)) := by
  have hB' : 0 ≤ B := by unfold corrCost at hB; linarith
  have hQ : 0 ≤ C+C+B+P₂ := by positivity
  filter_upwards [eventual_p1_marked (ι:=ι) hδ hJ hC hG hP hB,
    eventually_p2_global hA hκ hκ₁ hη hη₁ hκσ hρ hρ₁ hρσ hF hQ Nbands,
    eventually_gt_atTop (1:ℕ)]
    with Y hp1 hp2 hy x X hx Z N R L β hn hny hR hL hβ
  obtain ⟨r,hs,he,hr,hret,hc8⟩ := hp1 N Z R L β hn hny hβ
  refine ⟨r,hs,he,hr,?_,hc8⟩
  intro T hT hne α hα M hM hfar c hc l u W
  have hl : 0 < log (Y:ℝ) := Real.log_pos (by exact_mod_cast hy)
  have ht := hp2 x X hx T hT hne α hα M hM hfar c hc l u N R L hR hL
  refine (hret W _ (by positivity) ht).trans_eq ?_
  rw [Real.rpow_add hl, Real.rpow_add hl, Real.rpow_add hl]
  field_simp

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual ArithmeticFunction
open scoped BigOperators Classical

noncomputable def farFactor (flip : Bool) (x m : ℕ) : ℂ :=
  if flip then (vaughanTail (vaughanCut x) m:ℂ) else ((moebius m:ℤ):ℂ)

noncomputable def farShort (flip : Bool) (x m : ℕ) : ℂ :=
  if vaughanCut x < m then farFactor flip x m else 0

noncomputable def farLong (flip : Bool) (κ : ℝ) (x n : ℕ) :=
  farFactor (!flip) x n * rough (roughCut κ x) n

noncomputable def farLower (x : ℕ) (R : ℝ) (m : ℕ) :=
  max (vaughanCut x) ⌊(m:ℝ)*R⌋₊

noncomputable def farW (flip : Bool) (κ R : ℝ) (x X M N : ℕ) (G : ℕ → ℂ) :=
  p2Weight x X M (roughCut κ x) (farShort flip x) G (farLower x R) (fun _ => N)

theorem farFactor_bound {Y m : ℕ} (h1 : 1 ≤ Real.log (Y:ℝ)) (hm : 0 < m) (hmY : m ≤ Y)
    (flip : Bool) (x : ℕ) : ‖farFactor flip x m‖ ≤ Real.log (Y:ℝ) := by
  unfold farFactor
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vaughanTail_nonneg _ _)]
    exact (vaughanTail_le_log _ _).trans (Real.log_le_log
      (by exact_mod_cast hm) (by exact_mod_cast hmY))
  · rw [Complex.norm_intCast]
    exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=m) :
      |((moebius m:ℤ):ℝ)| ≤ 1) h1

theorem farShort_bound {Y M : ℕ} (h1 : 1 ≤ Real.log (Y:ℝ)) (hmY : M ≤ Y)
    (flip : Bool) (x : ℕ) (m : ℕ) (hm : m ∈ Ioc (M/2) M) :
    ‖farShort flip x m‖ ≤ Real.log (Y:ℝ) := by
  unfold farShort
  split
  · exact farFactor_bound h1 (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)
      ((mem_Ioc.mp hm).2.trans hmY) _ _
  · simpa using zero_le_one.trans h1

theorem farLong_bound {Y N : ℕ} (h1 : 1 ≤ Real.log (Y:ℝ)) (hnY : N ≤ Y)
    (flip : Bool) (κ : ℝ) (x Z : ℕ) (n : ℕ) (hn : n ∈ longSet N Z) :
    ‖farLong flip κ x n‖ ≤ Real.log (Y:ℝ) := by
  obtain ⟨h1',h2'⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  rw [farLong,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by unfold rough; split <;> simp)).trans
    (farFactor_bound h1 (Nat.zero_lt_of_lt h1') (h2'.trans hnY) _ _)

theorem ordered_ratio {M N m n : ℕ} {R : ℝ} (hMN : M ≤ N) (hR : 2 ≤ R)
    (hm : m ∈ Ioc (M/2) M) (hn : n ∈ Ioc (N/2) N) :
    (¬ thinRatio R m n ↔ ⌊(m:ℝ)*R⌋₊ < n) ∧ (¬ thinRatio R n m ↔ ⌊(m:ℝ)*R⌋₊ < n) := by
  have hr : 0 < R := by linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  have hmn : (m:ℝ) ≤ 2*n := by
    have := (mem_Ioc.mp hn).1
    have := (mem_Ioc.mp hm).2
    exact_mod_cast (show m ≤ 2*n by omega)
  have hmr := hmn.trans (mul_le_mul_of_nonneg_right hR hn0.le)
  rw [Nat.floor_lt (by positivity)]
  constructor
  · rw [thinRatio,div_le_iff₀ hn0,and_iff_left hmr,not_le,div_lt_div_iff₀ hn0 hr,mul_comm 1, mul_one]
  · have he : 1/R ≤ (n:ℝ)/m := (div_le_div_iff₀ hr hm0).mpr (by linarith)
    rw [thinRatio,and_iff_right he,not_le,lt_div_iff₀ hm0,mul_comm]

theorem ordered_entry (flip : Bool) {κ R : ℝ} {x X M N m n : ℕ} (G : ℕ → ℂ)
    (hMN : M ≤ N) (hR : 2 ≤ R) (hm : m ∈ Ioc (M/2) M) (hn : n ∈ Ioc (N/2) N) :
    (if ¬ thinRatio R (if flip then n else m) (if flip then m else n) then
      roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) G
        (if flip then n else m) (if flip then m else n) else 0) =
    (if x < m*n ∧ m*n ≤ X ∧ n ∈ Ioc (farLower x R m) N
      then farShort flip x m * rough (roughCut κ x) m * G (m*n) else 0) * farLong flip κ x n := by
  obtain ⟨h1,h2⟩ := ordered_ratio hMN hR hm hn
  have hnN := (mem_Ioc.mp hn).2
  cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true,h1,h2,
      roughVaughanLongIntegrand,farLower,mem_Ioc,hnN,and_true,max_lt_iff,farShort,
      farLong,farFactor,Bool.not_false,Bool.not_true,Nat.mul_comm n m] <;>
    split_ifs <;> first | (exfalso; tauto) | ring
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual ArithmeticFunction
open scoped BigOperators Classical

theorem ordered_box_identity (flip : Bool) {κ R : ℝ} {x X M N Z : ℕ} (G : ℕ → ℂ)
    (hMN : M ≤ N) (hR : 2 ≤ R) (hz : Z ≤ roughCut κ x) :
    roughVaughanOffDiagonalBox κ R x X (if flip then N else M) (if flip then M else N) G =
      ∑ n ∈ longSet N Z, farW flip κ R x X M N G n * farLong flip κ x n := by
  let f (m n : ℕ) := if ¬ thinRatio R (if flip then n else m) (if flip then m else n) then
      roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) G
        (if flip then n else m) (if flip then m else n) else 0
  have he : roughVaughanOffDiagonalBox κ R x X (if flip then N else M)
      (if flip then M else N) G = ∑ n ∈ Ioc (N/2) N, ∑ m ∈ Ioc (M/2) M, f m n := by
    unfold f roughVaughanOffDiagonalBox
    cases flip
    · exact sum_comm
    · rfl
  rw [he,longSet,sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases h : Rough Z n
  · rw [ite_eq_left h,farW,p2Weight,sum_mul]
    exact sum_congr rfl (fun _ hm => ordered_entry flip G hMN hR hm hn)
  · have hz' : ¬ Rough (roughCut κ x) n :=
      fun h' => h fun p hp hpn => lt_of_le_of_lt hz (h' p hp hpn)
    rw [ite_eq_right h]
    apply sum_eq_zero
    intro m hm
    rw [show f m n = _ from ordered_entry flip G hMN hR hm hn,farLong]
    simp only [rough,ite_eq_right hz',mul_zero]

theorem ordered_far_scale {U x M N : ℕ} {R : ℝ} (hMN : M ≤ N)
    (h : typeIIOffDiagonalBox U x R M N) :
    0 < M ∧ 0 < N ∧ (M:ℝ)^2*R ≤ 16*(x:ℝ) := by
  obtain ⟨hm,hn,_,hp,hfar⟩ := h
  have hp' : (M:ℝ)*N ≤ 8*x := by exact_mod_cast hp
  have hh : (M:ℝ)*R ≤ 2*N := by
    rcases hfar with ha|ha
    · exact ha.le
    by_cases hr : 0 ≤ R
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) hr).trans
        (ha.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMN) zero_le_two))
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hr)).trans (by positivity)
  exact ⟨Nat.zero_lt_of_lt hm,Nat.zero_lt_of_lt hn,
    by nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)]⟩

theorem ordered_swap {U x M N : ℕ} {R : ℝ} (h : typeIIOffDiagonalBox U x R M N) :
    typeIIOffDiagonalBox U x R N M := by
  obtain ⟨hm,hn,hlo,hhi,hfar⟩ := h
  exact ⟨hn,hm,by rwa [Nat.mul_comm],by rwa [Nat.mul_comm],hfar.symm⟩

theorem eventually_ordered_support {κ ρ σ : ℝ} (hκρ : κ ≤ ρ) (hσ : 0 < σ) :
    ∀ᶠ x : ℕ in atTop, 2 ≤ Real.exp (bandWidth σ x) ∧ roughCut ρ x ≤ roughCut κ x := by
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_bandWidth_atTop hσ).eventually_ge_atTop 1,
    ht.eventually_ge_atTop 1] with x hw h1
  refine ⟨by linarith [Real.add_one_le_exp (bandWidth σ x)],?_⟩
  exact Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)))
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real Mellin SparseEnergy MeasureTheory
open scoped BigOperators Classical Topology


def C8Ready (ι : Type*) (Y M N Z R : ℕ) (L C G P B : ℝ) (r : ℕ → ℂ) : Prop :=
        (∀ n ∉ longSet N Z, r n = 0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ) * ((log Y)^C)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(2*C+B+1)) ∧
        ∀ {d b K : ℕ} {B₀ : ℝ} (a : ℝ) (S : Finset ι) (m : ι → ℕ)
          (s : ι → Finset ℕ) (v : ι → ℕ → ℂ) (c : ℕ → ℂ),
          0<d → d≤R → b<d →
          (K:ℝ) ≤ (Y:ℝ)^2 → (K:ℝ)/((M*N:ℕ):ℝ) ≤ (log Y)^G →
          (∀ t ∈ Set.Icc a (a+K), |t| ≤ L) →
          (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C) →
          0<B₀ → (∀ i ∈ S, 0 < m i) →
          (∀ i ∈ S, ∀ p ∈ s i, Nat.Prime p) →
          (∀ i ∈ S, ∀ p ∈ s i, (m i:ℝ)*p ≤ 4*B₀) →
          (∀ i ∈ S, ∀ p ∈ s i, (log Y)^((1:ℝ)/10)/2 ≤ log p) →
          (∀ i ∈ S, ∀ p ∈ s i, log p ≤ (log Y)^((1:ℝ)/5)) →
          (∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) →
          (∫ u in a..(a+K), ‖markedPoly S m s v u *
            poly (Ioc (M/2) M) c u * poly (longClass N Z d b) r u‖^2) ≤
            (4*B₀*(∑ i ∈ S, (m i:ℝ)⁻¹))^2 * (((M*N:ℕ):ℝ)^2 * (log Y)^(-P))

private theorem eventually_sqrt_le_local_scale :
    ∀ᶠ Y : ℝ in atTop, Real.sqrt Y ≤ Y / (Real.log Y) ^ (2 : ℕ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with Y hsmallY hY
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hpow : (Real.log Y) ^ (2 : ℕ) ≤ Y ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log Y)),
      Real.norm_of_nonneg (Real.rpow_nonneg hYpos.le (1 / 2 : ℝ)), one_mul] using hsmallY
  have hsqrt : (Real.log Y) ^ (2 : ℕ) ≤ Real.sqrt Y := by
    simpa only [Real.sqrt_eq_rpow] using hpow
  apply (le_div_iff₀ (pow_pos (Real.log_pos hY) 2)).mpr
  calc
    Real.sqrt Y * (Real.log Y) ^ (2 : ℕ) ≤ Real.sqrt Y * Real.sqrt Y :=
      mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg Y)
    _ = Y := Real.mul_self_sqrt hYpos.le

theorem eventually_short_above :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ M : ℕ,
      vaughanCut x < M → (Y:ℝ)^((1:ℝ)/10) ≤ M := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_sqrt_le_local_scale]
    with Y hy x X hx M hm
  have h := (Nat.floor_lt (by positivity : 0 ≤ (x:ℝ)^((1:ℝ)/5))).mp hm
  have hs := hy.trans hx.lower
  rw [Real.sqrt_eq_rpow] at hs
  have hh := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/5)
  rw [← Real.rpow_mul (Nat.cast_nonneg Y),show (1:ℝ)/2*(1/5)=1/10 by norm_num] at hh
  exact hh.trans h.le

variable {ι : Type*}

set_option maxHeartbeats 1400000 in
theorem eventual_raw_projection {A κ η σ ρ F P₂ : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (hF : 1 ≤ F) (hP₂ : 0 ≤ P₂) (Nbands : ℕ)
    {C G P B : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N R : ℕ) (L : ℝ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      (R:ℝ) ≤ (log Y)^F → L ≤ (Y:ℝ)*(log Y)^F →
      ∃ r : ℕ → ℂ, C8Ready ι Y M N (roughCut ρ x) R L C G P B r ∧
        ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
        let H := markedBandPhase (localBands κ x) (range Nbands) T Y η α
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) H -
          ∑ n ∈ longSet N (roughCut ρ x), farW flip κ D x X M N H n * r n‖ ≤
            (x:ℝ)/(log Y)^P₂ := by
  have ht : Tendsto (fun Y : ℕ => Real.log (Y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_p1_p2_marked (ι:=ι) hA hκ hκ₁ hη hη₁ hκσ (hκ.trans_le hκρ) hρ₁
    hρσ (zero_le_one.trans hF) hP₂ Nbands (show (0:ℝ)<1/10 by norm_num)
      (J:=19) (by norm_num) (zero_le_one.trans hC) hG hP hB,
    eventually_block_start (eventually_ordered_support hκρ (hκ.trans hκσ)),
    eventually_short_above,ht.eventually_ge_atTop 1]
    with Y hp hcut hsc h1 x X hx D flip M N R L hMN hnX hbox hR hL
  obtain ⟨hm,hn,hfar⟩ := ordered_far_scale hMN hbox
  have hnY := hnX.trans hx.end_le
  have hmY := hMN.trans hnY
  have hm0 := hsc x X hx M hbox.1
  obtain ⟨hd,hz⟩ := hcut x X hx
  have hβ (n : ℕ) (h : n ∈ longSet N (roughCut ρ x)) :
      ‖farLong flip κ x n‖ ≤ (log Y)^C :=
    (farLong_bound h1 hnY flip κ x _ n h).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hC)
  have hc (m : ℕ) (h : m ∈ Ioc (M/2) M) : ‖farShort flip x m‖ ≤ (log Y)^F :=
    (farShort_bound h1 hmY flip x m h).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hF)
  obtain ⟨r,hs,he,hr,hret,hc8⟩ := hp x X hx N R L (farLong flip κ x) hn hnY hR hL hβ
  refine ⟨r,⟨hs,he,hr,?_⟩,?_⟩
  · intro d b K B₀ a S m s v c
    exact hc8 a S m s v c hm0 hmY
  · intro T hT hne α hα H
    rw [ordered_box_identity flip H hMN hd hz]
    exact hret T hT hne α hα M hm hfar (farShort flip x) hc (farLower x D) (fun _ => N)

end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι : Type*} {B M N J Y Z d b b' R : ℕ} {ψ ψ' ψ'' : ℝ → ℝ}
  {W A R₀ C L G P E : ℝ} {r : ℕ → ℂ}
  {S : Finset ι} {m : ι → ℕ} {s : ι → Finset ℕ}
  {v v' : ι → ℕ → ℂ} {c c' : ℕ → ℂ}

structure Marks (Y B : ℕ) (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ) : Prop where
  inj : Set.InjOn (fun i : Σ _ : ι, ℕ => m i.1*i.2) (S.sigma s)
  box : ∀ i ∈ S, ∀ p ∈ s i, B ≤ m i*p ∧ m i*p ≤ 4*B
  pos : ∀ i ∈ S, 0 < m i
  prime : ∀ i ∈ S, ∀ p ∈ s i, Nat.Prime p
  lo : ∀ i ∈ S, ∀ p ∈ s i, (log Y)^((1:ℝ)/10)/2 ≤ log p
  hi : ∀ i ∈ S, ∀ p ∈ s i, log p ≤ (log Y)^((1:ℝ)/5)

structure Height (Y M N J : ℕ) (G L : ℝ) : Prop where
  pos : 0 < J
  size : (((2*J:ℕ):ℝ)) ≤ (Y:ℝ)^2
  rel : (((2*J:ℕ):ℝ))/((M*N:ℕ):ℝ) ≤ (log Y)^G
  max : (J:ℝ) ≤ L

def polynomialCost (Y B M N : ℕ) (P V : ℝ) :=
  (4*(B:ℝ)*V)^2 * (((M*N:ℕ):ℝ)^2 * (log Y)^(-P))

def amplitude (Y : ℕ) (C E : ℝ) := (log Y)^C * (log Y)^(2*C+E+1)

def inverseMass (S : Finset ι) (m : ι → ℕ) := ∑ i ∈ S, (m i:ℝ)⁻¹

def signedClass (B M N Z d b b' : ℕ)
    (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    (v v' : ι → ℕ → ℂ) (c c' r : ℕ → ℂ) (ψ : ℝ → ℝ) (w : ℝ) :=
    ∑ i ∈ c5Set S s M N Z d b, ∑ j ∈ c5Set S s M N Z d b',
      c5Weight v c r i * conj (c5Weight v' c' r j) * kernel ψ B w (c5Key m i) (c5Key m j)

theorem class_input (hr : C8Ready ι Y M N Z R L C G P E r)
    (hJ : Height Y M N J G L) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hdR : d ≤ R) (hb : b < d)
    (hs : Marks Y B S m s)
    (hv : ∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1)
    (hc : ∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C) :
    window J (c5Range B M N) (c5Coeff S m s v M N Z d b c r) ≤
      polynomialCost Y B M N P (inverseMass S m) ∧
    ∀ n ∈ c5Range B M N, ‖c5Coeff S m s v M N Z d b c r n‖ ≤
      amplitude Y C E * (n.divisors.card:ℝ)^2 := by
  constructor
  · have he : -(J:ℝ)+((2*J:ℕ):ℝ)=(J:ℝ) := by push_cast; ring
    have ht : ∀ t ∈ Set.Icc (-(J:ℝ)) (-(J:ℝ)+((2*J:ℕ):ℝ)), |t| ≤ L := by
      rw [he]
      exact fun t h => (abs_le.mpr h).trans hJ.max
    have hx := hr.2.2.2 (K:=2*J) (B₀:=(B:ℝ)) (-(J:ℝ)) S m s v c hd hdR hb
      hJ.size hJ.rel ht hc (by positivity) hs.pos hs.prime
      (fun i hi p hp => by exact_mod_cast (hs.box i hi p hp).2) hs.lo hs.hi hv
    rw [he] at hx
    unfold window
    simp_rw [c5Coeff_poly hB hs.box]
    exact hx
  · intro n hn
    exact c5Coeff_bound hs.inj (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
      (Real.rpow_nonneg (Real.log_natCast_nonneg _) _) hv hc
      (fun k hk => hr.2.2.1 k (mem_filter.mp hk).1)
      (mem_Icc.mp ((prod_range hB hM hN).1 hn)).1

set_option maxHeartbeats 900000 in
theorem residual_class (hr : C8Ready ι Y M N Z R L C G P E r)
    (hJ : Height Y M N J G L) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hdR : d ≤ R) (hb : b < d) (hb' : b' < d)
    (hs : Marks Y B S m s)
    (hv : ∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1)
    (hv' : ∀ i ∈ S, ∀ p ∈ s i, ‖v' i p‖ ≤ 1)
    (hc : ∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C)
    (hc' : ∀ k ∈ Ioc (M/2) M, ‖c' k‖ ≤ (log Y)^C)
    (hR : 0 ≤ R₀) (hz : ∀ x, R₀ ≤ |x| → ψ x=0)
    (h₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hW : ∀ x, ‖ψ'' x‖ ≤ W)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (w : ℝ) :
    ‖signedClass B M N Z d b b' S m s v v' c c' r ψ w‖ ≤
      bound B M N J A R₀ W w (polynomialCost Y B M N P (inverseMass S m))
        (amplitude Y C E) := by
  obtain ⟨hp,hu⟩ := class_input hr hJ hB hM hN hd hdR hb hs hv hc
  obtain ⟨hp',hu'⟩ := class_input hr hJ hB hM hN hd hdR hb' hs hv' hc'
  have hx := signed_bound hJ.pos hB hM hN hR hz h₁ h₂ hW hA w _ _ hp hp' hu hu'
  unfold pair c5Coeff at hx
  rw [foldKey_pair (c5Key_range hs.box) (c5Key_range hs.box)] at hx
  exact hx

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {A R W v L T X : ℝ} {J Q : ℕ}



structure Scale (L X A R W v T : ℝ) (J Q : ℕ) : Prop where
  large : 2048 ≤ L
  expo : exp π ≤ L
  hA : 0 ≤ A
  hR : 0 ≤ R
  hW : 0 ≤ W
  amp : A ≤ L
  width : R ≤ L
  curvature : W ≤ L
  hT : 0 ≤ T
  freq : |v| ≤ L^T
  hX : 0 < X
  hJ : X ≤ J
  hQ : X ≤ Q
  logJ : log J ≤ 4*L
  logQ : log Q ≤ 4*L

theorem log_row {L : ℝ} {Q : ℕ} (hl : 2048 ≤ L) (h : log Q ≤ 4*L) :
    2*(1+log Q) ≤ L^2 := by nlinarith

theorem eps_row {L : ℝ} {J : ℕ} (hj : 0 < (J:ℝ)) (hl : 2048 ≤ L) (h : log J ≤ 4*L) :
    eps J+eps J ≤ L^4/(J:ℝ) := by
  have he := log_row hl h
  have h1 : 1 ≤ L := by linarith
  have hu : 24+1152*(2*(1+log J)) ≤ L^3 := by
    nlinarith only [he, mul_le_mul_of_nonneg_right hl (sq_nonneg L),
      (one_le_pow₀ h1 : 1 ≤ L^2)]
  have h2 : 2*L^3 ≤ L^4 := by
    rw [show L^4=L*L^3 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [le_div_iff₀ hj]
  unfold eps
  field_simp
  linarith only [h2,hu]

variable (h : Scale L X A R W v T J Q)

include h in
theorem rate_grid : gridCost J X A (exp π * R)/(J:ℝ) ≤ L^6/X := by
  have hl := h.large
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hj := h.hX.trans_le h.hJ
  have hx := h.hX
  have ha := h.hA
  have hr := h.hR
  have hlog := Real.log_natCast_nonneg J
  have hlog' := log_row hl h.logJ
  calc
    _ = A/(J:ℝ)+ A*(exp π*R)*(2*(1+log J))/X := by
      unfold gridCost rowCost
      field_simp
    _ ≤ L/X+L*(L*L)*L^2/X := by
      have := h.expo
      have := h.amp
      have := h.width
      have := h.hJ
      gcongr
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hx.le
      have hu : L ≤ L^5 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 5 by decide)
      nlinarith only [hu,mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith) (show 0 ≤ L^5 by positivity)]

include h in
theorem rate_lip : lipCost A W v ≤ L^3 * L^T := by
  have hl := h.large
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have ht := Real.one_le_rpow h1 h.hT
  have ha := h.hA
  have hw := h.hW
  have hv := h.freq
  have hA : A ≤ L*L^T := h.amp.trans (le_mul_of_one_le_right hp.le ht)
  have hW : W ≤ L*L^T := h.curvature.trans (le_mul_of_one_le_right hp.le ht)
  have hF : A*|v| ≤ L*L^T := mul_le_mul h.amp hv (abs_nonneg _) hp.le
  have hS : W+2*A+A*|v| ≤ 4*(L*L^T) := by linarith
  have hx := h.expo
  calc
    _ ≤ 4*(L*L^T)*L + L*L^T := add_le_add (mul_le_mul hS hx (by positivity) (by positivity)) hA
    _ = (4*L^2+L)*L^T := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right (show 5 ≤ L by linarith) (sq_nonneg L),
        (le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0))]

include h in
theorem rate_off : off A (exp π*R) (lipCost A W v) ≤ L^6 * L^T := by
  have hl := h.large
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have ht := Real.one_le_rpow h1 h.hT
  have ha := h.hA
  have hr := h.hR
  have hA : A ≤ L*L^T := h.amp.trans (le_mul_of_one_le_right hp.le ht)
  have hH := rate_lip h
  have hx := h.expo
  have hR := h.width
  calc
    _ ≤ 4*(L*L^T)+2*(L^3 * L^T)*(L*L) := by unfold off; gcongr
    _ = (4*L+2*L^5)*L^T := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hu : L ≤ L^5 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 5 by decide)
      nlinarith only [hu,mul_le_mul_of_nonneg_right (show 6 ≤ L by linarith)
        (show 0 ≤ L^5 by positivity)]

include h in
theorem rate_error : errorCost Q J X A (exp π*R) (lipCost A W v) ≤
    (Q:ℝ)/(J:ℝ) * (L^13*L^T) := by
  have hl := h.large
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hj := h.hX.trans_le h.hJ
  have hq := h.hX.trans_le h.hQ
  have hx := h.hX
  have hQ := h.hQ
  have hH := rate_lip h
  have hO := rate_off h
  have hL := log_row hl h.logQ
  have ht := Real.log_natCast_nonneg Q
  have hi := eps_nonneg J
  have he := eps_row hj hl h.logJ
  calc
    _ = (lipCost A W v*X + off A (exp π*R) (lipCost A W v)*Q*(2*(1+log Q))) *
          (eps J+eps J) := by unfold errorCost rowCost; ring
    _ ≤ (L^3*L^T*Q + L^6*L^T*Q*L^2) * (L^4/J) := by gcongr
    _ = (Q:ℝ)/(J:ℝ) * ((L^7+L^12)*L^T) := by ring
    _ ≤ _ := by
      have hu := pow_le_pow_right₀ h1 (show 7 ≤ 12 by decide)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hu,mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith)
        (show 0 ≤ L^12 by positivity)]


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section


def requiredP (U F : ℝ) := U+2*F+7

def requiredD (U T C E : ℝ) := U+T+6*C+2*E+48

variable {A R W v L T X Q B J P D U F C E V : ℝ}

theorem main_term (hl : 2048 ≤ L) (hx : 0 < X)
    (hP : requiredP U F ≤ P) (hv : 0 ≤ V) (hv' : V ≤ L^F) :
    L^6/X * (2*((4*B*V)^2*(X^2*L^(-P)))) ≤ 32*B^2*X*L^(-U-1) := by
  have h1 : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le h1
  have he : L^6 * V^2 * L^(-P) ≤ L^(-U-1) := by
    calc
      _ ≤ L^6 * (L^F)^2 * L^(-P) := by gcongr
      _ = L^((6:ℝ)+(F+F)+(-P)) := by
        rw [pow_sq_real hp,Real.rpow_add hp _ (-P),Real.rpow_add hp 6 (F+F)]
        norm_cast
      _ ≤ _ := by apply Real.rpow_le_rpow_of_exponent_le h1; unfold requiredP at hP; linarith
  calc
    _ = 32*B^2*X*(L^6 * V^2 * L^(-P)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

set_option maxHeartbeats 950000 in
theorem error_term (hl : 2048 ≤ L) (hx : 0 < X) (hb : 0 < B)
    (hq : Q=4*B*X) (hq' : 0 ≤ 1+log Q) (hlog : 1+log Q ≤ L^2)
    (hD : requiredD U T C E ≤ D) (hj : X*L^D ≤ J) :
    Q/J * (L^13 * L^T) *
      (2*((L^C*L^(2*C+E+1))^2 * (Q*(1+log Q)^16))) ≤ 32*B^2*X*L^(-U-1) := by
  have h1 : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le h1
  have hQ : 0 < Q := by rw [hq]; positivity
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have he : L^13 * L^T * (L^C*L^(2*C+E+1))^2 * (L^2)^16 / L^D ≤ L^(-U-1) := by
    calc
      _ = L^(((13:ℝ)+T)+((C+(2*C+E+1))+(C+(2*C+E+1)))+32-D) := by
        rw [← Real.rpow_add hp C, pow_sq_real hp,← pow_mul]
        rw [Real.rpow_sub hp,Real.rpow_add hp _ 32,Real.rpow_add hp (13+T),
          Real.rpow_add hp 13 T]
        norm_cast
      _ ≤ _ := by apply Real.rpow_le_rpow_of_exponent_le h1; unfold requiredD at hD; linarith
  calc
    _ ≤ Q/(X*L^D) * (L^13 * L^T) *
      (2*((L^C*L^(2*C+E+1))^2 * (Q*(L^2)^16))) := by gcongr
    _ = 32*B^2*X * (L^13 * L^T * (L^C*L^(2*C+E+1))^2 * (L^2)^16 / L^D) := by
      rw [hq]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

variable {Y M N B₀ J₀ : ℕ}
set_option maxHeartbeats 950000 in
theorem budget
    (h : Scale (log Y) ((M*N:ℕ):ℝ) A R W v T J₀ (4*B₀*M*N))
    (hb : 0 < B₀) (hP : requiredP U F ≤ P) (hD : requiredD U T C E ≤ D)
    (hv : 0 ≤ V) (hv' : V ≤ (log Y)^F) (hj : ((M*N:ℕ):ℝ)*(log Y)^D ≤ J₀) :
    bound B₀ M N J₀ A R W v (polynomialCost Y B₀ M N P V) (amplitude Y C E) ≤
      (B₀:ℝ)^2*((M*N:ℕ):ℝ)*(log Y)^(-U) := by
  let Q := 4*B₀*M*N
  have hx := h.hX
  have hp : 0 < log Y := by linarith [h.large]
  have hl := Real.log_natCast_nonneg Q
  have hq : (Q:ℝ) = 4*(B₀:ℝ)*((M*N:ℕ):ℝ) := by unfold Q; push_cast; ring
  have hlo : 1+log Q ≤ (log Y)^2 := by
    have hu : 2*(1+log Q) ≤ (log Y)^2 := log_row h.large h.logQ
    linarith
  have hg := main_term (B:=(B₀:ℝ)) h.large hx hP hv hv'
  have he := error_term h.large hx (by positivity : (0:ℝ)<B₀) hq
    (by positivity) hlo hD hj
  unfold bound polynomialCost amplitude
  rw [← two_mul]
  refine (add_le_add ((mul_le_mul_of_nonneg_right (rate_grid h) (by positivity)).trans hg)
    ((mul_le_mul_of_nonneg_right (rate_error h) (by positivity)).trans he)).trans ?_
  calc
    _ = ((B₀:ℝ)^2*((M*N:ℕ):ℝ))*(64*(log Y)^(-U-1)) := by ring
    _ ≤ ((B₀:ℝ)^2*((M*N:ℕ):ℝ))*(log Y*(log Y)^(-U-1)) := by
      have hu := h.large
      gcongr
      linarith
    _ = _ := by rw [Real.rpow_sub hp,Real.rpow_one,mul_div_cancel₀ _ hp.ne']

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real MeasureTheory L5Kernel C4Cyclic AddCircle
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {B D : ℝ}

theorem int_zero (k : ℤ) : (((k:ℝ)):Torus) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp [zsmul_eq_mul]⟩

theorem center_reduce (k : ℤ) {d : ℕ} (hd : 0 < d) :
    ∃ n < d, (((n:ℝ)/d:ℝ):Torus) = (((k:ℝ)/d:ℝ):Torus) := by
  have h : d • (((k:ℝ)/d:ℝ):Torus) = 0 := by
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    exact int_zero _
  obtain ⟨n,hn,he⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp h
  rw [mul_one] at he
  exact ⟨n,hn,he⟩

theorem arc_cover {θ : Torus} (hθ : θ ∈ majorSet B D) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D ∧ ∃ n < d,
      θ ∈ Metric.closedBall (((n:ℝ)/d:ℝ):Torus) (2*D/B) := by
  obtain ⟨d,k,h⟩ := Set.mem_iUnion₂.mp hθ
  split at h
  · rename_i hp
    obtain ⟨n,hn,he⟩ := center_reduce k hp.1
    exact ⟨d,hp.1,hp.2.1,n,hn,he.symm ▸ h⟩
  · exact False.elim h

theorem arc_coordinate {θ : Torus} (hθ : θ ∈ majorSet B D) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D ∧ ∃ k : ℤ, ∃ t : ℝ,
      |t| ≤ 2*D/B ∧ θ = (((k:ℝ)/d+t : ℝ):Torus) := by
  obtain ⟨d,hd,he,n,_,hn⟩ := arc_cover hθ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Metric.mem_closedBall,dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq] at hn
  let u := x - (n:ℝ)/d
  refine ⟨d,hd,he,(n:ℤ),u-(round u:ℝ),hn,?_⟩
  rw [Int.cast_natCast,AddCircle.coe_add,AddCircle.coe_sub,int_zero,sub_zero]
  unfold u
  rw [AddCircle.coe_sub,add_sub_cancel]

theorem arc_volume {x : Torus} {r : ℝ} (hr : 0 ≤ r) :
    μT.real (Metric.closedBall x r) ≤ 2*r := by
  have hv : (volume : Measure Torus) = μT := by
    simpa only [ENNReal.ofReal_one,one_smul] using
      (AddCircle.volume_eq_smul_haarAddCircle (T:=1))
  rw [← hv,measureReal_def,AddCircle.volume_closedBall,ENNReal.toReal_ofReal
    (le_min zero_le_one (by positivity))]
  exact min_le_right _ _

theorem major_volume (hb : 0 < B) (hd : 0 ≤ D) :
    μT.real (majorSet B D) ≤ D^2*(4*D/B) := by
  let f (d n : ℕ) := Metric.closedBall (((n:ℝ)/d:ℝ):Torus) (2*D/B)
  let S := Icc 1 ⌊D⌋₊
  have h : majorSet B D ⊆ ⋃ d ∈ S, ⋃ n ∈ range d, f d n := by
    intro θ hθ
    obtain ⟨d,h₁,h₂,n,h₃,h₄⟩ := arc_cover hθ
    exact Set.mem_iUnion₂.mpr ⟨d,mem_Icc.mpr ⟨h₁,Nat.le_floor h₂⟩,
      Set.mem_iUnion₂.mpr ⟨n,mem_range.mpr h₃,h₄⟩⟩
  refine (measureReal_mono (μ:=μT) h (measure_lt_top μT _).ne).trans ((measureReal_biUnion_finset_le S _).trans ?_)
  calc
    _ ≤ ∑ _d ∈ S, D*(4*D/B) := by
      apply sum_le_sum
      intro d hd'
      refine (measureReal_biUnion_finset_le (range d) (f d)).trans ?_
      calc
        _ ≤ ∑ _n ∈ range d, 4*D/B := sum_le_sum fun _ _ =>
          (arc_volume (by positivity : 0 ≤ 2*D/B)).trans_eq (by ring)
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (mem_Icc.mp hd').2).trans (Nat.floor_le hd)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,sq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hd
      unfold S
      rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le hd

theorem major_integral (hb : 0 < B) (hd : 0 ≤ D)
    {f : Torus → ℂ} {Z : ℝ} (hz : 0 ≤ Z)
    (h : ∀ (d : ℕ), 0 < d → (d:ℝ) ≤ D → ∀ (k : ℤ) (t : ℝ), |t| ≤ 2*D/B →
      ‖f (((k:ℝ)/d+t:ℝ):Torus)‖ ≤ (d:ℝ)^4*Z) :
    ‖∫ θ in majorSet B D, f θ ∂μT‖ ≤ 4*D^7*Z/B := by
  have hu (θ : Torus) (hθ : θ ∈ majorSet B D) : ‖f θ‖ ≤ D^4*Z := by
    obtain ⟨d,hd,he,k,t,ht,rfl⟩ := arc_coordinate hθ
    exact (h d hd he k t ht).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) he 4) hz)
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hu).trans ?_
  exact (mul_le_mul_of_nonneg_left (major_volume hb hd) (by positivity)).trans_eq (by ring)

theorem torus_phase (n : ℤ) (θ : ℝ) :
    fourier n (θ:Torus) = addPhase (θ*(n:ℝ)) := by
  rw [fourier_coe_apply,addPhase]
  push_cast
  congr 1
  ring



end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real MeasureTheory L5Kernel C4Cyclic L5Box AddCircle
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι : Type*} {p : ℕ} {u v : Pos} {W G r s D : ℝ}

def comparison (W D : ℝ) (k b a : ℤ) : ℂ :=
  (plateau ((k:ℝ)/W):ℂ)*arc (majorSet W D) k b a

theorem signed_split (W D : ℝ) (k b a : ℤ) :
    signed W D k b a = (if k=b-a then 1 else 0) - comparison W D k b a := rfl

theorem comparison_bound (hw : 0 < W) (hd : 0 ≤ D) (k b a : ℤ) :
    ‖comparison W D k b a‖ ≤ 4*D^3/W := by
  have hu (θ : Torus) (_ : θ ∈ majorSet W D) : ‖fourier (k-b+a) θ‖ ≤ 1 := by
    rw [fourier_apply,Circle.norm_coe]
  rw [comparison,norm_mul,Complex.norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) (plateau_bound _)).trans ?_
  unfold arc
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hu).trans ?_
  rw [one_mul]
  exact (C5.major_volume hw hd).trans_eq (by ring)

def lineCost (G D W : ℝ) (p : ℕ) :=
  4*(8*G+1)*D^3*(1/(p:ℝ)+W^(-(1:ℝ)/10))

theorem comparison_sum (h : Shape W G r s) {S : Finset ι} {f : ι → Pos}
    (hp : p.Prime) (hd : (det u v : ZMod p) ≠ 0)
    (hf : ∀ i ∈ S, Placed u v (f i) r s)
    (hi : Set.InjOn f S)
    (hprim : ∀ i ∈ S, IsCoprime (f i).1 (f i).2)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, (det (f i) (f j) : ZMod p) = 0)
    (hD : 0 ≤ D) (k b a : ι → ℤ) :
    (∑ i ∈ S, ‖comparison W D (k i) (b i) (a i)‖) ≤ lineCost G D W p := by
  have hw := zero_lt_one.trans_le h.hW
  refine (sum_le_sum (s:=S) (fun i _ => comparison_bound hw hD (k i) (b i) (a i))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (population h hp hd hf hi hprim hpair) (by positivity)).trans_eq ?_
  unfold lineCost
  rw [show (9:ℝ)/10 = -(1:ℝ)/10+1 by norm_num,Real.rpow_add hw,Real.rpow_one]
  field_simp

theorem unpinned_sum (h : Shape W G r s) {S : Finset ι} {f : ι → Pos}
    (hf : ∀ i ∈ S, Placed u v (f i) r s)
    (hi : Set.InjOn f S) (hD : 0 ≤ D) (k b a : ι → ℤ) :
    (∑ i ∈ S, ‖comparison W D (k i) (b i) (a i)‖) ≤ 4*(8*G+1)*D^3 := by
  have hw := zero_lt_one.trans_le h.hW
  obtain ⟨x,hx,hxm⟩ := locate h hf
  have hc : S.card ≤ (window r s).card := by
    refine card_le_card_of_injOn x (fun i hi => hxm i hi) ?_
    intro j hj l hl he
    apply hi hj hl
    rw [hx j hj,hx l hl,he]
  rw [window,card_product,card_ibox,card_ibox] at hc
  have hc' : (S.card:ℝ) ≤ (8*G+1)*W :=
    (show (S.card:ℝ) ≤ (width r:ℝ)*(width s:ℝ) by exact_mod_cast hc).trans h.widths.1
  refine (sum_le_sum (s:=S) (fun i _ => comparison_bound hw hD (k i) (b i) (a i))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_
  field_simp


end
end SmoothPred.CResidual.C4

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat


def offsets (D : ℤ) (B : ℕ) : Finset ℤ :=
  (Icc (-(12 * (B : ℤ))) (12 * (B : ℤ))).image (fun t => D * t)

noncomputable def envelope (B : ℕ) (P : ℝ) (t : ℤ) : ℝ :=
  (if t = 0 then 1 else 0) + 4 * P^3 / (B : ℝ)

theorem offsets_neg {D : ℤ} {B : ℕ} {t : ℤ} (ht : t ∈ offsets D B) :
    -t ∈ offsets D B := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  exact mem_image.mpr ⟨-a, mem_Icc.mpr ⟨by linarith, by linarith⟩, by ring⟩

theorem envelope_nonneg (B : ℕ) (P : ℝ) (hP : 0 ≤ P) (t : ℤ) :
    0 ≤ envelope B P t := by
  unfold envelope
  split <;> positivity

theorem envelope_even (B : ℕ) (P : ℝ) (t : ℤ) :
    envelope B P (-t) = envelope B P t := by simp [envelope]


theorem sum_envelope (D : ℤ) (B : ℕ) (hB : 0 < B) (P : ℝ) (hP : 0 ≤ P) :
    (∑ t ∈ offsets D B, envelope B P t) ≤ 1 + 100 * P^3 := by
  classical
  unfold envelope
  rw [sum_add_distrib]
  have hdiag : (∑ t ∈ offsets D B, (if t = 0 then 1 else 0 : ℝ)) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> norm_num
  have hc : (offsets D B).card ≤ 24 * B + 1 := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    have hh : 12 * (B : ℤ) + 1 - -(12 * (B : ℤ)) = ((24*B+1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hh, Int.toNat_natCast]
  have hcR : ((offsets D B).card : ℝ) ≤ 25 * (B : ℝ) := by
    have hcc : ((offsets D B).card : ℝ) ≤ 24 * (B : ℝ) + 1 := by exact_mod_cast hc
    have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have he : (∑ _t ∈ offsets D B, 4 * P^3 / (B : ℝ)) ≤ 100 * P^3 := by
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcR (by positivity : 0 ≤ 4 * P^3 / (B : ℝ))).trans_eq ?_
    have hBR : (0 : ℝ) < B := by exact_mod_cast hB
    field_simp
    <;> ring
  exact add_le_add hdiag he

theorem c4Signed_le_envelope (B : ℕ) (hB : 0 < B) (P : ℝ) (hP : 0 ≤ P)
    (D : ℤ) (hD : D ≠ 0) (k b a : ℤ) :
    ‖CResidual.C4.signed B P k b a‖ ≤ envelope B P (D * (k-(b-a))) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [CResidual.C4.signed_split]
  have HH := CResidual.C4.comparison_bound hBR hP k b a
  unfold envelope
  simp only [mul_eq_zero, or_iff_right hD, sub_eq_zero]
  refine (norm_sub_le _ _).trans (add_le_add ?_ HH)
  split <;> norm_num


end SmoothPred.V5.Repeat

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat

variable {K : Type*} [Fintype K] [DecidableEq K]

def tagProduct (a : K → ℕ) : ℤ := ((∏ i, a i : ℕ) : ℤ)




theorem c4_repeat_error (S T : Finset (Node K))
    (B : ℕ) (hB : 0 < B) (P : ℝ) (hP : 0 ≤ P) (d : ℤ) (hd : d ≠ 0)
    (u v c : ℝ) (s : K → Finset ℕ) (V : K → ℝ)
    (g old : Node K → Node K → ℂ)
    (eligible original : Node K → Node K → Prop)
    (hV : ∀ k, 0 < V k) (hc : 0 < c)
    (hn : ∀ k, ∑ q ∈ s k, atoms s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ s k → atoms s V k q ≤ ε)
    (hpos : ∀ i ∈ S ∪ T, (∃ w, det i.1 w = 1) ∧
      1/16 ≤ rootCoord u v i.1 ∧ rootCoord u v i.1 ≤ 16 ∧
      i.2 ∈ Fintype.piFinset s ∧ ∀ k, 0 < i.2 k)
    (hsize : ∀ i ∈ S ∪ T, (B : ℤ) ≤ tagProduct i.2 ∧ tagProduct i.2 ≤ 4 * (B : ℤ))
    (hf : ∀ i ∈ S, ∀ j ∈ T, eligible i j →
      d ∣ det i.1 j.1 ∧ |det i.1 j.1 / d| ≤ 8 * (B : ℤ) ∧ ‖g i j‖ ≤ 1)
    (x : Node K → ℂ) :
    Real.sqrt (energy S (fun i => applyKernel T
      (expandedKernel old eligible collides original
        (numerical V (fun i j => g i j *
          CResidual.C4.signed B P (det i.1 j.1 / d) (tagProduct i.2) (tagProduct j.2)))) x i -
      applyKernel T old x i)) ≤
      (257 * ((Fintype.card K : ℝ) * ε) * (1 + 100 * P^3)) *
        Real.sqrt (energy T x) := by
  classical
  let shift (a b : K → ℕ) := d * (tagProduct a - tagProduct b)
  let F (i j : Node K) :=
    g i j * CResidual.C4.signed B P (det i.1 j.1 / d) (tagProduct i.2) (tagProduct j.2)
  have H := shifted_expansion_norm S T (offsets d B) (envelope B P) shift u v c
    s V F old eligible original hV hc hn ε hε ha
    (fun t _ => envelope_nonneg B P hP t) (fun _ ht => offsets_neg ht)
    (fun t _ => envelope_even B P t) (fun a b => by dsimp [shift]; ring) hpos
    (fun i hi j hj he => by
      obtain ⟨hm,hk,hg⟩ := hf i hi j hj he
      obtain ⟨hbl,hbu⟩ := hsize i (mem_union_left _ hi)
      obtain ⟨hal,hau⟩ := hsize j (mem_union_right _ hj)
      have hmult : d * (det i.1 j.1 / d) = det i.1 j.1 := Int.mul_ediv_cancel' hm
      have hshift : d * (det i.1 j.1 / d - (tagProduct i.2 - tagProduct j.2)) =
          det i.1 j.1 - shift i.2 j.2 := by
        rw [mul_sub,hmult]
      constructor
      · obtain ⟨hkl,hku⟩ := abs_le.mp hk
        exact mem_image.mpr ⟨_,mem_Icc.mpr ⟨by linarith, by linarith⟩,hshift⟩
      · rw [← hshift]
        exact (norm_mul _ _).le.trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
          (c4Signed_le_envelope B hB P hP d hd _ _ _))) x
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_envelope d B hB P hP) (by positivity))
      (Real.sqrt_nonneg _))

end SmoothPred.V5.Repeat

end


section
open Filter Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat

theorem atoms_bound {K : Type*} (s : K → Finset ℕ) (V : K → ℝ)
    (v : ℝ) (hv : 0 < v) (hV : ∀ i, v ≤ V i)
    {i : K} {q : ℕ} (hq : q ∈ s i) (b : ℝ) (hb : Real.exp b ≤ q) :
    atoms s V i q ≤ v⁻¹ * Real.exp (-b) := by
  rw [atoms,ite_eq_left hq,Real.exp_neg]
  have h := mul_le_mul hb (hV i) hv.le ((Real.exp_pos b).le.trans hb)
  exact (inv_anti₀ (mul_pos (Real.exp_pos _) hv) h).trans_eq (by rw [mul_inv]; ring)

theorem eventual_repeat_price (K : ℕ) (v c β P E : ℝ)
    (hv : 0 < v) (hc : 0 < c) (hβ : 0 < β) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    ∀ᶠ L : ℝ in atTop,
      257 * ((K : ℝ) * (v⁻¹ * Real.exp (-(c * L^β)))) *
      (1 + 100 * (L^P)^3) ≤ L^(-E) := by
  let M := E + 3*P + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  filter_upwards [D6.eventually_exp_rpow_le_rpow_neg hβ hc hM,
      eventually_ge_atTop (1 : ℝ),
      TransitionMarkFibre.MarkBox.shrink_power (C := 257 * (K:ℝ) * v⁻¹ * 101)
        (by dsimp [M]; linarith : -M+3*P < -E) (by norm_num : (0:ℝ) < 1)]
    with L ht hL hsmall
  have hh : (L^P)^3 = L^(3*P) := by
    rw [← Real.rpow_mul_natCast (zero_lt_one.trans_le hL).le]; push_cast; rw [mul_comm]
  have hpow : 1 ≤ L^(3*P) := Real.one_le_rpow hL (by positivity)
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 257 * (K:ℝ) * v⁻¹))
    (show 1 + 100*(L^P)^3 ≤ 101 * L^(3*P) by rw [hh]; linarith)
    (by positivity : 0 ≤ 1 + 100*(L^P)^3)
    (by positivity : 0 ≤ 257 * (K:ℝ) * v⁻¹ * L^(-M))
  rw [show 257 * ((K:ℝ) * (v⁻¹ * Real.exp (-(c * L^β)))) *
      (1 + 100*(L^P)^3) =
      (257 * (K:ℝ) * v⁻¹ * Real.exp (-(c * L^β))) * (1 + 100*(L^P)^3) by ring]
  refine h.trans ?_
  rw [one_mul] at hsmall
  convert hsmall using 1
  · rw [Real.rpow_add (zero_lt_one.trans_le hL)]
    ring


end SmoothPred.V5.Repeat

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat
variable {K : Type*} [Fintype K] [DecidableEq K]



theorem transition_repeat_error (S T : Finset (Node K))
    (d : ℤ) (u v c : ℝ) (s : K → Finset ℕ) (V : K → ℝ)
    (g old : Node K → Node K → ℂ)
    (eligible original : Node K → Node K → Prop)
    (hV : ∀ k, 0 < V k) (hc : 0 < c)
    (hn : ∀ k, ∑ q ∈ s k, atoms s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ s k → atoms s V k q ≤ ε)
    (hpos : ∀ i ∈ S ∪ T, (∃ w, det i.1 w = 1) ∧
      1/16 ≤ rootCoord u v i.1 ∧ rootCoord u v i.1 ≤ 16 ∧
      i.2 ∈ Fintype.piFinset s ∧ ∀ k, 0 < i.2 k)
    (hf : ∀ i ∈ S, ∀ j ∈ T, eligible i j →
      det i.1 j.1 = d * (tagProduct i.2 - tagProduct j.2) ∧ ‖g i j‖ ≤ 1)
    (x : Node K → ℂ) :
    Real.sqrt (energy S (fun i => applyKernel T
      (expandedKernel old eligible collides original (numerical V g)) x i -
      applyKernel T old x i)) ≤
      (257 * ((Fintype.card K : ℝ) * ε)) * Real.sqrt (energy T x) := by
  classical
  have H := shifted_expansion_norm S T ({0} : Finset ℤ) (fun _ => 1)
    (fun a b => d * (tagProduct a - tagProduct b)) u v c s V g old eligible original
    hV hc hn ε hε ha (fun _ _ => zero_le_one)
    (fun a ha => by simp_all) (fun _ _ => rfl) (fun a b => by ring) hpos
    (fun i hi j hj hh => by
      have h := hf i hi j hj hh
      simpa [h.1] using h.2) x
  simpa only [sum_singleton,mul_one] using H

end SmoothPred.V5.Repeat

end
