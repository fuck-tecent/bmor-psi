import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part003
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part000

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

theorem attained_box_prefix_max {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (χ : MulChar (GMod d) ℂ)
    (K : ℕ) (hK : W*H < (2:ℝ)^K) :
    ∃ X Y : ℝ, ∀ x y : ℝ,
      ‖charCellSum χ (cutoffPoints htr hnm L V hW hH x y)‖ ≤
      ‖charCellSum χ (cutoffPoints htr hnm L V hW hH X Y)‖ := by
  let M := (2:ℝ)^K
  let u (i : ℕ) := L+(i:ℝ)/M*W
  let v (j : ℕ) := V+(j:ℝ)/M*H
  let B := (Finset.range (2^K+1)).product (Finset.range (2^K+1))
  let f (ij : ℕ×ℕ) := ‖charCellSum χ (cutoffPoints htr hnm L V hW hH (u ij.1) (v ij.2))‖
  have hn : B.Nonempty := ⟨(0,0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩
  obtain ⟨ij,_,hmax⟩ := Finset.exists_max_image B f hn
  refine ⟨u ij.1,v ij.2,fun x y => ?_⟩
  obtain ⟨i,j,hi,hj,hpts⟩ := gold_mesh_cutoffs (L:=L) (V:=V) (X:=x) (Y:=y) htr hnm hW hH K hK
  have heq : cutoffPoints htr hnm L V hW hH x y = cutoffPoints htr hnm L V hW hH (u i) (v j) := by
    ext n
    simp only [cutoffPoints,Finset.mem_filter]
    have hui : σ r n ≤ u i ↔ (σ r n-L)/W ≤ i/(2:ℝ)^K := by
      unfold u M; rw [div_le_iff₀ hW]; constructor <;> intro h <;> linarith
    have hvj : σ s n ≤ v j ↔ (σ s n-V)/H ≤ j/(2:ℝ)^K := by
      unfold v M; rw [div_le_iff₀ hH]; constructor <;> intro h <;> linarith
    exact ⟨fun ⟨h,hh⟩ => ⟨h,(and_congr hui hvj).mpr ((hpts n h).mp hh)⟩,
      fun ⟨h,hh⟩ => ⟨h,(hpts n h).mpr ((and_congr hui hvj).mp hh)⟩⟩
  rw [heq]
  exact hmax (i,j) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)

set_option maxHeartbeats 1000000 in


theorem maximal_box_prefix_mean {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) :
    ∃ X Y : MulChar (GMod d) ℂ → ℝ,
      (∀ χ x y, ‖charCellSum χ (cutoffPoints htr hnm L V hW hH x y)‖ ≤
        ‖charCellSum χ (cutoffPoints htr hnm L V hW hH (X χ) (Y χ))‖) ∧
      (∑ χ ∈ J, ‖charCellSum χ (cutoffPoints htr hnm L V hW hH (X χ) (Y χ))‖) /
        (Nat.card (GMod d)ˣ : ℝ) ≤ ((K:ℝ)+1)^2 * Real.sqrt (400*(W*H)+1) := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  choose X Y hXY using fun χ => attained_box_prefix_max (L:=L) (V:=V) htr hnm hW hH χ K hK
  refine ⟨X,Y,hXY,?_⟩
  let v (χ : MulChar (GMod d) ℂ) := ‖charCellSum χ
    (cutoffPoints htr hnm L V hW hH (X χ) (Y χ))‖
  let φ := (Nat.card (GMod d)ˣ : ℝ)
  have hφ : 0 < φ := by
    dsimp [φ]; rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have hcard : (J.card : ℝ) ≤ φ := by
    dsimp [φ]
    rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact_mod_cast Finset.card_le_univ J
  have he := varying_box_prefix_energy (L:=L) (V:=V) htr hnm hr1 hW hH hd J hJ K hK X Y
  change (∑ χ ∈ J, v χ^2) / φ ≤ _ at he
  rw [div_le_iff₀ hφ] at he
  have hc : (∑ χ ∈ J, v χ)^2 ≤ (J.card : ℝ)*∑ χ ∈ J, v χ^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) v
  have ht : 0≤400*(W*H)+1 := by positivity
  have ha : (∑ χ ∈ J, v χ)^2 ≤ (((K:ℝ)+1)^4 * (400*(W*H)+1))*φ^2 := by
    calc
      _ ≤ _ := hc
      _ ≤ φ * ((((K:ℝ)+1)^4 * (400*(W*H)+1))*φ) :=
        mul_le_mul hcard he (Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ.le
      _ = _ := by ring
  change (∑ χ ∈ J, v χ) / φ ≤ _
  apply (sq_le_sq₀ (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hφ.le) (by positivity)).mp
  rw [div_pow,mul_pow,Real.sq_sqrt ht]
  apply (div_le_iff₀ (sq_pos_of_pos hφ)).mpr
  convert ha using 1
  ring

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce norm_reduced_char_le_one)
open scoped Classical BigOperators
noncomputable def idealCutoff {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (A : Ideal GZ) (X Y : ℝ) :=
  (cutoffPoints htr hnm L V hW hH X Y).filter (· ∈ A)

private theorem idealCutoff_factor {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d q : GZ} (hrq : 0<σ r q) (hsq : 0<σ s q)
    (χ : MulChar (GMod d) ℂ) (X Y : ℝ) :
    charCellSum χ (idealCutoff htr hnm L V hW hH (Ideal.span {q}) X Y) =
    χ (reduce d q) * charCellSum χ
      (cutoffPoints htr hnm (L/σ r q) (V/σ s q) (div_pos hW hrq) (div_pos hH hsq)
       (X/σ r q) (Y/σ s q)) := by
  have hr : r*r=1+2*r := by linear_combination r*htr-hnm
  have hs : s*s=1+2*s := by linear_combination s*htr-hnm
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hq : q ≠ 0 := by rintro rfl; simp [σ] at hrq
  unfold charCellSum
  rw [Finset.mul_sum]
  symm
  have hcell (b : GZ) :
      b ∈ cutoffPoints htr hnm (L/σ r q) (V/σ s q) (div_pos hW hrq) (div_pos hH hsq)
          (X/σ r q) (Y/σ s q) ↔
        q*b ∈ cutoffPoints htr hnm L V hW hH X Y := by
    simp only [cutoffPoints,Finset.mem_filter,mem_cellPoints,inCell,σ_mul hr,σ_mul hs,←add_div]
    rw [div_lt_iff₀ hrq,le_div_iff₀ hrq,div_lt_iff₀ hsq,le_div_iff₀ hsq,
      le_div_iff₀ hrq,le_div_iff₀ hsq]
    simp only [mul_comm (σ r b) (σ r q),mul_comm (σ s b) (σ s q)]
  refine Finset.sum_nbij (q*·) ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_filter.mpr ⟨(hcell n).mp hn,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  · intro a _ b _ h; exact mul_left_cancel₀ hq h
  · intro n hn
    obtain ⟨hp,hdv⟩ := Finset.mem_filter.mp hn
    obtain ⟨m,rfl⟩ := Ideal.mem_span_singleton.mp hdv
    exact ⟨m,(hcell m).mpr hp,rfl⟩
  · intro n _; rw [map_mul,map_mul]




theorem ideal_prefix_mean_bound {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (A : Ideal GZ) (hA : A ≠ ⊥) (K : ℕ)
    (hK : W*H/(Nat.card (GZ ⧸ A) : ℝ) < (2:ℝ)^K) :
    ∃ B : MulChar (GMod d) ℂ → ℝ, (∀ χ, 0≤B χ) ∧
      (∀ χ x y, ‖charCellSum χ (idealCutoff htr hnm L V hW hH A x y)‖ ≤ B χ) ∧
      (∑ χ ∈ J, B χ) / (Nat.card (GMod d)ˣ : ℝ) ≤
        ((K:ℝ)+1)^2*Real.sqrt (400*(W*H/(Nat.card (GZ ⧸ A) : ℝ))+1) := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨t,ht⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({t} : Set GZ) at ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hA (ht.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm ht0
  have hqA : A = Ideal.span ({q} : Set GZ) := ht.trans hq.symm
  have hNA : (Nat.card (GZ ⧸ A) : ℝ) = σ r q*σ s q := by
    rw [hqA,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_of_pos (mul_pos hrq hsq)]
  have hdiv : W/σ r q*(H/σ s q) = W*H/(Nat.card (GZ ⧸ A) : ℝ) := by rw [hNA]; ring
  obtain ⟨X,Y,hmax,havg⟩ := maximal_box_prefix_mean (L:=L/σ r q) (V:=V/σ s q) htr hnm hr1
    (div_pos hW hrq) (div_pos hH hsq) hd J hJ K (hdiv.symm ▸ hK)
  let B (χ : MulChar (GMod d) ℂ) := ‖charCellSum χ (cutoffPoints htr hnm (L/σ r q) (V/σ s q)
    (div_pos hW hrq) (div_pos hH hsq) (X χ) (Y χ))‖
  refine ⟨B,fun χ => norm_nonneg _,fun χ x y => ?_,?_⟩
  · rw [hqA,idealCutoff_factor htr hnm hW hH hrq hsq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_reduced_char_le_one hd χ q)).trans
      (hmax χ _ _)
  · rw [hdiv] at havg
    exact havg
open MeasureTheory



theorem finite_layer_weight {ι : Type*} (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (L M : ℝ)
    (hL : 0≤L) (hw : ∀ n ∈ S, w n ∈ Set.Icc 0 L)
    (hS : ∀ x ∈ Set.Ioc 0 L, ‖∑ n ∈ S with x≤w n, a n‖ ≤ M) :
    ‖∑ n ∈ S, (w n : ℂ)*a n‖ ≤ M*L := by
  let f (n : ι) := ({x : ℝ | x ≤ w n} : Set ℝ).indicator (fun _ => a n)
  have hi (n : ι) : IntervalIntegrable (f n) volume 0 L := by
    rw [intervalIntegrable_iff]
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    exact (show Integrable (fun _ : ℝ => a n) (volume.restrict (Set.uIoc 0 L)) from
      intervalIntegrable_const.def').integrableOn
  have he : (∑ n ∈ S, (w n : ℂ)*a n) = ∫ x in (0:ℝ)..L, ∑ n ∈ S, f n x := by
    rw [intervalIntegral.integral_finsetSum (fun n _ => hi n)]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [show f n = ({x : ℝ | x ≤ w n} : Set ℝ).indicator (fun _ => a n) by rfl,
      intervalIntegral.integral_indicator (hw n hn),intervalIntegral.integral_const,sub_zero,
      Complex.real_smul]
  rw [he]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (C:=M)
    (f:=fun x : ℝ => ∑ n ∈ S, f n x) (a:=0) (b:=L) (by
      intro x hx
      rw [Set.uIoc_of_le hL] at hx
      have hf : (∑ n ∈ S, f n x) = ∑ n ∈ S with x≤w n, a n := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun n _ => Set.indicator_apply _ _ _)
      rw [hf]; exact hS x hx)
  simpa [abs_of_nonneg hL] using hh

private theorem positive_cell_norm_ge_one {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (n : GZ) (hr : 0<σ r n) (hs : 0<σ s n) : 1≤σ r n*σ s n := by
  rw [←σ_norm htr hnm]
  have h : 0<((QuadraticAlgebra.norm n : ℤ):ℝ) := by
    rw [σ_norm htr hnm]; exact mul_pos hr hs
  exact_mod_cast (show (0:ℤ)<QuadraticAlgebra.norm n by exact_mod_cast h)

set_option maxHeartbeats 1000000 in



theorem log_weighted_ideal_prefix {r s W H X Y C M : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (χ : MulChar (GMod d) ℂ) (A : Ideal GZ)
    (hX : 0<X) (hY : 0<Y) (hC : 0≤C) (_hM : 0≤M) (hXY : 1≤X*Y)
    (hb : ∀ x y, ‖charCellSum χ (idealCutoff htr hnm 0 0 hW hH A x y)‖ ≤ M) :
    ‖∑ n ∈ idealCutoff htr hnm 0 0 hW hH A X Y,
       ((Real.log (σ r n*σ s n)-C : ℝ) : ℂ) * χ (reduce d n)‖ ≤
       (3*Real.log (X*Y)+C)*M := by
  let F (x y : ℝ) := idealCutoff htr hnm 0 0 hW hH A x y
  let S := F X Y
  let a (n : GZ) := χ (reduce d n)
  let w (p : ℝ) (n : GZ) := Real.log (p / σ r n)
  let z (p : ℝ) (n : GZ) := Real.log (p / σ s n)
  let D := Real.log (X*Y)
  have hD : 0≤D := Real.log_nonneg hXY
  have hmem {n : GZ} (hn : n ∈ S) :
      0<σ r n ∧ 0<σ s n ∧ σ r n≤X ∧ σ s n≤Y := by
    obtain ⟨⟨hpt,hx,hy⟩,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1,
      (Finset.mem_filter.mp hn).2
    obtain ⟨hr,_,hs,_⟩ := (mem_cellPoints ..).mp hpt
    exact ⟨hr,hs,hx,hy⟩
  have hw (n : GZ) (hn : n ∈ S) : w X n ∈ Set.Icc 0 D := by
    obtain ⟨a,b,c,e⟩ := hmem hn
    have hn1 := (positive_cell_norm_ge_one htr hnm n a b).trans (mul_le_mul_of_nonneg_left e a.le)
    have hle : X / σ r n ≤ X*Y := by
      apply (div_le_iff₀ a).mpr
      calc X = X*1 := by ring
           _ ≤ X*(σ r n*Y) := mul_le_mul_of_nonneg_left hn1 hX.le
           _ = X*Y*σ r n := by ring
    exact ⟨Real.log_nonneg ((le_div_iff₀ a).mpr (by simpa using c)),
      Real.log_le_log (div_pos hX a) hle⟩
  have hz (n : GZ) (hn : n ∈ S) : z Y n ∈ Set.Icc 0 D := by
    obtain ⟨a,b,c,e⟩ := hmem hn
    have hn1 := (positive_cell_norm_ge_one htr hnm n a b).trans (mul_le_mul_of_nonneg_right c b.le)
    have hle : Y / σ s n ≤ X*Y := by
      apply (div_le_iff₀ b).mpr
      calc Y = Y*1 := by ring
           _ ≤ Y*(X*σ s n) := mul_le_mul_of_nonneg_left hn1 hY.le
           _ = X*Y*σ s n := by ring
    exact ⟨Real.log_nonneg ((le_div_iff₀ b).mpr (by simpa using e)),
      Real.log_le_log (div_pos hY b) hle⟩
  have hthreshold (p u t : ℝ) (hp : 0<p) (hu : 0<u) :
      t ≤ Real.log (p/u) ↔ u ≤ p/Real.exp t := by
    rw [Real.le_log_iff_exp_le (div_pos hp hu),le_div_iff₀ hu,
      le_div_iff₀ (Real.exp_pos t),mul_comm (Real.exp t) u]
  have hwr (t : ℝ) : (S.filter (fun n => t≤w X n)) = F (min X (X/Real.exp t)) Y := by
    unfold S F idealCutoff cutoffPoints
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hp,hx,hy⟩,ha⟩,ht⟩
      have hh := (hthreshold X (σ r n) t hX ((mem_cellPoints ..).mp hp).1).mp ht
      exact ⟨⟨hp,le_min hx hh,hy⟩,ha⟩
    · rintro ⟨⟨hp,hx,hy⟩,ha⟩
      exact ⟨⟨⟨hp,(le_min_iff.mp hx).1,hy⟩,ha⟩,
        (hthreshold X (σ r n) t hX ((mem_cellPoints ..).mp hp).1).mpr (le_min_iff.mp hx).2⟩
  have hzr (t : ℝ) : (S.filter (fun n => t≤z Y n)) = F X (min Y (Y/Real.exp t)) := by
    unfold S F idealCutoff cutoffPoints
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hp,hx,hy⟩,ha⟩,ht⟩
      have hh := (hthreshold Y (σ s n) t hY ((mem_cellPoints ..).mp hp).2.2.1).mp ht
      exact ⟨⟨hp,hx,le_min hy hh⟩,ha⟩
    · rintro ⟨⟨hp,hx,hy⟩,ha⟩
      exact ⟨⟨⟨hp,hx,(le_min_iff.mp hy).1⟩,ha⟩,
        (hthreshold Y (σ s n) t hY ((mem_cellPoints ..).mp hp).2.2.1).mpr (le_min_iff.mp hy).2⟩
  have hfw := finite_layer_weight S a (w X) D M hD hw
    (fun t _ => by rw [hwr]; exact hb _ _)
  have hfz := finite_layer_weight S a (z Y) D M hD hz
    (fun t _ => by rw [hzr]; exact hb _ _)
  have hterm (n : GZ) (hn : n ∈ S) :
      ((Real.log (σ r n*σ s n)-C : ℝ) : ℂ)*a n =
      ((D-C : ℝ):ℂ)*a n-(w X n : ℂ)*a n-(z Y n : ℂ)*a n := by
    obtain ⟨a,b,_,_⟩ := hmem hn
    simp only [w,z,D,Real.log_div hX.ne' a.ne',Real.log_div hY.ne' b.ne',
      Real.log_mul hX.ne' hY.ne',Real.log_mul a.ne' b.ne']
    push_cast
    ring
  have hconst : ‖((D-C : ℝ):ℂ) * ∑ n ∈ S, a n‖ ≤ (D+C)*M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul _ (hb X Y) (norm_nonneg _) (add_nonneg hD hC)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change ‖∑ n ∈ S, ((Real.log (σ r n*σ s n)-C : ℝ):ℂ)*a n‖ ≤ (3*D+C)*M
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum]
  have h1 := norm_sub_le (((D-C : ℝ):ℂ) * ∑ n ∈ S,a n) (∑ n ∈ S,(w X n : ℂ)*a n)
  have h2 := norm_sub_le ((((D-C : ℝ):ℂ) * ∑ n ∈ S,a n) - ∑ n ∈ S,(w X n : ℂ)*a n)
    (∑ n ∈ S,(z Y n : ℂ)*a n)
  nlinarith



theorem log_ideal_prefix_mean_bound {r s W H C : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (A : Ideal GZ) (hA : A ≠ ⊥) (K : ℕ)
    (hK : W*H/(Nat.card (GZ ⧸ A) : ℝ) < (2:ℝ)^K) (hC : 0≤C)
    (X Y : MulChar (GMod d) ℂ → ℝ)
    (hx : ∀ χ ∈ J, X χ ≤ W) (hy : ∀ χ ∈ J, Y χ ≤ H) :
    (∑ χ ∈ J, ‖∑ n ∈ idealCutoff htr hnm 0 0 hW hH A (X χ) (Y χ),
       ((Real.log (σ r n*σ s n)-C : ℝ):ℂ)*χ (reduce d n)‖) /
      (Nat.card (GMod d)ˣ : ℝ) ≤
      (3*Real.log (W*H)+C) *
        (((K:ℝ)+1)^2*Real.sqrt (400*(W*H/(Nat.card (GZ ⧸ A) : ℝ))+1)) := by
  obtain ⟨B,hB,hpt,havg⟩ := ideal_prefix_mean_bound (L:=0) (V:=0) htr hnm
    hr1 hW hH hd J hJ A hA K hK
  let L := 3*Real.log (W*H)+C
  have hL : 0≤L := by dsimp [L]; linarith [Real.log_nonneg hWH]
  have hχ (χ : MulChar (GMod d) ℂ) (hχ : χ ∈ J) :
      ‖∑ n ∈ idealCutoff htr hnm 0 0 hW hH A (X χ) (Y χ),
          ((Real.log (σ r n*σ s n)-C : ℝ):ℂ)*χ (reduce d n)‖ ≤ L*B χ := by
    let S := idealCutoff htr hnm 0 0 hW hH A (X χ) (Y χ)
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha⟩ := hS
      obtain ⟨⟨hap,hax,hay⟩,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1,
        (Finset.mem_filter.mp ha).2
      obtain ⟨ha1,_,ha2,_⟩ := (mem_cellPoints ..).mp hap
      have hx0 := ha1.trans_le hax
      have hy0 := ha2.trans_le hay
      have hP := (positive_cell_norm_ge_one htr hnm a ha1 ha2).trans
        (mul_le_mul hax hay ha2.le hx0.le)
      have hBound := log_weighted_ideal_prefix htr hnm hW hH χ A hx0 hy0 hC (hB χ) hP (hpt χ)
      apply hBound.trans
      apply mul_le_mul_of_nonneg_right _ (hB χ)
      dsimp [L]
      have hlog := Real.log_le_log (mul_pos hx0 hy0) (mul_le_mul (hx χ hχ) (hy χ hχ) hy0.le hW.le)
      linarith
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      change ‖∑ n ∈ S, ((Real.log (σ r n*σ s n)-C : ℝ):ℂ)*χ (reduce d n)‖ ≤ L*B χ
      rw [he,Finset.sum_empty,norm_zero]
      exact mul_nonneg hL (hB χ)
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hχ) (Nat.cast_nonneg _)).trans
  rw [←Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left havg hL

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators

noncomputable def charMean {d : GZ} (J : Finset (MulChar (GMod d) ℂ))
    (F : MulChar (GMod d) ℂ → ℂ) : ℝ :=
  (∑ χ ∈ J, ‖F χ‖) / (Nat.card (GMod d)ˣ : ℝ)

theorem charMean_coeff_sum {d : GZ} {ι : Type*} (J : Finset (MulChar (GMod d) ℂ))
    (I : Finset ι) (c : ι → ℂ) (f : ι → MulChar (GMod d) ℂ → ℂ)
    (M : ι → ℝ) (h : ∀ k ∈ I, charMean J (f k) ≤ M k) :
    charMean J (fun χ => ∑ k ∈ I, c k*f k χ) ≤ ∑ k ∈ I, ‖c k‖*M k := by
  unfold charMean
  have hs : (∑ χ ∈ J, ‖∑ k ∈ I, c k*f k χ‖) ≤
      ∑ χ ∈ J, ∑ k ∈ I, ‖c k‖*‖f k χ‖ := by
    refine Finset.sum_le_sum (fun χ _ => ?_)
    simpa only [norm_mul] using norm_sum_le I (fun k => c k*f k χ)
  apply (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum (fun k hk => ?_)
  rw [←Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)

private theorem nonzero_ideal_index_ge_one (A : Ideal GZ) (hA : A ≠ ⊥) :
    (1:ℝ) ≤ Nat.card (GZ ⧸ A) := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨t,ht⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({t} : Set GZ) at ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hA (ht.trans Ideal.span_singleton_zero)
  rw [ht,GoldenModulus.golden_quotient_card]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (HinzBridge.norm_ne_zero ht0))




theorem typeI_plain_coeff_mean {ι : Type*} {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (I : Finset ι) (A : ι → Ideal GZ) (hA : ∀ k ∈ I, A k ≠ ⊥)
    (c : ι → ℂ) (X Y : MulChar (GMod d) ℂ → ℝ) :
    charMean J (fun χ => ∑ k ∈ I, c k *
      charCellSum χ (idealCutoff htr hnm 0 0 hW hH (A k) (X χ) (Y χ))) ≤
      (((K:ℝ)+1)^2 * Real.sqrt (400*(W*H)+1)) * ∑ k ∈ I, ‖c k‖ := by
  rw [Finset.mul_sum]
  simp_rw [mul_comm (((K:ℝ)+1)^2 * Real.sqrt (400*(W*H)+1)) (‖c _‖)]
  apply charMean_coeff_sum
  intro k hk
  have ha : W*H/(Nat.card (GZ ⧸ A k):ℝ) ≤ W*H :=
    div_le_self (mul_pos hW hH).le (nonzero_ideal_index_ge_one _ (hA k hk))
  obtain ⟨B,_,hB,hμ⟩ := ideal_prefix_mean_bound (L:=0) (V:=0) htr hnm
    hr1 hW hH hd J hJ (A k) (hA k hk) K (ha.trans_lt hK)
  have hh : charMean J (fun χ =>
      charCellSum χ (idealCutoff htr hnm 0 0 hW hH (A k) (X χ) (Y χ))) ≤
      (∑ χ ∈ J, B χ) / (Nat.card (GMod d)ˣ : ℝ) := by
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _ => hB χ _ _)) (Nat.cast_nonneg _)
  apply hh.trans (hμ.trans ?_)
  gcongr



theorem typeI_log_coeff_mean {ι : Type*} {r s W H E : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (I : Finset ι) (A : ι → Ideal GZ) (hA : ∀ k ∈ I, A k ≠ ⊥)
    (c : ι → ℂ) (C : ι → ℝ) (hC : ∀ k ∈ I, C k ∈ Set.Icc 0 E)
    (X Y : MulChar (GMod d) ℂ → ℝ) (hx : ∀ χ ∈ J, X χ ≤ W) (hy : ∀ χ ∈ J, Y χ ≤ H) :
    charMean J (fun χ => ∑ k ∈ I, c k *
       ∑ n ∈ idealCutoff htr hnm 0 0 hW hH (A k) (X χ) (Y χ),
         ((Real.log (σ r n*σ s n)-C k : ℝ):ℂ)*χ (reduce d n)) ≤
      ((3*Real.log (W*H)+E) * (((K:ℝ)+1)^2 * Real.sqrt (400*(W*H)+1))) *
      ∑ k ∈ I, ‖c k‖ := by
  rw [Finset.mul_sum]
  simp_rw [mul_comm ((3*Real.log (W*H)+E) * (((K:ℝ)+1)^2 * Real.sqrt (400*(W*H)+1))) (‖c _‖)]
  apply charMean_coeff_sum
  intro k hk
  have ha : W*H/(Nat.card (GZ ⧸ A k):ℝ) ≤ W*H :=
    div_le_self (mul_pos hW hH).le (nonzero_ideal_index_ge_one _ (hA k hk))
  apply (log_ideal_prefix_mean_bound htr hnm hr1 hW hH hWH hd J hJ (A k) (hA k hk)
    K (ha.trans_lt hK) (hC k hk).1 X Y hx hy).trans
  have hE := (hC k hk).1.trans (hC k hk).2
  have hlog := Real.log_nonneg hWH
  gcongr
  exact (hC k hk).2

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open scoped Classical BigOperators



theorem balanced_ideal_generator {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (A : Ideal GZ) (hA : A≠⊥) :
    ∃ q : GZ, Ideal.span ({q} : Set GZ) = A ∧ 0<σ r q ∧ 0<σ s q ∧
      σ r q ≤ r * Real.sqrt (HinzVaughan.normI A) ∧
      σ s q ≤ r * Real.sqrt (HinzVaughan.normI A) ∧
      σ r q + σ s q ≤ 3 * Real.sqrt (HinzVaughan.normI A) := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨d,hd⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({d} : Set GZ) at hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hA (hd.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq,_,hrb,hsb⟩ := balanced_modulus_associate htr hnm hr1
    (W:=1) (H:=1) (by norm_num) (by norm_num) hd0
  let N : ℝ := (Nat.card (GZ ⧸ A) : ℝ)
  have hpN : N = σ r q*σ s q := by
    dsimp [N]
    rw [hd,←hq,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
      σ_norm htr hnm,abs_of_pos (mul_pos hrq hsq)]
  have hN : 0<N := hpN ▸ mul_pos hrq hsq
  have hEq : N*Real.sqrt (1/N) = Real.sqrt N := by
    have hl : 0≤N*Real.sqrt (1/N) := by positivity
    have hr : 0≤Real.sqrt N := Real.sqrt_nonneg _
    have h : (N*Real.sqrt (1/N))^2 = (Real.sqrt N)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤1/N),Real.sq_sqrt hN.le]
      field_simp
    have h' := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg hl,abs_of_nonneg hr] at h'
  have hwb : 1/σ r q ≤ r * Real.sqrt (1/N) := by
    unfold N
    rw [hd]
    simpa only [one_mul] using hrb
  have hhb : 1/σ s q ≤ r * Real.sqrt (1/N) := by
    unfold N
    rw [hd]
    simpa only [one_mul] using hsb
  have hx := mul_le_mul_of_nonneg_left hhb hN.le
  have hy := mul_le_mul_of_nonneg_left hwb hN.le
  have hx' : N*(1/σ s q) = σ r q := by rw [hpN]; field_simp
  have hy' : N*(1/σ r q) = σ s q := by rw [hpN]; field_simp
  rw [hx', mul_left_comm N r, hEq] at hx
  rw [hy', mul_left_comm N r, hEq] at hy
  exact ⟨q,hq.trans hd.symm,hrq,hsq,hx,hy,
    balanced_sum_three_le htr hnm hr1 hrq hsq hpN.symm hx hy⟩

private theorem coord_balanced {r s N : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    {q : GZ} (hx : 0 < σ r q) (hy : 0 < σ s q) (hn : N = σ r q * σ s q)
    (hxr : σ r q ≤ r*Real.sqrt N) (hyr : σ s q ≤ r*Real.sqrt N) :
    0 < q.re + q.im ∧ ((q.re + q.im : ℤ) : ℝ) ≤ 3/2 * Real.sqrt N ∧
      |(q.im:ℝ)| ≤ 3/4 * Real.sqrt N := by
  have hN := hn.symm ▸ mul_pos hx hy
  have hz := Real.sqrt_pos.mpr hN
  have hz2 := Real.sq_sqrt hN.le
  have hsum := balanced_sum_le htr hnm hr1 hx hy hn.symm hxr hyr
  have hsum2 : (σ r q + σ s q)^2 ≤ 8*N := by
    have h := pow_le_pow_left₀ (add_pos hx hy).le hsum 2
    rwa [mul_pow, hz2, show (r-s)^2=8 by linear_combination (r+s+2)*htr-4*hnm] at h
  have hcoord : σ r q + σ s q = 2 * ((q.re + q.im : ℤ) : ℝ) := by
    simp only [σ, Int.cast_add]
    linear_combination (q.im:ℝ) * htr
  have him : (σ r q - σ s q)^2 = 8 * (q.im:ℝ)^2 := by
    rw [show σ r q - σ s q = (r-s)*(q.im:ℝ) by unfold σ; ring, mul_pow,
      show (r-s)^2=8 by linear_combination (r+s+2)*htr-4*hnm]
  have hi : 0 < ((q.re + q.im : ℤ):ℝ) := by linarith only [hx, hy, hcoord]
  refine ⟨by exact_mod_cast hi, ?_, ?_⟩
  · rw [hcoord] at hsum2
    apply (sq_le_sq₀ hi.le (by positivity)).mp
    nlinarith only [hz2, hsum2, hN]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [him, hsum2, hn, hz2, hN]

private theorem lattice_pack {T : ℝ} (hT : 0<T) (S : Finset GZ)
    (hS : ∀ q ∈ S, 0 < q.re + q.im ∧ ((q.re + q.im : ℤ) : ℝ) ≤ 3/2 * Real.sqrt T ∧
      |(q.im:ℝ)| ≤ 3/4 * Real.sqrt T) :
    S.card ≤ ⌊3*T⌋₊+1 := by
  let m := ⌊3/2 * Real.sqrt T⌋₊
  let n := ⌊3/4 * Real.sqrt T⌋₊
  let R := (Finset.Ioc (0:ℤ) (m:ℤ)) ×ˢ (Finset.Icc (-(n:ℤ)) (n:ℤ))
  let f (q : GZ) := (q.re + q.im, q.im)
  have hmem : Set.MapsTo f S R := by
    intro q hq
    obtain ⟨ha,hb,hc⟩ := hS q hq
    have hm : q.re + q.im ≤ (m:ℤ) := by
      have hm' : (q.re + q.im).toNat ≤ m := Nat.le_floor (by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le]; exact hb)
      omega
    have hn : q.im.natAbs ≤ n := Nat.le_floor (by simpa using hc)
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨ha,hm⟩,
      Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩⟩
  have hinj : Set.InjOn f S := by
    intro q _ q' _ h
    simp only [f, Prod.mk.injEq] at h
    exact QuadraticAlgebra.ext (by omega) h.2
  have hc : R.card = m * (2*n+1) := by
    unfold R
    rw [Finset.card_product, Int.card_Ioc, Int.card_Icc]
    congr 1; omega
  have hm : (m:ℝ) ≤ 3/2 * Real.sqrt T := Nat.floor_le (by positivity)
  have hn : (n:ℝ) ≤ 3/4 * Real.sqrt T := Nat.floor_le (by positivity)
  have hbound : ((m * (2*n+1) : ℕ) : ℝ) ≤ 3*T+1 := by
    push_cast
    calc
      _ ≤ 3/2 * Real.sqrt T * (2*(3/4 * Real.sqrt T)+1) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (Real.sqrt T - 1), Real.sq_sqrt hT.le]
  have hc' := Finset.card_le_card_of_injOn f hmem hinj
  rw [hc] at hc'
  apply hc'.trans
  rw [← Nat.floor_add_one (by positivity : 0 ≤ 3*T)]
  exact Nat.le_floor hbound

theorem nonzero_ideal_count_le {r s T : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (hT : 0<T) (I : Finset (Ideal GZ))
    (hI : ∀ A ∈ I, A ≠ ⊥ ∧ (Nat.card (GZ ⧸ A) : ℝ) ≤ T) :
    I.card ≤ ⌊3*T⌋₊+1 := by
  have hchoose (A : Ideal GZ) (ha : A∈I) : ∃ q : GZ,
      Ideal.span ({q} : Set GZ) = A ∧ 0 < q.re + q.im ∧
      ((q.re + q.im : ℤ) : ℝ) ≤ 3/2 * Real.sqrt T ∧ |(q.im:ℝ)| ≤ 3/4 * Real.sqrt T := by
    obtain ⟨q,hq,hrq,hsq,hx,hy,_⟩ := balanced_ideal_generator htr hnm hr1 A (hI A ha).1
    have hn : HinzVaughan.normI A = σ r q * σ s q := by
      unfold HinzVaughan.normI
      rw [← hq, GoldenModulus.golden_quotient_card, Nat.cast_natAbs, Int.cast_abs,
        σ_norm htr hnm, abs_of_pos (mul_pos hrq hsq)]
    obtain ⟨hm,hm',hn'⟩ := coord_balanced htr hnm hr1 hrq hsq hn hx hy
    have hNT : Real.sqrt (HinzVaughan.normI A) ≤ Real.sqrt T := Real.sqrt_le_sqrt (hI A ha).2
    exact ⟨q,hq,hm,hm'.trans (by linarith),hn'.trans (by linarith)⟩
  choose q hq using hchoose
  let S := I.attach.image (fun a => q a.val a.property)
  have hcard : S.card = I.card := by
    unfold S
    rw [Finset.card_image_of_injOn,Finset.card_attach]
    intro a _ b _ he
    apply Subtype.ext
    have h := congrArg (fun z : GZ => Ideal.span ({z} : Set GZ)) he
    simpa only [(hq a.val a.property).1,(hq b.val b.property).1] using h
  rw [← hcard]
  refine lattice_pack hT S ?_
  intro n hn
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hn
  exact (hq A.val A.property).2


theorem choose_dyadic_depth (x : ℝ) (hx : 1≤x) :
    ∃ K : ℕ, x < (2:ℝ)^K ∧ (K:ℝ)+1 ≤ (3+1/Real.log 2)*(1+Real.log x) := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hxlog := Real.log_nonneg hx
  let t := Real.log x/Real.log 2
  have ht : 0≤t := div_nonneg hxlog h2.le
  let K := ⌈t⌉₊+1
  refine ⟨K,?_,?_⟩
  · apply (Real.log_lt_log_iff (zero_lt_one.trans_le hx) (by positivity)).mp
    rw [Real.log_pow]
    have h : Real.log x ≤ (⌈t⌉₊ : ℝ)*Real.log 2 := (div_le_iff₀ h2).mp (Nat.le_ceil t)
    dsimp [K]; push_cast
    nlinarith
  · have hh := Nat.ceil_lt_add_one ht
    have hp := mul_nonneg (by positivity : 0≤(3:ℝ)) hxlog
    dsimp [K,t] at hh ⊢
    push_cast
    have hn : 0≤(Real.log 2)⁻¹ := inv_nonneg.mpr h2.le
    simp only [div_eq_mul_inv,one_mul] at hh ⊢
    nlinarith



theorem typeI_log_budget {x Q U L : ℝ} {A B D : ℕ}
    (hx : 1≤x) (_hQ : 0≤Q) (hU : 0≤U) (hL : 1≤L)
    (hB : 2*D+A+9 ≤ B) (hU' : U≤L^D) (hQ' : Q≤Real.sqrt x / L^B) :
    Q*Real.sqrt (x+1)*U^2*L^6 ≤ 2*x/L^(A+3) := by
  have hx0 : 0≤x := zero_le_one.trans hx
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hs : Real.sqrt (x+1) ≤ 2*Real.sqrt x := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hx0,Real.sq_sqrt (by positivity : 0≤x+1)]
    linarith
  have hu2 : U^2≤L^(2*D) := by
    rw [mul_comm 2 D,pow_mul]
    exact (sq_le_sq₀ hU (by positivity)).mpr hU'
  have hpow : L^(2*D)*L^6*L^(A+3) ≤ L^B := by
    rw [←pow_add,←pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  calc
    _ ≤ (Real.sqrt x / L^B)*(2*Real.sqrt x)*L^(2*D)*L^6 := by
      gcongr
    _ = 2*x/L^B*(L^(2*D)*L^6) := by
      rw [show Real.sqrt x / L^B * (2*Real.sqrt x) = 2*(Real.sqrt x*Real.sqrt x)/L^B by ring,
        Real.mul_self_sqrt hx0]; ring
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hL0 _)).mpr
      have hb :=
        (div_le_iff₀ (pow_pos hL0 B)).mpr (mul_le_mul_of_nonneg_left hpow
          (by positivity : 0≤2*x))
      convert (hb : (2*x*(L^(2*D)*L^6*L^(A+3)))/L^B ≤ 2*x) using 1
      ring

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.HinzDivisorEnergy
open HinzVaughan HinzMobius GoldenTypeI
open scoped Classical BigOperators
theorem normI_ge_one {i : Ideal GI} (hi : i≠⊥) : 1≤normI i := by
  have h := Ideal.absNorm_eq_zero_iff.not.mpr hi
  dsimp [normI]
  rw [←Ideal.absNorm_eq_natCard]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)


theorem abs_lambdaI_le_log {i : Ideal GI} (hi : i≠⊥) :
    |lambdaI i| ≤ Real.log (normI i) := by
  have hiN := normI_ge_one hi
  by_cases h : ∃ p : Ideal GI, Prime p ∧ ∃ n : ℕ, i=p^(n+1)
  · obtain ⟨p,hp,n,rfl⟩ := h
    rw [lambdaI_power p hp n,abs_of_nonneg (Real.log_nonneg (normI_ge_one hp.ne_zero))]
    apply Real.log_le_log (by linarith [normI_ge_one hp.ne_zero])
    dsimp only [normI]
    simp only [←Ideal.absNorm_eq_natCard,Nat.cast_le]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hi))
      (map_dvd Ideal.absNorm (dvd_pow_self p (by omega : n+1 ≠ 0)))
  · rw [lambdaI,dite_eq_right h,abs_zero]; exact Real.log_nonneg hiN


theorem lambdaI_energy {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    {X : ℝ} (hX : 1≤X) (S : Finset (Ideal GI)) (hS : ∀ I∈S, I≠⊥ ∧ normI I ≤ X) :
    (∑ i∈S, |lambdaI i|^2) ≤ (3*X+1)*(Real.log X)^2 := by
  have hp : 0<X := by linarith
  calc
    _ ≤ ∑ _i∈S,(Real.log X)^2 := Finset.sum_le_sum (by
      intro i hi
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_lambdaI_le_log (hS i hi).1).trans
        (Real.log_le_log (by linarith [normI_ge_one (hS i hi).1]) (hS i hi).2)) _)
    _ = (S.card:ℝ)*(Real.log X)^2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hcard : (S.card:ℝ) ≤ (⌊3*X⌋₊:ℝ)+1 := by
        exact_mod_cast GoldenTypeI.nonzero_ideal_count_le htr hnm hr hp S hS
      linarith [Nat.floor_le (show 0≤3*X by linarith)]
end RootTwoDot.HinzDivisorEnergy

end
