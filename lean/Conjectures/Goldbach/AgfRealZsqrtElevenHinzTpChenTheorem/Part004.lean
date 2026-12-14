import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Balance

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part004.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

theorem attained_box_prefix_max (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {d : GZ} (χ : MulChar (GMod d) ℂ)
    (K : ℕ) (hK : W*H < (2:ℝ)^K) :
    ∃ X Y : ℝ, ∀ x y : ℝ,
      ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH x y)‖ ≤
      ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH X Y)‖ := by
  let M := (2:ℝ)^K
  let u (i : ℕ) := L+(i:ℝ)/M*W
  let v (j : ℕ) := V+(j:ℝ)/M*H
  let B := (Finset.range (2^K+1)).product (Finset.range (2^K+1))
  let f (ij : ℕ×ℕ) := ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH (u ij.1) (v ij.2))‖
  have hn : B.Nonempty := ⟨(0,0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩
  obtain ⟨ij,_,hmax⟩ := Finset.exists_max_image B f hn
  refine ⟨u ij.1,v ij.2,fun x y => ?_⟩
  obtain ⟨i,j,hi,hj,hpts⟩ := oriented_gold_mesh_cutoffs o (L:=L) (V:=V) (X:=x) (Y:=y) htr hnm hW hH K hK
  have heq : oriented_cutoffPoints o htr hnm L V hW hH x y = oriented_cutoffPoints o htr hnm L V hW hH (u i) (v j) := by
    ext n
    simp only [oriented_cutoffPoints,Finset.mem_filter]
    have hui : σ r n ≤ u i ↔ (σ r n-L)/W ≤ i/(2:ℝ)^K := by
      unfold u M; rw [div_le_iff₀ hW]; constructor <;> intro h <;> linarith
    have hvj : axis o s n ≤ v j ↔ (axis o s n-V)/H ≤ j/(2:ℝ)^K := by
      unfold v M; rw [div_le_iff₀ hH]; constructor <;> intro h <;> linarith
    exact ⟨fun ⟨h,hh⟩ => ⟨h,(and_congr hui hvj).mpr ((hpts n h).mp hh)⟩,
      fun ⟨h,hh⟩ => ⟨h,(hpts n h).mpr ((and_congr hui hvj).mp hh)⟩⟩
  rw [heq]
  exact hmax (i,j) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)

set_option maxHeartbeats 1000000 in


theorem maximal_box_prefix_mean (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) :
    ∃ X Y : MulChar (GMod d) ℂ → ℝ,
      (∀ χ x y, ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH x y)‖ ≤
        ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH (X χ) (Y χ))‖) ∧
      (∑ χ ∈ J, ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH (X χ) (Y χ))‖) /
        (Nat.card (GMod d)ˣ : ℝ) ≤ ((K:ℝ)+1)^2 * Real.sqrt (2500*(W*H)+1) := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  choose X Y hXY using fun χ => attained_box_prefix_max o (L:=L) (V:=V) htr hnm hW hH χ K hK
  refine ⟨X,Y,hXY,?_⟩
  let v (χ : MulChar (GMod d) ℂ) := ‖charCellSum χ
    (oriented_cutoffPoints o htr hnm L V hW hH (X χ) (Y χ))‖
  let φ := (Nat.card (GMod d)ˣ : ℝ)
  have hφ : 0 < φ := by
    dsimp [φ]; rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have hcard : (J.card : ℝ) ≤ φ := by
    dsimp [φ]
    rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact_mod_cast Finset.card_le_univ J
  have he := oriented_varying_box_prefix_energy o (L:=L) (V:=V) htr hnm hr1 hW hH hd J hJ K hK X Y
  change (∑ χ ∈ J, v χ^2) / φ ≤ _ at he
  rw [div_le_iff₀ hφ] at he
  have hc : (∑ χ ∈ J, v χ)^2 ≤ (J.card : ℝ)*∑ χ ∈ J, v χ^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) v
  have ht : 0≤2500*(W*H)+1 := by positivity
  have ha : (∑ χ ∈ J, v χ)^2 ≤ (((K:ℝ)+1)^4 * (2500*(W*H)+1))*φ^2 := by
    calc
      _ ≤ _ := hc
      _ ≤ φ * ((((K:ℝ)+1)^4 * (2500*(W*H)+1))*φ) :=
        mul_le_mul hcard he (Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ.le
      _ = _ := by ring
  change (∑ χ ∈ J, v χ) / φ ≤ _
  apply (sq_le_sq₀ (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hφ.le) (by positivity)).mp
  rw [div_pow,mul_pow,Real.sq_sqrt ht]
  apply (div_le_iff₀ (sq_pos_of_pos hφ)).mpr
  convert ha using 1
  ring

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce norm_reduced_char_le_one)
open scoped Classical BigOperators
noncomputable def idealCutoff {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (A : Ideal GZ) (X Y : ℝ) :=
  (cutoffPoints htr hnm L V hW hH X Y).filter (· ∈ A)

private theorem idealCutoff_factor {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {d q : GZ} (hrq : 0<σ r q) (hsq : 0 < |σ s q|)
    (χ : MulChar (GMod d) ℂ) (X Y : ℝ) :
    charCellSum χ (idealCutoff htr hnm L V hW hH (Ideal.span {q}) X Y) =
    χ (reduce d q) * charCellSum χ
      (oriented_cutoffPoints (orient false (σ s q)) htr hnm (L/σ r q) (V/|σ s q|) (div_pos hW hrq) (div_pos hH hsq)
       (X/σ r q) (Y/|σ s q|)) := by
  have hr : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs : s*s=2+6*s := by linear_combination s*htr-hnm
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hq : q ≠ 0 := by rintro rfl; simp [σ] at hrq
  unfold charCellSum
  rw [Finset.mul_sum]
  symm
  have hcell (b : GZ) :
      b ∈ oriented_cutoffPoints (orient false (σ s q)) htr hnm (L/σ r q) (V/|σ s q|) (div_pos hW hrq) (div_pos hH hsq)
          (X/σ r q) (Y/|σ s q|) ↔
        q*b ∈ cutoffPoints htr hnm L V hW hH X Y := by
    simp only [oriented_cutoffPoints,cutoffPoints,Finset.mem_filter,mem_cellPoints,
      mem_oriented_cellPoints,inCell,oriented_inCell,σ_mul hr,σ_mul_orient hs,←add_div]
    rw [div_lt_iff₀ hrq,le_div_iff₀ hrq,div_lt_iff₀ hsq,le_div_iff₀ hsq,
      le_div_iff₀ hrq,le_div_iff₀ hsq]
    simp only [mul_comm (σ r b) (σ r q),mul_comm (axis (orient false (σ s q)) s b) |σ s q|]
  refine Finset.sum_nbij (q*·) ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_filter.mpr ⟨(hcell n).mp hn,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  · intro a _ b _ h; exact mul_left_cancel₀ hq h
  · intro n hn
    obtain ⟨hp,hdv⟩ := Finset.mem_filter.mp hn
    obtain ⟨m,rfl⟩ := Ideal.mem_span_singleton.mp hdv
    exact ⟨m,(hcell m).mpr hp,rfl⟩
  · intro n _; rw [map_mul,map_mul]


theorem ideal_prefix_mean_bound {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (A : Ideal GZ) (hA : A ≠ ⊥) (K : ℕ)
    (hK : W*H/(Nat.card (GZ ⧸ A) : ℝ) < (2:ℝ)^K) :
    ∃ B : MulChar (GMod d) ℂ → ℝ, (∀ χ, 0≤B χ) ∧
      (∀ χ x y, ‖charCellSum χ (idealCutoff htr hnm L V hW hH A x y)‖ ≤ B χ) ∧
      (∑ χ ∈ J, B χ) / (Nat.card (GMod d)ˣ : ℝ) ≤
        ((K:ℝ)+1)^2*Real.sqrt (2500*(W*H/(Nat.card (GZ ⧸ A) : ℝ))+1) := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨t,ht⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({t} : Set GZ) at ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hA (ht.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm ht0
  have hqA : A = Ideal.span ({q} : Set GZ) := ht.trans hq.symm
  have hNA : (Nat.card (GZ ⧸ A) : ℝ) = σ r q*|σ s q| := by
    rw [hqA,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_mul, abs_of_pos hrq]
  have hdiv : W/σ r q*(H/|σ s q|) = W*H/(Nat.card (GZ ⧸ A) : ℝ) := by rw [hNA]; ring
  obtain ⟨X,Y,hmax,havg⟩ := maximal_box_prefix_mean (orient false (σ s q)) (L:=L/σ r q) (V:=V/|σ s q|) htr hnm hr1
    (div_pos hW hrq) (div_pos hH hsq) hd J hJ K (hdiv.symm ▸ hK)
  let B (χ : MulChar (GMod d) ℂ) := ‖charCellSum χ (oriented_cutoffPoints (orient false (σ s q)) htr hnm (L/σ r q) (V/|σ s q|)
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

private theorem positive_cell_norm_ge_one {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (n : GZ) (hr : 0<σ r n) (hs : 0<σ s n) : 1≤σ r n*σ s n := by
  rw [←σ_norm htr hnm]
  have h : 0<((QuadraticAlgebra.norm n : ℤ):ℝ) := by
    rw [σ_norm htr hnm]; exact mul_pos hr hs
  exact_mod_cast (show (0:ℤ)<QuadraticAlgebra.norm n by exact_mod_cast h)

set_option maxHeartbeats 1000000 in


theorem log_weighted_ideal_prefix {r s W H X Y C M : ℝ} (htr : r+s=6) (hnm : r*s= -2)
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


theorem log_ideal_prefix_mean_bound {r s W H C : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (A : Ideal GZ) (hA : A ≠ ⊥) (K : ℕ)
    (hK : W*H/(Nat.card (GZ ⧸ A) : ℝ) < (2:ℝ)^K) (hC : 0≤C)
    (X Y : MulChar (GMod d) ℂ → ℝ)
    (hx : ∀ χ ∈ J, X χ ≤ W) (hy : ∀ χ ∈ J, Y χ ≤ H) :
    (∑ χ ∈ J, ‖∑ n ∈ idealCutoff htr hnm 0 0 hW hH A (X χ) (Y χ),
       ((Real.log (σ r n*σ s n)-C : ℝ):ℂ)*χ (reduce d n)‖) /
      (Nat.card (GMod d)ˣ : ℝ) ≤
      (3*Real.log (W*H)+C) *
        (((K:ℝ)+1)^2*Real.sqrt (2500*(W*H/(Nat.card (GZ ⧸ A) : ℝ))+1)) := by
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

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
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


theorem typeI_plain_coeff_mean {ι : Type*} {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (I : Finset ι) (A : ι → Ideal GZ) (hA : ∀ k ∈ I, A k ≠ ⊥)
    (c : ι → ℂ) (X Y : MulChar (GMod d) ℂ → ℝ) :
    charMean J (fun χ => ∑ k ∈ I, c k *
      charCellSum χ (idealCutoff htr hnm 0 0 hW hH (A k) (X χ) (Y χ))) ≤
      (((K:ℝ)+1)^2 * Real.sqrt (2500*(W*H)+1)) * ∑ k ∈ I, ‖c k‖ := by
  rw [Finset.mul_sum]
  simp_rw [mul_comm (((K:ℝ)+1)^2 * Real.sqrt (2500*(W*H)+1)) (‖c _‖)]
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


theorem typeI_log_coeff_mean {ι : Type*} {r s W H E : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (I : Finset ι) (A : ι → Ideal GZ) (hA : ∀ k ∈ I, A k ≠ ⊥)
    (c : ι → ℂ) (C : ι → ℝ) (hC : ∀ k ∈ I, C k ∈ Set.Icc 0 E)
    (X Y : MulChar (GMod d) ℂ → ℝ) (hx : ∀ χ ∈ J, X χ ≤ W) (hy : ∀ χ ∈ J, Y χ ≤ H) :
    charMean J (fun χ => ∑ k ∈ I, c k *
       ∑ n ∈ idealCutoff htr hnm 0 0 hW hH (A k) (X χ) (Y χ),
         ((Real.log (σ r n*σ s n)-C k : ℝ):ℂ)*χ (reduce d n)) ≤
      ((3*Real.log (W*H)+E) * (((K:ℝ)+1)^2 * Real.sqrt (2500*(W*H)+1))) *
      ∑ k ∈ I, ‖c k‖ := by
  rw [Finset.mul_sum]
  simp_rw [mul_comm ((3*Real.log (W*H)+E) * (((K:ℝ)+1)^2 * Real.sqrt (2500*(W*H)+1))) (‖c _‖)]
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

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open scoped Classical BigOperators


private theorem ideal_row_bound {T : ℝ} (hT : 0 < T) {m n k : ℕ}
    (hm : (m : ℝ) ≤ 18/25 * Real.sqrt T)
    (hn : (n : ℝ) ≤ Real.sqrt (2*T)) (hk : (k : ℝ) ≤ Real.sqrt T) :
    ((2*m*(n+1)+k : ℕ) : ℝ) ≤ 3*T+1 := by
  push_cast
  have hs := Real.sq_sqrt hT.le
  have hu := Real.sq_sqrt (show (0:ℝ) ≤ 2*T by positivity)
  have rad : Real.sqrt (2*T) ≤ 3/2 * Real.sqrt T := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [hs, hu, hT]
  rcases le_or_gt (5/2 : ℝ) (Real.sqrt T) with h | h
  · calc
      _ ≤ 2*(18/25 * Real.sqrt T)*(3/2 * Real.sqrt T + 1) + Real.sqrt T := by
        have hn' := hn.trans rad
        gcongr
      _ ≤ _ := by linarith only [hs, h, sq_nonneg (Real.sqrt T - 5/2)]
  have step {i j : ℕ} (hij : (i : ℝ) < (j : ℝ)+1) : (i : ℝ) ≤ (j : ℝ) := by
    have : i < j+1 := by exact_mod_cast hij
    exact_mod_cast (show i ≤ j by omega)
  have hm1 : (m:ℝ) ≤ 1 := by
    simpa using step (i:=m) (j:=1) (by push_cast; linarith only [h,hm])
  rcases le_or_gt 2 (Real.sqrt T) with h2 | h2
  · have hk2 : (k:ℝ) ≤ 2 := by
      simpa using step (i:=k) (j:=2) (by push_cast; linarith only [h,hk])
    have hn3 : (n:ℝ) ≤ 3 := by
      simpa using step (i:=n) (j:=3) (by push_cast; linarith only [hn,rad,h])
    have ht : 4 ≤ T := by nlinarith only [hs,h2]
    calc
      _ ≤ 2*(1:ℝ)*(3+1)+2 := by gcongr
      _ ≤ _ := by linarith
  have hk1 : (k:ℝ) ≤ 1 := by
    simpa using step (i:=k) (j:=1) (by push_cast; linarith only [h2,hk])
  rcases le_or_gt 2 T with ht | ht
  · have hn2 : (n:ℝ) ≤ 2 := by
      simpa using step (i:=n) (j:=2) (by push_cast; linarith only [hn,rad,h2])
    calc
      _ ≤ 2*(1:ℝ)*(2+1)+1 := by gcongr
      _ ≤ _ := by linarith
  by_cases hm0 : m = 0
  · simp only [hm0, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    linarith
  have hmlo : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm0)
  have ht' : 4/3 ≤ T := by linarith only [hmlo, hm, hs, sq_nonneg (Real.sqrt T - 4/3)]
  have hn1 : (n:ℝ) ≤ 1 := by
    have hu' : Real.sqrt (2*T) < 2 := by nlinarith only [hu, ht]
    simpa using step (i:=n) (j:=1) (by push_cast; linarith only [hn,hu'])
  calc
    _ ≤ 2*(1:ℝ)*(1+1)+1 := by gcongr
    _ ≤ _ := by linarith

private theorem ideal_row_floor {i : ℤ} {x : ℝ} (h : (i:ℝ) ≤ x) :
    i ≤ (⌊x⌋₊ : ℤ) := by
  have h' : (i:ℝ) < (⌊x⌋₊ : ℝ) + 1 := h.trans_lt (Nat.lt_floor_add_one x)
  have h'' : i < (⌊x⌋₊ : ℤ) + 1 := by exact_mod_cast h'
  omega

set_option maxHeartbeats 1200000 in
theorem nonzero_ideal_count_le {r s T : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hT : 0<T) (I : Finset (Ideal GZ))
    (hI : ∀ A ∈ I, A ≠ ⊥ ∧ (Nat.card (GZ ⧸ A) : ℝ) ≤ T) :
    I.card ≤ ⌊3*T⌋₊+1 := by
  let a (q : GZ) : ℤ := q.re + 3*q.im
  let b (q : GZ) : ℤ := if 0 ≤ a q then q.im else -q.im
  have hbabs (q : GZ) : |b q| = |q.im| := by
    unfold b
    split_ifs <;> simp
  have hchoose (A : Ideal GZ) (ha : A∈I) : ∃ q : GZ,
      Ideal.span ({q} : Set GZ) = A ∧ 0<σ r q ∧
      |(b q : ℝ)| ≤ 18/25*Real.sqrt T ∧
      |(a q : ℝ)^2 - 11*(b q : ℝ)^2| ≤ T := by
    obtain ⟨q,hq,hrq,_,_,hsum⟩ := balanced_generator htr hnm hr1 A (hI A ha).1
    have hNT : HinzVaughan.normI A ≤ T := (hI A ha).2
    have hbound : σ r q + |σ s q| ≤ 19/4*Real.sqrt T :=
      hsum.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNT) (by norm_num))
    refine ⟨q,hq,hrq,?_,?_⟩
    · rw [← Int.cast_abs, hbabs, Int.cast_abs]
      have h := abs_sub (σ r q) (σ s q)
      rw [abs_of_pos hrq] at h
      have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 19/4*Real.sqrt T)).mpr
        (h.trans hbound)
      have hdt : (r-s)^2=44 := by linear_combination (r+s+6)*htr - 4*hnm
      have he : (σ r q - σ s q)^2 = 44*(q.im:ℝ)^2 := by
        rw [show σ r q - σ s q = (r-s)*(q.im:ℝ) by unfold σ; ring, mul_pow,hdt]
      rw [sq_abs,he,mul_pow,Real.sq_sqrt hT.le] at hs
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt hT.le]
      linarith only [hs,hT]
    · have hN := (hI A ha).2
      rw [←hq,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs] at hN
      have he : ((QuadraticAlgebra.norm q : ℤ) : ℝ) =
          (a q : ℝ)^2 - 11*(b q : ℝ)^2 := by
        rw [← sq_abs (b q : ℝ), ← Int.cast_abs, hbabs, Int.cast_abs, sq_abs,
          QuadraticAlgebra.norm_def]
        unfold a
        push_cast
        ring
      rwa [he] at hN
  choose q hq using hchoose
  let S := I.attach.image (fun A => q A.val A.property)
  have hcard : S.card = I.card := by
    unfold S
    rw [Finset.card_image_of_injOn,Finset.card_attach]
    intro A _ B _ he
    apply Subtype.ext
    have h := congrArg (fun z : GZ => Ideal.span ({z} : Set GZ)) he
    simpa only [(hq A.val A.property).1,(hq B.val B.property).1] using h
  have hS (z : GZ) (hz : z ∈ S) : 0 < σ r z ∧
      |(b z : ℝ)| ≤ 18/25*Real.sqrt T ∧ |(a z : ℝ)^2 - 11*(b z : ℝ)^2| ≤ T := by
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hq A.val A.property).2
  let m := ⌊18/25*Real.sqrt T⌋₊
  let n := ⌊Real.sqrt (2*T)⌋₊
  let k := ⌊Real.sqrt T⌋₊
  let c (j : ℤ) := ⌈Real.sqrt (11*(j:ℝ)^2-T)⌉
  let f (z : GZ) : ℤ × ℤ := (b z, |a z| - c (b z))
  let D := ((Finset.Icc (-(m:ℤ)) (m:ℤ)).erase 0 ×ˢ Finset.Icc (0:ℤ) (n:ℤ)) ∪
    ({(0:ℤ)} ×ˢ Finset.Icc (1:ℤ) (k:ℤ))
  have hf : Set.MapsTo f (↑S : Set GZ) D := by
    intro z hz
    obtain ⟨hpos, hb, hN⟩ := hS z hz
    obtain ⟨hL, hU⟩ := abs_le.mp hN
    change (b z, |a z| - c (b z)) ∈ D
    apply Finset.mem_union.mpr
    by_cases hb0 : b z = 0
    · right
      have him : z.im = 0 := by
        unfold b at hb0
        split_ifs at hb0 <;> omega
      have ha0 : 0 < a z := by
        simp [σ,him] at hpos
        simp [a,him,hpos]
      have hc0 : c 0 = 0 := by
        simp [c, Real.sqrt_eq_zero_of_nonpos (show -T ≤ 0 by linarith)]
      rw [hb0, hc0, sub_zero, abs_of_pos ha0]
      rw [hb0,Int.cast_zero] at hU
      refine Finset.mem_product.mpr ⟨by simp, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
      apply ideal_row_floor
      apply (sq_le_sq₀ (by exact_mod_cast ha0.le) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hT.le]
      linarith only [hU]
    · left
      have hbm : |b z| ≤ (m : ℤ) := ideal_row_floor (by rw [Int.cast_abs]; exact hb)
      obtain ⟨hbL,hbU⟩ := abs_le.mp hbm
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hb0,
        Finset.mem_Icc.mpr ⟨hbL,hbU⟩⟩, Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
      · rw [sub_nonneg]
        apply Int.ceil_le.mpr
        rw [Int.cast_abs,Real.sqrt_le_iff,sq_abs]
        exact ⟨abs_nonneg _, by linarith only [hL]⟩
      · apply ideal_row_floor
        rw [Int.cast_sub,Int.cast_abs,sub_le_iff_le_add]
        set x : ℝ := 11*(b z : ℝ)^2-T
        have hc : Real.sqrt x ≤ (c (b z):ℝ) := Int.le_ceil _
        apply le_trans _ (add_le_add (le_refl (Real.sqrt (2*T))) hc)
        apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
        rw [sq_abs, add_sq, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*T)]
        have hxx : x ≤ Real.sqrt x ^ 2 := (Real.sqrt_le_iff.mp (le_refl (Real.sqrt x))).2
        have hx : x = 11*(b z : ℝ)^2 - T := rfl
        linarith only [hxx,hx,hU,mul_nonneg (Real.sqrt_nonneg (2*T)) (Real.sqrt_nonneg x)]
  have hi : Set.InjOn f (↑S : Set GZ) := by
    intro z hz w hw he
    have hb : b z = b w := congrArg Prod.fst he
    have ha : |a z| - c (b z) = |a w| - c (b w) := congrArg Prod.snd he
    rw [hb] at ha
    have haa : |a z| = |a w| := by omega
    have hor : (z.re = w.re ∧ z.im = w.im) ∨ (z.re = -w.re ∧ z.im = -w.im) := by
      unfold b at hb
      by_cases h1 : 0 ≤ a z <;> by_cases h2 : 0 ≤ a w <;> simp only [h1,h2,if_true,if_false] at hb
      · rw [abs_of_nonneg h1,abs_of_nonneg h2] at haa
        unfold a at haa
        omega
      · rw [abs_of_nonneg h1,abs_of_neg (lt_of_not_ge h2)] at haa
        unfold a at haa
        omega
      · rw [abs_of_neg (lt_of_not_ge h1),abs_of_nonneg h2] at haa
        unfold a at haa
        omega
      · rw [abs_of_neg (lt_of_not_ge h1),abs_of_neg (lt_of_not_ge h2)] at haa
        unfold a at haa
        omega
    rcases hor with h | h
    · ext <;> first | exact h.1 | exact h.2
    · have hh : z = -w := by
        ext <;> simp [h.1,h.2,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]
      have hh' : σ r z = -σ r w := by
        rw [hh]
        simp [σ,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg] <;> ring
      linarith only [hh',(hS z hz).1,(hS w hw).1]
  have hc := Finset.card_le_card_of_injOn f hf hi
  have hD : D.card ≤ 2*m*(n+1)+k := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product,Finset.card_product,
      Finset.card_erase_of_mem (by simp : (0:ℤ) ∈ Finset.Icc (-(m:ℤ)) (m:ℤ)),
      Int.card_Icc,Int.card_Icc,Finset.card_singleton,Int.card_Icc,
      show ((m:ℤ)+1- -(m:ℤ)).toNat=2*m+1 by omega,
      show ((n:ℤ)+1-0).toNat=n+1 by omega,
      show ((k:ℤ)+1-1).toNat=k by omega]
    simp
  rw [hcard] at hc
  have hle : (I.card:ℝ) ≤ 3*T + 1 :=
    (show (I.card:ℝ) ≤ ((2*m*(n+1)+k : ℕ):ℝ) by exact_mod_cast hc.trans hD).trans
      (ideal_row_bound hT (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (Nat.floor_le (by positivity)))
  by_contra! hbad
  have hg : (⌊3*T⌋₊:ℝ)+2 ≤ (I.card:ℝ) := by
    exact_mod_cast (show ⌊3*T⌋₊+2 ≤ I.card by omega)
  linarith only [hg,hle,Nat.lt_floor_add_one (3*T)]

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

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.HinzDivisorEnergy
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
  · rw [lambdaI,dif_neg h,abs_zero]; exact Real.log_nonneg hiN


theorem lambdaI_energy {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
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
end Zsqrt3Chen.HinzDivisorEnergy

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce norm_reduced_char_le_one)
open HinzVaughan (lambdaI normI normI_mul)
open HinzMobius (muI abs_muI_le)
open HinzDivisorEnergy (normI_ge_one abs_lambdaI_le_log)
open scoped Classical BigOperators


theorem small_norm_box_count {r s W H U : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (_hH : 0<H) (hU : 0<U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    (S : Finset GZ) (hS : ∀ n ∈ S, 0<σ r n ∧ σ r n≤W ∧
      0<σ s n ∧ σ s n≤H ∧ σ r n*σ s n≤U) :
    S.card ≤ K*(⌊U⌋₊+1) := by
  let L (j : ℕ) := W/(2:ℝ)^(j+1)
  have hL (j) : 0<L j := div_pos hW (by positivity)
  let B (j : ℕ) := S.filter (fun n => L j < σ r n ∧ σ r n≤2*L j)
  have hcover : S ⊆ (Finset.range K).biUnion B := by
    intro n hn
    obtain ⟨a,b,c,d,e⟩ := hS n hn
    have hnonzero : 0 < ((QuadraticAlgebra.norm n : ℤ):ℝ) := by
      rw [σ_norm htr hnm]; exact mul_pos a c
    have hpos : 1≤σ r n*σ s n := by
      rw [←σ_norm htr hnm]
      exact_mod_cast (show (0:ℤ)<QuadraticAlgebra.norm n by exact_mod_cast hnonzero)
    have ht : 0 < W/σ r n := div_pos hW a
    obtain ⟨j,hj0,hj1⟩ := exists_mem_Ico_zpow ht (by norm_num : (1:ℝ)<2)
    have hj : 0≤j := by
      by_contra! hh
      have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤0 by omega)
      rw [zpow_zero] at h
      exact (not_lt_of_ge ((le_div_iff₀ a).mpr (by simpa using b))) (hj1.trans_le h)
    have hjK : j < (K : ℤ) := by
      apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      rw [zpow_natCast]
      apply hj0.trans_lt
      apply (div_lt_iff₀ a).mpr
      have h1 : 1≤σ r n*H := hpos.trans (mul_le_mul_of_nonneg_left d a.le)
      have h2 := mul_lt_mul_of_pos_right hK a
      have h3 := mul_le_mul_of_nonneg_left h1 hW.le
      nlinarith
    have hjn : (j.toNat : ℤ)=j := Int.toNat_of_nonneg hj
    have hleft : L j.toNat < σ r n := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ a).mp hj1
      have hj' : ((j.toNat+1:ℕ):ℤ) = j+1 := by push_cast; rw [hjn]
      rw [←hj',zpow_natCast] at h
      simpa only [mul_comm] using h
    have hright : σ r n ≤ 2*L j.toNat := by
      have h := (le_div_iff₀ a).mp hj0
      rw [←hjn,zpow_natCast] at h
      have hb' : σ r n ≤ W/(2:ℝ)^j.toNat :=
        (le_div_iff₀ (by positivity : (0:ℝ)<2^j.toNat)).mpr (by simpa only [mul_comm (σ r n)] using h)
      have hh : 2*L j.toNat = W/(2:ℝ)^j.toNat := by dsimp [L]; rw [pow_succ]; ring
      exact hh.symm ▸ hb'
    exact Finset.mem_biUnion.mpr ⟨j.toNat,Finset.mem_range.mpr (by exact_mod_cast (hjn.symm ▸ hjK)),
      Finset.mem_filter.mpr ⟨hn,hleft,hright⟩⟩
  have hc (j : ℕ) : (B j).card ≤ ⌊U⌋₊+1 := by
    have h := rectangle_pack (L:=L j) (V:=0) (W:=L j) (H:=U/L j)
      htr hnm (hL j).le (div_pos hU (hL j)) (B j) (fun n hn => by
        obtain ⟨ha,hb,hc⟩ := Finset.mem_filter.mp hn
        obtain ⟨a,b,c,d,e⟩ := hS n ha
        refine ⟨hb.le,by linarith,c.le,?_⟩
        rw [zero_add,le_div_iff₀ (hL j)]
        rw [mul_comm (σ s n)]
        exact (mul_le_mul_of_nonneg_right hb.le c.le).trans e)
    rwa [show L j*(U/L j)=U by rw [mul_comm,div_mul_cancel₀ _ (hL j).ne']] at h
  calc
    _ ≤ ((Finset.range K).biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range K, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range K, (⌊U⌋₊+1) := Finset.sum_le_sum fun j _ => hc j
    _ = _ := by simp

noncomputable def actualS1 {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (U X Y : ℝ) {d : GZ} (χ : MulChar (GMod d) ℂ) : ℂ :=
  ∑ n ∈ (cutoffPoints htr hnm 0 0 hW hH X Y).filter (fun n => σ r n*σ s n ≤ U),
    (lambdaI (Ideal.span {n}) : ℂ)*χ (reduce d n)

noncomputable def actualS2 {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (I : Finset (Ideal GZ)) (X Y : ℝ)
    {d : GZ} (χ : MulChar (GMod d) ℂ) : ℂ :=
  ∑ p ∈ I.product I, ((-(lambdaI p.1 * muI p.2) : ℝ):ℂ) *
    charCellSum χ (idealCutoff htr hnm 0 0 hW hH (p.1*p.2) X Y)

noncomputable def actualS3 {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (I : Finset (Ideal GZ)) (X Y : ℝ)
    {d : GZ} (χ : MulChar (GMod d) ℂ) : ℂ :=
  ∑ a ∈ I, (muI a : ℂ) *
    ∑ n ∈ idealCutoff htr hnm 0 0 hW hH a X Y,
      ((Real.log (σ r n*σ s n)-Real.log (normI a) : ℝ):ℂ)*χ (reduce d n)

private theorem normI_span_positive {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (n : GZ) (h1 : 0<σ r n) (h2 : 0<σ s n) :
    normI (Ideal.span {n}) = σ r n*σ s n := by
  unfold normI
  rw [GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
    σ_norm htr hnm,abs_of_pos (mul_pos h1 h2)]

theorem actualS1_bound {r s W H U X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    {d : GZ} (hd : d ≠ 0) (χ : MulChar (GMod d) ℂ) :
    ‖actualS1 htr hnm hW hH U X Y χ‖ ≤ (K:ℝ)*(U+1)*Real.log U := by
  let S := (cutoffPoints htr hnm 0 0 hW hH X Y).filter (fun n => σ r n*σ s n≤U)
  have hs (n : GZ) (hn : n∈S) : 0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H ∧
      σ r n*σ s n≤U := by
    obtain ⟨h,hN⟩ := Finset.mem_filter.mp hn
    obtain ⟨hm,_⟩ := Finset.mem_filter.mp h
    simpa only [inCell,zero_add,and_assoc] using And.intro ((mem_cellPoints ..).mp hm) hN
  have hsize := small_norm_box_count htr hnm hW hH (zero_lt_one.trans_le hU) K hK S hs
  have hsize' : (S.card:ℝ) ≤ K*((⌊U⌋₊ : ℕ)+1) := by exact_mod_cast hsize
  have hlog := Real.log_nonneg hU
  unfold actualS1
  calc
    _ ≤ ∑ n ∈ S, ‖(lambdaI (Ideal.span {n}) : ℂ)*χ (reduce d n)‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ S, Real.log U := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      obtain ⟨ha,_,hb,_,hnorm⟩ := hs n hn
      have hn0 : n≠0 := by rintro rfl; simp [σ] at ha
      have hi : (Ideal.span ({n}:Set GZ)) ≠ ⊥ :=
        fun h => hn0 (Ideal.span_singleton_eq_bot.mp h)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (abs_nonneg _) (norm_reduced_char_le_one hd χ n)).trans
      exact (abs_lambdaI_le_log hi).trans
        (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hi))
          ((normI_span_positive htr hnm n ha hb).symm ▸ hnorm))
    _ = (S.card:ℝ)*Real.log U := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (hsize'.trans ?_) hlog
      gcongr
      exact Nat.floor_le (zero_le_one.trans hU)

private theorem ideal_small_card {r s U : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hU : 1≤U) (I : Finset (Ideal GZ)) (hI : ∀ A ∈ I, A ≠ ⊥ ∧ normI A ≤ U) :
    (I.card:ℝ) ≤ 3*U+1 := by
  have h := nonzero_ideal_count_le htr hnm hr1 (zero_lt_one.trans_le hU) I hI
  have h' : (I.card:ℝ) ≤ (⌊3*U⌋₊ : ℕ)+1 := by exact_mod_cast h
  exact h'.trans (by linarith [Nat.floor_le (by positivity : (0:ℝ)≤3*U)])

theorem actualS2_mean {r s W H U : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    {d : GZ} (hd : d ≠ 0) (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A ∈ I, A≠⊥ ∧ normI A≤U)
    (X Y : MulChar (GMod d) ℂ → ℝ) :
    charMean J (fun χ => actualS2 htr hnm hW hH I (X χ) (Y χ) χ) ≤
      (((K:ℝ)+1)^2*Real.sqrt (2500*(W*H)+1))*((3*U+1)^2*Real.log U) := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hh := typeI_plain_coeff_mean htr hnm hr1 hW hH hd J hJ K hK (I.product I)
    (fun p => p.1*p.2) (by
      intro p hp
      obtain ⟨a,b⟩ := Finset.mem_product.mp hp
      exact mul_ne_zero (hI p.1 a).1 (hI p.2 b).1)
    (fun p => ((-(lambdaI p.1 * muI p.2) : ℝ):ℂ)) X Y
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : (∑ p ∈ I.product I, ‖((-(lambdaI p.1 * muI p.2) : ℝ):ℂ)‖) ≤
      ((I.product I).card : ℝ)*Real.log U := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨a,b⟩ := Finset.mem_product.mp hp
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (abs_muI_le p.2)).trans
    exact (abs_lambdaI_le_log (hI p.1 a).1).trans
      (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (hI p.1 a).1)) (hI p.1 a).2)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hU)
  have hc := Finset.card_product I I
  change (I.product I).card = _ at hc
  rw [hc,Nat.cast_mul,←pow_two]
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr (ideal_small_card htr hnm hr1 hU I hI)

theorem actualS3_mean {r s W H U : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    {d : GZ} (hd : d ≠ 0) (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A ∈ I, A≠⊥ ∧ normI A≤U)
    (X Y : MulChar (GMod d) ℂ → ℝ) (hx : ∀ χ∈J, X χ ≤ W) (hy : ∀ χ∈J, Y χ ≤ H) :
    charMean J (fun χ => actualS3 htr hnm hW hH I (X χ) (Y χ) χ) ≤
      ((3*Real.log (W*H)+Real.log U)*(((K:ℝ)+1)^2*Real.sqrt (2500*(W*H)+1)))*(3*U+1) := by
  have hh := typeI_log_coeff_mean htr hnm hr1 hW hH hWH hd J hJ K hK I id
    (fun a ha => (hI a ha).1) (fun a => (muI a : ℂ)) (fun a => Real.log (normI a))
    (E:=Real.log U) (fun a ha => ⟨Real.log_nonneg (normI_ge_one (hI a ha).1),
      Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (hI a ha).1)) (hI a ha).2⟩)
    X Y hx hy
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [Real.log_nonneg hWH,Real.log_nonneg hU]) (by positivity))
  calc
    _ ≤ ∑ _ ∈ I, (1:ℝ) := Finset.sum_le_sum fun a _ => by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_muI_le a
    _ ≤ _ := by simpa using ideal_small_card htr hnm hr1 hU I hI

theorem charMean_add {d : GZ} (J : Finset (MulChar (GMod d) ℂ))
    (f g : MulChar (GMod d) ℂ → ℂ) :
    charMean J (fun χ => f χ+g χ) ≤ charMean J f+charMean J g := by
  unfold charMean
  rw [←add_div,←Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => norm_add_le _ _) (Nat.cast_nonneg _)

theorem charMean_of_uniform {d : GZ} (hd : d≠0) (J : Finset (MulChar (GMod d) ℂ))
    (f : MulChar (GMod d) ℂ → ℂ) {C : ℝ} (hC : 0≤C) (hf : ∀ χ∈J, ‖f χ‖ ≤ C) :
    charMean J f ≤ C := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  have hφ : 0<(Nat.card (GMod d)ˣ : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have hc : (J.card:ℝ) ≤ Nat.card (GMod d)ˣ := by
    rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact_mod_cast Finset.card_le_univ J
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ _ ∈ J,C := Finset.sum_le_sum hf
    _ = (J.card:ℝ)*C := by simp
    _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right hc hC

noncomputable def typeIBound (x U : ℝ) (K : ℕ) : ℝ :=
  (K:ℝ)*(U+1)*Real.log U +
  (((K:ℝ)+1)^2*Real.sqrt (2500*x+1))*((3*U+1)^2*Real.log U) +
  ((3*Real.log x+Real.log U)*(((K:ℝ)+1)^2*Real.sqrt (2500*x+1)))*(3*U+1)


theorem actualS123_mean {r s W H U : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K) {d : GZ} (hd : d≠0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ∈J, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A∈I,A≠⊥ ∧ normI A≤U)
    (X Y : MulChar (GMod d) ℂ → ℝ) (hx : ∀ χ∈J, X χ ≤ W) (hy : ∀ χ∈J, Y χ ≤ H) :
    charMean J (fun χ => actualS1 htr hnm hW hH U (X χ) (Y χ) χ +
       actualS2 htr hnm hW hH I (X χ) (Y χ) χ +
       actualS3 htr hnm hW hH I (X χ) (Y χ) χ) ≤ typeIBound (W*H) U K := by
  let f (χ : MulChar (GMod d) ℂ) := actualS1 htr hnm hW hH U (X χ) (Y χ) χ
  let g (χ : MulChar (GMod d) ℂ) := actualS2 htr hnm hW hH I (X χ) (Y χ) χ
  let h (χ : MulChar (GMod d) ℂ) := actualS3 htr hnm hW hH I (X χ) (Y χ) χ
  have hf := charMean_of_uniform hd J f (C:=(K:ℝ)*(U+1)*Real.log U)
    (by have := Real.log_nonneg hU; positivity)
    (fun χ _ => actualS1_bound htr hnm hW hH hU K hK hd χ)
  have hg := actualS2_mean htr hnm hr1 hW hH hU K hK hd J hJ I hI X Y
  have hh := actualS3_mean htr hnm hr1 hW hH hWH hU K hK hd J hJ I hI X Y hx hy
  change charMean J (fun χ => f χ+g χ+h χ) ≤ _
  exact (charMean_add J (fun χ => f χ+g χ) h).trans
    (add_le_add ((charMean_add J f g).trans (add_le_add hf hg)) hh)


theorem actualS123_moduli {r s W H U Q : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) (hU : 1≤U) (hQ : 1≤Q)
    (K : ℕ) (hK : W*H < (2:ℝ)^K) (D : Finset GZ)
    (hd : ∀ d∈D, d≠0 ∧ normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ)) (hJ : ∀ d∈D, ∀ χ∈J d, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A∈I,A≠⊥ ∧ normI A≤U)
    (X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ)
    (hx : ∀ d∈D, ∀ χ∈J d, X d χ ≤ W) (hy : ∀ d∈D, ∀ χ∈J d, Y d χ ≤ H) :
    (∑ d ∈ D, charMean (J d) (fun χ => actualS1 htr hnm hW hH U (X d χ) (Y d χ) χ +
       actualS2 htr hnm hW hH I (X d χ) (Y d χ) χ +
       actualS3 htr hnm hW hH I (X d χ) (Y d χ) χ)) ≤ (3*Q+1)*typeIBound (W*H) U K := by
  have hb := ideal_small_card htr hnm hr1 hQ (D.image (fun d => Ideal.span ({d}:Set GZ))) (by
    intro A hA
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp hA
    exact ⟨fun hh => (hd d hd').1 (Ideal.span_singleton_eq_bot.mp hh),(hd d hd').2⟩)
  rw [Finset.card_image_of_injOn hdist] at hb
  have hnn : 0≤typeIBound (W*H) U K := by
    have hx := Real.log_nonneg hWH
    have hy := Real.log_nonneg hU
    unfold typeIBound
    positivity
  calc
    _ ≤ ∑ _ ∈ D, typeIBound (W*H) U K := Finset.sum_le_sum (fun d hd' =>
      actualS123_mean htr hnm hr1 hW hH hWH hU K hK (hd d hd').1 (J d) (hJ d hd') I hI
        (X d) (Y d) (hx d hd') (hy d hd'))
    _ = (D.card:ℝ)*typeIBound (W*H) U K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hnn

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators


theorem support_cutoff_attains {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (K : ℕ) (hK : W*H < (2:ℝ)^K) (F : ℝ → ℝ → ℝ)
    (hF : ∀ x y x' y', cutoffPoints htr hnm 0 0 hW hH x y =
      cutoffPoints htr hnm 0 0 hW hH x' y' → F x y = F x' y') :
    ∃ x y : ℝ, x≤W ∧ y≤H ∧ ∀ x' y', F x' y' ≤ F x y := by
  let M := (2:ℝ)^K
  have hM : 0<M := by dsimp [M]; positivity
  let u (i : ℕ) := (i:ℝ)/M*W
  let v (j : ℕ) := (j:ℝ)/M*H
  let B := (Finset.range (2^K+1)).product (Finset.range (2^K+1))
  have hn : B.Nonempty := ⟨(0,0),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩
  obtain ⟨ij,hij,hmax⟩ := Finset.exists_max_image B (fun p : ℕ×ℕ => F (u p.1) (v p.2)) hn
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have h1 : (ij.1:ℝ)≤M := by dsimp [M]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2 : (ij.2:ℝ)≤M := by dsimp [M]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨u ij.1,v ij.2,?_,?_,fun x y => ?_⟩
  · exact mul_le_of_le_one_left hW.le ((div_le_one hM).mpr h1)
  · exact mul_le_of_le_one_left hH.le ((div_le_one hM).mpr h2)
  obtain ⟨i,j,hi,hj,hpts⟩ := gold_mesh_cutoffs (L:=0) (V:=0) (X:=x) (Y:=y) htr hnm hW hH K hK
  have heq : cutoffPoints htr hnm 0 0 hW hH x y = cutoffPoints htr hnm 0 0 hW hH (u i) (v j) := by
    ext n
    simp only [cutoffPoints,Finset.mem_filter]
    have hui : σ r n ≤ u i ↔ (σ r n-0)/W ≤ i/(2:ℝ)^K := by
      unfold u M; rw [div_le_iff₀ hW,sub_zero]
    have hvj : σ s n ≤ v j ↔ (σ s n-0)/H ≤ j/(2:ℝ)^K := by
      unfold v M; rw [div_le_iff₀ hH,sub_zero]
    exact ⟨fun ⟨h,hh⟩ => ⟨h,(and_congr hui hvj).mpr ((hpts n h).mp hh)⟩,
      fun ⟨h,hh⟩ => ⟨h,(hpts n h).mpr ((and_congr hui hvj).mp hh)⟩⟩
  rw [hF x y _ _ heq]
  exact hmax (i,j) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)


theorem actualS123_max_moduli {r s W H U Q : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) (hU : 1≤U) (hQ : 1≤Q)
    (K : ℕ) (hK : W*H < (2:ℝ)^K) (D : Finset GZ)
    (hd : ∀ d∈D, d≠0 ∧ HinzVaughan.normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ)) (hJ : ∀ d∈D, ∀ χ∈J d, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A∈I,A≠⊥ ∧ HinzVaughan.normI A≤U) :
    let T (d : GZ) (χ : MulChar (GMod d) ℂ) (x y : ℝ) : ℂ :=
      actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
      actualS3 htr hnm hW hH I x y χ
    ∃ X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ,
      (∀ d χ x y, ‖T d χ x y‖ ≤ ‖T d χ (X d χ) (Y d χ)‖) ∧
      (∑ d ∈ D, charMean (J d) (fun χ => T d χ (X d χ) (Y d χ))) ≤
        (3*Q+1)*typeIBound (W*H) U K := by
  dsimp only
  have hm (d : GZ) (χ : MulChar (GMod d) ℂ) :=
    support_cutoff_attains htr hnm hW hH K hK (fun x y =>
      ‖actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
        actualS3 htr hnm hW hH I x y χ‖) (by
      intro x y x' y' he
      simp only [actualS1,actualS2,actualS3,idealCutoff,he])
  choose X Y hX hY hXY using hm
  refine ⟨X,Y,hXY,?_⟩
  exact actualS123_moduli htr hnm hr1 hW hH hWH hU hQ K hK D hd hdist J hJ I hI X Y
    (fun d _ χ _ => hX d χ) (fun d _ χ _ => hY d χ)


theorem actual_typeI_envelope {x U Q L F : ℝ} (hx : 1≤x) (hU : 1≤U) (hQ : 1≤Q)
    (hL : 1≤L) (hF : 1≤F) (D K : ℕ) (hxL : Real.log x≤L)
    (hUL : Real.log U≤(D:ℝ)*L) (hK : (K:ℝ)+1≤F*L) :
    (3*Q+1)*typeIBound x U K ≤
      (4*(2*(D:ℝ)*F+816*(D:ℝ)*F^2+204*(3+(D:ℝ))*F^2)) *
        (Q*Real.sqrt (x+1)*U^2*L^6) := by
  let R := Real.sqrt (x+1)
  let M := ((K:ℝ)+1)^2 * Real.sqrt (2500*x+1)
  have hR : 1≤R := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hM : M ≤ (F*L)^2*(51*R) := by
    have hs : Real.sqrt (2500*x+1) ≤ 51*R := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤2500*x+1)]
      dsimp [R]
      rw [Real.sq_sqrt (by positivity : 0≤x+1)]
      linarith
    exact mul_le_mul ((sq_le_sq₀ (by positivity) (by positivity)).mpr hK) hs
      (Real.sqrt_nonneg _) (by positivity)
  have hL0 : 0≤L := zero_le_one.trans hL
  have hF0 : 0≤F := zero_le_one.trans hF
  have hU0 : 0≤U := zero_le_one.trans hU
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hlx := Real.log_nonneg hx
  have hlU := Real.log_nonneg hU
  have hR0 := zero_le_one.trans hR
  have hK' : (K:ℝ)≤F*L := by linarith
  have hLc : 1≤L^2 := one_le_pow₀ hL
  have hU' : U+1≤2*U := by linarith
  have hU'' : 3*U+1≤4*U := by linarith
  have hUS : (1:ℝ)≤U := hU
  have h1 : (K:ℝ)*(U+1)*Real.log U ≤
      (2*(D:ℝ)*F)*(R*U^2*L^3) := by
    calc
      _ ≤ (F*L)*(2*U)*((D:ℝ)*L) := by gcongr
      _ = (2*(D:ℝ)*F)*(1*U*1*L^2) := by ring
      _ ≤ _ := by
        rw [pow_succ L 2,pow_two U]
        have ha : 1*U*1*L^2 ≤ R* (U*U)*(L^2*L) := by
          calc
            _ ≤ R*U*U*(L^2*L) := by
              gcongr
              simpa using mul_le_mul_of_nonneg_left hL (by positivity : 0≤L^2)
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_left ha (by positivity)
  have h2 : M*((3*U+1)^2*Real.log U) ≤
      (816*(D:ℝ)*F^2)*(R*U^2*L^3) := by
    calc
      _ ≤ ((F*L)^2*(51*R))*((4*U)^2*((D:ℝ)*L)) := by gcongr
      _ = _ := by ring
  have h3 : ((3*Real.log x+Real.log U)*M)*(3*U+1) ≤
      (204*(3+(D:ℝ))*F^2)*(R*U^2*L^3) := by
    have hh : 3*Real.log x+Real.log U ≤ (3+(D:ℝ))*L := by linarith
    calc
      _ ≤ (((3+(D:ℝ))*L)*((F*L)^2*(51*R)))*(4*U) := by gcongr
      _ = (204*(3+(D:ℝ))*F^2)*(R*(U*1)*L^3) := by ring
      _ ≤ _ := by rw [pow_two U]; gcongr
  let C := (2*(D:ℝ)*F+816*(D:ℝ)*F^2+204*(3+(D:ℝ))*F^2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hb : typeIBound x U K ≤ C*(R*U^2*L^3) := by
    have h := add_le_add (add_le_add h1 h2) h3
    unfold typeIBound
    change _ ≤ _ at h
    convert h using 1
    dsimp [C]; ring
  have hn : 0≤typeIBound x U K := by unfold typeIBound; positivity
  calc
    _ ≤ (4*Q)*(C*(R*U^2*L^3)) := mul_le_mul (by linarith) hb hn (by positivity)
    _ = (4*C)*(Q*R*U^2*L^3) := by ring
    _ ≤ _ := by gcongr; norm_num


theorem exists_all_small_ideals {r s U : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hU : 0<U) : ∃ I : Finset (Ideal GZ), ∀ A, A ∈ I ↔ A≠⊥ ∧ HinzVaughan.normI A≤U := by
  let S := {A : Ideal GZ | A≠⊥ ∧ HinzVaughan.normI A≤U}
  have h : S.Finite := by
    by_contra hh
    obtain ⟨I,hI,hc⟩ := Set.Infinite.exists_subset_card_eq hh (⌊3*U⌋₊+2)
    have hp := nonzero_ideal_count_le htr hnm hr1 hU I (fun A h => hI h)
    omega
  exact ⟨h.toFinset,fun A => Set.Finite.mem_toFinset _⟩


theorem genuine_primitive_ne_one {d : GZ} (hd : d≠0)
    (hN : 1 < Nat.card (GMod d)) {χ : MulChar (GMod d) ℂ}
    (hχ : GoldenGauss.PrimitiveOnCongruenceKernels χ) : χ≠1 := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Nontrivial (GMod d) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rwa [←Nat.card_eq_fintype_card])
  intro he
  obtain ⟨u,_,hu⟩ := hχ ⊤ top_ne_bot
  exact hu (he.symm ▸ MulChar.one_apply u.isUnit)


theorem actual_typeI_choose_range {x U Q : ℝ} (hx : 1≤x) (hU : 1≤U) (hQ : 1≤Q)
    (A B D : ℕ) (hB : 2*D+A+9≤B)
    (hU' : U≤(1+Real.log x)^D) (hQ' : Q≤Real.sqrt x/(1+Real.log x)^B) :
    ∃ K : ℕ, x<(2:ℝ)^K ∧
      (3*Q+1)*typeIBound x U K ≤
      (8*(2*(D:ℝ)*(3+1/Real.log 2)+816*(D:ℝ)*(3+1/Real.log 2)^2+
        204*(3+(D:ℝ))*(3+1/Real.log 2)^2))*x/(1+Real.log x)^(A+3) := by
  let L := 1+Real.log x
  let F := 3+1/Real.log 2
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hF : 1≤F := by
    have hp : 0≤1/Real.log 2 := by
      exact div_nonneg zero_le_one (Real.log_pos (by norm_num)).le
    dsimp [F]; linarith
  have hlU : Real.log U≤(D:ℝ)*L := by
    have hh := Real.log_le_log (zero_lt_one.trans_le hU) hU'
    change Real.log U ≤ Real.log (L^D) at hh
    rw [Real.log_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hL0).trans (by linarith)) (Nat.cast_nonneg _))
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx
  refine ⟨K,hK,?_⟩
  have he := actual_typeI_envelope hx hU hQ hL hF D K (by dsimp [L]; linarith) hlU hK'
  have hb := typeI_log_budget hx (zero_le_one.trans hQ) (zero_le_one.trans hU) hL hB hU' hQ'
  apply he.trans
  let C := 2*(D:ℝ)*F+816*(D:ℝ)*F^2+204*(3+(D:ℝ))*F^2
  have hC : 0≤4*C := by have := zero_le_one.trans hF; dsimp [C]; positivity
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by dsimp [C,F,L]; ring)


end Zsqrt3Chen.GoldenTypeI

end
