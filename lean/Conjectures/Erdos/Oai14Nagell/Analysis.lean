import Conjectures.Erdos.Oai14Nagell.Prelude
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases


namespace NagellFive

private theorem unit_power_dist {u : ℂ} (un : ‖u‖=1) (n : ℕ) :
    ‖u^n-1‖ ≤ (n:ℝ)*‖u-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : u^(n+1)-1=u*(u^n-1)+(u-1) := by ring
    rw [he]
    calc
      ‖u*(u^n-1)+(u-1)‖ ≤ ‖u*(u^n-1)‖+‖u-1‖ := norm_add_le _ _
      _ = ‖u^n-1‖+‖u-1‖ := by rw [norm_mul,un,one_mul]
      _ ≤ ((n+1:ℕ):ℝ)*‖u-1‖ := by push_cast; linarith

private theorem norm_four_add (a b c d : ℂ) :
    ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
  have h1 := norm_add_le a b
  have h2 := norm_add_le (a+b) c
  have h3 := norm_add_le (a+b+c) d
  linarith

private def geomFive (u : ℂ) : ℂ := 1+u+u^2+u^3+u^4

private theorem geom_center {u : ℂ} (un : ‖u‖=1) :
    ‖geomFive u-5*u^2‖ ≤ 6*‖u-1‖ := by
  have h2 := unit_power_dist un 2
  norm_num at h2
  have ha : ‖1-u^2‖ ≤ 2*‖u-1‖ := by simpa only [norm_sub_rev] using h2
  have hb : ‖u-u^2‖=‖u-1‖ := by
    rw [show u-u^2=u*(1-u) by ring,norm_mul,un,one_mul,norm_sub_rev]
  have hc : ‖u^3-u^2‖=‖u-1‖ := by
    rw [show u^3-u^2=u^2*(u-1) by ring,norm_mul,norm_pow,un,one_pow,one_mul]
  have hd : ‖u^4-u^2‖≤2*‖u-1‖ := by
    rw [show u^4-u^2=u^2*(u^2-1) by ring,norm_mul,norm_pow,un,one_pow,one_mul]
    exact h2
  have he : geomFive u-5*u^2 = (1-u^2)+(u-u^2)+(u^3-u^2)+(u^4-u^2) := by
    unfold geomFive
    ring
  rw [he]
  have hh := norm_four_add (1-u^2) (u-u^2) (u^3-u^2) (u^4-u^2)
  linarith

private theorem geom_tangent {u : ℂ} (un : ‖u‖=1) :
    ‖geomFive u-5‖ ≤ 10*‖u-1‖ := by
  have h1 := unit_power_dist un 1
  have h2 := unit_power_dist un 2
  have h3 := unit_power_dist un 3
  have h4 := unit_power_dist un 4
  norm_num at h1 h2 h3 h4
  have he : geomFive u-5 = (u-1)+(u^2-1)+(u^3-1)+(u^4-1) := by
    unfold geomFive
    ring
  rw [he]
  have hh := norm_four_add (u-1) (u^2-1) (u^3-1) (u^4-1)
  linarith

theorem near_fifth {x : ℝ} {u L : ℂ} (hx : 1024≤ x) (un : ‖u‖=1)
    (small : ‖u-1‖≤1/2)
    (first : ‖(x:ℂ)*(u^5-1)+L‖≤32/(x-1))
    (gap : ‖u^5-1‖≤8/(x-1)) :
    ‖(x:ℂ)*(u-1)+L/5‖≤1/20 := by
  have hx0 : 0≤ x := by linarith
  have hx1 : 0< x-1 := by linarith
  have hxn : x-1≠0 := ne_of_gt hx1
  have nd : 0≤‖u-1‖ := norm_nonneg _
  have hcen := geom_center un
  have htan := geom_tangent un
  have hn5 : ‖(5:ℂ)*u^2‖=5 := by simp [norm_mul,norm_pow,un]
  have htri := norm_sub_le (geomFive u) (geomFive u-5*u^2)
  rw [show geomFive u-(geomFive u-5*u^2)=5*u^2 by ring,hn5] at htri
  have hlo : 2≤‖geomFive u‖ := by linarith
  have hpoly : (u-1)*geomFive u=u^5-1 := by unfold geomFive;ring
  have hprod : ‖u-1‖*‖geomFive u‖≤8/(x-1) := by
    rw [← norm_mul,hpoly]
    exact gap
  have hd : ‖u-1‖≤4/(x-1) := by
    have hh := mul_le_mul_of_nonneg_left hlo nd
    have hc : 8/(x-1)=2*(4/(x-1)) := by ring
    rw [hc] at hprod
    linarith
  have hnX : ‖(x:ℂ)‖=x := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0]
  have hidentity :
      (5:ℂ)*((x:ℂ)*(u-1)+L/5) =
      ((x:ℂ)*(u^5-1)+L)+(x:ℂ)*(u-1)*(5-geomFive u) := by
    unfold geomFive
    ring
  have ht := norm_add_le ((x:ℂ)*(u^5-1)+L) ((x:ℂ)*(u-1)*(5-geomFive u))
  rw [← hidentity,norm_mul] at ht
  have hfiven : ‖(5:ℂ)‖=(5:ℝ) := by norm_num
  rw [hfiven] at ht
  have hnerr : ‖(x:ℂ)*(u-1)*(5-geomFive u)‖ =
      x*‖u-1‖*‖geomFive u-5‖ := by
    rw [norm_mul,norm_mul,hnX,norm_sub_rev (5:ℂ) (geomFive u)]
  rw [hnerr] at ht
  have herr := mul_le_mul_of_nonneg_left htan (mul_nonneg hx0 nd)
  have hmain : 5*‖(x:ℂ)*(u-1)+L/5‖ ≤ 32/(x-1)+10*x*‖u-1‖^2 := by
    nlinarith only [ht,first,herr]
  have hdnon : 0≤4/(x-1) := by positivity
  have hsq : ‖u-1‖^2≤(4/(x-1))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hdnon nd)]
  have hs := mul_le_mul_of_nonneg_left hsq (show 0≤10*x by positivity)
  have hcalc : 10*x*(4/(x-1))^2=160*x/(x-1)^2 := by rw [div_pow];ring
  rw [hcalc] at hs
  have hfrac : 32/(x-1)+160*x/(x-1)^2=(192*x-32)/(x-1)^2 := by
    field_simp [hxn]
    ring
  have hbound : (192*x-32)/(x-1)^2 ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hx1)).2
    nlinarith only [hx,sq_nonneg (x-1024)]
  rw [← hfrac] at hbound
  linarith

theorem near_any_root {ζ u : ℂ} (prim : IsPrimitiveRoot ζ 5) (un : ‖u‖=1)
    (gap : ‖u^5-1‖≤1/100) :
    ∃ j : ℕ, j<5 ∧ ‖u-ζ^j‖≤2/5 := by
  have hp := X_pow_sub_C_eq_prod prim (by decide : 0<5) (show (1:ℂ)^5=1 by norm_num)
  have he : u^5-1 = ∏ j ∈ Finset.range 5, (u-ζ^j) := by
    have hh := congrArg (Polynomial.eval u) hp
    simpa [Polynomial.eval_prod] using hh
  have hn := congrArg norm he
  rw [norm_prod] at hn
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  norm_num at h0 h1
  norm_num [Finset.prod_range_succ] at hn
  have hh : (2/5:ℝ)^5 <
      ‖u-1‖*‖u-ζ‖*‖u-ζ^2‖*‖u-ζ^3‖*‖u-ζ^4‖ := by
    calc
      (2/5:ℝ)^5 = (2/5)*(2/5)*(2/5)*(2/5)*(2/5) := by ring
      _ < ‖u-1‖*‖u-ζ‖*‖u-ζ^2‖*‖u-ζ^3‖*‖u-ζ^4‖ := by gcongr
  norm_num at hh
  nlinarith only [hh,hn,gap]

end NagellFive



namespace NagellFive
open scoped ComplexConjugate

noncomputable def ratio (x : ℝ) (z : ℂ) : ℂ := ((x:ℂ)-z)/((x:ℂ)-conj z)
def lin (z : ℂ) : ℂ := (z-conj z)+2*(z^2-conj (z^2))
def mid (z : ℂ) : ℂ := -(z-conj z)+3*(z^2-conj (z^2))

private theorem ratio_denom {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    x-1≤‖(x:ℂ)-conj z‖ := by
  have h := norm_sub_norm_le (x:ℂ) (conj z)
  have xn : ‖(x:ℂ)‖=x := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤ x)]
  simpa only [xn,Complex.norm_conj,hz] using h

private theorem small_div {x a b : ℝ} (hx : 1024≤ x) (ha : a≤2) (hb : x-1≤ b) :
    a/b≤2/(x-1) := by
  have hp : 0< x-1 := by linarith
  apply (div_le_iff₀ (by linarith : 0< b)).2
  have hh := mul_le_mul_of_nonneg_left hb (show 0≤2/(x-1) by positivity)
  have he : (2/(x-1))*(x-1)=2 := div_mul_cancel₀ _ (ne_of_gt hp)
  rw [he] at hh
  linarith

theorem ratio_norm {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    ‖ratio x z‖=1 := by
  have hd := ratio_denom hx hz
  have hp : 0<‖(x:ℂ)-conj z‖ := by linarith
  have hc : ‖(x:ℂ)-z‖=‖(x:ℂ)-conj z‖ := by
    simpa using (Complex.norm_conj ((x:ℂ)-z)).symm
  unfold ratio
  rw [norm_div,hc,div_self (ne_of_gt hp)]

theorem ratio_gap {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    ‖ratio x z-1‖≤2/(x-1) := by
  have hd := ratio_denom hx hz
  have hp : 0<‖(x:ℂ)-conj z‖ := by linarith
  have hn : (x:ℂ)-conj z≠0 := norm_pos_iff.mp hp
  have he : ratio x z-1 = -(z-conj z)/((x:ℂ)-conj z) := by
    unfold ratio
    field_simp [hn]
    ring
  rw [he,norm_div,norm_neg]
  apply small_div hx ?_ hd
  have hh := norm_sub_le z (conj z)
  norm_num [hz] at hh
  exact hh

private theorem ratio_first {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    ‖(x:ℂ)*(ratio x z-1)+(z-conj z)‖≤2/(x-1) := by
  have hd := ratio_denom hx hz
  have hp : 0<‖(x:ℂ)-conj z‖ := by linarith
  have hn : (x:ℂ)-conj z≠0 := norm_pos_iff.mp hp
  have he : (x:ℂ)*(ratio x z-1)+(z-conj z) =
      -(conj z)*(z-conj z)/((x:ℂ)-conj z) := by
    unfold ratio
    field_simp [hn]
    ring
  rw [he,norm_div,norm_mul,norm_neg,Complex.norm_conj,hz,one_mul]
  apply small_div hx ?_ hd
  have hh := norm_sub_le z (conj z)
  norm_num [hz] at hh
  exact hh

private def UnitJet (x k : ℝ) (r d : ℂ) : Prop :=
  ‖r‖=1 ∧ ‖d‖≤2*k ∧ ‖r-1‖≤2*k/(x-1) ∧
    ‖(x:ℂ)*(r-1)+d‖≤2*k^2/(x-1)

private theorem ratio_jet {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    UnitJet x 1 (ratio x z) (z-conj z) := by
  refine ⟨ratio_norm hx hz,?_,?_,?_⟩
  · have hh := norm_sub_le z (conj z)
    norm_num [hz] at hh
    simpa only [mul_one] using hh
  · simpa using ratio_gap hx hz
  · simpa using ratio_first hx hz

private theorem jet_mul {x k l : ℝ} {r s d e : ℂ}
    (hx : 1024≤ x) (hr : UnitJet x k r d) (hs : UnitJet x l s e) :
    UnitJet x (k+l) (r*s) (d+e) := by
  obtain ⟨rn,dn,rg,re⟩ := hr
  obtain ⟨sn,en,sg,se⟩ := hs
  have hk : 0≤ k := by linarith [norm_nonneg d]
  have hl : 0≤ l := by linarith [norm_nonneg e]
  have hx1 : 0< x-1 := by linarith
  refine ⟨by rw [norm_mul,rn,sn,one_mul],?_,?_,?_⟩
  · have ht := norm_add_le d e
    linarith
  · have heq : r*s-1=r*(s-1)+(r-1) := by ring
    rw [heq]
    have ht := norm_add_le (r*(s-1)) (r-1)
    rw [norm_mul,rn,one_mul] at ht
    calc
      ‖r*(s-1)+(r-1)‖ ≤ ‖s-1‖+‖r-1‖ := ht
      _ ≤ 2*l/(x-1)+2*k/(x-1) := add_le_add sg rg
      _ = 2*(k+l)/(x-1) := by ring
  · have heq : (x:ℂ)*(r*s-1)+(d+e) =
      (s*((x:ℂ)*(r-1)+d)+((x:ℂ)*(s-1)+e))+(1-s)*d := by ring
    rw [heq]
    have ht1 := norm_add_le (s*((x:ℂ)*(r-1)+d)) ((x:ℂ)*(s-1)+e)
    have ht2 := norm_add_le (s*((x:ℂ)*(r-1)+d)+((x:ℂ)*(s-1)+e)) ((1-s)*d)
    rw [norm_mul,sn,one_mul] at ht1
    rw [norm_mul,norm_sub_rev] at ht2
    have hp := mul_le_mul sg dn (norm_nonneg d) (show 0≤2*l/(x-1) by positivity)
    calc
      ‖s*((x:ℂ)*(r-1)+d)+((x:ℂ)*(s-1)+e)+(1-s)*d‖
          ≤ 2*k^2/(x-1)+2*l^2/(x-1)+(2*l/(x-1))*(2*k) := by linarith
      _ = 2*(k+l)^2/(x-1) := by ring

theorem ratio_linear {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    let a := ratio x z*(ratio x (z^2))^2
    ‖a-1‖≤8/(x-1) ∧ ‖(x:ℂ)*(a-1)+lin z‖≤32/(x-1) := by
  have h1 := ratio_jet hx hz
  have h2 := ratio_jet hx (show ‖z^2‖=1 by rw [norm_pow,hz,one_pow])
  have h := jet_mul hx h1 (jet_mul hx h2 h2)
  have he : (z-conj z)+((z^2-conj (z^2))+(z^2-conj (z^2)))=lin z := by unfold lin;ring
  rw [he,← sq] at h
  norm_num [UnitJet] at h
  dsimp only
  have hp : 0< x-1 := by linarith
  constructor
  · have hd : 6/(x-1)≤8/(x-1) := (div_le_div_iff_of_pos_right hp).2 (by norm_num)
    exact h.2.2.1.trans hd
  · have hd : 18/(x-1)≤32/(x-1) := (div_le_div_iff_of_pos_right hp).2 (by norm_num)
    exact h.2.2.2.trans hd

theorem ratio_middle {x : ℝ} {z : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1) :
    let a := ratio x (conj z)*(ratio x (z^2))^3
    ‖a-1‖≤8/(x-1) ∧ ‖(x:ℂ)*(a-1)+mid z‖≤32/(x-1) := by
  have h1 := ratio_jet hx (show ‖conj z‖=1 by rw [Complex.norm_conj,hz])
  have h2 := ratio_jet hx (show ‖z^2‖=1 by rw [norm_pow,hz,one_pow])
  have h := jet_mul hx h1 (jet_mul hx h2 (jet_mul hx h2 h2))
  have he : (conj z-conj (conj z))+
      ((z^2-conj (z^2))+((z^2-conj (z^2))+(z^2-conj (z^2))))=mid z := by
    simp [mid]
    ring
  have hp : ratio x (conj z)*(ratio x (z^2)*(ratio x (z^2)*ratio x (z^2))) =
      ratio x (conj z)*(ratio x (z^2))^3 := by ring
  rw [he,hp] at h
  norm_num [UnitJet] at h
  exact ⟨h.2.2.1,h.2.2.2⟩

end NagellFive



namespace NagellFive
open scoped ComplexConjugate

theorem sum_rigidity {u η w : ℂ} (hu : ‖u‖=1) (hη : ‖η‖=1) (hw : ‖w‖=1)
    (ne : η≠ -1) (h : u+η*w=1+η) : u*w=1 := by
  have hu1 : u*conj u=1 := by rw [Complex.mul_conj',hu];norm_num
  have hη1 : η*conj η=1 := by rw [Complex.mul_conj',hη];norm_num
  have hw1 : w*conj w=1 := by rw [Complex.mul_conj',hw];norm_num
  have hc := congrArg conj h
  simp only [map_add,map_mul,map_one] at hc
  have ht : (1+η)*(u*w-1)=0 := by
    linear_combination h - η*u*w*hc + η*w*hu1 + u*(η*conj η)*hw1 + (u-u*w)*hη1
  have hn : 1+η≠0 := by
    intro hz
    apply ne
    linear_combination hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)

end NagellFive



namespace NagellFive
open scoped ComplexConjugate

private theorem fifth_data {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    ‖z‖=1 ∧ conj z=z^4 ∧ conj (z^2)=z^3 ∧
      1+z+z^2+z^3+z^4=0 := by
  have hn : ‖z‖=1 := Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one (by decide)
  have hz : z≠0 := by intro h;rw [h,norm_zero] at hn;norm_num at hn
  have hc : conj z=z^4 := by
    apply mul_left_cancel₀ hz
    calc
      z*conj z=1 := by rw [Complex.mul_conj',hn];norm_num
      _ = z*z^4 := by convert hp.pow_eq_one.symm using 1 <;> ring
  have hc2 : conj (z^2)=z^3 := by
    rw [map_pow,hc,← pow_mul]
    norm_num
    calc
      z^8=z^5*z^3 := by ring
      _ = z^3 := by rw [hp.pow_eq_one];ring
  have hs := hp.geom_sum_eq_zero (by decide : 1<5)
  norm_num [Finset.sum_range_succ] at hs
  exact ⟨hn,hc,hc2,hs⟩

private theorem H1 {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    lin z+z*mid z= -5*z^4 := by
  obtain ⟨_,hc,hc2,hs⟩ := fifth_data hp
  unfold lin mid
  rw [hc,hc2]
  linear_combination z*hs

private theorem H2 {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    lin z+z^2*mid z= -5*(1+z^3) := by
  obtain ⟨_,hc,hc2,hs⟩ := fifth_data hp
  unfold lin mid
  rw [hc,hc2]
  linear_combination (z^2-4*z+5)*hs

private theorem H3 {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    lin z+z^3*mid z= 5*(1+z^2) := by
  obtain ⟨_,hc,hc2,hs⟩ := fifth_data hp
  unfold lin mid
  rw [hc,hc2]
  linear_combination (z^3-4*z^2+6*z-5)*hs

private theorem H4 {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    lin z+z^4*mid z= 5*z := by
  obtain ⟨_,hc,hc2,hs⟩ := fifth_data hp
  unfold lin mid
  rw [hc,hc2]
  linear_combination (z^4-4*z^3+6*z^2-4*z)*hs

private theorem norm_pair {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    ‖1+z‖^2+‖1+z^2‖^2=3 := by
  obtain ⟨_,hc,hc2,hs⟩ := fifth_data hp
  have he : (((‖1+z‖^2+‖1+z^2‖^2):ℝ):ℂ)=3 := by
    push_cast
    rw [← Complex.mul_conj',← Complex.mul_conj']
    simp only [map_add,map_one,hc,hc2]
    linear_combination hs+2*hp.pow_eq_one
  exact_mod_cast he

private theorem norm_conj_pairs {z : ℂ} (hp : IsPrimitiveRoot z 5) :
    ‖1+z^3‖=‖1+z^2‖ ∧ ‖1+z^4‖=‖1+z‖ := by
  obtain ⟨_,hc,hc2,_⟩ := fifth_data hp
  constructor
  · have he : 1+z^3=conj (1+z^2) := by rw [map_add,map_one,hc2]
    rw [he,Complex.norm_conj]
  · have he : 1+z^4=conj (1+z) := by rw [map_add,map_one,hc]
    rw [he,Complex.norm_conj]

theorem norm_table {ζ η : ℂ} (prim : IsPrimitiveRoot ζ 5) (hη : IsPrimitiveRoot η 5) :
    (‖lin ζ+η*mid ζ‖/5)^2+
      (‖lin (ζ^2)+η^2*mid (ζ^2)‖/5)^2≤3 := by
  have hp2 := prim.pow_of_coprime 2 (by decide)
  have hn := (fifth_data prim).1
  have hn2 := (fifth_data hp2).1
  have hs := norm_pair prim
  have hc := norm_conj_pairs prim
  obtain ⟨k,hk,he⟩ := prim.eq_pow_of_pow_eq_one hη.pow_eq_one
  have hk0 : k≠0 := by
    intro h
    rw [h,pow_zero] at he
    exact hη.ne_one (by decide : 1<5) he.symm
  rw [← he]
  have hp : (ζ^k)^2=(ζ^2)^k := by rw [← pow_mul,← pow_mul];congr 1;omega
  rw [hp]
  have hkpos : 1≤ k := by omega
  interval_cases k
  · simp only [pow_one]
    rw [H1 prim,H1 hp2]
    norm_num [norm_mul,norm_pow,hn,hn2]
  · rw [H2 prim,H2 hp2]
    have h6 : (ζ^2)^3=ζ := by
      calc
        (ζ^2)^3=ζ^5*ζ := by ring
        _ = ζ := by rw [prim.pow_eq_one];ring
    rw [h6]
    norm_num [norm_mul]
    rw [hc.1]
    nlinarith only [hs]
  · rw [H3 prim,H3 hp2]
    have h4 : (ζ^2)^2=ζ^4 := by ring
    rw [h4]
    norm_num [norm_mul]
    rw [hc.2]
    nlinarith only [hs]
  · rw [H4 prim,H4 hp2]
    norm_num [norm_mul,norm_pow,hn,hn2]

theorem swap_norm {ζ η : ℂ} (un : ‖η‖=1) :
    ‖η*lin ζ+mid ζ‖=‖lin ζ+η*mid ζ‖ := by
  have htwo : conj (2:ℂ)=2 := by
    calc
      conj (2:ℂ)=conj (1+1) := by congr 1 <;> ring
      _ = 2 := by rw [map_add,map_one];ring
  have hthree : conj (3:ℂ)=3 := by
    calc
      conj (3:ℂ)=conj (1+1+1) := by congr 1 <;> ring
      _ = 3 := by rw [map_add,map_add,map_one];ring
  have hl : conj (lin ζ)= -(lin ζ) := by simp [lin,htwo];ring
  have hm : conj (mid ζ)= -(mid ζ) := by simp [mid,hthree];ring
  have hu : η*conj η=1 := by rw [Complex.mul_conj',un];norm_num
  have he : η*lin ζ+mid ζ= -η*conj (lin ζ+η*mid ζ) := by
    rw [map_add,map_mul,hl,hm]
    linear_combination -(mid ζ)*hu
  rw [he,norm_mul,norm_neg,un,one_mul,Complex.norm_conj]

end NagellFive
