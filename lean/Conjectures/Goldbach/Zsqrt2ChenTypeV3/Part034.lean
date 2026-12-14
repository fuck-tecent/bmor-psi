import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part033
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part030
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part007
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part014
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part015
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part027

section
namespace RootTwoDot.HinzSwitch
open MeasureTheory Set
open scoped Classical BigOperators Interval Topology

set_option maxHeartbeats 900000 in
noncomputable def angleTent (P c t : ℝ) : ℝ := Real.exp (-(2*P)*|t-c|)

set_option maxHeartbeats 900000 in
theorem integral_angleTent {P : ℝ} (hP : 0<P) (c : ℝ) :
    Integrable (angleTent P c) ∧ (∫ t : ℝ,angleTent P c t)=1/P := by
  let L := fun t : ℝ => Real.exp (-(2*P)*c)*Real.exp (2*P*t)
  let U := fun t : ℝ => Real.exp (2*P*c)*Real.exp (-(2*P)*t)
  have hL (t : ℝ) (ht : t∈Iic c) : angleTent P c t=L t := by
    unfold angleTent L
    rw [abs_of_nonpos (sub_nonpos.mpr ht),←Real.exp_add]
    congr 1
    ring
  have hU (t : ℝ) (ht : t∈Ioi c) : angleTent P c t=U t := by
    unfold angleTent U
    rw [abs_of_nonneg (sub_nonneg.mpr ht.le),←Real.exp_add]
    congr 1
    ring
  have hP2 : 0<2*P := by positivity
  have hLi : IntegrableOn L (Iic c) := (integrableOn_exp_mul_Iic hP2 c).const_mul _
  have hUi : IntegrableOn U (Ioi c) := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hP2) c).const_mul _
  have hLi' := hLi.congr_fun (fun t ht=> (hL t ht).symm) measurableSet_Iic
  have hUi' := hUi.congr_fun (fun t ht=> (hU t ht).symm) measurableSet_Ioi
  have hAll : Integrable (angleTent P c) := by
    rw [←integrableOn_univ,←Iic_union_Ioi (a:=c)]
    exact hLi'.union hUi'
  refine ⟨hAll,?_⟩
  rw [←integral_add_compl (s:=Iic c) measurableSet_Iic hAll,compl_Iic]
  rw [setIntegral_congr_fun measurableSet_Iic hL,setIntegral_congr_fun measurableSet_Ioi hU]
  dsimp only [L,U]
  rw [integral_const_mul,integral_const_mul,integral_exp_mul_Iic hP2,
    integral_exp_mul_Ioi (neg_neg_of_pos hP2)]
  rw [show -(2*P)*c=-(2*P*c) by ring,neg_div_neg_eq]
  rw [←mul_div_assoc,←mul_div_assoc,←Real.exp_add,←Real.exp_add]
  simp only [neg_add_cancel,add_neg_cancel,Real.exp_zero]
  field_simp [hP.ne']
  norm_num

set_option maxHeartbeats 900000 in
theorem angleTent_mesh_upper {P d : ℝ} (hP : 0<P) (hd : 0<d) (c : ℝ) (S : Finset ℤ) :
    d*(∑ j∈S,angleTent P c ((j:ℝ)*d))≤Real.exp (2*P*d)/P := by
  let g := angleTent P c
  let A (j : ℤ) := Ioc ((j:ℝ)*d) (((j:ℝ)+1)*d)
  have hI := integral_angleTent hP c
  have hInt (j : ℤ) : (∫ t in (j:ℝ)*d..((j:ℝ)+1)*d,g t)=∫ t in A j,g t := by
    rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by linarith) hd.le)]
  have hpt (j : ℤ) (t : ℝ) (ht : t∈Icc ((j:ℝ)*d) (((j:ℝ)+1)*d)) :
      g ((j:ℝ)*d)≤Real.exp (2*P*d)*g t := by
    have hh := abs_sub_abs_le_abs_sub (t-c) ((j:ℝ)*d-c)
    have he : |t-c|≤|((j:ℝ)*d)-c|+d := by
      rw [show t-c-((j:ℝ)*d-c)=t-(j:ℝ)*d by ring,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
      linarith [ht.2]
    dsimp only [g,angleTent]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0≤2*P)]
  have hPair : Set.Pairwise (↑S) (fun i j => Disjoint (A i) (A j)) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro t ht ht'
    change (i:ℝ)*d<t ∧ t≤((i:ℝ)+1)*d at ht
    change (j:ℝ)*d<t ∧ t≤((j:ℝ)+1)*d at ht'
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (i:ℝ)+1≤ j := by exact_mod_cast (show i+1≤ j by omega)
      exact (not_lt_of_ge (ht.2.trans (mul_le_mul_of_nonneg_right hh hd.le))) ht'.1
    · have hh : (j:ℝ)+1≤ i := by exact_mod_cast (show j+1≤ i by omega)
      exact (not_lt_of_ge (ht'.2.trans (mul_le_mul_of_nonneg_right hh hd.le))) ht.1
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j∈S,Real.exp (2*P*d)*(∫ t in A j,g t) := by
      refine Finset.sum_le_sum (fun j _=>?_ )
      rw [←hInt,←intervalIntegral.integral_const_mul]
      have hc : Continuous g := by unfold g angleTent; fun_prop
      have he := intervalIntegral.integral_mono_on (μ:=volume)
        (mul_le_mul_of_nonneg_right (show (j:ℝ)≤(j:ℝ)+1 by linarith) hd.le)
        (continuous_const.intervalIntegrable _ _) ((hc.const_mul _).intervalIntegrable _ _)
        (hpt j)
      rw [intervalIntegral.integral_const,show ((j:ℝ)+1)*d-(j:ℝ)*d=d by ring,smul_eq_mul] at he
      exact he
    _ = Real.exp (2*P*d)*(∫ t in ⋃ j∈S,A j,g t) := by
      rw [←Finset.mul_sum,integral_biUnion_finset S (fun _ _=>measurableSet_Ioc) hPair
        (fun _ _=>hI.1.integrableOn)]
    _ ≤ _ := by
      rw [div_eq_mul_inv,←one_div P,←hI.2]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hI.1
        (Filter.Eventually.of_forall (fun _=>Real.exp_nonneg _))) (Real.exp_nonneg _)

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators

theorem angularLambdaClosed_mono {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (l u : ℝ) {y Y : ℝ} (hy : 0≤y) (hyY : y≤Y) :
    angularLambdaClosed ht hn hr l u y≤angularLambdaClosed ht hn hr l u Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _=>by
    unfold lambdaI
    split_ifs with h
    · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
    · exact le_rfl)
  intro q hq
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
  obtain ⟨h₀,hN⟩ := (mem_bounded hy).mp h₁
  exact Finset.mem_filter.mpr ⟨(mem_bounded (hy.trans hyY)).mpr ⟨h₀,hN.trans hyY⟩,h₂⟩




theorem uniform_closed_grid_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {η : ℝ} (hη : 0<η) (n : ℕ) (hn2 : 2≤n) :
    ∃ C : ℝ, 0≤C ∧ ∀ i : Fin n, ∀ y≥0,

      angularLambdaClosed ht hn hr ((i:ℕ)/(n:ℝ)) ((((i:ℕ):ℝ)+1)/(n:ℝ)) y≤
        (1+η)*((n:ℝ)⁻¹)*y+C := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  let L (i : Fin n) : ℝ := (i:ℕ)/(n:ℝ)
  let U (i : Fin n) : ℝ := (((i:ℕ):ℝ)+1)/(n:ℝ)
  let d := (n:ℝ)⁻¹
  have hd : 0<d := inv_pos.mpr hn0
  have hdiff (i : Fin n) : U i-L i=d := by dsimp [L,U,d]; field_simp; ring
  have he (i : Fin n) : ∃ T : ℝ, ∀ y≥T,
      angularLambdaClosed ht hn hr (L i) (U i) y≤(1+η)*d*y := by
    obtain ⟨T,h⟩ := Filter.eventually_atTop.1 (angularLambda_closed_upper ht hn hr
      (show L i≤U i by linarith [hdiff i]) (show U i-L i<1 by rw [hdiff]; exact inv_lt_one_of_one_lt₀ hn1)
      (mul_pos hη hd))
    refine ⟨T,fun y hy=>?_⟩
    have hh := h y hy
    rw [hdiff] at hh
    convert hh using 1; ring
  choose T hT using he
  let C : ℝ := ∑ i : Fin n,angularLambdaClosed ht hn hr (L i) (U i) (max 0 (T i))
  have hC (i : Fin n) : 0≤angularLambdaClosed ht hn hr (L i) (U i) (max 0 (T i)) :=
    Finset.sum_nonneg (fun q _=>by
      unfold lambdaI
      split_ifs with h
      · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
      · exact le_rfl)
  have hC0 : 0≤C := Finset.sum_nonneg (fun i _=>hC i)
  refine ⟨C,hC0,?_⟩
  intro i y hy
  change angularLambdaClosed ht hn hr (L i) (U i) y≤(1+η)*d*y + C
  by_cases h : T i≤y
  · exact (hT i y h).trans (le_add_of_nonneg_right hC0)
  · have hmax := (le_of_not_ge h).trans (le_max_right 0 (T i))
    exact ((angularLambdaClosed_mono ht hn hr (L i) (U i) hy hmax).trans
      (Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i))).trans
      (le_add_of_nonneg_left (by positivity))

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiAngle HinzMitsuiModes HinzMitsuiPolar
open scoped Classical BigOperators Topology
open Set Filter

set_option maxHeartbeats 1200000 in
private theorem angleGrid_division (n : ℕ) (hn : 0<n) (b : ℤ) :
    ∃ j : ℤ, ∃ i : Fin n, (b:ℝ)/(n:ℝ)=(j:ℝ)+(i:ℕ)/(n:ℝ) := by
  let N : ℤ := n
  let j := b/N
  let k := b % N
  have hN : 0<N := by dsimp only [N]; exact_mod_cast hn
  have hk : 0≤k := Int.emod_nonneg b hN.ne'
  have hk' : k<N := Int.emod_lt_of_pos b hN
  have hkn : k.toNat<n := by
    have he : (k.toNat:ℤ)<(n:ℤ) := by rw [Int.toNat_of_nonneg hk]; exact hk'
    exact_mod_cast he
  let i : Fin n := ⟨k.toNat,hkn⟩
  have hEq : b=j*N+k := by
    simpa only [j,k,mul_comm (b/N) N] using (Int.mul_ediv_add_emod b N).symm
  have hEq' : (b:ℝ)=(j:ℝ)*(n:ℝ)+(i:ℕ) := by
    have hZ : b=j*(n:ℤ)+(i:ℕ) := by
      change b=j*N+(k.toNat:ℤ)
      rw [Int.toNat_of_nonneg hk]
      exact hEq
    exact_mod_cast hZ
  have hn0 : (n:ℝ)≠0 := by positivity
  refine ⟨j,i,?_⟩
  rw [hEq',add_div,mul_div_cancel_right₀ _ hn0]

set_option maxHeartbeats 1200000 in
theorem lambda_box_mesh_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {η : ℝ} (hη : 0<η) (n : ℕ) (hn2 : 2≤n) :
    ∃ C : ℝ, 0≤C ∧ ∀ {W H : ℝ} (hW : 0<W) (hH : 0<H), 1≤W*H →
      let P := Real.log (r^2)
      let d := (n:ℝ)⁻¹
      lambdaStrictBox ht hn hW hH ≤ ((1+η)*Real.exp (4*P*d)/P)*(W*H) +
        C*((n:ℝ)*Real.log (W*H)/P+2) := by
  obtain ⟨C,hC,hGrid⟩ := uniform_closed_grid_bound ht hn hr hη n hn2
  refine ⟨C,hC,?_⟩
  intro W H hW hH hY
  let P := Real.log (r^2)
  let d := (n:ℝ)⁻¹
  let c := Real.log (W/H)/(2*P)
  let Y := W*H
  let B := strictBox ht hn hW hH
  let f (β : GZ) := ⌊(n:ℝ)*rawAngle r s β⌋
  let S := B.image f
  let g := angleTent P c
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn0' : 0<n := by omega
  have hd : 0<d := inv_pos.mpr hn0
  have hP : 0<P := Real.log_pos (by nlinarith)
  have hY0 : 0<Y := mul_pos hW hH
  have hL (β : GZ) (hβ : β∈B) : |rawAngle r s β-c|≤Real.log Y/(2*P) := by
    obtain ⟨hβr,hβW,hβs,hβH⟩ := (mem_strictBox ht hn hW hH).mp hβ
    have hβ0 : β≠0 := by rintro rfl; simp [σ] at hβr
    have hN := normI_ge_one (prin_ne hβ0)
    rw [norm_prin ht hn hβr.le hβs.le] at hN
    have h := (rectangle_iff_norm_cap hr hW hH ⟨hβr,hβs⟩).mp ⟨hβW.le,hβH.le⟩
    rw [boxCap_tent hP hW hH] at h
    have hh := Real.log_le_log zero_lt_one (hN.trans h)
    rw [Real.log_one,Real.log_mul hY0.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    apply (le_div_iff₀ (by positivity : 0<2*P)).mpr
    linarith only [hh]
  have hCard : (S.card:ℝ)≤(n:ℝ)*Real.log Y/P+2 := by
    let a := (n:ℝ)*(c-Real.log Y/(2*P))
    let b := (n:ℝ)*(c+Real.log Y/(2*P))
    have hab : a≤b := mul_le_mul_of_nonneg_left
      (show c-Real.log Y/(2*P)≤c+Real.log Y/(2*P) by
        linarith [div_nonneg (Real.log_nonneg hY) (show 0≤2*P by positivity)]) hn0.le
    have hp : S⊆Finset.Icc ⌊a⌋ ⌊b⌋ := by
      intro j hj
      obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hL β hβ)
      apply Finset.mem_Icc.mpr
      exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn0.le),
        Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn0.le)⟩
    have hcc : ((Finset.Icc ⌊a⌋ ⌊b⌋).card:ℝ)=(⌊b⌋:ℝ)+1-(⌊a⌋:ℝ) := by
      exact_mod_cast Int.card_Icc_of_le ⌊a⌋ ⌊b⌋ ((Int.floor_mono hab).trans (by omega))
    calc
      _ ≤ ((Finset.Icc ⌊a⌋ ⌊b⌋).card:ℝ) := by exact_mod_cast Finset.card_le_card hp
      _ = _ := hcc
      _ ≤ b-a+2 := by linarith [Int.floor_le b,Int.lt_floor_add_one a]
      _ = _ := by dsimp [a,b]; field_simp [hP.ne']; ring
  have hEach (b : ℤ) :
      (∑ β∈B with f β=b,lambdaI (prin β))≤
        (1+η)*d*(Y*Real.exp (2*P*d)*g ((b:ℝ)*d))+C := by
    obtain ⟨j,i,he⟩ := angleGrid_division n hn0' b
    let l := (i:ℕ)/(n:ℝ)
    let u := (((i:ℕ):ℝ)+1)/(n:ℝ)
    have hl : 0≤l := by dsimp [l]; positivity
    have hu : u≤1 := (div_le_one hn0).mpr (by exact_mod_cast (show (i:ℕ)+1≤n from i.isLt))
    have hu_l : u-l=d := by dsimp [l,u,d]; field_simp [hn0.ne']; ring
    have he₁ : (b:ℝ)*d=(j:ℝ)+l := by simpa only [d,l,div_eq_mul_inv] using he
    have pair : B.filter (fun β => f β=b) = angleCellElements ht hn hW hH j l u := by
      ext β
      rw [angleCellElements,Finset.mem_filter,Finset.mem_filter]
      change (β∈B ∧ f β=b) ↔ (β∈B ∧ rawAngle r s β∈Ico ((j:ℝ)+l) ((j:ℝ)+u))
      refine and_congr_right (fun _ => ?_)
      change ⌊(n:ℝ)*rawAngle r s β⌋=b ↔ rawAngle r s β∈Ico ((j:ℝ)+l) ((j:ℝ)+u)
      rw [Int.floor_eq_iff,mem_Ico,
        show (j:ℝ)+l=(b:ℝ)/(n:ℝ) from he.symm,
        show (j:ℝ)+u=((b:ℝ)+1)/(n:ℝ) by
          have hU : u=l+d := by linarith only [hu_l]
          rw [hU,←add_assoc,←he,add_div,one_div]]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨(div_le_iff₀ hn0).mpr (by linarith only [h₁]),
          (lt_div_iff₀ hn0).mpr (by linarith only [h₂])⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨by linarith only [(div_le_iff₀ hn0).mp h₁],by linarith only [(lt_div_iff₀ hn0).mp h₂]⟩
    have h := angleCellElements_norm_cap ht hn hr hW hH j hl hu
    dsimp only at h
    rw [hu_l,←he₁] at h
    let y := Y*Real.exp (2*P*d)*g ((b:ℝ)*d)
    have hy : 0≤y := by dsimp [y,g,angleTent]; positivity
    rw [pair]
    exact h.trans (hGrid i y hy)
  have hsum : (∑ b∈S,∑ β∈B with f β=b,lambdaI (prin β))=lambdaStrictBox ht hn hW hH :=
    Finset.sum_fiberwise_of_maps_to (fun β hβ => Finset.mem_image_of_mem _ hβ) _
  change _≤ ((1+η)*Real.exp (4*P*d)/P)*Y+C*((n:ℝ)*Real.log Y/P+2)
  rw [←hsum]
  calc
    _ ≤ ∑ b∈S,((1+η)*d*(Y*Real.exp (2*P*d)*g ((b:ℝ)*d))+C) := Finset.sum_le_sum (fun b _ => hEach b)
    _ = (1+η)*Y*Real.exp (2*P*d)*(d*(∑ b∈S,g ((b:ℝ)*d)))+C*S.card := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hg' : (∑ b∈S,(1+η)*d*(Y*Real.exp (2*P*d)*g ((b:ℝ)*d))) =
          ((1+η)*d*(Y*Real.exp (2*P*d)))*(∑ b∈S,g ((b:ℝ)*d)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _=>by ring)
      rw [hg']
      ring
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left (angleTent_mesh_upper hP hd c S)
        (show 0≤(1+η)*Y*Real.exp (2*P*d) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hCard hC
      have hEq : (1+η)*Y*Real.exp (2*P*d)*(Real.exp (2*P*d)/P)=((1+η)*Real.exp (4*P*d)/P)*Y := by
        rw [show 4*P*d=2*P*d+2*P*d by ring,Real.exp_add]
        ring
      rw [hEq] at h₁
      exact add_le_add h₁ h₂




set_option maxHeartbeats 1200000 in
theorem lambda_box_eventually_upper {r s ε : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hε : 0<ε) :
    ∃ X : ℝ, 1≤X ∧ ∀ {W H : ℝ} (hW : 0<W) (hH : 0<H), X≤W*H →
      lambdaStrictBox ht hn hW hH≤(1/Real.log (r^2)+ε)*(W*H) := by
  let P := Real.log (r^2)
  have hP : 0<P := Real.log_pos (by nlinarith)
  let A := 1+ε*P/4
  have hA : 1<A := by dsimp [A]; nlinarith [mul_pos hε hP]
  have hLA := Real.log_pos hA
  obtain ⟨n,hngt⟩ := exists_nat_gt (max 2 (4*P/Real.log A))
  have hn2 : 2≤n := by
    have h := (le_max_left (2:ℝ) (4*P/Real.log A)).trans_lt hngt
    exact_mod_cast h.le
  have hnP : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let d := (n:ℝ)⁻¹
  have hE : Real.exp (4*P*d)≤A := by
    rw [←Real.exp_log (zero_lt_one.trans hA)]
    apply Real.exp_le_exp.mpr
    change 4*P*(n:ℝ)⁻¹≤Real.log A
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ hnP).mpr
    have hh := (le_max_right (2:ℝ) (4*P/Real.log A)).trans_lt hngt
    have he := (div_lt_iff₀ hLA).mp hh
    linarith only [he, mul_comm (n:ℝ) (Real.log A)]
  let η := ε*P/(4*A)
  have hη : 0<η := div_pos (mul_pos hε hP) (mul_pos (by norm_num) (zero_lt_one.trans hA))
  have hCoeff : (1+η)*Real.exp (4*P*d)/P≤1/P+ε/2 := by
    calc
      _ ≤ (1+η)*A/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hP.le
      _ = _ := by dsimp [η]; field_simp [hP.ne',(zero_lt_one.trans hA).ne']; dsimp [A]; ring
  obtain ⟨C,hC,hmesh⟩ := lambda_box_mesh_bound ht hn hr hη n hn2
  let D := 2*C*((n:ℝ)/P+1)
  have hD : 0≤D := by dsimp [D]; positivity
  let X := max 1 ((2*D/ε)^2)
  refine ⟨X,le_max_left _ _,?_⟩
  intro W H hW hH hx
  let Y := W*H
  have hY : 1≤Y := (le_max_left _ _).trans hx
  have hY0 := zero_lt_one.trans_le hY
  have hs : 1≤Real.sqrt Y := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have hL : Real.log Y≤2*Real.sqrt Y := by
    have h := Real.log_le_rpow_div (ε:=(1/2:ℝ)) hY0.le (by norm_num)
    rw [←Real.sqrt_eq_rpow] at h
    linarith
  have hS : 2*D/ε≤Real.sqrt Y := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hx)
  have hSlack : C*((n:ℝ)*Real.log Y/P+2)≤(ε/2)*Y := by
    calc
      _ ≤ D*Real.sqrt Y := by
        have h := mul_le_mul_of_nonneg_left hL (show 0≤(n:ℝ)/P by positivity)
        have h' : 2≤2*Real.sqrt Y := by linarith
        apply (show C*((n:ℝ)*Real.log Y/P+2)≤C*((n:ℝ)/P*(2*Real.sqrt Y)+2*Real.sqrt Y) by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left (add_le_add h h') hC).trans_eq
        dsimp [D]; ring
      _ ≤ _ := by
        have h := (div_le_iff₀ hε).mp hS
        have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg Y)
        nlinarith only [hh,congrArg (fun v : ℝ=>ε*v) (Real.sq_sqrt hY0.le)]
  exact (hmesh hW hH hY).trans ((add_le_add (mul_le_mul_of_nonneg_right hCoeff hY0.le) hSlack).trans_eq
    (by ring))


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve HinzTypeIICoefficient IncidenceAlgebra
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def idealMobiusTransform (F : Id→ℝ) (I : Id) : ℝ :=
  ∑ d∈divs I,muI d * F (quotI I d)

set_option maxHeartbeats 900000 in
private theorem scalarKernel_mobius_mul (F : Id→ℝ) (t : GI) [NeZero t] :
    (mu ℝ : IA (DivWindow t))*scalarKernel F t = scalarKernel (idealMobiusTransform F) t := by
  rw [incidence_mu_eq_scalar]
  apply IncidenceAlgebra.ext
  intro a b hab
  let D := quotI a.1 b.1
  have ha := window_ne_zero t a
  have hb := window_ne_zero t b
  have hD : a.1 = b.1*D := quotI_spec hab
  rw [IncidenceAlgebra.mul_apply]
  have hR : scalarKernel (idealMobiusTransform F) t a b=idealMobiusTransform F D := by
    simp only [scalarKernel,IncidenceAlgebra.coe_mk,ite_eq_left hab,D]
  rw [hR,idealMobiusTransform]
  rw [←left_divisor_sum t hab (fun d => muI d * F (quotI D d))]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
  let u := quotI a.1 k.1
  let v := quotI k.1 b.1
  have hu : a.1=k.1*u := quotI_spec hak
  have hv : k.1=b.1*v := quotI_spec hkb
  have hu₀ : u≠⊥ := by
    intro h
    exact ha (hu.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
  have he : D=u*v := mul_left_cancel₀ hb (calc
    b.1*D = a.1 := hD.symm
    _ = k.1*u := hu
    _ = b.1*(u*v) := by rw [hv]; ring)
  have hd : u∣D := ⟨v,he⟩
  have hQ : quotI D u=v := mul_left_cancel₀ hu₀ ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans he)
  simp only [scalarKernel,IncidenceAlgebra.coe_mk,ite_eq_left hak,ite_eq_left hkb]
  change muI u*F v=muI u*F (quotI D u)
  rw [hQ]


set_option maxHeartbeats 900000 in
theorem sum_idealMobiusTransform (F : Id→ℝ) (I : Id) (hI : I≠⊥) :
    ∑ d∈divs I,idealMobiusTransform F d = F I := by
  obtain ⟨t,ht⟩ := (inferInstance : I.IsPrincipal).principal
  change I=Ideal.span ({t}:Set GZ) at ht
  have ht₀ : t≠0 := fun h => hI (ht.trans (Ideal.span_singleton_eq_bot.mpr h))
  let : NeZero t := ⟨ht₀⟩
  let a : DivWindow t := ⟨I,by rw [ht]; exact Ideal.mem_span_singleton_self _⟩
  let b : DivWindow t := ⟨⊤,by simp⟩
  have hab : a≤b := show I≤⊤ from le_top
  have hQ : quotI a.1 b.1=I := by
    have h := quotI_spec (show a.1≤b.1 from hab)
    change I = (⊤:Id)*quotI a.1 b.1 at h
    simpa only [←Ideal.one_eq_top,one_mul] using h.symm
  have he : (zeta ℝ : IA (DivWindow t))*scalarKernel (idealMobiusTransform F) t =
      scalarKernel F t := by
    rw [←scalarKernel_mobius_mul F t,←mul_assoc,zeta_mul_mu,one_mul]
  have h := congrArg (fun K : IA (DivWindow t) => K a b) he
  rw [zeta_scalar t hab (idealMobiusTransform F)
      (fun I=>∑ d∈divs I,idealMobiusTransform F d) (by
    intro I hI S hS
    have hEq : S=divs I := by ext q; rw [hS,mem_divs hI]
    rw [hEq]),
    scalarKernel,IncidenceAlgebra.coe_mk,ite_eq_left hab,hQ] at h
  exact h

set_option maxHeartbeats 900000 in
noncomputable def sieveMassCoeff (ξ : GZ) (I : Id) : ℝ :=
  if sf I ∧ IsCoprime I (prin ξ) then sieveG I else 0

set_option maxHeartbeats 900000 in
noncomputable def sieveGCorrection (ξ : GZ) (I : Id) : ℝ :=
  idealMobiusTransform (fun q=> normI q*sieveMassCoeff ξ q) I / normI I

set_option maxHeartbeats 900000 in
theorem paperG_top_mass_sum (ξ : GZ) (y : ℝ) :
    paperG ξ ⊤ y = ∑ I∈bounded y,sieveMassCoeff ξ I := by
  unfold paperG paperGSupport sieveMassCoeff
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun I _=> ?_)
  have h : IsCoprime I (⊤:Id) := Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _)
  simp [h]

set_option maxHeartbeats 900000 in
theorem sieveMassCoeff_factorization (ξ : GZ) {I : Id} (hI : I≠⊥) :
    sieveMassCoeff ξ I = ∑ d∈divs I,sieveGCorrection ξ d / normI (quotI I d) := by
  let F (q : Id) := normI q*sieveMassCoeff ξ q
  have hi : 0<normI I := zero_lt_one.trans_le (normI_ge_one hI)
  calc
    _ = F I / normI I := by dsimp [F]; field_simp
    _ = (∑ d∈divs I,idealMobiusTransform F d)/normI I := by rw [sum_idealMobiusTransform F I hI]
    _ = _ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun d hd=> ?_)
      have he := quotI_spec (Ideal.dvd_iff_le.mp ((mem_divs hI).mp hd))
      have hen : normI I = normI d*normI (quotI I d) := (congrArg normI he).trans (normI_mul _ _)
      rw [hen]
      change idealMobiusTransform F d/(normI d*normI (quotI I d)) =
        idealMobiusTransform F d / normI d / normI (quotI I d)
      rw [div_div]





set_option maxHeartbeats 900000 in
theorem paperG_top_convolution (ξ : GZ) {y : ℝ} (hy : 0≤y) :
    paperG ξ ⊤ y = ∑ d∈bounded y,sieveGCorrection ξ d * idealHarmonic (y/normI d) := by
  let B := bounded y
  let S := B.sigma divs
  let T := B.sigma (fun d=>bounded (y/normI d))
  let f (r : (_:Id)×Id) : (_:Id)×Id := ⟨r.2,quotI r.1 r.2⟩
  let c (r : (_:Id)×Id) : ℝ := sieveGCorrection ξ r.1 * (normI r.2)⁻¹
  have hs (r : (_:Id)×Id) (hr : r∈S) :
      r.1=r.2*(f r).2 ∧ r.2∈B ∧ (f r).2∈bounded (y/normI r.2) := by
    obtain ⟨hI,hd⟩ := Finset.mem_sigma.mp hr
    obtain ⟨hI₀,hIN⟩ := (mem_bounded hy).mp hI
    have hD := (mem_divs hI₀).mp hd
    have he : r.1=r.2*(f r).2 := quotI_spec (Ideal.dvd_iff_le.mp hD)
    have hd₀ : r.2≠⊥ := by
      intro h
      rw [h,←Ideal.zero_eq_bot] at hD
      exact hI₀ (zero_dvd_iff.mp hD)
    have hb₀ : (f r).2≠⊥ := by
      intro h
      exact hI₀ (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
    have hp := zero_lt_one.trans_le (normI_ge_one hd₀)
    have hB : r.2∈B := (mem_bounded hy).mpr ⟨hd₀,(normI_le_of_dvd hI₀ hD).trans hIN⟩
    have hC : (f r).2∈bounded (y/normI r.2) := by
      apply (mem_bounded (div_nonneg hy hp.le)).mpr
      refine ⟨hb₀,(le_div_iff₀ hp).mpr ?_⟩
      rw [mul_comm,←normI_mul,←he]
      exact hIN
    exact ⟨he,hB,hC⟩
  have hf : S.image f = T := by
    ext r
    rw [Finset.mem_image,Finset.mem_sigma]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(hs a ha).2.1,(hs a ha).2.2⟩
    · intro hr
      obtain ⟨hd,hb⟩ := hr
      obtain ⟨hd₀,hdN⟩ := (mem_bounded hy).mp hd
      have hp := zero_lt_one.trans_le (normI_ge_one hd₀)
      obtain ⟨hb₀,hbN⟩ := (mem_bounded (div_nonneg hy hp.le)).mp hb
      let I := r.1*r.2
      have hI₀ : I≠⊥ := mul_ne_zero hd₀ hb₀
      have hIN : normI I≤y := by
        rw [show I=r.1*r.2 from rfl,normI_mul,mul_comm]
        exact (le_div_iff₀ hp).mp hbN
      have hdvd : r.1∣I := ⟨r.2,rfl⟩
      have hQ : quotI I r.1 = r.2 :=
        mul_left_cancel₀ hd₀ (quotI_spec (Ideal.dvd_iff_le.mp hdvd)).symm
      exact ⟨⟨I,r.1⟩,Finset.mem_sigma.mpr
        ⟨(mem_bounded hy).mpr ⟨hI₀,hIN⟩,(mem_divs hI₀).mpr hdvd⟩,
        Sigma.ext rfl (heq_of_eq hQ)⟩
  have hinj : Set.InjOn f S := by
    intro a ha b hb he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun g : (_ : Id)×Id => g.2) he
    have h : a.1=b.1 := (hs a ha).1.trans ((congrArg₂ (·*·) h₁ h₂).trans (hs b hb).1.symm)
    exact Sigma.ext h (heq_of_eq h₁)
  rw [paperG_top_mass_sum]
  calc
    _ = ∑ I∈B,∑ d∈divs I,sieveGCorrection ξ d/normI (quotI I d) := by
      exact Finset.sum_congr rfl (fun I hI => sieveMassCoeff_factorization ξ ((mem_bounded hy).mp hI).1)
    _ = ∑ r∈S,c (f r) := by
      exact (Finset.sum_sigma B divs (fun r : (_:Id)×Id =>
        sieveGCorrection ξ r.2/normI (quotI r.1 r.2))).symm
    _ = ∑ r∈T,c r := by rw [←hf,Finset.sum_image hinj]
    _ = _ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun d _=>?_ )
      unfold idealHarmonic
      rw [Finset.mul_sum]





set_option maxHeartbeats 900000 in
theorem paperG_harmonic_main_error {r s y : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hy : 1≤y) :
    let κ := HinzMitsuiUnweightedSector.idealDensity r s
    |paperG ξ ⊤ y - κ*(1+Real.log y)*(∑ d∈bounded y,sieveGCorrection ξ d)| ≤
      51*(∑ d∈bounded y, |sieveGCorrection ξ d|) +
      |κ| *(∑ d∈bounded y, |sieveGCorrection ξ d| *Real.log (normI d)) := by
  let κ := HinzMitsuiUnweightedSector.idealDensity r s
  let S := bounded y
  let c := sieveGCorrection ξ
  let M := κ*(1+Real.log y)
  have hy₀ := zero_lt_one.trans_le hy
  have h (d : Id) (hd : d∈S) :
      |idealHarmonic (y/normI d)-M|≤ 51+|κ| *Real.log (normI d) := by
    obtain ⟨hd₀,hN⟩ := (mem_bounded hy₀.le).mp hd
    have hdN := normI_ge_one hd₀
    have hdN₀ := zero_lt_one.trans_le hdN
    have hY : 1≤y/normI d := (le_div_iff₀ hdN₀).mpr (by simpa using hN)
    have hh := idealHarmonic_eval_bound htr hnm hr1 hY
    have he : idealHarmonic (y/normI d)-M =
        (idealHarmonic (y/normI d)-κ*(1+Real.log (y/normI d)))-κ*Real.log (normI d) := by
      rw [Real.log_div hy₀.ne' hdN₀.ne']
      dsimp only [M]
      ring
    rw [he]
    have htri := norm_sub_le (idealHarmonic (y/normI d)-κ*(1+Real.log (y/normI d))) (κ*Real.log (normI d))
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_nonneg hdN)] at htri
    linarith only [htri,hh]
  change |paperG ξ ⊤ y - M*(∑ d∈S,c d)| ≤ _
  rw [paperG_top_convolution ξ hy₀.le,Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    _ = |∑ d∈S,c d*(idealHarmonic (y/normI d)-M)| := by
      congr 1
      exact Finset.sum_congr rfl (fun d _=>by ring)
    _ ≤ ∑ d∈S,|c d*(idealHarmonic (y/normI d)-M)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d∈S, |c d| *(51+|κ| *Real.log (normI d)) := Finset.sum_le_sum (fun d hd => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h d hd) (abs_nonneg _))
    _ = _ := by
      simp_rw [mul_add,Finset.sum_add_distrib, mul_comm (|c _|) 51]
      rw [←Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _=> by ring)


open UniqueFactorizationMonoid

set_option maxHeartbeats 900000 in
private theorem divs_prime_pow (p : Id) (hp : Prime p) (k : ℕ) :
    divs (p^k) = (Finset.range (k+1)).image (fun i=>p^i) := by
  ext q
  rw [mem_divs (pow_ne_zero k hp.ne_zero),Finset.mem_image,dvd_prime_pow hp k]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),(associated_iff_eq.mp he).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),Associated.refl _⟩

set_option maxHeartbeats 900000 in
private theorem quotient_prime_pow (p : Id) (hp : Prime p) {i k : ℕ} (h : i≤k) :
    quotI (p^k) (p^i) = p^(k-i) := by
  have hd : p^i∣p^k := pow_dvd_pow p h
  refine mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans ?_)
  rw [←pow_add,show i+(k-i)=k by omega]

set_option maxHeartbeats 900000 in
private theorem normalizedFactors_prime_pow {p : Id} (hp : Prime p) (k : ℕ) :
    normalizedFactors (p^k) = Multiset.replicate k p := by
  rw [normalizedFactors_of_irreducible_pow hp.irreducible,normalize_eq]

set_option maxHeartbeats 900000 in
private theorem sf_prime_pow {p : Id} (hp : Prime p) (k : ℕ) :
    sf (p^k) ↔ k≤1 := by
  unfold sf
  rw [normalizedFactors_prime_pow hp k]
  cases k with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [Multiset.replicate_succ,Multiset.nodup_cons]
      simp

set_option maxHeartbeats 900000 in
theorem idealMobiusTransform_prime_pow_succ (F : Id→ℝ) (p : Id) (hp : Prime p) (k : ℕ) :
    idealMobiusTransform F (p^(k+1)) = F (p^(k+1))-F (p^k) := by
  have hpow : Function.Injective (fun i : ℕ => p^i) :=
    fun _ _ h => (pow_inj_of_not_isUnit hp.not_isUnit hp.ne_zero).mp h
  unfold idealMobiusTransform
  rw [divs_prime_pow p hp,Finset.sum_image hpow.injOn]
  let f (i : ℕ) := muI (p^i)*F (quotI (p^(k+1)) (p^i))
  change (∑ i∈Finset.range (k+1+1),f i)=_
  have hS : ({0,1}:Finset ℕ) ⊆ Finset.range (k+1+1) := by
    intro i hi
    have hh := Finset.mem_insert.mp hi
    simp only [Finset.mem_singleton] at hh
    exact Finset.mem_range.mpr (by omega)
  have hzero (i : ℕ) (_ : i∈Finset.range (k+1+1)) (hi : i∉({0,1}:Finset ℕ)) :
      f i=0 := by
    have hh : ¬i≤1 := by
      intro h; apply hi
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have hm : muI (p^i)=0 := by
      unfold muI
      exact ite_eq_right (fun h => hh ((sf_prime_pow hp i).mp h))
    simp [f,hm]
  rw [←Finset.sum_subset hS hzero,Finset.sum_insert (by simp),Finset.sum_singleton]
  have hm₀ : muI (p^0)=1 := by unfold muI; rw [normalizedFactors_prime_pow hp 0]; simp
  have hm₁ : muI (p^1) = -1 := by unfold muI; rw [normalizedFactors_prime_pow hp 1]; simp
  dsimp only [f]
  rw [hm₀,hm₁,quotient_prime_pow p hp (by omega : 0≤k+1),
    quotient_prime_pow p hp (by omega : 1≤k+1),Nat.sub_zero,Nat.add_sub_cancel,one_mul,neg_one_mul,sub_eq_add_neg]



set_option maxHeartbeats 900000 in
theorem sieveGCorrection_prime_pow_succ (ξ : GZ) (p : Id) (hp : Prime p) (k : ℕ) :
    sieveGCorrection ξ (p^(k+1)) =
      sieveMassCoeff ξ (p^(k+1))-sieveMassCoeff ξ (p^k)/normI p := by
  have hpN : normI p≠0 := (zero_lt_one.trans_le (normI_ge_one hp.ne_zero)).ne'
  unfold sieveGCorrection
  rw [idealMobiusTransform_prime_pow_succ _ p hp]
  rw [HinzBadPrimePowers.normI_pow,HinzBadPrimePowers.normI_pow,pow_succ]
  field_simp [hpN]

set_option maxHeartbeats 900000 in
private theorem sieveMassCoeff_one (ξ : GZ) : sieveMassCoeff ξ (1:Id)=1 := by
  have hc : IsCoprime (1:Id) (prin ξ) := isCoprime_one_left
  unfold sieveMassCoeff sf sieveG
  simp only [normalizedFactors_one, Multiset.nodup_zero, hc, and_self, ite_true,
    Multiset.toFinset_zero,Finset.prod_empty]

set_option maxHeartbeats 900000 in
private theorem sieveMassCoeff_prime (ξ : GZ) {p : Id} (hp : Prime p) :
    sieveMassCoeff ξ p = if IsCoprime p (prin ξ) then localG p else 0 := by
  have hs : sf p := by
    unfold sf
    rw [normalizedFactors_irreducible hp.irreducible,normalize_eq]
    simp
  unfold sieveMassCoeff sieveG
  simp [hs,normalizedFactors_irreducible hp.irreducible,normalize_eq]

set_option maxHeartbeats 900000 in
private theorem sieveMassCoeff_prime_high (ξ : GZ) {p : Id} (hp : Prime p) {k : ℕ} (hk : 2≤k) :
    sieveMassCoeff ξ (p^k)=0 := by
  unfold sieveMassCoeff
  refine ite_eq_right (fun h => ?_)
  have hh := (sf_prime_pow hp k).mp h.1
  omega


set_option maxHeartbeats 900000 in
theorem sieveGCorrection_prime_profile (ξ : GZ) (p : Id) (hp : Prime p) :
    sieveGCorrection ξ p =
        (if IsCoprime p (prin ξ) then localG p else 0)-(normI p)⁻¹ ∧
    sieveGCorrection ξ (p^2) =
        -(if IsCoprime p (prin ξ) then localG p else 0)/normI p ∧
    (∀ k : ℕ, 3≤k → sieveGCorrection ξ (p^k)=0) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.zero_add,pow_one,pow_zero,sieveMassCoeff_one,one_div,sieveMassCoeff_prime ξ hp]
      using sieveGCorrection_prime_pow_succ ξ p hp 0
  · have h := sieveGCorrection_prime_pow_succ ξ p hp 1
    rw [sieveMassCoeff_prime_high ξ hp (k:=2) (by decide),pow_one,sieveMassCoeff_prime ξ hp,zero_sub,←neg_div] at h
    exact h
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [sieveGCorrection_prime_pow_succ ξ p hp j, sieveMassCoeff_prime_high ξ hp (by omega),
      sieveMassCoeff_prime_high ξ hp (by omega),zero_div,sub_zero]


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 800000 in
private theorem ideal_coprime_down {a b d e : Id} (h : IsCoprime a b) (hd : d∣a) (he : e∣b) :
    IsCoprime d e := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  rw [←h.sup_eq]
  exact sup_le_sup (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp he)

set_option maxHeartbeats 800000 in
private theorem coprime_normalizedFactors_disjoint {a b : Id} (h : IsCoprime a b) :
    Disjoint (normalizedFactors a) (normalizedFactors b) := by
  apply Multiset.disjoint_left.mpr
  intro p hp hq
  have hP := prime_of_normalized_factor p hp
  have ht := sup_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hp))
    (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hq))
  rw [h.sup_eq] at ht
  exact (Ideal.isPrime_of_prime hP).ne_top (top_le_iff.mp ht)

set_option maxHeartbeats 800000 in
private theorem mobius_mul_coprime {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    muI (a*b)=muI a*muI b := by
  unfold muI
  rw [normalizedFactors_mul ha hb]
  have hd := coprime_normalizedFactors_disjoint hc
  by_cases ha' : (normalizedFactors a).Nodup <;> by_cases hb' : (normalizedFactors b).Nodup <;>
    simp [Multiset.nodup_add,Multiset.card_add,ha',hb',hd,pow_add]

set_option maxHeartbeats 800000 in
theorem sieveMassCoeff_mul_coprime (ξ : GZ) {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    sieveMassCoeff ξ (a*b)=sieveMassCoeff ξ a*sieveMassCoeff ξ b := by
  have hdis := coprime_normalizedFactors_disjoint hc
  have hf : sf (a*b) ↔ sf a ∧ sf b := by
    unfold sf
    rw [normalizedFactors_mul ha hb,Multiset.nodup_add]
    simp [hdis]
  have hD : Disjoint (normalizedFactors a).toFinset (normalizedFactors b).toFinset := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Multiset.disjoint_left.mp hdis) (Multiset.mem_toFinset.mp hp) (Multiset.mem_toFinset.mp hq)
  have hG : sieveG (a*b)=sieveG a*sieveG b := by
    unfold sieveG
    rw [normalizedFactors_mul ha hb,Multiset.toFinset_add,Finset.prod_union hD]
  unfold sieveMassCoeff
  rw [hf,IsCoprime.mul_left_iff,hG]
  by_cases ha' : sf a ∧ IsCoprime a (prin ξ)
  · by_cases hb' : sf b ∧ IsCoprime b (prin ξ)
    · simp [ha'.1,ha'.2,hb'.1,hb'.2]
    · rw [ite_eq_right hb',mul_zero]
      exact ite_eq_right (fun h => hb' ⟨h.1.2,h.2.2⟩)
  · rw [ite_eq_right ha',zero_mul]
    exact ite_eq_right (fun h => ha' ⟨h.1.1,h.2.1⟩)

set_option maxHeartbeats 800000 in
private theorem divs_mul_coprime {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    divs (a*b) = ((divs a).product (divs b)).image (fun p=>p.1*p.2) ∧
    Set.InjOn (fun p : Id×Id => p.1*p.2) ((divs a).product (divs b)) := by
  constructor
  · ext q
    rw [mem_divs (mul_ne_zero ha hb),Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨d,e,hd,he,hq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      exact ⟨(d,e),Finset.mem_product.mpr ⟨(mem_divs ha).mpr hd,(mem_divs hb).mpr he⟩,hq.symm⟩
    · rintro ⟨⟨d,e⟩,h,rfl⟩
      obtain ⟨hd,he⟩ := Finset.mem_product.mp h
      exact mul_dvd_mul ((mem_divs ha).mp hd) ((mem_divs hb).mp he)
  · intro d hd e he hh
    obtain ⟨hda,hdb⟩ := Finset.mem_product.mp hd
    obtain ⟨hea,heb⟩ := Finset.mem_product.mp he
    have h1 := ideal_coprime_down hc ((mem_divs ha).mp hda) ((mem_divs hb).mp heb)
    have h2 := ideal_coprime_down hc ((mem_divs ha).mp hea) ((mem_divs hb).mp hdb)
    have hh' : d.1*d.2=e.1*e.2 := hh
    have hD : d.1∣e.1*e.2 := by rw [←hh']; exact ⟨_,rfl⟩
    have hE : e.1∣d.1*d.2 := by rw [hh']; exact ⟨_,rfl⟩
    have heq : d.1=e.1 := associated_iff_eq.mp (associated_of_dvd_dvd
      (h1.dvd_of_dvd_mul_right hD) (h2.dvd_of_dvd_mul_right hE))
    have h0 := ((mem_bounded (zero_le_one.trans (normI_ge_one ha))).mp (Finset.mem_filter.mp hda).1).1
    exact Prod.ext heq (mul_left_cancel₀ h0 (by simpa only [←heq] using hh))

set_option maxHeartbeats 800000 in
theorem idealMobiusTransform_mul_coprime (F : Id→ℝ)
    (hF : ∀ a b : Id, a≠⊥ → b≠⊥ → IsCoprime a b → F (a*b)=F a*F b)
    {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    idealMobiusTransform F (a*b)=idealMobiusTransform F a*idealMobiusTransform F b := by
  obtain ⟨hs,hinj⟩ := divs_mul_coprime ha hb hc
  unfold idealMobiusTransform
  rw [hs,Finset.sum_image hinj]
  have hp := Finset.sum_product (divs a) (divs b)
    (fun j : Id×Id => muI (j.1*j.2)*F (quotI (a*b) (j.1*j.2)))
  change (∑ j∈(divs a).product (divs b),muI (j.1*j.2)*F (quotI (a*b) (j.1*j.2))) = _ at hp
  rw [hp,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hdv := (mem_divs ha).mp hd
  have hev := (mem_divs hb).mp he
  have heqD := quotI_spec (Ideal.dvd_iff_le.mp hdv)
  have heqE := quotI_spec (Ideal.dvd_iff_le.mp hev)
  have hd₀ : d≠⊥ := fun h => ha (heqD.trans (by rw [h,←Ideal.zero_eq_bot,zero_mul]))
  have he₀ : e≠⊥ := fun h => hb (heqE.trans (by rw [h,←Ideal.zero_eq_bot,zero_mul]))
  have hD₀ : quotI a d≠⊥ := fun h => ha (heqD.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
  have hE₀ : quotI b e≠⊥ := fun h => hb (heqE.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
  have heq : quotI (a*b) (d*e) = quotI a d * quotI b e := by
    apply mul_left_cancel₀ (mul_ne_zero hd₀ he₀)
    rw [←quotI_spec (Ideal.dvd_iff_le.mp (mul_dvd_mul hdv hev))]
    exact (congrArg₂ (·*·) heqD heqE).trans (by ring)
  have hda : quotI a d ∣ a := ⟨d,heqD.trans (mul_comm _ _)⟩
  have heb : quotI b e ∣ b := ⟨e,heqE.trans (mul_comm _ _)⟩
  rw [heq,mobius_mul_coprime hd₀ he₀ (ideal_coprime_down hc hdv hev),hF _ _ hD₀ hE₀
    (ideal_coprime_down hc hda heb)]
  ring

set_option maxHeartbeats 800000 in
theorem sieveGCorrection_mul_coprime (ξ : GZ) {a b : Id} (ha : a≠⊥) (hb : b≠⊥)
    (hc : IsCoprime a b) :
    sieveGCorrection ξ (a*b)=sieveGCorrection ξ a*sieveGCorrection ξ b := by
  unfold sieveGCorrection
  rw [idealMobiusTransform_mul_coprime _ (fun d e hd he h => by
    rw [normI_mul,sieveMassCoeff_mul_coprime ξ hd he h]; ring) ha hb hc,normI_mul]
  ring

set_option maxHeartbeats 800000 in
theorem sieveGCorrection_local_mass (ξ : GZ) (p : Id) (hp : Prime p) :
    1+sieveGCorrection ξ p+sieveGCorrection ξ (p^2) =
      (1-(normI p)⁻¹)*(1+(if IsCoprime p (prin ξ) then localG p else 0)) := by
  obtain ⟨h₁,h₂,_⟩ := sieveGCorrection_prime_profile ξ p hp
  rw [h₁,h₂,div_eq_mul_inv]
  ring





/-- The model omits the ramified singularity by replacing the sieve
denominator there. The complementary factor retains the true ideal norm. -/
noncomputable def badEulerFactor (p : Id) : ℝ := 1-(sieveNorm p-1)⁻¹

noncomputable def neutralEulerFactor (p : Id) : ℝ :=
  if Prime p then (1-(normI p)⁻¹)/badEulerFactor p else 1

theorem badEulerFactor_eq (p : Id) :
    badEulerFactor p = (sieveNorm p-2)/(sieveNorm p-1) := by
  have hm := three_le_sieveNorm p
  have h1 : 0 < sieveNorm p-1 := by linarith
  rw [badEulerFactor]
  field_simp
  ring

theorem badEulerFactor_pos {p : Id} (_hp : Prime p) : 0<badEulerFactor p := by
  have hm := three_le_sieveNorm p
  rw [badEulerFactor_eq]
  exact div_pos (by linarith) (by linarith)

theorem badEulerFactor_le_one {p : Id} (_hp : Prime p) : badEulerFactor p≤1 := by
  have hm := three_le_sieveNorm p
  rw [badEulerFactor]
  exact sub_le_self _ (inv_nonneg.mpr (by linarith))

theorem bad_mul_neutral {p : Id} (hp : Prime p) :
    badEulerFactor p * neutralEulerFactor p = 1-(normI p)⁻¹ := by
  rw [neutralEulerFactor, ite_eq_left hp, mul_div_cancel₀ _ (badEulerFactor_pos hp).ne']

theorem eulerFactors_of_norm_two {p : Id} (hp : Prime p) (h : normI p = 2) :
    badEulerFactor p = 1/2 ∧ neutralEulerFactor p = 1 := by
  rw [neutralEulerFactor, ite_eq_left hp, badEulerFactor, sieveNorm, h]
  norm_num

set_option maxHeartbeats 800000 in
theorem sieveGCorrection_local_singular (ξ : GZ) (p : Id) (hp : Prime p) :
    1+sieveGCorrection ξ p+sieveGCorrection ξ (p^2) =
      neutralEulerFactor p * (if IsCoprime p (prin ξ) then 1 else badEulerFactor p) := by
  rw [sieveGCorrection_local_mass ξ p hp]
  by_cases h : IsCoprime p (prin ξ)
  · have hm := three_le_sieveNorm p
    have h1 : 0 < sieveNorm p-1 := by linarith
    have h2 : 0 < sieveNorm p-2 := by linarith
    rw [ite_eq_left h,ite_eq_left h,mul_one,neutralEulerFactor,ite_eq_left hp,
      badEulerFactor_eq,localG]
    field_simp
    ring
  · rw [ite_eq_right h,ite_eq_right h,add_zero,mul_one,mul_comm (neutralEulerFactor p),
      bad_mul_neutral hp]


end RootTwoDot.HinzSwitch

end
