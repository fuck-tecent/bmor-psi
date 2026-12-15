import Conjectures.Goldbach.FfsumGap.GapVariance

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64BrunLowBridge -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part34
open scoped Classical BigOperators Topology
noncomputable section
noncomputable local instance BrunLowBridgefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e a : ℕ} {D M H : K[X]}

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem gb_brun_low_offset {V : K[X]} {j : ℕ} (hD : D.Monic)
    (hV : V.degree < (j:WithBot ℕ)) :
    (D*V).degree < ((D.natDegree+j:ℕ):WithBot ℕ) := by
  by_cases h0 : V=0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hV
    have ht : V.natDegree < j := by exact_mod_cast hV
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero h0),natDegree_mul hD.ne_zero h0]
    exact_mod_cast (by omega : D.natDegree+V.natDegree < D.natDegree+j)

omit [CharP K 2] in

theorem goldbach_low_CRT_lift
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M)
    (hn : D.natDegree+M.natDegree+a+gapN=n)
    (hh : IsMonicOfDegree H n) (g : K[X] → K[X] → ℝ) :
    (∑ F ∈ compactCRTLayer (n-gapN) D M H, g (F.val /ₘ D) ((F.val+H) /ₘ M)) / (qK K:ℝ)^a =
      𝔼 Z : MonicDegK K a,
        g ((compactAxisLift D H M).1+M*Z.val) (D*Z.val+(compactAxisLift D H M).2) := by
  let A := (compactAxisLift D H M).1
  let B := (compactAxisLift D H M).2
  have hDe : IsMonicOfDegree D D.natDegree := ⟨rfl,hD⟩
  have hMe : IsMonicOfDegree M M.natDegree := ⟨rfl,hM⟩
  obtain ⟨hA,hB,_⟩ := axisOne_lift_stats hDe hMe hc (hn.symm ▸ hh)
  have ha : A.degree < (M.natDegree:WithBot ℕ) :=
    hA.trans_le degree_le_natDegree
  have hsmall : (D*A).degree < ((n-gapN:ℕ):WithBot ℕ) :=
    (gb_brun_low_offset hD ha).trans_le (by exact_mod_cast (by omega : D.natDegree+M.natDegree ≤ n-gapN))
  have hB : M*B=D*A+H := hB
  have hmdeg (Z : MonicDegK K a) : ((D*M)*Z.val).natDegree = n-gapN := by
    rw [(hD.mul hM).natDegree_mul Z.property.1,hD.natDegree_mul hM,Z.property.2]
    omega
  have hlt (Z : MonicDegK K a) : (D*A).degree < ((D*M)*Z.val).degree := by
    rw [degree_eq_natDegree ((hD.mul hM).mul Z.property.1).ne_zero,hmdeg]
    exact hsmall
  let lift (Z : MonicDegK K a) : MonicDegK K (n-gapN) :=
    ⟨(D*M)*Z.val+D*A, ((hD.mul hM).mul Z.property.1).add_of_left (hlt Z),
      by rw [natDegree_add_eq_left_of_degree_lt (hlt Z),hmdeg]⟩
  let E : MonicDegK K a ↪ MonicDegK K (n-gapN) :=
    ⟨lift, fun X Y hxy => by
      have hE : D*M*X.val+D*A=D*M*Y.val+D*A := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel₀ (hD.mul hM).ne_zero (add_right_cancel hE))⟩
  have hFx (Z : MonicDegK K a) : (lift Z).val = D*(A+M*Z.val) := by
    change D*M*Z.val+D*A=D*(A+M*Z.val)
    ring
  have hFy (Z : MonicDegK K a) : (lift Z).val+H = M*(D*Z.val+B) := by
    change D*M*Z.val+D*A+H=M*(D*Z.val+B)
    rw [mul_add,hB]
    ring
  let T := compactCRTLayer (n-gapN) D M H
  have hs : univ.map E ⊆ T := by
    intro F hF
    obtain ⟨Z,_,rfl⟩ := mem_map.mp hF
    change lift Z ∈ compactCRTLayer (n-gapN) D M H
    exact mem_compactCRTLayer.mpr ⟨⟨_,hFx Z⟩,⟨_,hFy Z⟩⟩
  have hT : univ.map E = T := by
    apply eq_of_subset_of_card_le hs
    rw [card_map,card_univ,card_monicDegK]
    have hv := card_compactCRTLayer_coprime H hD hM hc (by omega : D.natDegree+M.natDegree ≤ n-gapN)
    change (compactCRTLayer (n-gapN) D M H).card ≤ qK K^a
    rw [hv,show n-gapN-(D.natDegree+M.natDegree)=a by omega]
  change (∑ F ∈ T, g (F.val /ₘ D) ((F.val+H) /ₘ M)) / (qK K:ℝ)^a = _
  rw [compactLow_full_expect,←hT,sum_map]
  congr 1
  apply sum_congr rfl
  intro Z _
  change g ((lift Z).val /ₘ D) (((lift Z).val+H) /ₘ M) = _
  rw [hFy Z,hFx Z,mul_divByMonic_cancel_left _ hD,mul_divByMonic_cancel_left _ hM]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem gb_brun_low_crt_unit_abs {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n-gapN) (D : MonicDegK K i) (M : MonicDegK K j) (hc : IsCoprime D.val M.val) :
    |∑ F ∈ compactCRTLayer (n-gapN) D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
        (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0| ≤
      (qK K:ℝ)^(n-gapN-i-j) := by
  calc
    _ ≤ ∑ F ∈ compactCRTLayer (n-gapN) D.val M.val h,
        |if IsCoprime h (F.val /ₘ D.val) then (muK (F.val /ₘ D.val):ℝ)*
          (muK ((F.val+h) /ₘ M.val):ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F ∈ compactCRTLayer (n-gapN) D.val M.val h,(1:ℝ) := by
      apply sum_le_sum
      intro F _
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (by exact_mod_cast abs_muK_le_one (F.val /ₘ D.val))
          (by exact_mod_cast abs_muK_le_one ((F.val+h) /ₘ M.val)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · norm_num
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := card_compactCRTLayer_coprime (n := n-gapN) h D.property.1 M.property.1 hc
        (by rwa [D.property.2,M.property.2])
      rw [he,D.property.2,M.property.2,Nat.cast_pow,show n-gapN-(i+j)=n-gapN-i-j by omega]

set_option maxHeartbeats 4000000 in
theorem goldbach_low_cell_remove_outer_square {n i j b : ℕ} {h : K[X]}
    (hij : i+j ≤ n-gapN) (hn : gapN ≤ n) (hm : h.Monic) (hh : h.natDegree=n) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |∑ F ∈ compactCRTLayer (n-gapN) D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-gapN-i-j) ≤ R) :
    |goldbachCofactorCell n h i j|/(qK K:ℝ)^(n-gapN) ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  rw [goldbach_cofactor_plain (by have := gap_pos; omega) hm hh (show i ≤ n-gapN by omega) (show j ≤ n by omega),
    goldbachGatedBracket,compactBrun_bracket_CRT]
  simp only [one_mul]
  let S := fun D : MonicDegK K i => fun M : MonicDegK K j =>
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      ∑ F ∈ compactCRTLayer (n-gapN) D.val M.val h,
        if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0
    else 0
  let R₁ (D : MonicDegK K i) : ℝ := if compactLowSquareBad b D.val then 1 else 0
  let R₂ (M : MonicDegK K j) : ℝ := if compactLowSquareBad b M.val then 1 else 0
  let a := n-gapN-i-j
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^(n-gapN) ≤ _
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := pow_pos (qK_cast_pos (K := K)) _
  have hBound (D : MonicDegK K i) (M : MonicDegK K j) :
      |S D M| ≤ (R+R₁ D+R₂ M)*(qK K:ℝ)^a := by
    have hR₁ : 0 ≤ R₁ D := by unfold R₁; split_ifs <;> norm_num
    have hR₂ : 0 ≤ R₂ M := by unfold R₂; split_ifs <;> norm_num
    unfold S
    split_ifs with h
    · by_cases hD : compactLowSquareBad b D.val
      · exact (gb_brun_low_crt_unit_abs hij D M h.1).trans
          (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
            (by simp only [R₁,hD,ite_true]; linarith) (hq _).le))
      · by_cases hM : compactLowSquareBad b M.val
        · exact (gb_brun_low_crt_unit_abs hij D M h.1).trans
            (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
              (by simp only [R₂,hM,ite_true]; linarith) (hq _).le))
        · rw [show R₁ D=0 by simp [R₁,hD],show R₂ M=0 by simp [R₂,hM],add_zero,add_zero]
          exact (div_le_iff₀ (hq a)).mp (hlocal D M h.1 h.2 hD hM)
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (hq a).le
  calc
    _ ≤ (∑ D,∑ M, |S D M|)/(qK K:ℝ)^(n-gapN) := by
      apply div_le_div_of_nonneg_right _ (hq (n-gapN)).le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ D : MonicDegK K i,∑ M : MonicDegK K j,(R+R₁ D+R₂ M)*(qK K:ℝ)^a)/(qK K:ℝ)^(n-gapN) :=
      div_le_div_of_nonneg_right (sum_le_sum fun D _ => sum_le_sum fun M _ => hBound D M) (hq (n-gapN)).le
    _ = (𝔼 D : MonicDegK K i, (𝔼 M : MonicDegK K j,(R+R₁ D+R₂ M))) := by
      simp_rw [← sum_mul,expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow,←sum_div]
      rw [show (qK K:ℝ)^(n-gapN) = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^a by
        rw [←pow_add,←pow_add,show i+j+a=n-gapN by unfold a; omega]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    _ ≤ _ := by
      have hi : (univ : Finset (MonicDegK K i)).Nonempty :=
        ⟨⟨Polynomial.X^i,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      have hj : (univ : Finset (MonicDegK K j)).Nonempty :=
        ⟨⟨Polynomial.X^j,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hi,expect_const hj]
      exact add_le_add (add_le_add le_rfl (compactLow_outer_square_tail (b:=b) (i:=i)))
        (compactLow_outer_square_tail (b:=b) (i:=j))

set_option maxHeartbeats 4000000 in
theorem goldbach_low_affine_bound {i j b : ℕ} (hij : i+j ≤ n-gapN) (hn : gapN ≤ n)
    (hm : H.Monic) (hh : H.natDegree=n) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) H →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |𝔼 Z : MonicDegK K (n-gapN-i-j),
        let A := (compactAxisLift D.val H M.val).1+M.val*Z.val
        let B := D.val*Z.val+(compactAxisLift D.val H M.val).2
        if IsCoprime H A then (muK A:ℝ)*(muK B:ℝ) else 0| ≤ R) :
    |goldbachCofactorCell n H i j / (qK K:ℝ)^(n-gapN)| ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  rw [abs_div,abs_of_pos (pow_pos (qK_cast_pos (K:=K)) _)]
  apply goldbach_low_cell_remove_outer_square hij hn hm hh R hR
  intro D M hc hu hD hM
  rw [← abs_of_pos (pow_pos (qK_cast_pos (K:=K)) _),← abs_div]
  let g (A B : K[X]) : ℝ := if IsCoprime H A then (muK A:ℝ)*(muK B:ℝ) else 0
  change |(∑ F ∈ compactCRTLayer (n-gapN) D.val M.val H, g (F.val/ₘD.val) ((F.val+H)/ₘM.val)) /
    (qK K:ℝ)^(n-gapN-i-j)| ≤ R
  have hdim : D.val.natDegree+M.val.natDegree+(n-gapN-i-j)+gapN=n := by
    rw [D.property.2,M.property.2]; omega
  rw [goldbach_low_CRT_lift D.property.1 M.property.1 hc hdim ⟨hh,hm⟩ g]
  exact hlocal D M hc hu hD hM

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
theorem goldbach_low_sqPart_le {F : K[X]} {b : ℕ}
    (hf : F.Monic) (hkeep : ¬ compactLowSquareBad b F) : (sqPartK F).natDegree ≤ b := by
  by_contra! hb
  obtain ⟨hm,_,_,he⟩ := sqPartK_props hf
  exact hkeep ⟨sqPartK F,hm,hb,⟨sqfCoreK F,he⟩⟩

end
end SuperPolyChar2.Gap


/- Source Part64LowBudget -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part63
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 4000000 in
def goldbachLowSquareCut (n : ℕ) : ℕ := (Nat.clog 2 n)^2

set_option maxHeartbeats 4000000 in
def goldbachLowAxisDegree (n i j : ℕ) : ℕ :=
  let b := goldbachLowSquareCut n
  if (n-gapN-i-j+b) % 2=1 then b else b+1

set_option maxHeartbeats 4000000 in
theorem goldbach_low_axis_parity (n i j : ℕ) :
    (n-gapN-i-j+goldbachLowAxisDegree n i j) % 2=1 ∧
      goldbachLowSquareCut n ≤ goldbachLowAxisDegree n i j ∧
      goldbachLowAxisDegree n i j ≤ goldbachLowSquareCut n+1 := by
  unfold goldbachLowAxisDegree
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_geometry {n i j r : ℕ} (hn : 20000≤n) (hbig : 50000*gapN ≤ n) (hi : 100*i≤11*n)
    (hj : 100*j≤11*n) (hr : 7≤r) (hrn : 500*r≤n)
    (hParity : (n-gapN-i-j+r) % 2=1) :
    let a := n-gapN-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let u := H/3
    let ρ₀ := 12*n/100
    let ρ₁ := 13*n/100
    a+i+j=n-gapN ∧ n/1000≤a ∧ 1≤k ∧ 1≤H ∧ r≤a ∧
      r+2*m=a+1 ∧ r+a=2*k+1 ∧
      i+r+rise+6*H+3≤ρ₁ ∧ j+r+rise+6*H+3≤ρ₀ ∧
      2*ρ₀+5*H+3 ≤ m ∧ ρ₁+6*H+3 ≤ m ∧ ρ₀+ρ₁ ≤ m ∧
      ρ₀<ρ₁ ∧ ρ₁≤n ∧ n/3≤k ∧ 7≤ρ₀ ∧ n/10≤ρ₀ ∧
      3*u≤k ∧ 3*u≤H ∧ i+rise+2*u≤k ∧ j+rise+2*u≤k ∧
      n/5000≤u-n/12000 := by
  dsimp only
  have gs := gap_spec
  repeat' apply And.intro
  all_goals omega

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem goldbach_low_parameters_eventually (P : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      20000≤n ∧ 12000*goldbachLowSquareCut n≤n ∧
      (n+1)^P≤qK K^(goldbachLowSquareCut n) ∧
      ∀ i j : ℕ,
        let r := goldbachLowAxisDegree n i j
        7≤r ∧ 500*r≤n ∧ (n-gapN-i-j+r) % 2=1 ∧
          16*n≤qK K^r ∧ (n+1)^P≤qK K^r := by
  let P₀ := max 2 P
  have hClog := (compactBrun_clog_div 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/24000))
  filter_upwards [eventually_ge_atTop (20000:ℕ),eventually_ge_atTop (2^(2*P₀+1):ℕ),
    compactBrun_clog_atTop.eventually (eventually_ge_atTop (3:ℕ)),hClog]
    with n hn hHuge hCl ht
  let b := goldbachLowSquareCut n
  have hnb : 24000*b≤n := by
    clear * - n b ht hn
    have ht' := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp ht
    have hReal : 24000*(Nat.clog 2 n:ℝ)^2≤(n:ℝ) := by linarith
    unfold b goldbachLowSquareCut
    exact_mod_cast hReal
  have hb : 9≤b := by
    unfold b goldbachLowSquareCut
    exact Nat.pow_le_pow_left hCl 2
  have hp : (n+1)^P₀≤qK K^b :=
    compact_axis_clog_square_absorb (two_le_qK (K:=K)) hHuge
  have hP : (n+1)^P≤qK K^b :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)).trans hp
  have hl : 16*n≤(n+1)^P₀ := by
    have hs : 16≤n+1 := by omega
    have hnn : 16*n≤(n+1)^2 := (Nat.mul_le_mul_left 16 (Nat.le_succ n)).trans
      (by simpa only [pow_two] using Nat.mul_le_mul_right (n+1) hs)
    exact hnn.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨hn, (by omega : 12000*b≤n), hP, ?_⟩
  intro i j r
  obtain ⟨hp₀,hrb,hrb'⟩ := goldbach_low_axis_parity n i j
  have hbr : b≤r := hrb
  have hbr' : r≤b+1 := hrb'
  have hm : qK K^b≤qK K^r := Nat.pow_le_pow_right Fintype.card_pos hbr
  refine ⟨?_,?_,hp₀,hl.trans (hp.trans hm),hP.trans hm⟩
  · clear * - hb hbr
    omega
  · clear * - hn hnb hbr'
    omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_error_power (Cq : ℝ) (hCq : 0≤Cq) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H≠0 → H.natDegree≤n → ∀ i j : ℕ,
        100*i≤11*n → 100*j≤11*n →
        (compactLowError n (goldbachLowAxisDegree n i j) Cq H +
          ((i+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1))*(n:ℝ)^B ≤ 1 := by
  let q : ℝ := qK K
  let P := 9+(B+2)*2
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0<q := zero_lt_one.trans hq
  obtain ⟨C,hC,hShort⟩ := compactLow_short_rate_exp (K:=K)
  have hGateE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/4000)
    (show 0 ≤ Cq*64 by positivity) B 4
  have hShortE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/2048000) hC B 5
  filter_upwards [goldbach_low_parameters_eventually (K:=K) P, hGateE,hShortE]
    with n hparams hGateE hShortE
  obtain ⟨hn,_,hbPow,hAxis⟩ := hparams
  intro H hH hd i j hi hj
  let b := goldbachLowSquareCut n
  let r := goldbachLowAxisDegree n i j
  let N : ℝ := (n:ℝ)+1
  have hN1 : 1≤N := by unfold N; linarith [show (0:ℝ)≤n by positivity]
  obtain ⟨_,hrn,_,_,hrPow⟩ := hAxis i j
  have hrle : r≤n := by
    change 500*r≤n at hrn
    clear * - hrn
    omega
  have hQr : N^P≤q^r := by unfold N q; exact_mod_cast hrPow
  have hQb : N^(B+2) ≤ q^(b+1) := by
    have hb' : N^P≤q^b := by unfold N q; exact_mod_cast hbPow
    exact (pow_le_pow_right₀ hN1 (by unfold P; clear * - B; omega)).trans
      (hb'.trans (pow_le_pow_right₀ hq.le (Nat.le_succ b)))
  have hn₁ : 31≤n := (by decide : 31≤20000).trans hn
  have hii : i≤n := by clear * - hi; omega
  have hjj : j≤n := by clear * - hj; omega
  have hAX := compactLow_axis_regular_power hq0 hn₁ hrle hQr
  have hSquare := compactLow_square_regular_power hq0 hn₁ hii hjj hQb
  have hGE : (Cq*(64*N^4)*q^(-(1/4000:ℝ)*(n:ℝ)))*(n:ℝ)^B≤1/4 := by
    simpa only [mul_assoc] using hGateE
  have hSE := (mul_le_mul_of_nonneg_right (hShort hn hH hd)
      (by positivity : (0:ℝ)≤(n:ℝ)^B)).trans hShortE
  unfold compactLowError
  change (√(65536*N^8*((r:ℝ)+1)/q^r)+_+_+_+_)*(n:ℝ)^B≤1
  simp only [add_mul] at hSquare ⊢
  linarith only [hAX,hGE,hSE,hSquare]


end
end SuperPolyChar2.Gap
