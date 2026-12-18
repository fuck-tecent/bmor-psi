import Conjectures.Erdos.P100.Part018

namespace Diameter100.Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angleLoss_positive {R : ℝ} (hR : 0 < R) : 0 < Direct.angleLoss R := by
  have hQ : 0 < Direct.quotientLoss R := by
    unfold Direct.quotientLoss
    positivity
  have hCap : 0 < Direct.captureLoss R := by
    unfold Direct.captureLoss
    positivity
  have hDir : 0 ≤ Direct.dirLoss R := by
    unfold Direct.dirLoss
    positivity
  unfold Direct.angleLoss
  exact add_pos_of_pos_of_nonneg hR
    (mul_nonneg hCap.le (add_nonneg zero_le_one hDir))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retainedLoss_positive {J : ℝ} (hJ : 0 < J) : 0 < retainedLoss J := by
  have hR : 0 < (256 : ℝ)*J^2 := mul_pos (by norm_num) (pow_pos hJ 2)
  have ha : 0 < Direct.angleLoss (256*J^2) := angleLoss_positive hR
  unfold retainedLoss
  generalize hx : Direct.angleLoss (256*J^2) = x at ha ⊢
  exact mul_pos (by norm_num) (pow_pos ha 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem doublingLoss_positive {J : ℝ} (hJ : 0 < J) : 0 < doublingLoss J := by
  have hR : 0 < (256 : ℝ)*J^2 := mul_pos (by norm_num) (pow_pos hJ 2)
  have ha := angleLoss_positive (R:=256*J^2) hR
  unfold doublingLoss retainedLoss
  dsimp only
  generalize hx : Direct.angleLoss (256*J^2) = x at ha ⊢
  positivity
end Diameter100.Annular

section
namespace Diameter100.Iteration
open scoped Classical
open Filter Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_grid_halves_eventually {C : ℕ} (hC : Klein.RegularIncidence C) (r B : ℕ) :
    ∃ P₀ : ℕ, ∃ D₀ n₀ : ℝ, 1 ≤ D₀ ∧
    ∀ (A : Finset Plane), Separated A → Maximal A → 1 ≤ density A → n₀ ≤ (A.card:ℝ) →
    ∀ (K : ℕ), Contacts.ConicCap A K → (K:ℝ) ≤ (A.card:ℝ)^(19/20:ℝ) →
    ∀ (E : Circle → Finset Link) {H : ℝ}, 0 ≤ H → (∀ z, Network (A ×ˢ A) z H (E z)) →
    ∀ (G : Finset GridTag), G ⊆ gridTags A (graphLevels A) →
    ∀ (c : ℕ), P₀ ≤ 2^c → 40 ≤ (2:ℝ)^c → H ≤ (2:ℝ)^c → 4*density A ≤ (2:ℝ)^c →
    let L := 1+Real.log A.card
    (2:ℝ)^c ≤ L^r → 4*density A ≤ L^4 →
    (∀ t ∈ G, (A.card:ℝ)/L^B ≤ (2:ℝ)^t.1 ∧
      (2:ℝ)^t.1/L^8 ≤ ((min t.2.2.1.card t.2.2.2.card : ℕ):ℝ)) →
    ∀ i k : ℕ, (densityGridBin A E G i k).Halves (7/8:ℝ) (1+(c:ℝ)+i+k)
      (D₀*(A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)) 16 := by
  obtain ⟨P₀,A₀,D₀,hA₀,hD₀,hhalve⟩ := density_grid_halves_of_scale_bounds hC
  let u := (r+26)*16504
  obtain ⟨n₀,hwindow⟩ := eventually_atTop.mp (eventually_grid_cost_window hA₀ u B)
  refine ⟨P₀,D₀,n₀,hD₀,?_⟩
  intro A hs hA hM hn K hK hKp E H hH hE G hG c hP₀ h40 hHc hMc L hc hML hG' i k
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg A.card)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let T := (densityGridBin A E G i k).cells
  let d := Real.sqrt (((2*density A)*(1/2:ℝ)^i)*((2*density A)*(1/2:ℝ)^k))
  have hbin (t : GridTag) (ht : t ∈ T) := density_bin_indices_of_population hA hG ht hL hML
    (hG' t (mem_densityGridBin.mp ht).1).2
  refine hhalve A hs hA hM K hK E hH hE G hG c i k hP₀ h40 hHc hMc hL le_rfl ?_ ?_
  · intro t ht
    let s := (2:ℝ)^t.1
    have hs₀ : 0 ≤ s := by positivity
    have hlong := (hG' t (mem_densityGridBin.mp ht).1).1
    have h := hwindow (A.card:ℝ) hn (P:=1) le_rfl (one_le_pow₀ hL) (Nat.cast_nonneg K) hKp hlong
    have hb : s/L^8 ≤ 2*d*s := calc
      _ = (1/L^8)*s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbin t ht).2.2 hs₀
    exact ⟨((le_div_iff₀ (by positivity : 0 < L^8)).mpr (by simpa only [one_mul] using h.1)).trans hb,
      ((le_div_iff₀ (by positivity : 0 < L^8)).mpr h.2.1).trans hb⟩
  · intro j hj P t ht
    obtain ⟨hi,hk,_⟩ := hbin t ht
    have hj' := hj.le
    have hR : (2:ℝ)^(c+i+k+j) ≤ L^(r+26) := calc
      _ = (2:ℝ)^c*2^i*2^k*2^j := by rw [pow_add,pow_add,pow_add]
      _ ≤ L^r*L^12*L^12*L^2 := by gcongr
      _ = L^(r+12+12+2) := by simp only [pow_add]
      _ = _ := by rw [show r+12+12+2 = r+26 by omega]
    have hP : 1 ≤ P := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hPu : P ≤ L^u := calc
      _ ≤ (L^(r+26))^16504 := pow_le_pow_left₀
        (by positivity : 0 ≤ (2:ℝ)^(c+i+k+j)) hR 16504
      _ = _ := (pow_mul L (r+26) 16504).symm
    exact (hwindow (A.card:ℝ) hn hP hPu (Nat.cast_nonneg K) hKp (hG' t (mem_densityGridBin.mp ht).1).1).2.2
end Diameter100.Iteration
namespace Diameter100.Iteration
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optimal_dyadic_seed (P₀ : ℕ) :
    ∃ M₀ C₀ : ℝ, 1 ≤ M₀ ∧ 1 ≤ C₀ ∧
    ∀ (A : Finset Plane), Separated A → Maximal A → M₀ ≤ density A →
    ∀ t : ℕ, Optimal A t →
    let L := 1+Real.log A.card
    let a := Real.log (100+density A+t)
    1 ≤ a ∧ ∃ c : ℕ, P₀ ≤ 2^c ∧ 40 ≤ (2:ℝ)^c ∧ graphCap t ≤ (2:ℝ)^c ∧
      4*density A ≤ (2:ℝ)^c ∧ (2:ℝ)^c ≤ L^4 ∧ 1+(c:ℝ) ≤ C₀*a := by
  obtain ⟨D,hD,hD'⟩ := logarithmic_density
  obtain ⟨T,hT,hT'⟩ := MotionIncidence.optimal_polylog
  let F : ℝ := 9*(125*4^20)
  have hF (t : ℕ) : graphCap t = F*t := by unfold graphCap F; push_cast; ring
  let G : ℝ := (P₀:ℝ)+40+F+4
  have hF₀ : 0 ≤ F := by positivity
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [hF₀,Nat.cast_nonneg (α:=ℝ) P₀]
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hln₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ := (Real.log G+1)/Real.log 2+2
  have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; linarith [div_nonneg (by linarith : 0 ≤ Real.log G+1) hln₂.le]
  let W := 2*G*(100+D+T)
  have hW : 0 ≤ W := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop W)
  refine ⟨max (10^33) (max N 2),C₀,by have := le_max_left (10^33:ℝ) (max N 2); linarith,hC₀,?_⟩
  intro A hs hm hM t ht L a
  let M := density A
  let n : ℝ := A.card
  let X : ℝ := 100+M+t
  have hM₀ := density_nonneg A
  have hn : 2 ≤ n := (le_max_right N (2:ℝ)).trans ((le_max_right _ _).trans (hM.trans (density_le_card A)))
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg A.card)
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  have hN' : N ≤ n := (le_max_left N (2:ℝ)).trans ((le_max_right _ _).trans (hM.trans (density_le_card A)))
  have hWL : W ≤ L^2 := (hN n hN').trans (calc
    Real.log n ≤ L := by dsimp only [L,n]; linarith
    _ ≤ _ := le_self_pow₀ hL (by decide))
  have hln : Real.log (2+n) ≤ L := calc
    _ ≤ Real.log (2*n) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2+Real.log n := Real.log_mul (by norm_num) (by linarith : n ≠ 0)
    _ ≤ _ := by
      have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      dsimp only [L,n]; linarith
  have hMB : M ≤ D*L^2 := (hD' A hs).trans (mul_le_mul_of_nonneg_left
    (hln.trans (le_self_pow₀ hL (by decide))) hD.le)
  have hTB : (t:ℝ) ≤ T*L^2 := hT' A hs hm ((le_max_left _ _).trans hM) t ht
  have hX : 100 ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hX₀ : 0 < X := by linarith
  have ha : 1 ≤ a := (Real.le_log_iff_exp_le hX₀).mpr (by linarith only [Real.exp_one_lt_d9,hX])
  let U := G*X
  have hUX : X ≤ U := le_mul_of_one_le_left hX₀.le hG
  have hU : 2 ≤ U := (by linarith : 2 ≤ X).trans hUX
  obtain ⟨c,_,hcl,hcu,hc⟩ := dyadic_list_seed hU
  have hcu' : (2:ℝ)^c ≤ L^4 := hcu.trans (calc
    2*U ≤ W*L^2 := by
      have hh : X ≤ (100+D+T)*L^2 := by
        dsimp only [X]
        nlinarith only [hMB,hTB,mul_le_mul_of_nonneg_left hL₂ (by norm_num : (0:ℝ) ≤ 100)]
      calc
        _ = (2*G)*X := by simp only [U,mul_assoc]
        _ ≤ (2*G)*((100+D+T)*L^2) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by simp only [W,mul_assoc]
    _ ≤ L^2*L^2 := mul_le_mul_of_nonneg_right hWL (sq_nonneg _)
    _ = _ := by ring)
  have hU₀ : 0 < U := by linarith
  have hlogU : Real.log U = Real.log G+a := Real.log_mul hG₀.ne' hX₀.ne'
  have hc' : 1+(c:ℝ) ≤ C₀*a := calc
    _ ≤ (Real.log G+a)/Real.log 2+2 := by rw [Real.logb,hlogU] at hc; linarith
    _ ≤ (Real.log G+1)*a/Real.log 2+2*a := by
      have h₂ : (2:ℝ) ≤ 2*a := by linarith only [ha]
      apply add_le_add _ h₂
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hlogG (sub_nonneg.mpr ha)]) hln₂.le
    _ = _ := by dsimp only [C₀]; ring
  have hgP : (P₀:ℝ) ≤ G := by dsimp only [G]; linarith
  have hgF : F ≤ G := by dsimp only [G]; linarith [Nat.cast_nonneg (α:=ℝ) P₀]
  have hg4 : 4 ≤ G := by dsimp only [G]; linarith [Nat.cast_nonneg (α:=ℝ) P₀]
  have hGU : G ≤ U := le_mul_of_one_le_right hG₀.le (by linarith)
  refine ⟨ha,c,?_,(by linarith : 40 ≤ X).trans (hUX.trans hcl),?_,?_,hcu',hc'⟩
  · exact_mod_cast (hgP.trans (hGU.trans hcl))
  · rw [hF]
    exact (mul_le_mul hgF (by dsimp only [X]; linarith) (Nat.cast_nonneg _) hG₀.le).trans hcl
  · exact (mul_le_mul hg4 (by dsimp only [X]; linarith [Nat.cast_nonneg (α:=ℝ) t]) hM₀ hG₀.le).trans hcl
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Filter Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regroup_bin_cost (d n m s x y : ℝ) :
    d*n^2*m*s*(x*y) = (d*x)*(n^2*m*s*y) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SublinearConicCap : Prop :=
  ∃ M₀ : ℝ, ∀ (A : Finset Plane), Separated A → Maximal A → M₀ ≤ density A →
    ∃ K : ℕ, Contacts.ConicCap A K ∧ (K:ℝ) ≤ (A.card:ℝ)^(19/20:ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_decomposition_of_grid_energy {C B : ℕ} (hC : Klein.RegularIncidence C)
    (hconic : SublinearConicCap) (hshort : ShortGridEnergy B) : UniformDecomposition := by
  classical
  obtain ⟨M₁,hconic⟩ := hconic
  obtain ⟨C₂,M₂,k,hC₂,hshort⟩ := short_grid_weight_of_energy B hshort
  obtain ⟨P₀,D₀,n₀,hD₀,hlong⟩ := density_grid_halves_eventually hC 4 B
  obtain ⟨M₃,D₃,hM₃,hD₃,hseed⟩ := optimal_dyadic_seed P₀
  obtain ⟨n₁,hwin⟩ := eventually_atTop.mp (eventually_grid_cost_window (A₀:=1) le_rfl 0 B)
  let M₀ := max M₁ (max M₂ (max M₃ (max n₀ n₁)))
  let m := max k 16
  let Q : ℝ := 32*(10*(8*(C:ℝ)+7))
  let D : ℝ := C₂+Q+D₀*D₃^16
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hD₀' : 0 ≤ D₀ := zero_le_one.trans hD₀
  have hD₃' : 0 ≤ D₃ := zero_le_one.trans hD₃
  have hD : 0 ≤ D := add_nonneg (add_nonneg hC₂ hQ) (mul_nonneg hD₀' (pow_nonneg hD₃' _))
  refine ⟨7/8,D,M₀,m,by norm_num,by norm_num,hD,?_⟩
  intro A hs hm hM t ht E hE _ a b
  have h₁ : M₁ ≤ density A := (le_max_left _ _).trans hM
  have h₂ : M₂ ≤ density A := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have h₃ : M₃ ≤ density A := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM' : 1 ≤ density A := hM₃.trans h₃
  have hn : max n₀ n₁ ≤ (A.card:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (hM.trans (density_le_card A))))
  obtain ⟨K,hK,hKp⟩ := hconic A hs hm h₁
  obtain ⟨ha,c,hP,h40,hH,hMc,hc,hca⟩ := hseed A hs hm h₃ t ht
  let L : ℝ := 1+Real.log A.card
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg A.card)
  have hML : 4*density A ≤ L^4 := hMc.trans hc
  let V := gridTags A (graphLevels A)
  let S := V.filter fun g => g.1 ∈ shortGridLevels A B
  let T := V.filter fun g => (A.card:ℝ)/L^B ≤ (2:ℝ)^g.1 ∧
    ((min g.2.2.1.card g.2.2.2.card : ℕ):ℝ) < (2:ℝ)^g.1/L^8
  let G := V.filter fun g => (A.card:ℝ)/L^B ≤ (2:ℝ)^g.1 ∧
    (2:ℝ)^g.1/L^8 ≤ ((min g.2.2.1.card g.2.2.2.card : ℕ):ℝ)
  have hT : T ⊆ V := Finset.filter_subset ..
  have hG : G ⊆ V := Finset.filter_subset ..
  have hrest : V \ G = S ∪ T := by
    ext g
    simp only [S,T,G,shortGridLevels,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨hg,hn⟩
      by_cases h : (A.card:ℝ)/L^B ≤ (2:ℝ)^g.1
      · exact Or.inr ⟨hg,h,lt_of_not_ge (fun hp => hn ⟨hg,h,hp⟩)⟩
      · exact Or.inl ⟨hg,(mem_gridTags.mp hg).1,lt_of_not_ge h⟩
    · rintro (⟨hg,_,hs'⟩ | ⟨hg,_,ht'⟩)
      · exact ⟨hg,fun hp => hs'.not_ge hp.2.1⟩
      · exact ⟨hg,fun hp => ht'.not_ge hp.2.2⟩
  have hTS : Disjoint S T := Finset.disjoint_left.mpr (fun g hg ht' =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).2).2).not_ge (Finset.mem_filter.mp ht').2.1)
  have hlarge (g : GridTag) (hg : g ∈ T) : L^2 ≤ (2:ℝ)^g.1 ∧ (K:ℝ)*L^2 ≤ (2:ℝ)^g.1 := by
    have h := hwin (A.card:ℝ) ((le_max_right _ _).trans hn) (P:=1) le_rfl
      (by rw [pow_zero]) (Nat.cast_nonneg K) hKp (Finset.mem_filter.mp hg).2.1
    have hp : L^2 ≤ L^8 := pow_le_pow_right₀ hL (by decide)
    exact ⟨hp.trans h.1,(mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K)).trans h.2.1⟩
  have hthin := imbalanced_grid_budget hC A hs hm hK E (fun z => (hE z).1) hL le_rfl
    ((show 2*density A ≤ 4*density A by linarith).trans hML) T hT
    (fun g hg => (Finset.mem_filter.mp hg).2.2.le) hlarge
  have hshort' := hshort A hs hm h₂ E (fun z => (hE z).1)
  have hthin' := (grid_family_weight_eq_sum A E (fun z => (hE z).1) T hT) ▸ hthin
  obtain ⟨R,I,J,hR,hRw,hcover⟩ := densityGrid_cover A hs hM' E (fun z => (hE z).1) G
  refine ⟨R,I,J,densityGridBin A E G,hR,?_,hcover,?_⟩
  · rw [hrest,Finset.sum_union hTS] at hRw
    have hl₀ : 0 ≤ Real.log (100+density A) := Real.log_nonneg (by linarith)
    have hl : Real.log (100+density A) ≤ a := Real.log_le_log (by positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg t))
    have hp : Real.log (100+density A)^k ≤ a^m :=
      (pow_le_pow_left₀ hl₀ hl k).trans (pow_le_pow_right₀ ha (le_max_left _ _))
    have htail : 1 ≤ density A*a^m := one_le_mul_of_one_le_of_one_le hM' (one_le_pow₀ ha)
    have hD' : C₂+Q ≤ D := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ _ := hRw
      _ ≤ (C₂*(A.card:ℝ)^2*density A)*(a^m)+Q*(A.card:ℝ)^2*(density A*a^m) :=
        (add_le_add) (hshort'.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
          (hthin'.trans (le_mul_of_one_le_right (by positivity) htail))
      _ = (C₂+Q)*((A.card:ℝ)^2*density A*a^m) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hD' (by positivity)).trans_eq (by dsimp only [b]; ring)
  · intro i _ k' _ j F hF hsp
    have hcap : 0 ≤ graphCap t := by unfold graphCap; positivity
    have hbin := hlong A hs hm hM' ((le_max_left _ _).trans hn) K hK hKp E hcap hE G hG c hP h40 hH hMc
      hc hML (fun g hg => (Finset.mem_filter.mp hg).2) i k'
    obtain ⟨F',hF',hsp',hcost⟩ := hbin j F hF hsp
    refine ⟨F',hF',hsp',hcost.trans (add_le_add le_rfl ?_)⟩
    let σ : ℝ := (7/8:ℝ)^i*(7/8:ℝ)^k'*(7/8:ℝ)^j
    let p : ℝ := a+i+k'+j
    have hp : 1 ≤ p := by
      change 1 ≤ a at ha
      dsimp only [p]
      linarith only [ha,(Nat.cast_nonneg i : (0:ℝ) ≤ i),(Nat.cast_nonneg k' : (0:ℝ) ≤ k'),
        (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hh : 1+(c:ℝ)+i+k'+j ≤ D₃*p := by
      have hi : 0 ≤ (i:ℝ)+k'+j := by positivity
      have hc' := le_mul_of_one_le_left hi hD₃
      change 1+(c:ℝ) ≤ D₃*a at hca
      dsimp only [p]
      nlinarith only [hca,hc']
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(c:ℝ)+i+k'+j) hh 16
    have hp' : p^16 ≤ p^m := pow_le_pow_right₀ hp (le_max_right _ _)
    have hD' : D₀*D₃^16 ≤ D := le_add_of_nonneg_left (add_nonneg hC₂ hQ)
    calc
      _ = D₀*(A.card:ℝ)^2*density A*σ*(1+(c:ℝ)+i+k'+j)^16 := by simp only [σ,mul_assoc]
      _ ≤ D₀*(A.card:ℝ)^2*density A*σ*(D₃*p)^16 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = D₀*D₃^16*((A.card:ℝ)^2*density A*σ*p^16) := by
        rw [mul_pow]
        exact regroup_bin_cost _ _ _ _ _ _
      _ ≤ D*((A.card:ℝ)^2*density A*σ*p^m) := mul_le_mul hD'
        (mul_le_mul_of_nonneg_left hp' (by positivity)) (by positivity) hD
      _ = _ := by simp only [σ,p,b,mul_assoc]
end Diameter100.Iteration
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Progressions.enlarge_parameter {K : ℝ} {w v : ℕ} (h : Progressions K w)
    (hw : 0 < w) (hWV : w ≤ v) : Progressions K v := by
  intro Z hZ hsmall
  obtain ⟨d,N,L,hd,hi,hs,hc⟩ := h Z hZ hsmall
  have hv : (w:ℝ) ≤ v := Nat.cast_le.mpr hWV
  exact ⟨d,N,L,hd.trans (Real.log_le_log (Nat.cast_pos.mpr hw) hv),hi,hs,
    hc.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotated_scale_count_of_progressions {A F : Finset Plane} (hA : Maximal A) (hF : F ⊆ A)
    (hne : F.Nonempty) (u : Circle) (hp : 1+(u:ℂ) ≠ 0) (hn : 1-(u:ℂ) ≠ 0)
    {c : Plane} {s K M L : ℝ} (hK : 0 < K) (hM : 0 < M) (hL : 0 < L) (hden : density A ≤ M)
    (hsmall : 2*(2*K^3)*M*L < s) (hpop : s/L ≤ F.card) (hin : ∀ x ∈ F, dist x c ≤ s)
    (hd : let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ)); ((Z-Z).card:ℝ) ≤ K*Z.card)
    (w : ℕ) (hw : 1000 ≤ w) (hprog : Progressions K w) (hcover : 2*K^4 ≤ w)
    (hW : 2*K^3 ≤ w) (hWM : 2*M ≤ w) (hangle : 2*(2*(2*K^3)*M*L)^2 ≤ w)
    (E : Finset ℕ) (hE : ∀ i ∈ E, Dense F w (2^i)) : (E.card:ℝ) ≤ scaleLimit w :=
  rotated_count_of_cover_or_doubling hA hF hne u hp hn hK hM hL hden hsmall hpop hin hd w hw
    (Or.inl (hprog.rotated_cover F hne u hcover hd)) hW hWM hangle E hE
end Diameter100.Scales
namespace Diameter100.Annular
open scoped Classical Pointwise
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_disk_scale_count_of_progressions (A X : Finset Plane) (hA : Maximal A) (hx : X ⊆ A)
    {c : Plane} (r : ℕ) (hr : 0 < r) (hin : ∀ x ∈ X, dist x c ≤ 2*(r:ℝ))
    (hM : 0 < density A) {J : ℝ} (hJ : 1 ≤ J) (hm : (r:ℝ) ≤ X.card*J) (hxsize : X.card ≤ r)
    (hscale : shortThreshold J ≤ r) (hcount : DiskCounts X r (256*J^2)) :
    let L := retainedLoss J
    let K := doublingLoss J
    let B := 2*(2*K^3)*density A*(2*L)
    ∃ F ⊆ X, (r:ℝ) ≤ F.card*L ∧ ∀ w : ℕ, 1000 ≤ w → Progressions K w →
      2*K^4 ≤ w → 2*K^3 ≤ (w:ℝ) → 2*density A ≤ (w:ℝ) → 2*B^2 ≤ (w:ℝ) → B < 2*(r:ℝ) →
      ∀ E : Finset ℕ, (∀ i ∈ E, Dense F w (2^i)) → (E.card:ℝ) ≤ scaleLimit w := by
  have hR : 0 < (256:ℝ)*J^2 := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hJ) 2)
  have ha := angleLoss_positive (R:=256*J^2) hR
  have hdata := dense_disk_of_counts X r hr hJ hm hxsize hscale hcount
  dsimp only at hdata
  unfold doublingLoss retainedLoss
  dsimp only
  generalize hθ : Direct.angleLoss (256*J^2) = θ at ha hdata ⊢
  clear hθ
  let L : ℝ := 8*θ^3
  let Q : ℝ := 8*256^2*θ^21
  let K : ℝ := (2*Q+2*256^2*L^5*Q^4)*L
  let B : ℝ := 2*(2*K^3)*density A*(2*L)
  change ∃ F ⊆ X, (r:ℝ) ≤ F.card*L ∧ ∀ w : ℕ, 1000 ≤ w → Progressions K w →
      2*K^4 ≤ w → 2*K^3 ≤ (w:ℝ) → 2*density A ≤ (w:ℝ) → 2*B^2 ≤ (w:ℝ) → B < 2*(r:ℝ) →
      ∀ E : Finset ℕ, (∀ i ∈ E, Dense F w (2^i)) → (E.card:ℝ) ≤ scaleLimit w
  have hL : 0 < L := by dsimp only [L]; positivity
  have hK : 0 < K := by dsimp only [K,Q,L]; positivity
  obtain ⟨F,hF,hf,u,hn,hp,hz⟩ := hdata
  change (r:ℝ) ≤ F.card*L at hf
  change (let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ)); ((Z-Z).card:ℝ) ≤ K*Z.card) at hz
  have hne : F.Nonempty := by
    by_contra! h
    rw [h,Finset.card_empty,Nat.cast_zero,zero_mul] at hf
    exact (Nat.cast_pos.mpr hr).not_ge hf
  refine ⟨F,hF,hf,?_⟩
  intro w hw hprog hc hW hWM ha hs E hE
  exact rotated_scale_count_of_progressions hA (hF.trans hx) hne u hp hn hK hM
    (show 0 < 2*L by positivity) le_rfl hs
    ((div_le_iff₀ (by positivity : 0 < 2*L)).mpr (by nlinarith only [hf]))
    (fun x hx => hin x (hF hx)) hz w hw hprog hc hW hWM ha E hE
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disk_population_of_progressions (A U : Finset Plane) (hA : Maximal A) (hU : U ⊆ A)
    {c : Plane} (r : ℕ) (hr : 0 < r) (hin : ∀ x ∈ U, dist x c ≤ 2*(r:ℝ))
    (hM : 0 < density A) (J : ℕ) (hJ : 1 ≤ J) (hscale : shortThreshold J ≤ r)
    (hcount : ∀ X ⊆ U, X.card ≤ r → DiskCounts X r (256*(J:ℝ)^2))
    (cells : Finset (Finset Plane)) (hsub : ∀ S ∈ cells, S ⊆ U)
    (hlam : ∀ S ∈ cells, ∀ T ∈ cells, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (I : Plane → Finset ℕ) {Q : ℝ} (hQ : 0 ≤ Q) (N : ℕ) (hN : ∀ x ∈ U, (I x).card ≤ N)
    (hI : ∀ x ∈ U, ∀ i ∈ I x, ∃ S ∈ cells, x ∈ S ∧ (2:ℝ)^i ≤ Q*S.card ∧
      ∃ b : Plane, ∀ y ∈ S, dist y b ≤ (2:ℝ)^i)
    (w : ℕ) (hw : 1000 ≤ w) :
    let L := retainedLoss J
    let K := doublingLoss J
    let B := 2*(2*K^3)*density A*(2*L)
    Progressions K w → 2*K^4 ≤ (w:ℝ) → 2*K^3 ≤ (w:ℝ) → 2*density A ≤ (w:ℝ) →
      2*B^2 ≤ (w:ℝ) → B < 2*(r:ℝ) →
      Q*U.card*L ≤ (w:ℝ)^2*r →
      (∑ x ∈ U, ((I x).card:ℝ)) ≤ 9*scaleLimit w*U.card+(N:ℝ)*(r/J:ℕ) := by
  classical
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hR : 0 < (256:ℝ)*(J:ℝ)^2 := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hJ') 2)
  have ha := angleLoss_positive (R:=256*(J:ℝ)^2) hR
  unfold doublingLoss retainedLoss
  dsimp only
  generalize hθ : Direct.angleLoss (256*(J:ℝ)^2) = θ at ha ⊢
  let L : ℝ := 8*θ^3
  let Q₀ : ℝ := 8*256^2*θ^21
  let K : ℝ := (2*Q₀+2*256^2*L^5*Q₀^4)*L
  let B : ℝ := 2*(2*K^3)*density A*(2*L)
  change Progressions K w → 2*K^4 ≤ (w:ℝ) → 2*K^3 ≤ (w:ℝ) → 2*density A ≤ (w:ℝ) →
      2*B^2 ≤ (w:ℝ) → B < 2*(r:ℝ) → Q*U.card*L ≤ (w:ℝ)^2*r →
      (∑ x ∈ U, ((I x).card:ℝ)) ≤ 9*scaleLimit w*U.card+(N:ℝ)*(r/J:ℕ)
  intro hprog hcov hW hWM hangle hB hcharge
  have hL : 0 < L := by dsimp only [L]; positivity
  have hlim := scaleLimit_pos w
  apply peel_cost U _ (r/J) (by positivity) (Nat.cast_nonneg N) (fun x hx => Nat.cast_le.mpr (hN x hx))
  intro Y hY hy
  obtain ⟨X,hX,hcard⟩ := Finset.exists_subset_card_eq (min_le_right r Y.card)
  have hxU : X ⊆ U := hX.trans hY
  have hmin : r ≤ X.card*J := by
    rw [hcard]
    rcases le_total r Y.card with h | h
    · rw [min_eq_left h]
      exact Nat.le_mul_of_pos_right r hJ
    rw [min_eq_right h]
    exact ((Nat.div_lt_iff_lt_mul hJ).mp hy).le
  have hcount' : DiskCounts X r (256*(J:ℝ)^2) :=
    hcount X hxU (hcard.trans_le (min_le_left ..))
  have hresult := dense_disk_scale_count_of_progressions A X hA (hxU.trans hU) r hr
    (fun x hx => hin x (hxU hx)) hM hJ' (by exact_mod_cast hmin) (hcard.trans_le (min_le_left ..))
    hscale hcount'
  dsimp only [doublingLoss, retainedLoss] at hresult
  rw [hθ] at hresult
  obtain ⟨F,hF,hpop,hcounts⟩ := hresult
  change (r:ℝ) ≤ F.card*L at hpop
  have hne : F.Nonempty := by
    by_contra! h
    rw [h,Finset.card_empty,Nat.cast_zero,zero_mul] at hpop
    exact (show 0 < (r:ℝ) from Nat.cast_pos.mpr hr).not_ge hpop
  refine ⟨F,hF.trans hX,hne,?_⟩
  refine transfer_dense_levels U F cells hsub hlam I hQ
    (fun x hx => hI x (hxU (hF hx))) w (by omega) ?_ ?_
  · apply le_of_mul_le_mul_right (a := L) _ hL
    calc
      _ ≤ (w:ℝ)^2*r := hcharge
      _ ≤ (w:ℝ)^2*(F.card*L) := mul_le_mul_of_nonneg_left hpop (by positivity)
      _ = _ := by ring
  · intro v hv E hE
    have hwv : (w:ℝ) ≤ v := Nat.cast_le.mpr hv
    exact hcounts v (hw.trans hv) (hprog.enlarge_parameter (by omega) hv)
      (hcov.trans hwv) (hW.trans hwv) (hWM.trans hwv) (hangle.trans hwv) hB E hE
end Diameter100.Annular
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_population_of_disk_counts (A : Finset Plane) (hmax : Maximal A)
    (hM : 0 < density A) (g : Shift) (E : Finset ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (J w : ℕ) (hlarge : 16*Q ≤ J) (hJ : 1 ≤ J) (hw : 1000 ≤ w)
    (hlower : ∀ i ∈ E, Annular.shortThreshold J ≤ (2:ℝ)^i)
    (hcount : ∀ i ∈ E, ∀ U ∈ cells A g i, (2:ℝ)^i ≤ Q*U.card →
      ∀ X ⊆ U, X.card ≤ (2:ℕ)^i → Annular.DiskCounts X ((2:ℕ)^i) (256*(J:ℝ)^2)) :
    let L := Annular.retainedLoss J
    let K := Annular.doublingLoss J
    let B := 2*(2*K^3)*density A*(2*L)
    Scales.Progressions K w → 2*K^4 ≤ (w:ℝ) → 2*K^3 ≤ (w:ℝ) → 2*density A ≤ (w:ℝ) → 2*B^2 ≤ (w:ℝ) →
      (∀ i ∈ E, B < 2*(2:ℝ)^i) → 2*density A*Q*L ≤ (w:ℝ)^2 →
      (∑ i ∈ E, ∑ S ∈ (cells A g i).filter (fun S => (2:ℝ)^i ≤ Q*S.card), (S.card:ℝ)) ≤
        (36*Scales.scaleLimit w+1)*A.card := by
  classical
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hR : 0 < (256:ℝ)*(J:ℝ)^2 := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hJ') 2)
  have ha := Annular.angleLoss_positive (R:=256*(J:ℝ)^2) hR
  unfold Annular.doublingLoss Annular.retainedLoss
  dsimp only
  generalize hθ : Direct.angleLoss (256*(J:ℝ)^2) = θ at ha ⊢
  let L : ℝ := 8*θ^3
  let Q₀ : ℝ := 8*256^2*θ^21
  let K : ℝ := (2*Q₀+2*256^2*L^5*Q₀^4)*L
  let B : ℝ := 2*(2*K^3)*density A*(2*L)
  change Scales.Progressions K w → 2*K^4 ≤ (w:ℝ) → 2*K^3 ≤ (w:ℝ) → 2*density A ≤ (w:ℝ) → 2*B^2 ≤ (w:ℝ) →
      (∀ i ∈ E, B < 2*(2:ℝ)^i) → 2*density A*Q*L ≤ (w:ℝ)^2 →
      (∑ i ∈ E, ∑ S ∈ (cells A g i).filter (fun S => (2:ℝ)^i ≤ Q*S.card), (S.card:ℝ)) ≤
        (36*Scales.scaleLimit w+1)*A.card
  intro hprog hcov hW hWM hangle hB hcharge
  let Dn := fun i => (cells A g i).filter (fun S => (2:ℝ)^i ≤ Q*S.card)
  let P := E.sigma Dn
  let s : (Σ _ : ℕ, Finset Plane) → Finset Plane := fun p => p.2
  have hdata (p : Σ _ : ℕ, Finset Plane) (hp : p ∈ P) :
      p.1 ∈ E ∧ s p ∈ cells A g p.1 ∧ (2:ℝ)^p.1 ≤ Q*(s p).card := by
    obtain ⟨hi,hp'⟩ := Finset.mem_sigma.mp hp
    exact ⟨hi,Finset.mem_filter.mp hp'⟩
  have hlam (p : Σ _ : ℕ, Finset Plane) (hp : p ∈ P) (q : Σ _ : ℕ, Finset Plane) (hq : q ∈ P) :
      Disjoint (s p) (s q) ∨ s p ⊆ s q ∨ s q ⊆ s p := nested (hdata p hp).2.1 (hdata q hq).2.1
  have hphi := Scales.scaleLimit_pos w
  change (∑ i ∈ E, ∑ S ∈ Dn i, (S.card:ℝ)) ≤ _
  rw [Finset.sum_sigma']
  apply le_trans (Laminar.absorb_depth P s A (fun p hp => cell_sub (hdata p hp).2.1) hlam
    (H:=9*Scales.scaleLimit w) (by positivity) ?_) (le_of_eq (by ring))
  intro p hp N
  let U := s p
  let k := p.1
  obtain ⟨hk,hu,hsize⟩ := hdata p hp
  obtain ⟨c,hc,heq⟩ := mem_cells.mp hu
  let b := center g k (address g k c)
  have hdist (x : Plane) (hx : x ∈ U) : dist x b ≤ (2:ℝ)^k := by
    change x ∈ s p at hx
    rw [heq] at hx
    change dist x (center g p.1 (address g p.1 c)) ≤ _
    rw [← (Finset.mem_filter.mp hx).2]
    exact in_disk ..
  have hU : U ⊆ A := cell_sub hu
  have hrad : (U.card:ℝ) ≤ 2*density A*(2:ℝ)^k :=
    disk_bound hmax hU (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (fun x hx => hdist x hx)
  have hcU : c ∈ U := by change c ∈ s p; rw [heq]; exact self_cell hc g _
  let T := Laminar.inside P s U
  let V := fun x => Laminar.members T s x
  let idx := fun x => (V x).image Sigma.fst
  have he (x : Plane) : (idx x).card = Laminar.depth T s x := by
    apply Finset.card_image_of_injOn
    intro q hq a ha hsame
    obtain ⟨hq,hx⟩ := Laminar.mem_members.mp hq
    obtain ⟨ha,hy⟩ := Laminar.mem_members.mp ha
    obtain ⟨hq,_⟩ := Laminar.mem_inside.mp hq
    obtain ⟨ha,_⟩ := Laminar.mem_inside.mp ha
    rcases q with ⟨l,S⟩
    rcases a with ⟨m,R⟩
    change l = m at hsame
    subst m
    have hsr : S = R := by
      by_contra hh
      exact Finset.disjoint_left.mp (cell_disjoint A g l (hdata _ hq).2.1 (hdata _ ha).2.1 hh) hx hy
    subst R
    rfl
  choose I hI hcnt using fun x : Plane => Finset.exists_subset_card_eq (s:=idx x) (min_le_left (idx x).card N)
  let C := T.image s
  have hC (S : Finset Plane) (hS : S ∈ C) : S ⊆ U := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
    exact (Laminar.mem_inside.mp hq).2
  have hnest (S : Finset Plane) (hS : S ∈ C) (R : Finset Plane) (hR : R ∈ C) :
      Disjoint S R ∨ S ⊆ R ∨ R ⊆ S := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hR
    exact hlam q (Laminar.mem_inside.mp hq).1 a (Laminar.mem_inside.mp ha).1
  have hwit (x : Plane) (i : ℕ) (hi : i ∈ I x) :
      ∃ S ∈ C, x ∈ S ∧ (2:ℝ)^i ≤ Q*S.card ∧ ∃ z : Plane, ∀ y ∈ S, dist y z ≤ (2:ℝ)^i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (hI x hi)
    obtain ⟨hq,hx⟩ := Laminar.mem_members.mp hq
    obtain ⟨_,hs,hd⟩ := hdata q (Laminar.mem_inside.mp hq).1
    obtain ⟨a,_,heq⟩ := mem_cells.mp hs
    refine ⟨s q,Finset.mem_image_of_mem _ hq,hx,hd,center g q.1 (address g q.1 a),?_⟩
    intro y hy
    rw [heq] at hy
    rw [← (Finset.mem_filter.mp hy).2]
    exact in_disk ..
  let r := (2:ℕ)^k
  have hr : (r:ℝ) = (2:ℝ)^k := by simp [r]
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hpop := Annular.disk_population_of_progressions A U hmax hU (c:=c) r (by dsimp [r]; positivity)
    (by intro x hx; rw [hr]; linarith only [dist_triangle x b c,hdist x hx,dist_comm b c,hdist c hcU])
    hM J hJ (hr ▸ hlower k hk) (hcount k hk U hu hsize) C hC hnest I hQ N
    (fun x _ => (hcnt x).trans_le (min_le_right ..)) (fun x _ => hwit x) w hw
  dsimp only [Annular.doublingLoss, Annular.retainedLoss] at hpop
  rw [hθ] at hpop
  have hpop := hpop hprog hcov hW hWM hangle (hr ▸ hB k hk) (by
      rw [hr]
      calc
        _ ≤ Q*(2*density A*(2:ℝ)^k)*L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad hQ) hL
        _ = (2*density A*Q*L)*(2:ℝ)^k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcharge (by positivity))
  simp_rw [hcnt,he] at hpop
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have hrem : ((r/J:ℕ):ℝ) ≤ U.card/16 := by
    apply le_of_mul_le_mul_right (a:=(J:ℝ)) _ hj
    have hdiv : ((r/J:ℕ):ℝ)*J ≤ r := by exact_mod_cast Nat.div_mul_le_self r J
    have hh := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg U.card : (0:ℝ) ≤ U.card)
    change (2:ℝ)^k ≤ Q*U.card at hsize
    linarith only [hdiv,hr,hsize,hh]
  exact hpop.trans (by
    change _ ≤ 9*Scales.scaleLimit w*U.card+N*U.card/16
    rw [mul_div_assoc (N:ℝ)]
    gcongr)
end Diameter100.Dyadic
namespace Diameter100.Annular
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev SeedBounded (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ {M J : ℝ}, 1 ≤ M → 1 ≤ J → 0 ≤ f M J ∧ f M J ≤ (256+M+J)^n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seedBounded_const {x : ℝ} (hx : 0 ≤ x) : SeedBounded (fun _ _ => x) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
  refine ⟨m,fun hM hJ => ⟨hx,hm.le.trans ?_⟩⟩
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seedBounded_density : SeedBounded (fun M _ => M) := by
  refine ⟨1,fun hM hJ => ⟨by linarith,?_⟩⟩
  rw [pow_one]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seedBounded_threshold : SeedBounded (fun _ J => J) := by
  refine ⟨1,fun hM hJ => ⟨by linarith,?_⟩⟩
  rw [pow_one]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem SeedBounded.mul {f g : ℝ → ℝ → ℝ} (hf : SeedBounded f) (hg : SeedBounded g) :
    SeedBounded (fun M J => f M J*g M J) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun {M J} hM hJ => ?_⟩
  obtain ⟨hf₀,hf₁⟩ := ha hM hJ
  obtain ⟨hg₀,hg₁⟩ := hb hM hJ
  refine ⟨mul_nonneg hf₀ hg₀,?_⟩
  rw [pow_add]
  exact mul_le_mul hf₁ hg₁ hg₀ (hf₀.trans hf₁)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem SeedBounded.pow {f : ℝ → ℝ → ℝ} (hf : SeedBounded f) (q : ℕ) :
    SeedBounded (fun M J => f M J ^ q) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*q,fun hM hJ => ?_⟩
  obtain ⟨h₀,h₁⟩ := ha hM hJ
  rw [pow_mul]
  exact ⟨pow_nonneg h₀ _,pow_le_pow_left₀ h₀ h₁ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem SeedBounded.add {f g : ℝ → ℝ → ℝ} (hf : SeedBounded f) (hg : SeedBounded g) :
    SeedBounded (fun M J => f M J+g M J) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun {M J} hM hJ => ?_⟩
  let P : ℝ := 256+M+J
  have hP : 1 ≤ P := by dsimp [P]; linarith
  obtain ⟨hf₀,hf₁⟩ := ha hM hJ
  obtain ⟨hg₀,hg₁⟩ := hb hM hJ
  refine ⟨add_nonneg hf₀ hg₀,?_⟩
  change f M J+g M J ≤ P^(max a b+1)
  calc
    _ ≤ P^max a b+P^max a b := add_le_add
      (hf₁.trans (pow_le_pow_right₀ hP (le_max_left _ _)))
      (hg₁.trans (pow_le_pow_right₀ hP (le_max_right _ _)))
    _ = P^max a b*2 := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (pow_nonneg (zero_le_one.trans hP) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seedBounded_angle : SeedBounded (fun _ J => Direct.angleLoss (256*J^2)) := by
  refine ⟨50000,fun {M J} hM hJ => ?_⟩
  let P : ℝ := 256+M+J
  let R := 256*J^2
  have hP : 2 ≤ P := by dsimp only [P]; linarith
  have hr : 1 ≤ R := by
    have h := one_le_pow₀ hJ (n:=2)
    dsimp only [R]
    linarith
  have hR : R ≤ P^7 := calc
    _ ≤ P*P^2 := mul_le_mul (by dsimp only [P]; linarith)
      (pow_le_pow_left₀ (by linarith) (by dsimp only [P]; linarith) 2) (by positivity) (by dsimp only [P]; linarith)
    _ = P^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨?_,(LocalList.motion_losses_of_power hP hr hR).2⟩
  unfold Direct.angleLoss Direct.captureLoss Direct.dirLoss Direct.quotientLoss
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seedBounded_capture : SeedBounded (fun _ J => Direct.captureLoss (256*J^2)) := by
  refine ⟨510,fun {M J} hM hJ => ?_⟩
  let P : ℝ := 256+M+J
  let R := 256*J^2
  have hP : 2 ≤ P := by dsimp only [P]; linarith
  have hr : 1 ≤ R := by
    have h := one_le_pow₀ hJ (n:=2)
    dsimp only [R]
    linarith
  have hR : R ≤ P^7 := calc
    _ ≤ P*P^2 := mul_le_mul (by dsimp only [P]; linarith)
      (pow_le_pow_left₀ (by linarith) (by dsimp only [P]; linarith) 2) (by positivity) (by dsimp only [P]; linarith)
    _ = P^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨?_,(LocalList.motion_losses_of_power hP hr hR).1⟩
  unfold Direct.captureLoss Direct.quotientLoss
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_progression_window :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {M J : ℝ}, 1 ≤ M → 1 ≤ J →
      let P := 256+M+J
      let L := retainedLoss J
      let K := doublingLoss J
      let B := 2*(2*K^3)*M*(2*L)
      shortThreshold J ≤ P^d ∧ B ≤ P^d ∧ ∃ w : ℕ, 2048 ≤ w ∧ Progressions K w ∧
        2*K^4 ≤ (w:ℝ) ∧ 2*K^3 ≤ (w:ℝ) ∧ 2*M ≤ (w:ℝ) ∧ 2*B^2 ≤ (w:ℝ) ∧
        2*M*J*L ≤ (w:ℝ) ∧ Real.log w ≤ C*(1+Real.log P)^8 := by
  have hc {a : ℝ} (ha : 0 ≤ a) := seedBounded_const ha
  have htwo := hc (by norm_num : (0:ℝ) ≤ 2)
  have hs : SeedBounded (fun _ J => 256*J^2) := (hc (by norm_num)).mul (seedBounded_threshold.pow 2)
  have hl : SeedBounded (fun _ J => retainedLoss J) :=
    (hc (by norm_num : (0:ℝ) ≤ 8)).mul (seedBounded_angle.pow 3)
  have hq : SeedBounded (fun _ J => 8*256^2*Direct.angleLoss (256*J^2)^21) :=
    (hc (by norm_num)).mul (seedBounded_angle.pow 21)
  have hk : SeedBounded (fun _ J => doublingLoss J) :=
    ((htwo.mul hq).add (((hc (by norm_num : (0:ℝ) ≤ 2*256^2)).mul (hl.pow 5)).mul (hq.pow 4))).mul hl
  have hB : SeedBounded (fun M J => 2*(2*(doublingLoss J)^3)*M*(2*retainedLoss J)) :=
    ((htwo.mul (htwo.mul (hk.pow 3))).mul seedBounded_density).mul (htwo.mul hl)
  have hcap : SeedBounded (fun _ J => (4*Direct.captureLoss (256*J^2)*(256*J^2)^2)^2) :=
    (((hc (by norm_num : (0:ℝ) ≤ 4)).mul seedBounded_capture).mul (hs.pow 2)).pow 2
  have hterms := (((seedBounded_threshold.pow 2).add (hs.pow 7)).add hcap).add (hl.pow 2)
  have ht : SeedBounded (fun _ J => shortThreshold J) := (hc (by norm_num : (0:ℝ) ≤ 512)).mul hterms
  have hsum := ((((((ht.add hB).add hk).add (htwo.mul (hk.pow 4))).add (htwo.mul (hk.pow 3))).add
    (htwo.mul seedBounded_density)).add (htwo.mul (hB.pow 2))).add
    (((htwo.mul seedBounded_density).mul seedBounded_threshold).mul hl)
  obtain ⟨d,hd⟩ := hsum
  obtain ⟨C,hC,hprog⟩ := exists_quasipoly_progressions
  have hd₁ : 1 ≤ (d:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨d,C*((d:ℝ)+1)^8,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hd₁),?_⟩
  intro M J hM hJ P L K B
  have hP : 1 ≤ P := by dsimp only [P]; linarith
  have hD : 1 ≤ P^d := one_le_pow₀ hP
  have htotal := (hd hM hJ).2
  change shortThreshold J+B+K+2*K^4+2*K^3+2*M+2*B^2+2*M*J*L ≤ P^d at htotal
  obtain ⟨_,hkn⟩ := hk
  obtain ⟨_,hBn⟩ := hB
  obtain ⟨_,htn⟩ := ht
  obtain ⟨_,hLn⟩ := hl
  have hK₀ : 0 ≤ K := (hkn hM hJ).1
  have hB₀ : 0 ≤ B := (hBn hM hJ).1
  have ht₀ : 0 ≤ shortThreshold J := (htn hM hJ).1
  have hL₀ : 0 ≤ L := (hLn hM hJ).1
  have h₃ : 0 ≤ 2*K^3 := by positivity
  have h₄ : 0 ≤ 2*K^4 := by positivity
  have h₅ : 0 ≤ 2*M*J*L := by positivity
  have h₆ : 0 ≤ 2*B^2 := by positivity
  obtain ⟨w,hw,hwP,hp,hwlog⟩ := hprog (P^d) hD
  have hwD : P^d ≤ (w:ℝ) := (le_self_pow₀ hD (by decide : 5 ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hwP)
  have hK : K ≤ P^d := by linarith only [htotal,hB₀,ht₀,h₃,h₄,h₅,h₆,hM]
  refine ⟨by linarith only [htotal,hB₀,hK₀,h₃,h₄,h₅,h₆,hM],
    by linarith only [htotal,ht₀,hK₀,h₃,h₄,h₅,h₆,hM],w,hw,hp.mono hK₀ hK,?_,?_,?_,?_,?_,?_⟩
  · exact (show 2*K^4 ≤ P^d by linarith only [htotal,ht₀,hB₀,hK₀,h₃,h₅,h₆,hM]).trans hwD
  · exact (show 2*K^3 ≤ P^d by linarith only [htotal,ht₀,hB₀,hK₀,h₄,h₅,h₆,hM]).trans hwD
  · exact (show 2*M ≤ P^d by linarith only [htotal,ht₀,hB₀,hK₀,h₃,h₄,h₅,h₆]).trans hwD
  · exact (show 2*B^2 ≤ P^d by linarith only [htotal,ht₀,hB₀,hK₀,h₃,h₄,h₅,hM]).trans hwD
  · exact (show 2*M*J*L ≤ P^d by linarith only [htotal,ht₀,hB₀,hK₀,h₃,h₄,h₆,hM]).trans hwD
  · rw [Real.log_pow] at hwlog
    have hlog := Real.log_nonneg hP
    have hs' : 1+(d:ℝ)*Real.log P ≤ ((d:ℝ)+1)*(1+Real.log P) := by
      nlinarith only [hlog,Nat.cast_nonneg (α:=ℝ) d]
    exact hwlog.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs' 8)
      (zero_le_one.trans hC)).trans_eq (by rw [mul_pow]; ring))
end Diameter100.Annular
namespace Diameter100.Iteration
open scoped Classical
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_scales_below_power {P : ℝ} (hP : 1 ≤ P) (d : ℕ) (E : Finset ℕ)
    (hE : ∀ i ∈ E, (2:ℝ)^i ≤ P^d) :
    (E.card:ℝ) ≤ ((d:ℝ)/Real.log 2+1)*(1+Real.log P) := by
  let a := Real.log (P^d)/Real.log 2
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (one_le_pow₀ hP)) (Real.log_nonneg (by norm_num))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi (i : ℕ) (hi : i ∈ E) : (i:ℝ) ≤ a := by
    apply (le_div_iff₀ hlog).mpr
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^i) (hE i hi)
    rwa [Real.log_pow] at h
  have hsub : E ⊆ Finset.range (⌊a⌋₊+1) := by
    intro i hi'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff ha).mpr (hi i hi')))
  have hcard : (E.card:ℝ) ≤ (⌊a⌋₊:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hlogP := Real.log_nonneg hP
  calc
    _ ≤ a+1 := hcard.trans (add_le_add (Nat.floor_le ha) le_rfl)
    _ = ((d:ℝ)/Real.log 2)*Real.log P+1 := by dsimp only [a]; rw [Real.log_pow]; ring
    _ ≤ _ := by nlinarith only [hlogP, div_nonneg (Nat.cast_nonneg d) hlog.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaleLimit_le_log_sq (w : ℕ) : scaleLimit w ≤ 6400*(1+Real.log w)^2 := by
  unfold scaleLimit
  nlinarith only [Real.log_natCast_nonneg w]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaleLimit_of_log_power {w : ℕ} {C P : ℝ} (hP : 1 ≤ P)
    (hw : Real.log w ≤ C*(1+Real.log P)^8) :
    scaleLimit w ≤ 6400*(C+1)^2*(1+Real.log P)^16 := by
  have h₀ : 0 ≤ 1+Real.log w := by linarith only [Real.log_natCast_nonneg w]
  have h₁ : 1 ≤ 1+Real.log P := le_add_of_nonneg_right (Real.log_nonneg hP)
  have hs : 1+Real.log w ≤ (C+1)*(1+Real.log P)^8 :=
    (add_le_add (one_le_pow₀ h₁ (n:=8)) hw).trans_eq (by rw [add_mul,one_mul,add_comm])
  exact (scaleLimit_le_log_sq w).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hs 2) (by norm_num)).trans_eq
      (by rw [mul_pow,← pow_mul,← mul_assoc]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_short_parameter {M : ℝ} (hM : 1 ≤ M) (q : ℕ) :
    1+Real.log (256+M+(16:ℝ)*2^q) ≤ 4*(Real.log (100+M)+q) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hq : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have hbound : 256+M+(16:ℝ)*2^q ≤ 3*(100+M)*(2:ℝ)^q := by
    nlinarith only [hM₀,hq,mul_nonneg hM₀ (sub_nonneg.mpr hq)]
  have h := Real.log_le_log (by positivity : 0 < 256+M+(16:ℝ)*2^q) hbound
  rw [Real.log_mul (by positivity : 3*(100+M) ≠ 0) (by positivity : (2:ℝ)^q ≠ 0),
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : 100+M ≠ 0),Real.log_pow] at h
  have ha : 1 ≤ Real.log (100+M) := (Real.le_log_iff_exp_le (show 0 < 100+M by positivity)).mpr
    (by linarith only [Real.exp_one_lt_d9,hM₀])
  have h₃ : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h,h₃,ha,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) q) h₂,
    Nat.cast_nonneg (α:=ℝ) q]
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Scales Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ShortRichScales (B : ℕ) : Prop :=
  ∃ M₀ : ℝ, ∀ (A : Finset Plane), Separated A → Maximal A → M₀ ≤ density A →
    ∀ (g : Shift) (i : ℕ), i ∈ shortGridLevels A B → ∀ (J : ℕ),
    1 ≤ J → (J:ℝ) ≤ 64*(1+Real.log A.card) → shortThreshold J ≤ (2:ℝ)^i →
    ∀ U ∈ cells A g i, (2:ℝ)^i ≤ (J:ℝ)*U.card →
      ∀ X ⊆ U, X.card ≤ (2:ℕ)^i → DiskCounts X ((2:ℕ)^i) (256*(J:ℝ)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_grid_energy_of_rich_motions {B : ℕ} (h : ShortRichScales B) : ShortGridEnergy B := by
  obtain ⟨M₀,hcount⟩ := h
  obtain ⟨d,C,hC,hparams⟩ := short_progression_window
  let D : ℝ := 36*6400*(C+1)^2+1+((d:ℝ)/Real.log 2+1)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine short_grid_energy_of_dense_populations B 16
    (C:=D*4^16) (M₀:=max M₀ 1) (by positivity) (le_max_right ..) ?_
  intro A hs hm hM g q hq
  have hM' : 1 ≤ density A := (le_max_right M₀ 1).trans hM
  have hM₀ : M₀ ≤ density A := (le_max_left M₀ 1).trans hM
  let M := density A
  let Q := (2:ℝ)^q
  let J := 16*(2:ℕ)^q
  have hJQ : (J:ℝ) = 16*Q := by simp only [J,Q,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hJ : 1 ≤ J := Nat.succ_le_of_lt (by dsimp only [J]; positivity)
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hQ : 0 ≤ Q := by positivity
  have hJHi : (J:ℝ) ≤ 64*(1+Real.log A.card) := by
    rw [hJQ]
    linarith only [mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 16)]
  let P : ℝ := 256+M+J
  have hAngleR : 0 < (256:ℝ)*(J:ℝ)^2 := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hJ') 2)
  have ha := Annular.angleLoss_positive (R:=256*(J:ℝ)^2) hAngleR
  generalize hθ : Direct.angleLoss (256*(J:ℝ)^2) = θ at ha
  let L : ℝ := 8*θ^3
  let Q₀ : ℝ := 8*256^2*θ^21
  let K : ℝ := (2*Q₀+2*256^2*L^5*Q₀^4)*L
  let R := 2*(2*K^3)*M*(2*L)
  have hseed := hparams hM' hJ'
  dsimp only [Annular.doublingLoss, Annular.retainedLoss] at hseed
  rw [hθ] at hseed
  obtain ⟨ht,hR,w,hw,hp,hK₄,hK₃,hMw,hRw,hU,hwlog⟩ := hseed
  change shortThreshold J ≤ P^d at ht
  change R ≤ P^d at hR
  have hP : 1 ≤ P := by dsimp only [P,M]; linarith only [hM',hJ']
  have hlP : 1 ≤ 1+Real.log P := le_add_of_nonneg_right (Real.log_nonneg hP)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let E := shortGridLevels A B
  let E₁ := E.filter fun i => P^d < (2:ℝ)^i
  let E₂ := E.filter fun i => (2:ℝ)^i ≤ P^d
  let S := fun i => ∑ U ∈ (cells A g i).filter (fun U => (2:ℝ)^i ≤ Q*U.card), (U.card:ℝ)
  have hE₁ : E₁ ⊆ E := Finset.filter_subset ..
  have hcut (i : ℕ) (hi : i ∈ E₁) : P^d < (2:ℝ)^i := (Finset.mem_filter.mp hi).2
  have hQc : Q ≤ (J:ℝ) := by linarith only [hJQ,hQ]
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hpop := dense_population_of_disk_counts A hm (zero_lt_one.trans_le hM') g E₁ hQ J w
    hJQ.ge hJ (by omega) (fun i hi => ht.trans (hcut i hi).le)
    (fun i hi U hU' hd => hcount A hs hm hM₀ g i (hE₁ hi) J hJ hJHi (ht.trans (hcut i hi).le)
      U hU' (hd.trans (mul_le_mul_of_nonneg_right hQc (Nat.cast_nonneg _))))
  dsimp only [Annular.doublingLoss, Annular.retainedLoss] at hpop
  rw [hθ] at hpop
  have hpop := hpop hp hK₄ hK₃ hMw hRw (fun i hi => (hR.trans_lt (hcut i hi)).trans_le
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQc (by positivity : 0 ≤ 2*M)) hL).trans
      (hU.trans (le_self_pow₀ hw₁ (by decide : 2 ≠ 0))))
  clear hθ
  have hE₂ : (E₂.card:ℝ) ≤ ((d:ℝ)/Real.log 2+1)*(1+Real.log P) :=
    card_scales_below_power hP d E₂ fun _ hi => (Finset.mem_filter.mp hi).2
  have hsmall : (∑ i ∈ E₂, S i) ≤ (E₂.card:ℝ)*(A.card:ℝ) := by
    calc
      _ ≤ ∑ i ∈ E₂, (A.card:ℝ) := Finset.sum_le_sum fun i _ => by
        unfold S
        rw [← cell_sum A g i]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => by positivity)
      _ = _ := by simp
  have hpart : E₁ ∪ E₂ = E := by
    ext i
    simp only [E₁,E₂,Finset.mem_union,Finset.mem_filter,← not_lt]
    constructor
    · rintro (⟨hi,_⟩ | ⟨hi,_⟩) <;> exact hi
    · intro hi
      by_cases hp : P^d < (2:ℝ)^i
      · exact Or.inl ⟨hi,hp⟩
      · exact Or.inr ⟨hi,hp⟩
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (hcut _ h₁).not_ge (Finset.mem_filter.mp h₂).2
  have hscale := scaleLimit_of_log_power hP hwlog
  have hexpand : (∑ i ∈ E, S i) ≤ D*(1+Real.log P)^16*(A.card:ℝ) := by
    rw [← hpart,Finset.sum_union hdisj]
    have hmono : (1+Real.log P) ≤ (1+Real.log P)^16 := le_self_pow₀ hlP (by decide)
    have hone : 1 ≤ (1+Real.log P)^16 := one_le_pow₀ hlP
    have h₁ := mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 36)
    have h₂ := mul_le_mul_of_nonneg_left hmono (show 0 ≤ (d:ℝ)/Real.log 2+1 by positivity)
    exact (add_le_add hpop (hsmall.trans (mul_le_mul_of_nonneg_right hE₂ (Nat.cast_nonneg _)))).trans (by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp only [D]
      linarith only [h₁,h₂,hone])
  have hlog := log_short_parameter hM' q
  change 1+Real.log (256+M+16*Q) ≤ 4*(Real.log (100+M)+q) at hlog
  rw [← hJQ] at hlog
  refine hexpand.trans ?_
  calc
    _ ≤ D*(4*(Real.log (100+M)+q))^16*(A.card:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hlP) hlog 16) hD) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ac_rfl
end Diameter100.Iteration
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem discard_of_radius_card {A X : Finset Plane} {r : ℕ} (hr : 0 < r)
    (hM : 1536 ≤ density A) (hR : 1540*(r:ℝ) ≤ A.card) (hX : X.card ≤ r) :
    2*(X.card+(⌊D A/(r:ℝ)⌋₊+1)*(384*r)) ≤ A.card := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hn : 1536*D A ≤ (A.card:ℝ) := calc
    _ ≤ 1536*max 1 (D A) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    _ ≤ _ := (le_div_iff₀ (denom_pos A)).mp hM
  have hD : 0 ≤ D A := Metric.diam_nonneg
  have hfloor := (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg hD hr'.le))
  have hX' : (X.card:ℝ) ≤ r := Nat.cast_le.mpr hX
  exact_mod_cast (show 2*((X.card:ℝ)+((⌊D A/(r:ℝ)⌋₊:ℝ)+1)*(384*(r:ℝ))) ≤ A.card by
    nlinarith only [hn,hfloor,hR,hX'])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_rich_of_annular_bound (A X : Finset Plane) (hs : Separated A) (hx : X ⊆ A)
    {c : Plane} (hc : c ∈ A) (r : ℕ) (hr : 0 < r) (hin : ∀ x ∈ X, dist x c ≤ 2*(r:ℝ))
    (hM : 1536 ≤ density A) (hR : 1540*(r:ℝ) ≤ A.card) (hmr : X.card ≤ r) (hsize : 512*r ≤ X.card^2)
    (hbound : ∀ blue : Finset Label, blue ⊆ A ×ˢ A → Disjoint blue (X ×ˢ X) →
      192*r*A.card ≤ blue.card → blue.card ≤ 384*r*A.card →
      let H := X.card^2/(256*r)
      (∑ b ∈ blue, (low (X ×ˢ X) H b).card) ≤ (9*H+2)*blue.card+4*A.card*X.card^2) :
    RichCounts X r := by
  classical
  let H := X.card^2/(256*r)
  have hH : 0 < H := Nat.div_pos (by omega) (by positivity)
  have hdiscard := discard_of_radius_card hr hM hR hmr
  obtain ⟨blue,hblue,hlo,hhi,hcB⟩ := grouped_contacts A X hs hx hc (by exact_mod_cast hr : (1:ℝ) ≤ r)
    hin (384*r) (by positivity)
  have hB : blue ⊆ A ×ˢ A := hblue.trans (Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset)
  have hn : Disjoint blue (X ×ˢ X) := Finset.disjoint_left.mpr fun p hp hh =>
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (hblue hp)).1).2 (Finset.mem_product.mp hh).1
  have hpop : 192*r*A.card ≤ blue.card := by
    have h := Nat.mul_le_mul_left (192*r) hdiscard
    nlinarith only [hlo,h]
  have hA : 0 < A.card := Finset.card_pos.mpr ⟨c,hc⟩
  have hX : 0 < X.card := by
    by_contra! hh
    rw [show X.card = 0 by omega,zero_pow (by decide : 2 ≠ 0)] at hsize
    omega
  have hu : H*(256*r) ≤ X.card^2 := Nat.div_mul_le_self ..
  have hcoeff : 24*r*(9*H+2) ≤ X.card^2 := by nlinarith only [hu,hsize]
  have hlow := low_charge_budget (hbound blue hB hn hpop hhi) le_rfl hcoeff hpop
  exact rich_of_low_charge A X A blue hB hn r H hr hH (by exact_mod_cast hcB) hlow hpop hA hX
end Diameter100.Annular
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ShortAnnularContactBound (B : ℕ) : Prop :=
  ∃ M₀ : ℝ, ∀ (A : Finset Plane), Separated A → Maximal A → M₀ ≤ density A →
    ∀ (r : ℕ), 0 < r → (r:ℝ) < (A.card:ℝ)/(1+Real.log A.card)^B →
    ∀ (J : ℕ), 1 ≤ J → (J:ℝ) ≤ 64*(1+Real.log A.card) → shortThreshold J ≤ r →
    ∀ (X : Finset Plane), X ⊆ A → X.card ≤ r → 512*r ≤ X.card^2 →
    (r:ℝ) ≤ X.card*diskLoss (256*(J:ℝ)^2) →
    ∀ c ∈ A, (∀ x ∈ X, dist x c ≤ 2*(r:ℝ)) →
    ∀ blue : Finset Label, blue ⊆ A ×ˢ A → Disjoint blue (X ×ˢ X) →
    192*r*A.card ≤ blue.card → blue.card ≤ 384*r*A.card →
    let H := X.card^2/(256*r)
    (∑ b ∈ blue, (low (X ×ˢ X) H b).card) ≤ (9*H+2)*blue.card+4*A.card*X.card^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_rich_scales_of_contact_bound {B : ℕ} (hB : 0 < B) (h : ShortAnnularContactBound B) :
    ShortRichScales B := by
  obtain ⟨M₀,hcontact⟩ := h
  let M₁ : ℝ := max M₀ (max 1536 (Real.exp 1540))
  refine ⟨M₁,?_⟩
  intro A hs hm hM g i hi J hJ hJmax hscale U hU _ X hX hXsize Y hY hYlower hYsize
  have hM₀ : M₀ ≤ density A := (le_max_left _ _).trans hM
  have hM' : 1536 ≤ density A := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hn : Real.exp 1540 ≤ (A.card:ℝ) := (le_max_right (1536:ℝ) _).trans
    ((le_max_right _ _).trans (hM.trans (density_le_card A)))
  have hn₀ : 0 < (A.card:ℝ) := (Real.exp_pos _).trans_le hn
  have hlog : 1540 ≤ Real.log A.card := (Real.le_log_iff_exp_le hn₀).mpr hn
  let L := 1+Real.log A.card
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hL₀ : 1540 ≤ L^B := (show 1540 ≤ L by dsimp only [L]; linarith).trans
    (le_self_pow₀ hL hB.ne')
  let r := (2:ℕ)^i
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr' : (r:ℝ) = (2:ℝ)^i := by simp [r]
  have hwindow : (r:ℝ) < (A.card:ℝ)/L^B := by rw [hr']; exact (Finset.mem_filter.mp hi).2
  have hR : 1540*(r:ℝ) ≤ A.card := by
    have h := (le_div_iff₀ (show 0 < L^B by positivity)).mp hwindow.le
    exact ((mul_le_mul_of_nonneg_right hL₀ (Nat.cast_nonneg r)).trans_eq (mul_comm ..)).trans h
  have hYsize' : Y.card ≤ r := (Finset.card_le_card hY).trans hXsize
  have hYU := hY.trans hX
  have hYA := hYU.trans (cell_sub hU)
  obtain ⟨c,hc,heq⟩ := mem_cells.mp hU
  let b := center g i (address g i c)
  have hcb : dist c b ≤ (2:ℝ)^i := in_disk ..
  have hin (x : Plane) (hx : x ∈ Y) : dist x c ≤ 2*(r:ℝ) := by
    have hx' : x ∈ cell A g i (address g i c) := heq ▸ hYU hx
    have hxb : dist x b ≤ (2:ℝ)^i := by
      dsimp only [b]
      rw [← (Finset.mem_filter.mp hx').2]
      exact in_disk ..
    rw [hr']
    linarith only [dist_triangle x b c,hxb,hcb,dist_comm b c]
  exact short_rich_of_annular_bound A Y hs hYA hc r hr hin hM' hR hYsize' hYsize
    (hcontact A hs hm hM₀ r hr hwindow J hJ hJmax (hr'.symm ▸ hscale) Y hYA hYsize' hYsize hYlower c hc hin)
end Diameter100.Iteration
namespace Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_incidence_and_annular_contacts
    (hregular : ∃ C : ℕ, Klein.RegularIncidence C)
    (hconic : SublinearConicCap)
    (hannular : ∃ B : ℕ, 0 < B ∧ ShortAnnularContactBound B) :
    Erdos100PublicTarget := by
  obtain ⟨C,hC⟩ := hregular
  obtain ⟨B,hB,hcontacts⟩ := hannular
  exact target_of_bin_decomposition (uniform_decomposition_of_grid_energy hC hconic
    (short_grid_energy_of_rich_motions (short_rich_scales_of_contact_bound hB hcontacts)))
end Diameter100.Iteration
end
namespace Diameter100.MotionIncidence
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_shear (S L : Finset (ℝ × ℝ)) :
    ∃ a : ℝ, Set.InjOn (fun p : ℝ × ℝ => p.1+a*p.2) S ∧
      ∀ l ∈ L, 1+a*l.2 ≠ 0 := by
  let A := (S ×ˢ S).image fun p => (p.2.1-p.1.1)/(p.1.2-p.2.2)
  let B := L.image fun l => -1/l.2
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (A ∪ B)
  refine ⟨a,?_⟩
  constructor
  · intro x hx y hy he
    change x.1+a*x.2 = y.1+a*y.2 at he
    by_cases h : x.2 = y.2
    · exact Prod.ext (by rw [h] at he; linarith only [he]) h
    apply False.elim
    apply ha
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩)
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith only [he]
  · intro l hl he
    have hn : l.2 ≠ 0 := by rintro h; rw [h,mul_zero,add_zero] at he; exact one_ne_zero he
    apply ha
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,hl,?_⟩)
    apply (div_eq_iff hn).mpr
    linarith only [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_graph_incidence (S L : Finset (ℝ × ℝ)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (∑ l ∈ L, ((S.filter fun p => p.2 = l.1+p.1*l.2).card:ℝ))*t^2 ≤
      (L.card:ℝ)*t^2+3*((S.card:ℝ)*t)+(L.card:ℝ)^2*t^4 := by
  classical
  obtain ⟨a,hx,ha⟩ := exists_shear S L
  let x (p : ℝ × ℝ) : ℝ := p.1+a*p.2
  let V := S.image x
  let y (u : ℝ) : ℝ := if h : ∃ p ∈ S, x p = u then h.choose.2 else 0
  let g (l : ℝ × ℝ) : Sweep.Line := (-l.2/(1+a*l.2),l.1/(1+a*l.2))
  have hy (p : ℝ × ℝ) (hp : p ∈ S) : y (x p) = p.2 := by
    let h : ∃ v ∈ S, x v = x p := ⟨p,hp,rfl⟩
    rw [show y (x p) = h.choose.2 by dsimp only [y]; rw [dite_eq_left h]]
    exact congrArg Prod.snd (hx h.choose_spec.1 hp h.choose_spec.2)
  have hg : Set.InjOn g L := by
    intro l hl k hk he
    have h₁ : -l.2/(1+a*l.2) = -k.2/(1+a*k.2) := congrArg Prod.fst he
    have h₂ : l.1/(1+a*l.2) = k.1/(1+a*k.2) := congrArg Prod.snd he
    have h₃ := (div_eq_div_iff (ha l hl) (ha k hk)).mp h₁
    have h₄ : l.2 = k.2 := by linarith only [show -l.2*(1+a*k.2) = -l.2-a*l.2*k.2 by ring,
      show -k.2*(1+a*l.2) = -k.2-a*l.2*k.2 by ring,h₃]
    rw [h₄] at h₂
    have h₅ := (div_eq_div_iff (ha k hk) (ha k hk)).mp h₂
    exact Prod.ext (mul_right_cancel₀ (ha k hk) h₅) h₄
  have hlocal (l : ℝ × ℝ) (hl : l ∈ L) :
      (S.filter fun p => p.2 = l.1+p.1*l.2).card ≤ (Sweep.onLine V y (g l)).card := by
    apply Finset.card_le_card_of_injOn x
    · intro p hp
      obtain ⟨hp,hinc⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,?_⟩
      rw [hy p hp]
      change p.2 = l.1/(1+a*l.2)-x p*(-l.2/(1+a*l.2))
      field_simp [ha l hl]
      dsimp only [x]
      linear_combination hinc
    · intro p hp q hq he
      exact hx (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  have hsum : (∑ l ∈ L, ((S.filter fun p => p.2 = l.1+p.1*l.2).card:ℝ)) ≤
      (∑ l ∈ L.image g, ((Sweep.onLine V y l).card:ℝ)) := by
    rw [Finset.sum_image hg]
    exact Finset.sum_le_sum fun l hl => Nat.cast_le.mpr (hlocal l hl)
  have h := Sweep.incidence_inequality V y (L.image g) t ht
  push_cast at h
  rw [Finset.card_image_of_injOn hg,Finset.card_image_of_injOn hx] at h
  exact (mul_le_mul_of_nonneg_right hsum (sq_nonneg t)).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_crossing_incidence (S : Finset OMA.Space) (L : Finset OMA.Pair) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (∑ l ∈ L, ((S.filter fun p => (OMA.esLine l.1 l.2).Contains p).card:ℝ))*t^2 ≤
      (L.card:ℝ)*t^2+3*((S.card:ℝ)*t)+(L.card:ℝ)^2*t^4 := by
  classical
  let b (l : OMA.Pair) : ℝ × ℝ := ((OMA.esLine l.1 l.2).x,(OMA.esLine l.1 l.2).y)
  let v (l : OMA.Pair) : ℝ × ℝ := ((OMA.esLine l.1 l.2).u,(OMA.esLine l.1 l.2).v)
  let U := S.image Prod.snd ∪ L.image b ∪ L.image v
  obtain ⟨a,ha,_⟩ := exists_shear U ∅
  let z (p : ℝ × ℝ) := p.1+a*p.2
  let f (p : OMA.Space) : ℝ × ℝ := (p.1,z p.2)
  let g (l : OMA.Pair) : ℝ × ℝ := (z (b l),z (v l))
  have hf : Set.InjOn f S := by
    intro p hp q hq he
    have ht' : (f p).1 = (f q).1 := congrArg Prod.fst he
    exact Prod.ext ht' (ha
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.snd hp)))
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.snd hq))) (congrArg Prod.snd he))
  have hg : Set.InjOn g L := by
    intro l hl k hk he
    have hb := ha (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hl)))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hk))) (congrArg Prod.fst he)
    have hv := ha (Finset.mem_union_right _ (Finset.mem_image_of_mem v hl))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem v hk)) (congrArg Prod.snd he)
    apply OMA.esLine_injective
    obtain ⟨hb₁,hb₂⟩ := Prod.mk.inj hb
    obtain ⟨hv₁,hv₂⟩ := Prod.mk.inj hv
    cases el : OMA.esLine l.1 l.2
    cases ek : OMA.esLine k.1 k.2
    simp_all [b,v]
  have hlocal (l : OMA.Pair) : (S.filter fun p => (OMA.esLine l.1 l.2).Contains p).card ≤
      ((S.image f).filter fun p => p.2 = (g l).1+p.1*(g l).2).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,?_⟩
      have h₁ := congrArg (fun q : OMA.Space => q.2.1) he
      have h₂ := congrArg (fun q : OMA.Space => q.2.2) he
      dsimp only [OMA.ESLine.atHeight] at h₁ h₂
      dsimp only [f,g,z,b,v]
      linear_combination -h₁-a*h₂
    · intro p hp q hq he
      exact hf (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  have h := planar_graph_incidence (S.image f) (L.image g) t ht
  rw [Finset.sum_image hg,Finset.card_image_of_injOn hg,Finset.card_image_of_injOn hf] at h
  exact (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l _ => Nat.cast_le.mpr (hlocal l)) (sq_nonneg t)).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_excess_incidence (S : Finset OMA.Space) (hS : S.Nonempty) (L : Finset OMA.Pair) :
    let e := (∑ l ∈ L, ((S.filter fun p => (OMA.esLine l.1 l.2).Contains p).card:ℝ))-(L.card:ℝ)
    e ≤ 4*S.card ∨ e^3 ≤ 64*(L.card:ℝ)^2*(S.card:ℝ)^2 := by
  intro e
  rcases le_or_gt e (4*(S.card:ℝ)) with he|he
  · exact Or.inl he
  right
  have hn : 0 < (S.card:ℝ) := Nat.cast_pos.mpr hS.card_pos
  have he₀ : 0 < e := (by positivity : 0 < 4*(S.card:ℝ)).trans he
  let t := 4*(S.card:ℝ)/e
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one he₀).mpr he.le
  have h := es_crossing_incidence S L t ⟨ht.le,ht₁⟩
  have h' : e*t^2 ≤ 3*((S.card:ℝ)*t)+(L.card:ℝ)^2*t^4 := by dsimp only [e]; linarith only [h]
  have ht' : e*t = 4*(S.card:ℝ) := by dsimp only [t]; field_simp
  have hle : (S.card:ℝ) ≤ (L.card:ℝ)^2*t^3 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h',congrArg (fun x : ℝ => x*t) ht']
  apply le_of_mul_le_mul_right (a:=(S.card:ℝ)) _ hn
  have he' := mul_le_mul_of_nonneg_right hle (pow_nonneg he₀.le 3)
  calc
    _ ≤ ((L.card:ℝ)^2*t^3)*e^3 := (mul_comm _ _).le.trans he'
    _ = (L.card:ℝ)^2*(e*t)^3 := by rw [mul_pow,mul_comm (e^3) (t^3),mul_assoc]
    _ = _ := by rw [ht']; ring
end Diameter100.MotionIncidence
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def isolatedLow (R : Finset Label) (H : ℕ) (e : Label) : Finset Label :=
  (low R H e).filter fun r => ∀ q, (carried R q (motion q e r)).card ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mediumMotions (R : Finset Label) (H : ℕ) : Finset Tag :=
  (rich R 1).filter fun t => (carried R t.1 t.2).card ≤ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isolatedLow_selected (R B : Finset Label) (H m : ℕ) (hm : 0 < m)
    (hRB : Disjoint B R) : Cutting.Selected R B (isolatedLow R H) m := by
  classical
  have hsub (e : Label) (r : Label) (hr : r ∈ isolatedLow R H e) : r ∈ neighbors R e :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  refine ⟨fun e _ r hr => (mem_neighbors.mp (hsub e r hr)).1,
    fun e _ r hr => (Contacts.contact_iff ..).mpr (mem_neighbors.mp (hsub e r hr)).2,
    fun e he r hr h => Finset.disjoint_left.mp hRB he (h ▸ (mem_neighbors.mp (hsub e r hr)).1),?_,?_⟩
  · intro e _ r hr
    exact (Finset.mem_filter.mp hr).2 false
  · intro e _ r hr
    exact ((Finset.mem_filter.mp hr).2 true).trans hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem medium_motion_witness {R : Finset Label} {H : ℕ} {e r : Label}
    (h : r ∈ low R H e \ isolatedLow R H e) (hn : e ≠ r) :
    ∃ t ∈ mediumMotions R H, Carries t.1 t.2 e ∧ r ∈ carried R t.1 t.2 := by
  classical
  obtain ⟨hlow,hout⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hnear,hupper⟩ := Finset.mem_filter.mp hlow
  have hq : ¬∀ q, (carried R q (motion q e r)).card ≤ 1 :=
    fun hh => hout (Finset.mem_filter.mpr ⟨hlow,hh⟩)
  push Not at hq
  obtain ⟨q,hq⟩ := hq
  let g := motion q e r
  have hr := mem_neighbors.mp hnear
  obtain ⟨he,hr'⟩ := (Contacts.match_of_contact hr.2 hn).carried_by q
  exact ⟨(q,g),Finset.mem_filter.mpr ⟨(mem_rich (by decide) _).mpr hq,hupper q⟩,
    he,mem_carried.mpr ⟨hr.1,hr'⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem medium_motion_charge (R B : Finset Label) (H : ℕ) (hRB : Disjoint B R) :
    (∑ e ∈ B, ((low R H e) \ isolatedLow R H e).card) ≤
      ∑ t ∈ mediumMotions R H, (carried R t.1 t.2).card*(carried B t.1 t.2).card := by
  classical
  let I := mediumMotions R H
  let w := fun (e : Label) (t : Tag) => if Carries t.1 t.2 e then (carried R t.1 t.2).card else 0
  calc
    _ ≤ ∑ e ∈ B, ∑ t ∈ I, w e t := by
      apply Finset.sum_le_sum
      intro e he
      let F := fun t : Tag => if Carries t.1 t.2 e then carried R t.1 t.2 else ∅
      have hsub : low R H e \ isolatedLow R H e ⊆ I.biUnion F := by
        intro r hr
        have hr' := (mem_neighbors.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1).1
        obtain ⟨t,ht,ht',hm⟩ := medium_motion_witness hr (fun hh => Finset.disjoint_left.mp hRB he (hh ▸ hr'))
        exact Finset.mem_biUnion.mpr ⟨t,ht,by simpa [F,ht'] using hm⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl (by
        intro t _
        by_cases h : Carries t.1 t.2 e <;> simp [F,w,h]))
    _ = ∑ t ∈ I, ∑ e ∈ B, w e t := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp [w,← Finset.sum_filter,carried,Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem low_contacts_of_balanced {C m K k : ℕ} (hc : Klein.Balanced C) (hm : 0 < m) (hk : 0 < k)
    (A : Finset Plane) (R B : Finset Label) (H : ℕ) (hB : B ⊆ A ×ˢ A) (hRB : Disjoint B R)
    (hs : R.card/k ≤ m^2) (hK : Contacts.ConicCap A K) :
    ∑ b ∈ B, (low R H b).card ≤ (LocalList.slope C m)*B.card+LocalList.remainder C m K k R.card+
      ∑ t ∈ mediumMotions R H, (carried R t.1 t.2).card*(carried B t.1 t.2).card := by
  have hsel := Klein.isolation_of_balanced hc hm hk A R B (isolatedLow R H) hB hs
    (isolatedLow_selected R B H m hm hRB) hK
  have hsum : ∑ b ∈ B, (low R H b).card =
      (∑ b ∈ B, (isolatedLow R H b).card)+(∑ b ∈ B, ((low R H b) \ isolatedLow R H b).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => ((Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)).symm.trans
      (Nat.add_comm ..))
  rw [hsum]
  exact Nat.add_le_add hsel (medium_motion_charge R B H hRB)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem medium_motion_layer_sum (R B : Finset Label) (H : ℕ) :
    (∑ t ∈ mediumMotions R H, (carried R t.1 t.2).card*(carried B t.1 t.2).card) =
      ∑ j ∈ Finset.range H, ∑ t ∈ (mediumMotions R H).filter
        (fun t => max 2 (j+1) ≤ (carried R t.1 t.2).card), (carried B t.1 t.2).card := by
  classical
  let I := mediumMotions R H
  let a := fun t : Tag => (carried R t.1 t.2).card
  let b := fun t : Tag => (carried B t.1 t.2).card
  have ha (t : Tag) (ht : t ∈ I) : 2 ≤ a t ∧ a t ≤ H := by
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp ht
    exact ⟨Nat.succ_le_of_lt ((mem_rich (by decide) t).mp hm),hu⟩
  change (∑ t ∈ I, a t*b t) = ∑ j ∈ Finset.range H,
    ∑ t ∈ I.filter (fun t => max 2 (j+1) ≤ a t), b t
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨ha₂,haH⟩ := ha t ht
  have he : (Finset.range H).filter (fun j => max 2 (j+1) ≤ a t) = Finset.range (a t) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,max_le_iff]
    omega
  rw [← Finset.sum_filter,he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem medium_mass_of_layer_bounds :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ (R B : Finset Label) (H : ℕ) {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∀ j < H,
        (∑ t ∈ (mediumMotions R H).filter (fun t => max 2 (j+1) ≤ (carried R t.1 t.2).card),
          ((carried B t.1 t.2).card:ℝ)) ≤
          4*(B.card:ℝ)+a*((j+1:ℕ):ℝ)⁻¹+b*(((j+1:ℕ):ℝ)^(4/3:ℝ))⁻¹+c*(((j+1:ℕ):ℝ)^2)⁻¹) →
      (∑ t ∈ mediumMotions R H, ((carried R t.1 t.2).card:ℝ)*((carried B t.1 t.2).card:ℝ)) ≤
        4*(H:ℝ)*B.card+a*(1+Real.log H)+b*U+c*V := by
  let f := fun j : ℕ => (((j+1:ℕ):ℝ)^(4/3:ℝ))⁻¹
  let g := fun j : ℕ => (((j+1:ℕ):ℝ)^2)⁻¹
  have hf : Summable f := (summable_nat_add_iff (f:=fun j : ℕ => ((j:ℝ)^(4/3:ℝ))⁻¹) 1).mpr
    (Real.summable_nat_rpow_inv.mpr (by norm_num))
  have hg : Summable g := (summable_nat_add_iff (f:=fun j : ℕ => ((j:ℝ)^2)⁻¹) 1).mpr
    (by simpa only [Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 2)))
  refine ⟨∑' j, f j,∑' j, g j,tsum_nonneg (by intro; dsimp only [f]; positivity),
    tsum_nonneg (by intro; dsimp only [g]; positivity),?_⟩
  intro R B H a b c ha hb hc h
  have hcount := congrArg (fun (n : ℕ) => (n:ℝ)) (medium_motion_layer_sum R B H)
  push_cast at hcount
  rw [hcount]
  have ha' : (∑ j ∈ Finset.range H, ((j+1:ℕ):ℝ)⁻¹) ≤ 1+Real.log H := by
    simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log H
  have hsum :
      (∑ j ∈ Finset.range H, (4*(B.card:ℝ)+a*((j+1:ℕ):ℝ)⁻¹+b*f j+c*g j)) ≤
        4*(H:ℝ)*B.card+a*(1+Real.log H)+b*(∑' j, f j)+c*(∑' j, g j) := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
    have hb' := hf.sum_le_tsum (Finset.range H) (fun j _ => by dsimp only [f]; positivity)
    have hc' := hg.sum_le_tsum (Finset.range H) (fun j _ => by dsimp only [g]; positivity)
    rw [show (H:ℝ)*(4*B.card) = 4*(H:ℝ)*B.card by ring]
    exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha' ha))
      (mul_le_mul_of_nonneg_left hb' hb)) (mul_le_mul_of_nonneg_left hc' hc)
  exact (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)).trans hsum
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MotionPointLineBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset Plane) (B : Finset Label), B ⊆ A ×ˢ A →
    ∀ (q : Bool) (I : Finset Motion),
    (∑ g ∈ I, ((carried B q g).card:ℝ)) ≤ 2*(B.card:ℝ)+C*(
      (I.card:ℝ)^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ)+
      (I.card:ℝ)^(2/3:ℝ)*((B.card:ℝ)*A.card)^(1/3:ℝ)+I.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rpow_cardinality_from_tail {x T v : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T)
    (hv : 0 < v) (h : x*v^2 ≤ T) {s : ℝ} (hs : 0 ≤ s) :
    x^s ≤ T^s*(v^((2:ℝ)*s))⁻¹ := by
  have he : (v^2)^s = v^((2:ℝ)*s) := calc
    _ = (v^(2:ℝ))^s := by rw [Real.rpow_two]
    _ = _ := (Real.rpow_mul hv.le 2 s).symm
  exact (Real.rpow_le_rpow hx ((le_div_iff₀ (sq_pos_of_pos hv)).mpr h) hs).trans_eq
    (by rw [Real.div_rpow hT (sq_nonneg v),he,div_eq_mul_inv])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem medium_mass_of_point_line (hbound : MotionPointLineBound) :
    ∃ C D U V : ℝ, 0 ≤ C ∧ 0 < D ∧ 0 ≤ U ∧ 0 ≤ V ∧
    ∀ (A X : Finset Plane) (B : Finset Label), B ⊆ A ×ˢ A → ∀ H : ℕ,
    let T := D*(X.card:ℝ)^3
    let R := X ×ˢ X
    (∑ t ∈ mediumMotions R H, ((carried R t.1 t.2).card:ℝ)*((carried B t.1 t.2).card:ℝ)) ≤
      4*(H:ℝ)*B.card+
      (2*C*T^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ))*(1+Real.log H)+
      (2*C*T^(2/3:ℝ)*((B.card:ℝ)*A.card)^(1/3:ℝ))*U+2*C*T*V := by
  classical
  obtain ⟨C,hC,hinc⟩ := hbound
  obtain ⟨D,hD,hrich⟩ := MotionIncidence.sharp
  obtain ⟨U,V,hU,hV,hdecay⟩ := medium_mass_of_layer_bounds
  refine ⟨C,2*D,U,V,hC,by positivity,hU,hV,?_⟩
  intro A X B hB H T R
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hrel := hdecay R B H (a:=2*C*T^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ))
    (b:=2*C*T^(2/3:ℝ)*((B.card:ℝ)*A.card)^(1/3:ℝ)) (c:=2*C*T)
    (by positivity) (by positivity) (by positivity)
  refine hrel ?_
  intro j _
  let k := max 2 (j+1)
  let F := (mediumMotions R H).filter fun t => k ≤ (carried R t.1 t.2).card
  let G := fun q : Bool => F.filter fun t => t.1=q
  let J := fun q : Bool => (G q).image Prod.snd
  let v : ℝ := j+1
  have hv : 0 < v := by positivity
  have hvk : v ≤ (k:ℝ) := by dsimp only [v,k]; exact_mod_cast le_max_right 2 (j+1)
  have hparity (q : Bool) :
      (∑ t ∈ G q, ((carried B t.1 t.2).card:ℝ)) ≤
        2*(B.card:ℝ)+(C*T^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ))*v⁻¹+
        (C*T^(2/3:ℝ)*((B.card:ℝ)*A.card)^(1/3:ℝ))*(v^(4/3:ℝ))⁻¹+C*T*(v^2)⁻¹ := by
    have hi : Set.InjOn Prod.snd (G q : Set Tag) := by
      intro t ht s hs he
      exact Prod.ext ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hs).2.symm) he
    have hj (g : Motion) (hg : g ∈ J q) : k ≤ (carried R q g).card := by
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨ht,hq⟩ := Finset.mem_filter.mp ht
      exact hq ▸ (Finset.mem_filter.mp ht).2
    have hcard : ((J q).card:ℝ)*(k:ℝ)^2 ≤ T := by
      have h := hrich X X R (Finset.Subset.refl _) q (J q) k (le_max_left ..) hj
      refine h.trans_eq ?_
      simp only [R,T,Finset.card_product,Nat.cast_mul]
      ring
    have htail := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvk 2) (Nat.cast_nonneg ((J q).card))).trans hcard
    have hl := rpow_cardinality_from_tail (Nat.cast_nonneg ((J q).card)) hT hv htail (by norm_num : 0 ≤ (1/2:ℝ))
    have hq' := rpow_cardinality_from_tail (Nat.cast_nonneg ((J q).card)) hT hv htail (by norm_num : 0 ≤ (2/3:ℝ))
    have hc' := (le_div_iff₀ (sq_pos_of_pos hv)).mpr htail
    rw [show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at hl
    rw [show (2:ℝ)*(2/3)=4/3 by norm_num] at hq'
    rw [div_eq_mul_inv] at hc'
    have hsum : (∑ t ∈ G q, ((carried B t.1 t.2).card:ℝ)) =
        ∑ g ∈ J q, ((carried B q g).card:ℝ) := by
      rw [Finset.sum_image hi]
      exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hsum]
    refine (hinc A B hB q (J q)).trans ?_
    calc
      _ ≤ 2*(B.card:ℝ)+C*(T^(1/2:ℝ)*v⁻¹*(B.card:ℝ)^(3/4:ℝ)+
          T^(2/3:ℝ)*(v^(4/3:ℝ))⁻¹*((B.card:ℝ)*A.card)^(1/3:ℝ)+T*(v^2)⁻¹) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hl (by positivity))
            (mul_le_mul_of_nonneg_right hq' (by positivity))) hc') hC)
      _ = _ := by ring
  change (∑ t ∈ F, ((carried B t.1 t.2).card:ℝ)) ≤ _
  have hmap : ∀ t ∈ F, t.1 ∈ (Finset.univ : Finset Bool) := fun t _ => Finset.mem_univ t.1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide,Finset.sum_pair (by decide)]
  exact (add_le_add (hparity false) (hparity true)).trans_eq (by dsimp only [v]; push_cast; ring)
end Diameter100.Annular
namespace Diameter100.Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_of_small_motion_threshold {r m J T : ℕ} (hr : 0 < r) (hJ : 0 < J)
    (hpop : r ≤ m*J) (hsmall : m^2/(256*r) < T) : r < 256*T*J^2 := by
  have h := (Nat.div_lt_iff_lt_mul (show 0 < 256*r by positivity)).mp hsmall
  have hmul : r*r < r*(256*T*J^2) := calc
    _ = r^2 := by ring
    _ ≤ (m*J)^2 := Nat.pow_le_pow_left hpop 2
    _ = m^2*J^2 := by ring
    _ < (T*(256*r))*J^2 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_isolated_cut_parameters {C H J m : ℕ} (hH : 2*(C+10) ≤ H) (hJ : 0 < J)
    (hm : m ≤ 512*J*H) :
    let s := H/(C+10)
    let k := (1024*J*(C+10))^2
    0 < s ∧ 0 < k ∧ m^2/k ≤ s^2 ∧ LocalList.slope C s ≤ H := by
  intro s k
  have hC : 0 < C+10 := by omega
  have hs : 0 < s := Nat.div_pos (by omega) hC
  have hk : 0 < k := by dsimp only [k]; positivity
  have hmod := Nat.mod_lt H hC
  have hsum := Nat.mod_add_div H (C+10)
  change H % (C+10)+(C+10)*s = H at hsum
  have hHs : H ≤ 2*(C+10)*s := by
    nlinarith only [hmod,hsum,Nat.mul_le_mul_left (C+10) (show 1 ≤ s from hs)]
  have hms : m ≤ (1024*J*(C+10))*s := calc
    _ ≤ 512*J*H := hm
    _ ≤ 512*J*(2*(C+10)*s) := Nat.mul_le_mul_left _ hHs
    _ = _ := by ring
  have hquot : m^2/k ≤ s^2 := by
    have hpow := (Nat.pow_le_pow_left hms 2).trans_eq (show ((1024*J*(C+10))*s)^2 = s^2*k by
      dsimp only [k]
      ring)
    exact (Nat.div_le_div_right hpow).trans_eq (Nat.mul_div_cancel _ hk)
  have hslope : LocalList.slope C s ≤ H := by
    unfold LocalList.slope
    rw [max_eq_right (show 1 ≤ s from hs)]
    have hh : (C+10)*s ≤ H := Nat.mul_comm s (C+10) ▸ Nat.div_mul_le_self H (C+10)
    nlinarith only [hh,hs]
  exact ⟨hs,hk,hquot,hslope⟩
end Diameter100.Annular
namespace Diameter100.Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_rpow_then_pow {x s : ℝ} (hx : 0 ≤ x) {j k : ℕ} (h : s*(j:ℝ) = k) :
    (x^s)^j = x^k := by
  calc
    _ = (x^s)^(j:ℝ) := (Real.rpow_natCast _ _).symm
    _ = x^(s*(j:ℝ)) := (Real.rpow_mul hx _ _).symm
    _ = _ := by rw [h,Real.rpow_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_first_term {r m n L : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hL : 1 ≤ L)
    (a : ℕ) (hpop : r ≤ m*L^a) (hwindow : r*L^(2*a+12) ≤ n) :
    (m^3)^(1/2:ℝ)*(r*n)^(3/4:ℝ)*L^3 ≤ m^2*n := by
  have hL₀ := zero_le_one.trans hL
  have hr₂ := pow_le_pow_left₀ hr hpop 2
  have hp : (L^a)^2 = L^(2*a) := by rw [← pow_mul,Nat.mul_comm a 2]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  calc
    _ = (m^6*n^3*r*L^12)*r^2 := by
      simp only [mul_pow]
      rw [short_rpow_then_pow (pow_nonneg hm 3) (by norm_num : (1/2:ℝ)*(4:ℕ) = (2:ℕ)),
        short_rpow_then_pow (mul_nonneg hr hn) (by norm_num : (3/4:ℝ)*(4:ℕ) = (3:ℕ))]
      ring
    _ ≤ (m^6*n^3*r*L^12)*(m*L^a)^2 := mul_le_mul_of_nonneg_left hr₂ (by positivity)
    _ = (m^8*n^3)*(r*L^(2*a+12)) := by rw [mul_pow,hp,pow_add]; ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left hwindow (by positivity : 0 ≤ m^8*n^3)).trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_second_term {r m n L : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n) (hL : 1 ≤ L)
    (hwindow : r*L^9 ≤ n) : (m^3)^(2/3:ℝ)*(r*n^2)^(1/3:ℝ)*L^3 ≤ m^2*n := by
  have hL₀ := zero_le_one.trans hL
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  calc
    _ = (m^6*n^2)*(r*L^9) := by
      simp only [mul_pow]
      rw [short_rpow_then_pow (pow_nonneg hm 3) (by norm_num : (2/3:ℝ)*(3:ℕ) = (2:ℕ)),
        short_rpow_then_pow (mul_nonneg hr (sq_nonneg n)) (by norm_num : (1/3:ℝ)*(3:ℕ) = (1:ℕ))]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hwindow (by positivity : 0 ≤ m^6*n^2)).trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem medium_radius_error {C D U V n L r m b : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hn : 0 ≤ n) (hL : 1 ≤ L) (hr : 0 ≤ r) (hm : 0 ≤ m) (hb : 0 ≤ b) (hmr : m ≤ r)
    (hbnd : b ≤ 384*r*n) (a B H : ℕ) (hB : 2*a+12 ≤ B) (hpop : r ≤ m*L^a)
    (hwindow : r*L^B ≤ n) (hlog : 1+Real.log H ≤ 2*L)
    (hfirst : 4*C*D^(1/2:ℝ)*384^(3/4:ℝ) ≤ L^2)
    (hsecond : 2*C*D^(2/3:ℝ)*384^(1/3:ℝ)*U ≤ L^3) (hthird : 2*C*D*V ≤ L^B) :
    let T := D*m^3
    (2*C*T^(1/2:ℝ)*b^(3/4:ℝ))*(1+Real.log H)+
      (2*C*T^(2/3:ℝ)*(b*n)^(1/3:ℝ))*U+2*C*T*V ≤ 3*n*m^2 := by
  intro T
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hw {j : ℕ} (hj : j ≤ B) : r*L^j ≤ n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hj) hr).trans hwindow
  have h₁ := short_first_term hr hm hn hL a hpop (hw hB)
  have h₂ := short_second_term hr hm hn hL (hw (by omega))
  have hlog₀ : 0 ≤ 1+Real.log H := by linarith only [Real.log_natCast_nonneg H]
  have hfirstTerm : (2*C*T^(1/2:ℝ)*b^(3/4:ℝ))*(1+Real.log H) ≤ n*m^2 := calc
    _ ≤ (2*C*T^(1/2:ℝ)*(384*(r*n))^(3/4:ℝ))*(2*L) := by
      have hb' : b ≤ 384*(r*n) := by simpa only [mul_assoc] using hbnd
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hb' (by norm_num)) (by positivity))
        hlog hlog₀ (by positivity)
    _ = (4*C*D^(1/2:ℝ)*384^(3/4:ℝ))*((m^3)^(1/2:ℝ)*(r*n)^(3/4:ℝ)*L) := by
      dsimp only [T]
      rw [Real.mul_rpow hD (pow_nonneg hm 3),Real.mul_rpow (by norm_num) (mul_nonneg hr hn)]
      ring
    _ ≤ L^2*((m^3)^(1/2:ℝ)*(r*n)^(3/4:ℝ)*L) := mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = (m^3)^(1/2:ℝ)*(r*n)^(3/4:ℝ)*L^3 := by ring
    _ ≤ _ := h₁.trans_eq (mul_comm ..)
  have hsecondTerm : (2*C*T^(2/3:ℝ)*(b*n)^(1/3:ℝ))*U ≤ n*m^2 := calc
    _ ≤ (2*C*T^(2/3:ℝ)*(384*(r*n^2))^(1/3:ℝ))*U := by
      have hbn : b*n ≤ 384*(r*n^2) := (mul_le_mul_of_nonneg_right hbnd hn).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hb hn) hbn (by norm_num)) (by positivity)) hU
    _ = (2*C*D^(2/3:ℝ)*384^(1/3:ℝ)*U)*((m^3)^(2/3:ℝ)*(r*n^2)^(1/3:ℝ)) := by
      dsimp only [T]
      rw [Real.mul_rpow hD (pow_nonneg hm 3),Real.mul_rpow (by norm_num) (mul_nonneg hr (sq_nonneg n))]
      ring
    _ ≤ L^3*((m^3)^(2/3:ℝ)*(r*n^2)^(1/3:ℝ)) := mul_le_mul_of_nonneg_right hsecond (by positivity)
    _ ≤ _ := (mul_comm ..).le.trans (h₂.trans_eq (mul_comm ..))
  have hthirdTerm : 2*C*T*V ≤ n*m^2 := calc
    _ = (2*C*D*V)*m^3 := by dsimp only [T]; ring
    _ ≤ L^B*m^3 := mul_le_mul_of_nonneg_right hthird (pow_nonneg hm 3)
    _ = (m*L^B)*m^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hmr (pow_nonneg hL₀ _)).trans hwindow) (sq_nonneg m)
  linarith only [hfirstTerm,hsecondTerm,hthirdTerm]
end Diameter100.Annular
namespace Diameter100.Annular
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_mul_power {L x y : ℝ} {a b : ℕ} (hL : 0 ≤ L)
    (hx : x ≤ L^a) (hy : y ≤ L^b) (hy₀ : 0 ≤ y) : x*y ≤ L^(a+b) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy₀ (pow_nonneg hL _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_disk_loss_le_log_power {L : ℝ} (hL : 256 ≤ L) {J : ℕ}
    (hJ : 1 ≤ J) (hJ' : (J:ℝ) ≤ 64*L) :
    let Q := ⌈diskLoss (256*(J:ℝ)^2)⌉₊
    1 ≤ Q ∧ (Q:ℝ) ≤ L^150002 := by
  intro Q
  let R : ℝ := 256*(J:ℝ)^2
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hJ₁ : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hJ₀ : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have hR₁ : 1 ≤ R := by
    have h := one_le_pow₀ hJ₁ (n:=2)
    dsimp only [R]
    linarith
  have hR₀ := zero_le_one.trans hR₁
  have hJ₂ : (J:ℝ) ≤ L^2 := hJ'.trans ((mul_le_mul_of_nonneg_right
    (show (64:ℝ) ≤ L by linarith) hL₀).trans_eq (pow_two L).symm)
  have hR₅ : R ≤ L^5 := calc
    _ ≤ L*(L^2)^2 := mul_le_mul hL (pow_le_pow_left₀ hJ₀ hJ₂ 2) (sq_nonneg _) hL₀
    _ = _ := by rw [← pow_mul,← pow_succ']
  obtain ⟨hcap,hang⟩ := LocalList.motion_losses_of_power (by linarith : 2 ≤ L) hR₁
    (hR₅.trans (pow_le_pow_right₀ hL₁ (by decide : 5 ≤ 7)))
  have hcap₀ : 0 ≤ Direct.captureLoss R := by unfold Direct.captureLoss Direct.quotientLoss; positivity
  have hang₀ : 0 ≤ Direct.angleLoss R := by
    unfold Direct.angleLoss Direct.captureLoss Direct.dirLoss Direct.quotientLoss
    positivity
  have hx : 4*Direct.captureLoss R*R^2 ≤ L^150001 := calc
    _ ≤ L^((1+510)+(5*2)) := short_mul_power hL₀
      (short_mul_power hL₀ (show (4:ℝ) ≤ L^1 by simpa only [pow_one] using (show 4 ≤ L by linarith)) hcap hcap₀)
      (by rw [pow_mul]; exact pow_le_pow_left₀ hR₀ hR₅ 2) (sq_nonneg _)
    _ ≤ _ := pow_le_pow_right₀ hL₁ (by norm_num)
  have hy : 8*Direct.angleLoss R^3 ≤ L^150001 := calc
    _ ≤ L^(1+(50000*3)) := short_mul_power hL₀
      (show (8:ℝ) ≤ L^1 by simpa only [pow_one] using (show 8 ≤ L by linarith))
      (by rw [pow_mul]; exact pow_le_pow_left₀ hang₀ hang 3) (pow_nonneg hang₀ _)
    _ ≤ _ := le_rfl
  have hD : diskLoss R ≤ L^150001 := max_le (hR₅.trans (pow_le_pow_right₀ hL₁ (by norm_num))) (max_le hx hy)
  have hD₁ : 1 ≤ diskLoss R := hR₁.trans (le_max_left _ _)
  have hD₀ := zero_le_one.trans hD₁
  have hQ₁ : (1:ℝ) ≤ Q := hD₁.trans (Nat.le_ceil _)
  refine ⟨by exact_mod_cast hQ₁,?_⟩
  calc
    _ ≤ diskLoss R+1 := (Nat.ceil_lt_add_one hD₀).le
    _ ≤ L^150001+L^150001 := add_le_add hD (one_le_pow₀ hL₁)
    _ = L^150001*2 := (mul_two _).symm
    _ ≤ L^150001*L := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hL₀ _)
    _ = _ := (pow_succ L 150001).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_short_conic_budget (e v : ℕ) (S : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      let L := 1+Real.log n
      S ≤ L ∧ 2 ≤ L ∧ 1 ≤ n ∧ ∀ K : ℝ, 0 ≤ K → K ≤ n^(19/20:ℝ) →
        L^e*(K+1+L^v) ≤ n := by
  let d := max (e+2) v
  have hprog := Scales.eventually_quasipolynomial_uniform
    (show 0 < (d:ℝ)+1 by positivity) (show (0:ℝ) < 1/100 by norm_num) 1 1
  filter_upwards [hprog, Real.tendsto_log_atTop.eventually_ge_atTop (max S 1), eventually_ge_atTop (1:ℝ)]
    with n hp hlog hn
  let L := 1+Real.log n
  have hlog₁ : 1 ≤ Real.log n := (le_max_right _ _).trans hlog
  have hL : 2 ≤ L := by dsimp only [L]; linarith
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hlogL : Real.log L ≤ 1+Real.log (Real.log n) := calc
    _ ≤ Real.log (2*Real.log n) := Real.log_le_log hL₀ (by dsimp only [L]; linarith)
    _ = Real.log 2+Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ _ := add_le_add (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]) le_rfl
  have hLbound : L^d ≤ n^(1/100:ℝ) := by
    apply hp (K:=Real.log n) hlog₁ (by positivity : 0 < L^d) (by rw [pow_one])
    rw [Real.log_pow,pow_one]
    exact (mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ (d:ℝ)+1 by linarith)
        (by linarith only [Real.log_nonneg hlog₁] : 0 ≤ 1+Real.log (Real.log n)))
  have hLf {i : ℕ} (hi : i ≤ d) : L^i ≤ n^(1/100:ℝ) := (pow_le_pow_right₀ hL₁ hi).trans hLbound
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hnin : (1:ℝ) ≤ n^(19/20:ℝ) := Real.one_le_rpow hn (by norm_num)
  have hpow : n^(1/100:ℝ) ≤ n^(19/20:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hSL : S ≤ L := (le_max_left S (1:ℝ)).trans (hlog.trans
    (show Real.log n ≤ L by change Real.log n ≤ 1+Real.log n; linarith))
  refine ⟨hSL,hL,hn,?_⟩
  intro K _ hK
  have hsum : K+1+L^v ≤ 3*n^(19/20:ℝ) := by
    have hv := (hLf (le_max_right _ _)).trans hpow
    linarith only [hK,hnin,hv]
  have hL₂ : (3:ℝ) ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-2)]
  calc
    _ ≤ L^e*(3*n^(19/20:ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ L^e*(L^2*n^(19/20:ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hL₂ (by positivity)) (by positivity)
    _ = L^(e+2)*n^(19/20:ℝ) := by rw [pow_add,mul_assoc]
    _ ≤ n^(1/100:ℝ)*n^(19/20:ℝ) := mul_le_mul_of_nonneg_right (hLf (le_max_left _ _)) (by positivity)
    _ = n^((1/100:ℝ)+19/20) := (Real.rpow_add hn₀ _ _).symm
    _ ≤ n := (Real.rpow_le_rpow_of_exponent_le hn (show (1/100:ℝ)+19/20 ≤ (1:ℝ) by norm_num)).trans_eq
      (Real.rpow_one n)
end Diameter100.Annular
namespace Diameter100.Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_cut_coefficient_of_log {L : ℝ} (hL : 190 ≤ L) (a T Q : ℕ)
    (hT : (T:ℝ) ≤ L) (hQ : (Q:ℝ) ≤ L^a) :
    (((2*(94*(T*Q)^2+1))^121:ℕ):ℝ) ≤ L^(((1+a)*2+1)*121) := by
  push_cast
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hTQ : (T:ℝ)*(Q:ℝ) ≤ L^(1+a) := by
    rw [pow_add,pow_one]
    exact mul_le_mul hT hQ (Nat.cast_nonneg _) hL₀
  have h₂ : ((T:ℝ)*(Q:ℝ))^2 ≤ L^((1+a)*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hTQ 2
  have h := one_le_pow₀ hL₁ (n:=(1+a)*2)
  have h' : 2*(94*((T:ℝ)*(Q:ℝ))^2+1) ≤ L^((1+a)*2+1) := calc
    _ ≤ 190*L^((1+a)*2) := by linarith only [h₂,h]
    _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hL (pow_nonneg hL₀ _)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h' _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_isolated_cut_error {L n : ℝ} (hL : 2 ≤ L) (e C m r s K k : ℕ)
    (hmr : m ≤ r) (hs : s ≤ m) (hC : (C:ℝ)+4 ≤ L)
    (hcut : (((2*(94*k+1))^121:ℕ):ℝ) ≤ L^e)
    (hK : L^(e+2)*((K:ℝ)+1) ≤ n) (hr : L^(e+2)*(r:ℝ) ≤ n) :
    (LocalList.remainder C s K k (m^2):ℝ) ≤ n*(m:ℝ)^2 := by
  unfold LocalList.remainder
  push_cast
  have hL₀ : 0 ≤ L := by linarith
  have hdiv : ((m^2/k:ℕ):ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.div_le_self (m^2) k
  have hs₃ : (s:ℝ)^3 ≤ (r:ℝ)*(m:ℝ)^2 := by
    rw [pow_succ']
    exact mul_le_mul (Nat.cast_le.mpr (hs.trans hmr))
      (pow_le_pow_left₀ (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) 2) (sq_nonneg _) (Nat.cast_nonneg _)
  have hbrace : 2*((K:ℝ)+1)*(m:ℝ)^2+((C:ℝ)*(s:ℝ)^3+2*(K:ℝ)*((m^2/k:ℕ):ℝ)) ≤
      ((C:ℝ)+4)*((K:ℝ)+1+r)*(m:ℝ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hs₃ (Nat.cast_nonneg C)
    have h₂ := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2*(K:ℝ))
    have h₃ := mul_nonneg (by positivity : 0 ≤ (C:ℝ)*((K:ℝ)+1)+4*r) (sq_nonneg (m:ℝ))
    nlinarith only [h₁,h₂,h₃,sq_nonneg (m:ℝ)]
  have hbudget : L^(e+1)*((K:ℝ)+1+r) ≤ n := by
    have hs : L^(e+2)*((K:ℝ)+1+r) ≤ 2*n := by
      simpa only [mul_add,two_mul] using add_le_add hK hr
    have h2 : 2*(L^(e+1)*((K:ℝ)+1+r)) ≤ L^(e+2)*((K:ℝ)+1+r) := calc
      _ = (2*L^(e+1))*((K:ℝ)+1+r) := by ring
      _ ≤ _ := by
        rw [show e+2 = (e+1)+1 by omega,pow_succ' L (e+1)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (pow_nonneg hL₀ _)) (by positivity)
    linarith only [h2.trans hs]
  have hcut' : (2*(94*(k:ℝ)+1))^121 ≤ L^e := by exact_mod_cast hcut
  calc
    _ ≤ L^e*(((C:ℝ)+4)*((K:ℝ)+1+r)*(m:ℝ)^2) := mul_le_mul hcut' hbrace (by positivity) (by positivity)
    _ ≤ L^e*(L*((K:ℝ)+1+r)*(m:ℝ)^2) := by gcongr
    _ = (L^(e+1)*((K:ℝ)+1+r))*(m:ℝ)^2 := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)
end Diameter100.Annular
namespace Diameter100.Annular
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_motion_threshold_bounds {r m Q : ℕ} (hr : 0 < r) (hmr : m ≤ r)
    (hsize : 512*r ≤ m^2) (hpop : r ≤ m*Q) :
    let H := m^2/(256*r)
    0 < H ∧ m ≤ 512*Q*H ∧ H ≤ m := by
  intro H
  have hH : 0 < H := Nat.div_pos (by omega) (by positivity)
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide : 2 ≠ 0)] at hsize
    omega
  have hu : m^2 ≤ (512*r)*H := by
    have hmod := Nat.mod_lt (m^2) (show 0 < 256*r by positivity)
    have he := Nat.mod_add_div (m^2) (256*r)
    have h := Nat.mul_le_mul_left (256*r) (show 1 ≤ H from hH)
    change m^2 % (256*r)+(256*r)*H = _ at he
    nlinarith only [he,hmod,h]
  refine ⟨hH,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c:=m) _ hm
    calc
      _ = m^2 := by ring
      _ ≤ (512*r)*H := hu
      _ ≤ (512*(m*Q))*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpop)
      _ = _ := by ring
  · have h := Nat.mul_le_mul_left m (show m ≤ 256*r by omega)
    have he : m^2 ≤ m*(256*r) := by simpa only [pow_two] using h
    exact (Nat.div_le_div_right he).trans_eq (Nat.mul_div_cancel _ (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_low_contacts_of_cubic (A X : Finset Plane) (B : Finset Label) {r Q K : ℕ}
    (hr : 0 < r) (hQ : 0 < Q) (hmr : X.card ≤ r) (hsize : 512*r ≤ X.card^2) (hpop : r ≤ X.card*Q)
    (hB : B ⊆ A ×ˢ A) (hn : Disjoint B (X ×ˢ X)) (hK : Contacts.ConicCap A K)
    (hscale : (2*(94*(512*Q)^2+1))^121*(K+1+r^3) ≤ A.card) :
    let H := X.card^2/(256*r)
    (∑ b ∈ B, (low (X ×ˢ X) H b).card) ≤ (9*H+2)*B.card+4*A.card*X.card^2 := by
  intro H
  let R := X ×ˢ X
  let k := (512*Q)^2
  let C := (2*(94*k+1))^121
  have hk : 0 < k := by dsimp only [k]; positivity
  obtain ⟨hH,hHm,hmH⟩ := short_motion_threshold_bounds hr hmr hsize hpop
  have hR : R.card = X.card^2 := by simp [R,pow_two]
  have hsq : R.card/k ≤ H^2 := by
    have h₂ : R.card ≤ H^2*k := by
      rw [hR]
      exact (Nat.pow_le_pow_left hHm 2).trans_eq (by dsimp only [k]; ring)
    exact (Nat.div_le_div_right h₂).trans_eq (Nat.mul_div_cancel _ hk)
  have hpow : H^5 ≤ X.card^2*r^3 := calc
    _ = H^2*H^3 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hmH 2) (Nat.pow_le_pow_left (hmH.trans hmr) 3)
  have hsub (e : Label) (_ : e ∈ B) : low R H e ⊆ R := fun _ h => (mem_neighbors.mp (Finset.mem_filter.mp h).1).1
  have hm (e : Label) (he : e ∈ B) (x : Label) (hh : x ∈ low R H e) : Match e x :=
    Contacts.match_of_contact (mem_neighbors.mp (Finset.mem_filter.mp hh).1).2
      (fun h => Finset.disjoint_left.mp hn he (h ▸ hsub e he hh))
  have hlow := cut_four hH hk A R B (low R H) hB hsub hm (fun _ _ _ hh => (Finset.mem_filter.mp hh).2) hsq hK
  rw [hR] at hlow
  have herr : C*(4*(K+1)*X.card^2+2*H^5) ≤ 4*A.card*X.card^2 := four_cut_error hscale hpow
  exact hlow.trans (Nat.add_le_add_left herr _)
end Diameter100.Annular
namespace Diameter100.Klein
open Module Submodule
open MotionIncidence
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_affine_plane_cap_of_product {X Y : Finset Plane} {S T : Finset Label}
    (hS : S ⊆ X ×ˢ Y) (hT : T ⊆ S)
    (a b c d : ℝ) (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0))
    (hplane : ∀ r ∈ T, ∀ t : ℝ, a*t+b*((OMA.esLine r.1 r.2).coords t 1)+
      c*((OMA.esLine r.1 r.2).coords t 2)+d=0) : T.card ≤ min X.card Y.card :=
  es_affine_plane_cap_of_carried (carried_card hS true) hT a b c d h hplane
end Diameter100.Klein
namespace Diameter100.Klein
open scoped Classical
open MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESAffinePlaneBound (B : Finset Label) (N : ℕ) : Prop :=
  ∀ T ⊆ B, ∀ a b c d : ℝ, ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0) →
    (∀ r ∈ T, ∀ t : ℝ, a*t+b*((OMA.esLine r.1 r.2).coords t 1)+
      c*((OMA.esLine r.1 r.2).coords t 2)+d=0) → T.card ≤ N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESAffineIncidence : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset OMA.Space) (B : Finset Label) (N : ℕ), ESAffinePlaneBound B N →
    (∑ r ∈ B, ((P.filter fun p => (OMA.esLine r.1 r.2).Contains p).card:ℝ)) ≤ (B.card:ℝ)+C*(
      (P.card:ℝ)^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ)+
      (P.card:ℝ)^(2/3:ℝ)*((B.card:ℝ)*N)^(1/3:ℝ)+P.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def positionTuple (g : Motion) : OMA.Space :=
  (position g 0,position g 1,position g 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positionTuple_inj {g h : Motion} (hg : g.1 ≠ 1) (hh : h.1 ≠ 1)
    (he : positionTuple g = positionTuple h) : g = h := by
  apply position_inj hg hh
  funext i
  fin_cases i
  · exact congrArg (fun p : OMA.Space => p.1) he
  · exact congrArg (fun p : OMA.Space => p.2.1) he
  · exact congrArg (fun p : OMA.Space => p.2.2) he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positionTuple_contains {g : Motion} {r : Label} (hg : g.1 ≠ 1) (hr : Carries false g r) :
    (OMA.esLine r.1 r.2).Contains (positionTuple g) := by
  have h := incident_of_carries hg hr
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact (congrFun h (1:Fin 3)).symm
  · exact (congrFun h (2:Fin 3)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nontranslation_mass (B : Finset Label) (I : Finset Motion) (hI : ∀ g ∈ I, g.1 ≠ 1) :
    let P := I.image positionTuple
    (∑ g ∈ I, ((carried B false g).card:ℝ)) ≤
      ∑ r ∈ B, ((P.filter fun p => (OMA.esLine r.1 r.2).Contains p).card:ℝ) := by
  intro P
  have hswap : (∑ g ∈ I, ((carried B false g).card:ℝ)) =
      ∑ r ∈ B, ((I.filter fun g => Carries false g r).card:ℝ) := by
    simp_rw [carried,← Finset.sum_boole]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun r _ => Nat.cast_le.mpr ?_
  apply Finset.card_le_card_of_injOn positionTuple
  · intro g hg
    obtain ⟨hg,hcarry⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg,positionTuple_contains (hI g hg) hcarry⟩
  · intro g hg k hk he
    exact positionTuple_inj (hI g (Finset.mem_filter.mp hg).1) (hI k (Finset.mem_filter.mp hk).1) he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem motion_point_line_of_affine (h : ESAffineIncidence) : Annular.MotionPointLineBound := by
  obtain ⟨C,hC,hinc⟩ := h
  refine ⟨C,hC,?_⟩
  intro A B hB q I
  let X := A.image (Direct.reflectPoint q)
  let B' := B.image (flipLabel q)
  have hB' : B' ⊆ X ×ˢ A := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (hB hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp₁,hp₂⟩
  have hBcard : B'.card = B.card := Finset.card_image_of_injective _ (flipLabel_inj q)
  have hplane : ESAffinePlaneBound B' A.card := by
    intro T hT a b c d hnon hplane
    exact (es_affine_plane_cap_of_product hB' hT a b c d hnon hplane).trans (min_le_right ..)
  let I₀ := I.filter fun g => g.1 = 1
  let I₁ := I.filter fun g => g.1 ≠ 1
  let P := I₁.image positionTuple
  have hP : P.card ≤ I.card := Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset ..))
  have hne (g : Motion) (hg : g ∈ I₁) : g.1 ≠ 1 := (Finset.mem_filter.mp hg).2
  have htrans : (∑ g ∈ I₀, ((carried B' false g).card:ℝ)) ≤ (B.card:ℝ) := by
    rw [← hBcard]
    exact_mod_cast parallel_sum B' false 1 I₀ (fun _ hg => (Finset.mem_filter.mp hg).2)
  have haff := (nontranslation_mass B' I₁ hne).trans (hinc P B' A.card hplane)
  rw [hBcard] at haff
  have hsplit : (∑ g ∈ I, ((carried B' false g).card:ℝ)) =
      (∑ g ∈ I₀, ((carried B' false g).card:ℝ))+(∑ g ∈ I₁, ((carried B' false g).card:ℝ)) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  calc
    _ ≤ ∑ g ∈ I, ((carried B' false g).card:ℝ) :=
      Finset.sum_le_sum fun g _ => Nat.cast_le.mpr (flipLabel_carries B q g)
    _ ≤ (B.card:ℝ)+((B.card:ℝ)+C*((P.card:ℝ)^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ)+
        (P.card:ℝ)^(2/3:ℝ)*((B.card:ℝ)*A.card)^(1/3:ℝ)+P.card)) := by
      rw [hsplit]
      exact add_le_add htrans haff
    _ = 2*(B.card:ℝ)+C*((P.card:ℝ)^(1/2:ℝ)*(B.card:ℝ)^(3/4:ℝ)+
        (P.card:ℝ)^(2/3:ℝ)*((B.card:ℝ)*A.card)^(1/3:ℝ)+P.card) := by ring
    _ ≤ _ := by gcongr
end Diameter100.Klein
namespace Diameter100.MotionIncidence
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_square_tail {u : ℝ} (hu : 0 < u) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1/(u+j+1)^2) ≤ 1/u-1/(u+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have hx : 0 < u+N := by positivity
    have hx' : 0 < u+N+1 := by positivity
    have h : 1/(u+N+1)^2 ≤ 1/(u+N)-1/(u+N+1) := by
      field_simp
      linarith
    rw [← add_assoc]
    linarith only [ih,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_cube_tail {u : ℝ} (hu : 0 < u) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1/(u+j+1)^3) ≤ 1/u^2-1/(u+N)^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have hx : 0 < u+N := by positivity
    have hx' : 0 < u+N+1 := by positivity
    have h : 1/(u+N+1)^3 ≤ 1/(u+N)^2-1/(u+N+1)^2 := by
      field_simp
      nlinarith only [hx,sq_nonneg (u+N)]
    rw [← add_assoc]
    linarith only [ih,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_of_square_cube_tails {α : Type*} (P : Finset α) (ν : α → ℕ) (N d : ℕ)
    (hd : 0 < d) (hN : ∀ p ∈ P, ν p ≤ N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ k : ℕ, d < k → ((P.filter fun p => k ≤ ν p).card:ℝ) ≤ A/(k:ℝ)^2+B/(k:ℝ)^3) :
    (∑ p ∈ P, (ν p:ℝ)) ≤ (P.card:ℝ)*d+A/d+B/(d:ℝ)^2 := by
  classical
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hpoint (p : α) (hp : p ∈ P) :
      (ν p:ℝ) ≤ d+∑ j ∈ Finset.range N, if d+j+1 ≤ ν p then (1:ℝ) else 0 := by
    have h := hN p hp
    have he : (Finset.range N).filter (fun j => d+j+1 ≤ ν p) = Finset.range (ν p-d) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [Finset.sum_boole,he,Finset.card_range]
    exact_mod_cast (show ν p ≤ d+(ν p-d) by omega)
  calc
    _ ≤ ∑ p ∈ P, ((d:ℝ)+∑ j ∈ Finset.range N, if d+j+1 ≤ ν p then (1:ℝ) else 0) :=
      Finset.sum_le_sum hpoint
    _ = (P.card:ℝ)*d+∑ j ∈ Finset.range N, ((P.filter fun p => d+j+1 ≤ ν p).card:ℝ) := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp only [Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]
    _ ≤ (P.card:ℝ)*d+∑ j ∈ Finset.range N, (A/((d:ℝ)+j+1)^2+B/((d:ℝ)+j+1)^3) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j _
      simpa only [Nat.cast_add,Nat.cast_one] using ht (d+j+1) (by omega)
    _ = (P.card:ℝ)*d+(A*(∑ j ∈ Finset.range N, 1/((d:ℝ)+j+1)^2)+
        B*(∑ j ∈ Finset.range N, 1/((d:ℝ)+j+1)^3)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_one_div]
    _ ≤ _ := by
      have h₂ : (∑ j ∈ Finset.range N, 1/((d:ℝ)+j+1)^2) ≤ 1/(d:ℝ) :=
        (shifted_square_tail hd' N).trans (sub_le_self _ (by positivity))
      have h₃ : (∑ j ∈ Finset.range N, 1/((d:ℝ)+j+1)^3) ≤ 1/(d:ℝ)^2 :=
        (shifted_cube_tail hd' N).trans (sub_le_self _ (by positivity))
      exact (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h₂ hA) (mul_le_mul_of_nonneg_left h₃ hB))).trans_eq
        (by rw [mul_one_div,mul_one_div,← add_assoc])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_of_square_cube_tails_optimized {α : Type*} (P : Finset α) (ν : α → ℕ) (N : ℕ)
    (hN : ∀ p ∈ P, ν p ≤ N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ k : ℕ, 3 ≤ k → ((P.filter fun p => k ≤ ν p).card:ℝ) ≤ A/(k:ℝ)^2+B/(k:ℝ)^3) :
    let p : ℝ := P.card
    (∑ x ∈ P, (ν x:ℝ)) ≤ 4*p+2*p*Real.sqrt (A/p)+2*p*(B/p)^(1/3:ℝ) := by
  intro p
  rcases P.eq_empty_or_nonempty with he|hne
  · simp [p,he]
  have hp : 0 < p := Nat.cast_pos.mpr hne.card_pos
  let u := Real.sqrt (A/p)
  let v := (B/p)^(1/3:ℝ)
  let d : ℕ := ⌈u⌉₊+⌈v⌉₊+2
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := by positivity
  have hd : 2 ≤ d := by dsimp only [d]; omega
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  have hlu : u ≤ (d:ℝ) := (Nat.le_ceil u).trans (by
    exact_mod_cast (show ⌈u⌉₊ ≤ d by dsimp only [d]; omega))
  have hlv : v ≤ (d:ℝ) := (Nat.le_ceil v).trans (by
    exact_mod_cast (show ⌈v⌉₊ ≤ d by dsimp only [d]; omega))
  have hdmax : (d:ℝ) ≤ u+v+4 := by
    dsimp only [d]
    push_cast
    linarith only [Nat.ceil_lt_add_one hu,Nat.ceil_lt_add_one hv]
  have he₁ : p*u^2 = A := by
    dsimp only [u]
    rw [Real.sq_sqrt (div_nonneg hA hp.le)]
    field_simp
  have he₂ : p*v^3 = B := by
    dsimp only [v]
    rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg hB hp.le)]
    rw [show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]
    field_simp
  have h₁ : A/(d:ℝ) ≤ p*u := by
    apply (div_le_iff₀ hd').mpr
    calc
      _ = (p*u)*u := by rw [← he₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlu (mul_nonneg hp.le hu)
  have h₂ : B/(d:ℝ)^2 ≤ p*v := by
    apply (div_le_iff₀ (pow_pos hd' 2)).mpr
    calc
      _ = (p*v)*v^2 := by rw [← he₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hlv 2) (mul_nonneg hp.le hv)
  have h := mass_of_square_cube_tails P ν N d hd₀ hN hA hB (fun k hk => ht k (by omega))
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hdmax hp.le,h₁,h₂])
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem high_degree_count_of_excess {b p k E : ℝ} (hb : 0 < b) (hp : 0 ≤ p)
    (hk : 8 ≤ k) (hkb : Real.sqrt b ≤ k) (hmass : k*p ≤ E+b)
    (he : E ≤ 4*p ∨ E^3 ≤ 64*b^2*p^2) : p ≤ 512*Real.sqrt b := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsq := Real.sq_sqrt hb.le
  have hk₀ : 0 < k := by linarith
  by_cases h : k*p ≤ 2*b
  · apply le_of_mul_le_mul_right (a:=k) _ hk₀
    have h' : (2*Real.sqrt b)*Real.sqrt b ≤ (512*Real.sqrt b)*k := by
      exact (mul_le_mul_of_nonneg_right (show 2*Real.sqrt b ≤ 512*Real.sqrt b by linarith) hs.le).trans
        (mul_le_mul_of_nonneg_left hkb (by positivity))
    calc
      _ = k*p := mul_comm ..
      _ ≤ 2*b := h
      _ = (2*Real.sqrt b)*Real.sqrt b := by nlinarith only [hsq]
      _ ≤ _ := h'
  have hp₀ : 0 < p := by
    by_contra! hp₀
    have heq : p = 0 := le_antisymm hp₀ hp
    simp [heq,show 0 ≤ 2*b by positivity] at h
  have hE : k*p/2 ≤ E := by linarith only [hmass,lt_of_not_ge h]
  have hslope : 4*p ≤ k*p/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hk hp]
  have hcub : E^3 ≤ 64*b^2*p^2 := by
    rcases he with hl|hh
    · have heq : E = k*p/2 := le_antisymm (hl.trans hslope) hE
      exact (h (by linarith only [hmass,heq])).elim
    · exact hh
  have h₁ : (k*p/2)^3 ≤ 64*b^2*p^2 :=
    (pow_le_pow_left₀ (by positivity) hE 3).trans hcub
  have h₂ : k^3*p ≤ 512*b^2 := by
    apply le_of_mul_le_mul_right (a:=p^2) _ (sq_pos_of_pos hp₀)
    nlinarith only [h₁]
  apply le_of_mul_le_mul_left (a:=(Real.sqrt b)^3) _ (pow_pos hs _)
  calc
    _ ≤ k^3*p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hkb _) hp
    _ ≤ 512*b^2 := h₂
    _ = _ := by
      calc
        _ = 512*((Real.sqrt b)^2)^2 := congrArg (fun x : ℝ => 512*x^2) hsq.symm
        _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem high_degree_mass_of_excess {b p q E : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hqp : q ≤ p) (hqb : q ≤ 512*Real.sqrt b)
    (he : E ≤ 4*q ∨ E^3 ≤ 64*b^2*q^2) : E ≤ 4*p+16*p^(1/2:ℝ)*b^(3/4:ℝ) := by
  have hpos : 0 ≤ 4*p+16*p^(1/2:ℝ)*b^(3/4:ℝ) := by positivity
  rcases he with h|h
  · exact (h.trans (mul_le_mul_of_nonneg_left hqp (by norm_num))).trans
      (le_add_of_nonneg_right (by positivity))
  by_cases hE : E ≤ 0
  · exact hE.trans hpos
  have hE₀ : 0 ≤ E := le_of_lt (lt_of_not_ge hE)
  have hp6 : (p^(1/2:ℝ))^6 = p^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp,show (1/2:ℝ)*(6:ℕ) = (3:ℕ) by norm_num,Real.rpow_natCast]
  have hb6 : (b^(3/4:ℝ))^6 = b^4*Real.sqrt b := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hb.le,show (3/4:ℝ)*(6:ℕ) = (4:ℕ)+(1/2:ℝ) by norm_num]
    rw [Real.rpow_add hb,Real.rpow_natCast,← Real.sqrt_eq_rpow]
  have h₁ : E ≤ 16*p^(1/2:ℝ)*b^(3/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
    calc
      _ = (E^3)^2 := by ring
      _ ≤ (64*b^2*q^2)^2 := pow_le_pow_left₀ (pow_nonneg hE₀ _) h 2
      _ = (4096*b^4)*(q^3*q) := by ring
      _ ≤ (4096*b^4)*(p^3*(512*Real.sqrt b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hq hqp _) hqb hq (pow_nonneg hp _)) (by positivity)
      _ ≤ (16:ℝ)^6*p^3*(b^4*Real.sqrt b) := by
        have hprod : 0 ≤ p^3*b^4*Real.sqrt b := by positivity
        nlinarith only [hprod]
      _ = _ := by simp only [mul_pow,hp6,hb6]
  exact h₁.trans (le_add_of_nonneg_left (by positivity))
end Diameter100.MotionIncidence

