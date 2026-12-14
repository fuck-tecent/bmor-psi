import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle001
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle016
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle033
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle044

section
namespace SmoothPred.L5Box
open Filter Finset Real
open scoped BigOperators Classical

def DiskBound (M N : ℕ) (f : ℕ → ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
    ‖∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N, a m * b n * f m n‖ ≤ K

theorem drift_freeze {M N : ℕ} (S : Finset ℕ) (hS : S ⊆ Ioc (M/2) M)
    (f : ℕ → ℕ → ℂ) {K B : ℝ} (hK : 0 ≤ K) (hb : DiskBound M N f K)
    (δ : ℝ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hcost : 1+4*Real.pi*|((M*N:ℕ):ℝ)*δ| ≤ B) :
    ‖∑ m ∈ S, ∑ n ∈ Ioc (N/2) N, drift δ m n * (g n * f m n)‖ ≤
      B*((2+log (N+1:ℕ))*K) := by
  let F (m n : ℕ) := if n ∈ Ioc (N/2) N then g n * f m n else 0
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hcost
  have hfull (ξ w : ℕ → ℂ) (hξ : ∀ m ∈ S, ‖ξ m‖ ≤ 1) (hw : ∀ n, ‖w n‖ ≤ 1) :
      ‖∑ m ∈ S, ξ m * ∑ n ∈ Ioc 0 N, w n * F m n‖ ≤ K := by
    let a (m : ℕ) := if m ∈ S then ξ m else 0
    have ha (m : ℕ) : ‖a m‖ ≤ 1 := by
      by_cases h : m ∈ S
      · simpa only [a,ite_eq_left h] using hξ m h
      · simp [a,h]
    have hwg (n : ℕ) : ‖w n * g n‖ ≤ 1 :=
      (norm_mul _ _).le.trans ((mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans (hg n))
    refine le_trans (le_of_eq (congrArg norm ?_)) (hb a (fun n => w n*g n) ha hwg)
    have hi : (Ioc 0 N).filter (fun n => n ∈ Ioc (N/2) N) = Ioc (N/2) N := by
      ext n; simp only [mem_filter,mem_Ioc]; omega
    conv_rhs => rw [← sum_subset hS (by intro m _ hm; simp [a,hm])]
    apply sum_congr rfl
    intro m hm
    unfold F
    simp only [mul_ite,mul_zero,← sum_filter,hi,mul_sum,a,ite_eq_left hm]
    exact sum_congr rfl fun _ _ => by ring
  have hp := row_cut_abel S N F K hK hfull (fun _ => N/2) (fun _ => N)
    (fun _ _ => le_rfl) (drift δ) B hB (fun m hm =>
      (drift_cost δ m _ _ (M*N) (by rw [Nat.mul_comm N m]; exact Nat.mul_le_mul_right _ (mem_Ioc.mp (hS hm)).2)).trans hcost)
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) hp
  intro m _
  exact sum_congr rfl fun n hn => by simp only [F,ite_eq_left hn]

theorem phase_freeze {M N q : ℕ} (f : ℕ → ℕ → ℂ) {K B : ℝ}
    (hK : 0 ≤ K) (hb : DiskBound M N f K) (b : ℤ) (δ : ℝ) (hq : 0 < q)
    (hcost : 1+4*Real.pi*|((M*N:ℕ):ℝ)*δ| ≤ B) :
    ‖∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N,
      addPhase (((b:ℝ)/q+δ)*m*n) * f m n‖ ≤ (q:ℝ)*(B*((2+log (N+1:ℕ))*K)) := by
  have hmap : ∀ m ∈ Ioc (M/2) M, m % q ∈ range q :=
    fun m _ => mem_range.mpr (Nat.mod_lt m hq)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (norm_sum_le_of_le _ (n:=fun _ => B*((2+log (N+1:ℕ))*K)) ?_).trans ?_
  · intro j _
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
      (drift_freeze _ (filter_subset _ _) f hK hb δ (fun n => addPhase ((b:ℝ)/q*j*n))
        (fun n => (norm_addPhase _).le) hcost)
    intro m hm
    refine sum_congr rfl fun n _ => ?_
    rw [addPhase_major_mul_eq_residue hq (mem_filter.mp hm).2,drift]
    ring
  · rw [sum_const,nsmul_eq_mul,card_range]

theorem eventually_prephase {A P : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ α : ℝ, MajorZone A Y x α →
      ∀ M N : ℕ, M*N ≤ 8*x → N ≤ Y → ∀ f : ℕ → ℕ → ℂ,
      DiskBound M N f ((x:ℝ)/(log Y)^(P+(A+5)+(A+5)+2)) →
      ‖∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N, addPhase (α*m*n) * f m n‖ ≤
        (x:ℝ)/(log Y)^P := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_phase_budget hA, ht.eventually_ge_atTop 32,
    eventually_ge_atTop (2:ℕ)] with Y hp hL h2 x X hx α hα M N hMN hnY f hf
  let L := log (Y:ℝ)
  have hl : 0 < L := by unfold L; linarith
  obtain ⟨b,q,δ,hphase,hq,hq',hδ⟩ := hp x X hx α hα
  have hu : log (x:ℝ)^(A+5) ≤ L^(A+5) := Real.rpow_le_rpow (Real.log_natCast_nonneg x)
    (Real.log_le_log (by exact_mod_cast (show 0 < x by have := hx.two; omega))
      (by exact_mod_cast hx.le.trans hx.end_le)) (by linarith)
  have hcost : 1+4*Real.pi*|((M*N:ℕ):ℝ)*δ| ≤ 8*L^(A+5) := by
    have hm : ((M*N:ℕ):ℝ) ≤ 8*(Y:ℝ) :=
      by exact_mod_cast hMN.trans (Nat.mul_le_mul_left 8 (hx.le.trans hx.end_le))
    have hh : |((M*N:ℕ):ℝ)*δ| ≤ 8*|(Y:ℝ)*δ| := by
      rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    linarith only [hδ.trans hu,mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hn : 2+log (N+1:ℕ) ≤ 4*L := by
    have h : log (N+1:ℕ) ≤ log ((Y:ℝ)*(Y:ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show N+1 ≤ Y*Y by nlinarith)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    unfold L; linarith
  have hK : 0 ≤ (x:ℝ)/L^(P+(A+5)+(A+5)+2) := by positivity
  rw [hphase]
  refine (phase_freeze f hK hf b δ hq hcost).trans ?_
  calc
    _ ≤ L^(A+5)*(8*L^(A+5)*(4*L*((x:ℝ)/L^(P+(A+5)+(A+5)+2)))) := by
      have h₀ := Real.log_natCast_nonneg (N+1)
      gcongr
      exact hq'.trans hu
    _ = 32*(x:ℝ)/(L^P*L) := by
      rw [Real.rpow_add hl (P+(A+5)+(A+5)) 2,Real.rpow_add hl (P+(A+5)) (A+5),Real.rpow_add hl P (A+5),Real.rpow_two]
      field_simp; ring
    _ ≤ (x:ℝ)/L^P := by
      field_simp
      exact (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg x)).trans_eq (mul_comm _ _)
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real
open scoped BigOperators Classical
noncomputable section

def cutLo (x : ℕ) (D : ℝ) (m : ℕ) := max (farLower x D m) (x/m)
def baseFar (flip : Bool) (κ : ℝ) (x : ℕ) (H : ℕ → ℂ) (m n : ℕ) :=
  farShort flip x m * rough (roughCut κ x) m * H (m*n) * farLong flip κ x n

theorem cut_iff {x X m n N : ℕ} (D : ℝ) (hm : 0 < m) (hn : n ≤ N) :
    n ∈ Ioc (cutLo x D m) (X/m) ↔ x < m*n ∧ m*n ≤ X ∧ n ∈ Ioc (farLower x D m) N := by
  simp only [mem_Ioc,cutLo,max_lt_iff,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,
    Nat.mul_comm n m,hn,and_true]
  tauto

theorem ordered_cut_identity (flip : Bool) {κ D η α : ℝ} {x X M N Y : ℕ}
    (U : ℕ → Finset ℕ) (I T : Finset ℕ) (hMN : M ≤ N) (hD : 2 ≤ D) :
    roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N)
      (markedBandPhase U I T Y η α) =
    ∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N, addPhase (α*m*n) *
      (if n ∈ Ioc (cutLo x D m) (X/m) then
        baseFar flip κ x (markedBandPhase U I T Y η 0) m n else 0) := by
  let H := markedBandPhase U I T Y η α
  let f (m n : ℕ) := if ¬ thinRatio D (if flip then n else m) (if flip then m else n) then
      roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H
        (if flip then n else m) (if flip then m else n) else 0
  have he : roughVaughanOffDiagonalBox κ D x X (if flip then N else M)
      (if flip then M else N) H = ∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N, f m n := by
    unfold f roughVaughanOffDiagonalBox
    cases flip
    · rfl
    · exact sum_comm
  rw [he]
  refine sum_congr rfl (fun m hm => sum_congr rfl (fun n hn => ?_))
  rw [show f m n = _ from ordered_entry flip H hMN hD hm hn]
  simp only [cut_iff D (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (mem_Ioc.mp hn).2]
  have hp : H (m*n) = addPhase (α*m*n)*markedBandPhase U I T Y η 0 (m*n) := by
    unfold H markedBandPhase addPhase
    simp only [Nat.cast_mul,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
      mul_assoc]
  split
  · rw [hp,baseFar]; ring
  · simp

def selectShort (S : Finset ℕ) (a : ℕ → ℂ) (flip : Bool) (x m : ℕ) :=
  if m ∈ S then a m * farShort flip x m else 0

theorem inside_cut_eq {M N l u x Z : ℕ} {κ : ℝ} (flip : Bool) (H a b : ℕ → ℂ)
    {S : Finset ℕ} (hS : S ⊆ Ioc (M/2) M) (hz : Z ≤ roughCut κ x) :
    (∑ n ∈ Ioc (N/2) N ∩ Ioc l u, ∑ m ∈ S, a m*b n*baseFar flip κ x H m n) =
      ∑ n ∈ longSet N Z ∩ Ioc l u,
        rectW M (roughCut κ x) (selectShort S a flip x) H n * (b n*farLong flip κ x n) := by
  have he : longSet N Z ∩ Ioc l u = (Ioc (N/2) N ∩ Ioc l u).filter (Rough Z) := by
    ext n; simp only [longSet,mem_filter,mem_inter]; tauto
  rw [he,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : Rough Z n
  · rw [ite_eq_left h,rectW,sum_mul]
    refine (sum_congr rfl (g:=fun m => selectShort S a flip x m * rough (roughCut κ x) m *
      H (m*n) * (b n*farLong flip κ x n)) ?_).trans (sum_subset hS ?_)
    · intro m hm; rw [selectShort,ite_eq_left hm,baseFar]; ring
    · intro m _ hm; simp [selectShort,hm]
  · have hz' : ¬ Rough (roughCut κ x) n :=
      fun h' => h fun p hp hpn => lt_of_le_of_lt hz (h' p hp hpn)
    simp [h,baseFar,farLong,rough,hz']
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real
open scoped BigOperators Classical

theorem baseFar_norm {M N Y x m n : ℕ} {κ : ℝ} (flip : Bool) {H : ℕ → ℂ}
    (h1 : 1 ≤ log Y) (hmY : M ≤ Y) (hnY : N ≤ Y) (hm : m ∈ Ioc (M/2) M)
    (hn : n ∈ Ioc (N/2) N) (hH : ‖H (m*n)‖ ≤ log Y)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a*b*baseFar flip κ x H m n‖ ≤ (log Y)^3 := by
  have hr (k : ℕ) : ‖rough (roughCut κ x) k‖ ≤ 1 := by unfold rough; split <;> simp
  have hc := farShort_bound h1 hmY flip x m hm
  have hβ := farFactor_bound h1 (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
    ((mem_Ioc.mp hn).2.trans hnY) (!flip) x
  simp only [baseFar,farLong,norm_mul]
  calc
    _ ≤ 1*1*(log Y*1*log Y*(log Y*1)) := by gcongr <;> apply hr
    _ = _ := by ring

noncomputable def rectCost (A Q : ℝ) := 2*(Q+(A+5)+(A+5)+2)+10

set_option maxHeartbeats 1200000 in
theorem eventually_far_rectangle {A κ η σ ρ Q : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hQ : 0 ≤ Q) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, ∀ α : ℝ, MajorZone A Y x α →
      let H := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H α)‖ →
      ∃ (l u : ℕ) (c β : ℕ → ℂ),
        (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ log Y) ∧
        (∀ n ∈ longSet N (roughCut ρ x) ∩ Ioc l u, ‖β n‖ ≤ log Y) ∧
        (∀ m ∈ Ioc (M/2) M, c m ≠ 0 → ∀ n ∈ Ioc (N/2) N,
          n ∈ Ioc l u → x < m*n ∧ m*n ≤ X) ∧
        (x:ℝ)/(log Y)^(rectCost A Q) <
          ‖∑ n ∈ longSet N (roughCut ρ x) ∩ Ioc l u,
            rectW M (roughCut κ x) c (H 0) n * β n‖ := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨C,hC,hg⟩ := center_factor_bounded η
  filter_upwards [eventually_prephase (P:=Q) hA,
    eventually_bin_reduction (show 0 ≤ Q+(A+5)+(A+5)+2 by linarith),
    eventually_block_start (eventually_ordered_support hκρ (hκ.trans hκσ)),
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ Nbands),eventually_ge_atTop (4:ℕ),
    eventually_short_above,ht.eventually_ge_atTop 1,ht.eventually_ge_atTop C]
    with Y hph hbin hcut hb hy hsc h1 hCY x X hx D flip M N hMN hnX hbox T hT α hα H hbig
  have hnY := hnX.trans hx.end_le
  have hmY := hMN.trans hnY
  obtain ⟨hd,hz⟩ := hcut x X hx
  have hp := hbox.2.2.2.1
  unfold H at hbig
  rw [ordered_cut_identity flip _ _ _ hMN hd] at hbig
  by_contra h
  refine (not_le.mpr hbig) (hph x X hx α hα M N hp hnY _ ?_)
  intro a b ha hb'
  simp only [mul_ite,mul_zero]
  apply hbin x M N hp (hsc x X hx N hbox.2.1) (cutLo x D) (fun m => X/m)
    (fun m n => a m*b n*baseFar flip κ x (H 0) m n)
  · intro m hm n hn hmn
    obtain ⟨hlo,hhi,_⟩ := (cut_iff D (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)
      (mem_Ioc.mp hn).2).mp hmn
    obtain ⟨hp',hsmall⟩ := hb x X hx
    apply baseFar_norm flip h1 hmY hnY hm hn _ (ha m) (hb' n)
    refine (norm_markedBandPhase_le hp' hT (by have := hx.two; omega)
      ((Nat.sub_le _ _).trans (hhi.trans hx.end_le)) η _ ?_).trans ((hg Y hy).trans hCY)
    exact fun i hi p h' => (hsmall i hi p h').2.2.trans (hx.le.trans hx.end_le)
  · intro l u S hS hinside
    rw [inside_cut_eq flip _ a b hS hz]
    apply le_of_not_gt
    intro hgt
    apply h
    refine ⟨l,u,selectShort S a flip x,fun n => b n*farLong flip κ x n,?_,?_,?_,hgt⟩
    · intro m hm
      unfold selectShort
      split
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha m)).trans
          (farShort_bound h1 hmY flip x m hm)
      · simpa using zero_le_one.trans h1
    · intro n hn
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb' n)).trans
        (farLong_bound h1 hnY flip κ x _ n (mem_inter.mp hn).1)
    · intro m hm hc n hn hl
      have hs : m ∈ S := by by_contra h'; simp [selectShort,h'] at hc
      obtain ⟨hx',hx'',_⟩ := (cut_iff D (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)
        (mem_Ioc.mp hn).2).mp (hinside m hs n (mem_inter.mpr ⟨hn,hl⟩))
      exact ⟨hx',hx''⟩
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real
open scoped BigOperators Classical
variable {ι : Type*}

private theorem residual_large {x L P : ℝ} (hL : 2 ≤ L) (hx : 0 ≤ x) {a b : ℂ}
    (ha : x/L^P < ‖a‖) (hh : ‖a-b‖ ≤ x/L^(P+1)) : x/L^(P+1) < ‖b‖ := by
  have h0 : 0 < L := by linarith
  by_contra! he
  apply (not_le.mpr ha)
  rw [norm_sub_rev] at hh
  refine (norm_le_norm_add_norm_sub b a).trans ((add_le_add he hh).trans ?_)
  rw [Real.rpow_add h0,Real.rpow_one,div_mul_eq_div_div,← add_div,div_le_iff₀ h0]
  linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ x/L^P by positivity)]




set_option maxHeartbeats 1200000 in
theorem eventual_far_obstruction {A κ η σ ρ F Q : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (hF : 1 ≤ F) (hQ : 0 ≤ Q) (Nbands : ℕ)
    {C G P B : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N R : ℕ) (L : ℝ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      (R:ℝ) ≤ (log Y)^F → L ≤ (Y:ℝ)*(log Y)^F →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H α)‖ →
      ∃ c r : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ log Y) ∧
        C8Ready ι Y M N (roughCut ρ x) R L C G P B r ∧
        (x:ℝ)/(log Y)^(rectCost A Q+1) <
          ‖∑ n ∈ longSet N (roughCut ρ x), rectW M (roughCut κ x) c (H 0) n * r n‖ := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ' : 0 ≤ rectCost A Q+1 := by unfold rectCost; linarith
  filter_upwards [eventually_far_rectangle (η:=η) hA hκ hκ₁ hκσ hκρ hQ Nbands,
    eventual_inside_projection (ι:=ι) hκ hκ₁ hη hη₁ hκσ (hκ.trans_le hκρ) hρ₁ hρσ
      (zero_le_one.trans hF) hQ' Nbands (zero_le_one.trans hC) hG hP hB,ht.eventually_ge_atTop 2]
    with Y hrect hi h2 x X hx D flip M N R L hMN hnX hbox hR hL T hT hne α hα H hbig
  obtain ⟨l,u,c,β,hc,hβ,hinside,hl⟩ := hrect x X hx flip M N hMN hnX hbox T hT α hα hbig
  have h1 : 1 ≤ log Y := by linarith
  have hβ' : ∀ n ∈ longSet N (roughCut ρ x) ∩ Ioc l u, ‖β n‖ ≤ (log Y)^C :=
    fun n hn => (hβ n hn).trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 hC)
  have hc' : ∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ (log Y)^F :=
    fun m hm => (hc m hm).trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 hF)
  obtain ⟨_,hn,hfar⟩ := ordered_far_scale hMN hbox
  have hnY := hnX.trans hx.end_le
  obtain ⟨r,hr,_,hret⟩ := hi x X hx M N R L hbox.1 (hMN.trans hnY) hn hnY hfar hR hL l u β hβ'
  refine ⟨c,r,hc,hr,?_⟩
  exact residual_large h2 (Nat.cast_nonneg x) hl (hret T hT hne c hc' hinside)

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real
open scoped Classical
noncomputable section

def sliceMarks (A : Finset ℕ) (B : ℕ) := A.filter (fun d => B ≤ d ∧ d ≤ 4*B)

def ramp (y : ℝ) := min 1 (max 0 (y-1))
def tent (y : ℝ) := ramp y - ramp (y/2)

theorem tent_bounds {y : ℝ} (hy : 0 ≤ y) : 0 ≤ tent y ∧ tent y ≤ 1 := by
  unfold tent ramp
  constructor
  · exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (by linarith)))
  · exact sub_le_self _ (le_min zero_le_one (le_max_left _ _)) |>.trans (min_le_left _ _)

theorem tent_support {y : ℝ} (hy : tent y ≠ 0) : 1 < y ∧ y < 4 := by
  unfold tent ramp at hy
  constructor
  · by_contra! h
    rw [max_eq_left (by linarith : y-1 ≤ 0),max_eq_left (by linarith : y/2-1 ≤ 0),
      sub_self] at hy
    exact hy rfl
  · by_contra! h
    rw [min_eq_left (le_max_of_le_right (by linarith : 1 ≤ y-1)),
      min_eq_left (le_max_of_le_right (by linarith : 1 ≤ y/2-1)),sub_self] at hy
    exact hy rfl

theorem tent_lip (x y : ℝ) : |tent x-tent y| ≤ 2*|x-y| := by
  have hr (a b : ℝ) : |ramp a-ramp b| ≤ |a-b| := by
    unfold ramp
    rw [abs_le]
    have hl := neg_le_abs (a-b)
    have hu := le_abs_self (a-b)
    have hz := abs_nonneg (a-b)
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  unfold tent
  rw [sub_sub_sub_comm]
  have h := hr (x/2) (y/2)
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  refine (abs_sub _ _).trans ?_
  linarith [hr x y,abs_nonneg (x-y)]

theorem tent_partition {d J : ℕ} (hd : 2 ≤ d) (hJ : d ≤ 2^J) :
    (∑ j ∈ range J, tent ((d:ℝ)/((2^j:ℕ):ℝ))) = 1 := by
  let f := fun j : ℕ => ramp ((d:ℝ)/((2^j:ℕ):ℝ))
  have he (j : ℕ) : tent ((d:ℝ)/((2^j:ℕ):ℝ)) = f j-f (j+1) := by
    unfold tent f
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div]
  simp_rw [he]
  rw [sum_range_sub']
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hj : (d:ℝ)/((2^J:ℕ):ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hJ)
  unfold f ramp
  rw [pow_zero,Nat.cast_one,div_one,min_eq_left (le_max_of_le_right (by linarith : 1 ≤ (d:ℝ)-1)),
    max_eq_left (sub_nonpos.mpr hj),min_eq_right zero_le_one,sub_zero]
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Box
open scoped BigOperators Classical
noncomputable section

theorem eventual_qualified {κ : ℝ} (hκ : (1:ℝ)/10 ≤ κ) (hκ' : κ < (1:ℝ)/5)
    (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      ∀ i ∈ range Nbands, ∀ p ∈ localBands κ x i, Qualified Y p := by
  have hg := (tendsto_bandWidth_atTop (sub_pos.mpr hκ')).eventually_ge_atTop
    (2*(16:ℝ)^Nbands)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,hg]
    with Y hlog hbig x X hx i hi p hp
  obtain ⟨_,h1,h2,h3,_⟩ := hlog x hx.lower (by exact_mod_cast hx.le.trans hx.end_le)
  have hp' := mem_canonicalBand.mp hp
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp'.1.pos
  have hL := zero_lt_one.trans_le h1
  have hy := hL.trans_le h2
  have hn : 0 ≤ κ := by linarith
  have hband : 0 ≤ bandWidth κ x := Real.rpow_nonneg hL.le _
  refine ⟨hp'.1,?_,?_⟩
  · have hlo : canonicalBandScale (bandWidth κ x) i ≤ log p := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hp'.2.1.le
    apply le_trans _ ((le_canonicalBandScale hband i).trans hlo)
    unfold bandWidth
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*log x)^((1:ℝ)/10) := Real.rpow_le_rpow hy.le h3 (by norm_num)
      _ = (log x)^((1:ℝ)/10)*2^((1:ℝ)/10) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hL.le,mul_comm]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 hκ)
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/10 ≤ 1)) (by positivity) (by positivity)
  · have hhi : log p ≤ 2*canonicalBandScale (bandWidth κ x) i :=
      (Real.log_le_iff_le_exp hpos).mpr hp'.2.2
    apply hhi.trans
    unfold canonicalBandScale bandWidth
    calc
      _ ≤ 2*((16:ℝ)^Nbands*(log Y)^κ) := by
        have hm := (mem_range.mp hi).le
        gcongr
        norm_num
      _ = 2*(16:ℝ)^Nbands*(log Y)^κ := by ring
      _ ≤ (log Y)^((1:ℝ)/5-κ)*(log Y)^κ :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = _ := by rw [← Real.rpow_add hy,sub_add_cancel]

theorem eventual_slice_marks {κ : ℝ} (hκ : (1:ℝ)/10 ≤ κ) (hκ' : κ < (1:ℝ)/5)
    (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
    ∀ T ⊆ range Nbands, T.Nonempty → ∀ B : ℕ, 0 < B → B ≤ Y →
    ∃ (S : Finset ℕ) (s : ℕ → Finset ℕ),
      Marks Y B S id s ∧ inverseMass S id ≤ (log Y)^((2:ℝ)) ∧
      Set.BijOn markValue (S.sigma s) (sliceMarks (markingProducts (localBands κ x) T) B) := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually_ge_atTop 4,
    eventual_qualified hκ hκ' Nbands] with Y hy hl hq x X hx T hT hne B hb hby
  exact marks_exists hy hl hb hby _ (fun _ h => (mem_filter.mp h).2)
    (fun _ h => product_qualified hne (fun i hi => hq x X hx i (hT hi)) (mem_filter.mp h).1)

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def targetP (U H : ℝ) := requiredP (classTarget U H) 2
def targetE (U H : ℝ) := corrCost 1 (targetP U H)
def targetD (U H : ℝ) := requiredD (classTarget U H) (H+1) 1 (targetE U H)

def Dominated (Y M N Z : ℕ) (r : ℕ → ℂ) (marks : Finset ℕ) (U H A W R₀ : ℝ) :=
  ∀ B : ℕ, 0 < B → B ≤ Y →
    ∃ (S : Finset ℕ) (s : ℕ → Finset ℕ),
    Marks Y B S id s ∧ Set.BijOn markValue (S.sigma s) (sliceMarks marks B) ∧
    ∀ (v v' : ℕ → ℕ → ℂ) (c c' : ℕ → ℂ),
      (∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) →
      (∀ i ∈ S, ∀ p ∈ s i, ‖v' i p‖ ≤ 1) →
      (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) →
      (∀ k ∈ Ioc (M/2) M, ‖c' k‖ ≤ log Y) →
      ∀ ψ ψ' ψ'' : ℝ → ℝ, (∀ x, R₀ ≤ |x| → ψ x=0) →
      (∀ x, HasDerivAt ψ (ψ' x) x) → (∀ x, HasDerivAt ψ' (ψ'' x) x) →
      (∀ x, ‖ψ'' x‖ ≤ W) → (∀ x, ‖ψ x‖ ≤ A) →
      ‖majorPair B M N Z S id s v v' c c' r ψ ((log Y)^H)‖ ≤
        (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U)

set_option maxHeartbeats 1600000 in



theorem far_to_major {A κ η σ ρ Q U H W R₀ Aψ : ℝ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hH : 0 ≤ H) (hR : 0 ≤ R₀) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      let Z := roughCut ρ x
      ∃ c r : ℕ → ℂ, (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) ∧
        (∀ n ∉ longSet N Z, r n=0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ)*(log Y)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(targetE U H+3)) ∧
        Dominated Y M N Z r (markingProducts (localBands κ x) T) U H Aψ W R₀ ∧
        (x:ℝ)/(log Y)^(rectCost A Q+1) <
          ‖∑ n ∈ longSet N Z, rectW M (roughCut κ x) c (H₀ 0) n * r n‖ := by
  let G := targetD U H+1
  have hd : 0 ≤ targetD U H := by
    unfold targetD requiredD targetE targetP requiredP classTarget corrCost
    linarith
  have hg : 1 ≤ G := by unfold G; linarith
  have hh : H ≤ G := by
    unfold G targetD requiredD targetE targetP requiredP classTarget corrCost
    linarith
  have hp : 0 ≤ targetP U H := by unfold targetP requiredP classTarget; linarith
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,eventual_slice_marks hκ hκ₁ Nbands,
    eventual_major_bound (ι:=ℕ) (A:=Aψ) (W:=W) (U:=U) (P:=targetP U H)
      (F:=2) (E:=targetE U H) (C:=1) (G:=G) hH hd le_rfl le_rfl le_rfl hR,
    eventual_far_obstruction (ι:=ℕ) hA (by linarith : 0 < κ) (by linarith)
      hη hη₁ hκσ hκρ hρ₁ hρσ hg hQ Nbands (C:=1) (G:=G) (B:=targetE U H)
      le_rfl hg hp le_rfl] with
    Y h1 hmarks hmaj hfar x X hx D flip M N hmn hnx hbox T hT hne α hα H₀ hbig Z
  have hu := Real.rpow_nonneg (Real.log_natCast_nonneg Y) H
  have hc₀ := (Nat.floor_le hu).trans (Real.rpow_le_rpow_of_exponent_le h1 hh)
  obtain ⟨c,r,hc,hr,hbad⟩ := hfar x X hx flip M N _ _ hmn hnx hbox hc₀ le_rfl T hT hne α hα hbig
  refine ⟨c,r,hc,hr.1,?_,?_,?_,hbad⟩
  · simpa only [Real.rpow_one] using hr.2.1
  · simpa only [show 2*(1:ℝ)+targetE U H+1=targetE U H+3 by ring] using hr.2.2.1
  · intro B hb hby
    obtain ⟨S,s,hs,hi,hbij⟩ := hmarks x X hx T hT hne B hb hby
    refine ⟨S,s,hs,hbij,?_⟩
    obtain ⟨hm,hn,_⟩ := ordered_far_scale hmn hbox
    have hmy := hbox.2.2.2.1.trans (Nat.mul_le_mul_left 8 (hx.le.trans hx.end_le))
    simpa only [Real.rpow_one] using hmaj B M N Z hb hby hm hn hmy r hr S id s hs hi

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual TransitionMarkFibre
open scoped Classical
noncomputable section

def fibreSet (M N Z : ℕ) := Ioc (M/2) M ×ˢ longSet N Z
def fibreProd (p : ℕ × ℕ) := p.1*p.2
def fibreCoef (B : ℕ) (c r : ℕ → ℂ) (p : ℕ × ℕ) (d : ℕ) :=
  (tent ((d:ℝ)/B) : ℂ) * (c p.1 * r p.2)
def fibrePiece (M N Z : ℕ) (A : Finset ℕ) (γ c r : ℕ → ℂ) (B : ℕ) :=
  ∑ p ∈ fibreSet M N Z, ∑ d ∈ (sliceMarks A B).filter (fun d => d ∣ fibreProd p-1),
    γ ((fibreProd p - 1)/d)*fibreCoef B c r p d

def fibreEnergy (M N Z : ℕ) (A : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ) :=
  ∑ h ∈ Icc 1 (M*N/B+1), ‖fibre (fibreSet M N Z) (sliceMarks A B)
    fibreProd (fibreCoef B c r) h‖^2

theorem fibre_range {M N Z : ℕ} (hM : 2 ≤ M) (p : ℕ × ℕ) (hp : p ∈ fibreSet M N Z) :
    2 ≤ fibreProd p ∧ fibreProd p ≤ M*N := by
  obtain ⟨hm,hn⟩ := mem_product.mp hp
  obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact ⟨by simpa [fibreProd] using Nat.mul_le_mul (show 2 ≤ p.1 by omega) (show 1 ≤ p.2 by omega),
    Nat.mul_le_mul hm₂ hn₂⟩

theorem fibre_cauchy {M N Z B : ℕ} (hM : 2 ≤ M) (hB : 0 < B)
    (A : Finset ℕ) (γ c r : ℕ → ℂ) {G : ℝ} (hg : ∀ h, ‖γ h‖ ≤ G) :
    ‖fibrePiece M N Z A γ c r B‖^2 ≤ ((M*N/B+1:ℕ):ℝ)*G^2*fibreEnergy M N Z A c r B := by
  apply TransitionMarkFibre.cauchy _ _ _ _ _ hB (fun d hd => (mem_filter.mp hd).2.1)
    _ (fun h _ => hg h)
  intro p hp
  obtain ⟨h1,h2⟩ := fibre_range hM p hp
  refine ⟨h1,h2.trans ?_⟩
  have h3 := Nat.div_add_mod (M*N) B
  have h4 := Nat.mod_lt (M*N) hB
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem slice_lift (A : Finset ℕ) (p : ℕ × ℕ) (γ c r : ℕ → ℂ) (B : ℕ) (hb : 0 < B) :
    (∑ d ∈ (sliceMarks A B).filter (fun d => d ∣ fibreProd p-1),
      γ ((fibreProd p - 1)/d)*fibreCoef B c r p d) =
    ∑ d ∈ A.filter (fun d => d ∣ fibreProd p-1), γ ((fibreProd p - 1)/d)*fibreCoef B c r p d := by
  apply sum_subset (fun d hd => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩)
  intro d hd h'
  have he : tent ((d:ℝ)/B) = 0 := by
    by_contra ht
    obtain ⟨hl,hu⟩ := tent_support ht
    rw [one_lt_div (by positivity)] at hl
    rw [div_lt_iff₀ (by positivity)] at hu
    exact h' (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hd).1,
      by exact_mod_cast hl.le,by exact_mod_cast hu.le⟩,(mem_filter.mp hd).2⟩)
  simp [fibreCoef,he]

theorem fibre_decomp {M N Z J : ℕ} (A : Finset ℕ) (γ c r : ℕ → ℂ)
    (hd : ∀ d ∈ A, 2 ≤ d ∧ d ≤ 2^J) :
    (∑ p ∈ fibreSet M N Z, markConv A γ (fibreProd p-1) * (c p.1*r p.2)) =
    ∑ j ∈ range J, fibrePiece M N Z A γ c r (2^j) := by
  unfold fibrePiece
  rw [sum_comm (s:=range J)]
  apply sum_congr rfl
  intro p _
  simp_rw [slice_lift A p γ c r _ (pow_pos (by decide : 0 < (2:ℕ)) _)]
  rw [sum_comm,markConv,sum_mul]
  apply sum_congr rfl
  intro d h
  obtain ⟨h₁,h₂⟩ := hd d (mem_filter.mp h).1
  simp only [fibreCoef,← mul_sum,← sum_mul,← Complex.ofReal_sum,tent_partition h₁ h₂,
    Complex.ofReal_one,one_mul]

theorem fibre_dyadic_count {Y : ℕ} (h1 : 1 ≤ log Y) (hy : 0 < Y) :
    ((Nat.log 2 Y + 1 : ℕ):ℝ) ≤ 3*log Y := by
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  have h : (2:ℝ)^(Nat.log 2 Y) ≤ Y := by exact_mod_cast Nat.pow_log_le_self 2 hy.ne'
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at e
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 Y)]

theorem fibre_to_rect {M N Z Z' Y : ℕ} (hM : 2 ≤ M) (hMN : M*N ≤ 8*Y)
    (U : ℕ → Finset ℕ) (I T : Finset ℕ) (η : ℝ) (c r : ℕ → ℂ)
    (hd : ∀ d ∈ markingProducts U T, 8 ≤ d) :
    (∑ n ∈ longSet N Z, rectW M Z' c (markedBandPhase U I T Y η 0) n * r n) =
      ∑ p ∈ fibreSet M N Z, markConv (markingProducts U T) (markGamma U I T Y η)
        (fibreProd p-1) * (c p.1*rough Z' p.1*r p.2) := by
  rw [fibreSet,sum_product,sum_comm (s:=Ioc (M/2) M)]
  apply sum_congr rfl
  intro n hn
  rw [rectW,sum_mul]
  apply sum_congr rfl
  intro m hm
  obtain ⟨h1,h2⟩ := fibre_range hM (m,n) (mem_product.mpr ⟨hm,hn⟩ : (m,n) ∈ fibreSet M N Z)
  change 2 ≤ m*n at h1
  rw [marked_eq_conv U I T Y η 0 h1 (fun d h => h2.trans (hMN.trans
    (Nat.mul_le_mul_right Y (hd d h))))]
  simp only [addPhase,zero_mul,mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_mul,fibreProd]
  ring
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical

theorem large_dyadic {Y x : ℕ} {P : ℝ} (hy : 0 < Y) (hL : 3 ≤ log Y)
    {f : ℕ → ℂ} (hbig : (x:ℝ)/(log Y)^P < ‖∑ j ∈ range (Nat.log 2 Y+1), f j‖) :
    ∃ j ∈ range (Nat.log 2 Y+1), (x:ℝ)/(log Y)^(P+2) < ‖f j‖ := by
  by_contra! h
  have h0 : 0 < log Y := by linarith
  apply (not_le.mpr hbig)
  refine (norm_sum_le_of_le _ (n:=fun _ => (x:ℝ)/(log Y)^(P+2)) h).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Real.rpow_add h0,Real.rpow_two,div_mul_eq_div_div,
    ← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left ((fibre_dyadic_count (by linarith) hy).trans
    (by nlinarith)) (by positivity)

theorem fibre_price {x L B K H P : ℝ} (hx : 0 ≤ x) (hL : 16 ≤ L) (hB : 0 < B)
    (hk : 0 ≤ K) (hK : K ≤ 8*x) (_hh : 0 ≤ H) (hH : H*B ≤ 2*K) :
    H*L^2*(B*K*L^(-(2*P+4))) ≤ (x/L^P)^2 := by
  have h0 : 0 < L := by linarith
  have hl : 128 ≤ L^2 := by nlinarith
  rw [Real.rpow_neg h0.le,Real.rpow_add h0,mul_comm (2:ℝ) P,Real.rpow_mul h0.le,
    Real.rpow_two,show (4:ℝ) = ((4:ℕ):ℝ) from by norm_num,Real.rpow_natCast]
  calc
    _ = (H*B*K)/((L^P)^2*L^2) := by field_simp
    _ ≤ (2*K*K)/((L^P)^2*L^2) := by gcongr
    _ ≤ (2*(8*x)*(8*x))/((L^P)^2*L^2) := by gcongr
    _ ≤ (L^2*x^2)/((L^P)^2*L^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg x)]
    _ = _ := by field_simp

theorem large_fibre {M N Z B Y x : ℕ} (hM : 2 ≤ M) (hB : 0 < B)
    (hL : 16 ≤ log Y) (hlo : x ≤ M*N) (hhi : M*N ≤ 8*x)
    {A : Finset ℕ} (hd : ∀ d ∈ A, d ≤ x) {γ c r : ℕ → ℂ} (hg : ∀ h, ‖γ h‖ ≤ log Y)
    {P : ℝ} (hbig : (x:ℝ)/(log Y)^P < ‖fibrePiece M N Z A γ c r B‖) :
    (sliceMarks A B).Nonempty ∧ B ≤ x ∧
    (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-(2*P+4)) < fibreEnergy M N Z A c r B := by
  have hl : 0 < log Y := by linarith
  have hs : (sliceMarks A B).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [fibrePiece,h] at hbig
    exact (not_lt_of_ge (by positivity : 0 ≤ (x:ℝ)/(log Y)^P)) hbig
  obtain ⟨d,hd'⟩ := hs
  have hb := (mem_filter.mp hd').2.1.trans (hd d (mem_filter.mp hd').1)
  refine ⟨⟨d,hd'⟩,hb,?_⟩
  have hH : (M*N/B+1)*B ≤ 2*(M*N) := by
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self (M*N) B
    omega
  have hh := fibre_price (P:=P) (Nat.cast_nonneg x) hL (by exact_mod_cast hB : 0 < (B:ℝ))
    (Nat.cast_nonneg (M*N)) (by exact_mod_cast hhi) (Nat.cast_nonneg (M*N/B+1))
    (by exact_mod_cast hH)
  by_contra! he
  apply (not_le.mpr (pow_lt_pow_left₀ hbig (by positivity) (by decide : (2:ℕ) ≠ 0)))
  exact (fibre_cauchy hM hB A γ c r hg).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans hh)

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real
open scoped BigOperators Classical
variable {ι : Type*}


noncomputable def fibreCost (A Q : ℝ) := 2*(rectCost A Q+1+2)+4

theorem eventually_fibre_marks {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ T ⊆ range N, T.Nonempty →
      ∀ d ∈ markingProducts (localBands κ x) T, 8 ≤ d ∧ d ≤ x := by
  filter_upwards [eventually_markingProducts_bounds hκ hκ₁ N (show (0:ℝ)<1 by norm_num),
    (tendsto_bandWidth_atTop hκ).eventually_ge_atTop 8] with x h h8 T hT hne d hd
  obtain ⟨h1,h2⟩ := h T hT hne d hd
  rw [Real.rpow_one] at h2
  exact ⟨by exact_mod_cast (show 8 ≤ (d:ℝ) by linarith [Real.add_one_le_exp (bandWidth κ x)]),
    by exact_mod_cast h2⟩

set_option maxHeartbeats 1200000 in
theorem eventual_fibre_obstruction {A κ η σ ρ F Q : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (hF : 1 ≤ F) (hQ : 0 ≤ Q) (Nbands : ℕ)
    {C G P B : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N R : ℕ) (L : ℝ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      (R:ℝ) ≤ (log Y)^F → L ≤ (Y:ℝ)*(log Y)^F →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H α)‖ →
      ∃ (b : ℕ) (c r : ℕ → ℂ), 0 < b ∧ b ≤ x ∧
        (sliceMarks (markingProducts (localBands κ x) T) b).Nonempty ∧
        (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ log Y) ∧
        (∀ m, ¬ Rough (roughCut κ x) m → c m=0) ∧
        C8Ready ι Y M N (roughCut ρ x) R L C G P B r ∧
        (b:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-(fibreCost A Q)) <
          fibreEnergy M N (roughCut ρ x) (markingProducts (localBands κ x) T) c r b := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨C₀,_,hg⟩ := center_factor_bounded η
  filter_upwards [eventual_far_obstruction (ι:=ι) hA hκ hκ₁ hη hη₁ hκσ hκρ hρ₁ hρσ hF hQ
    Nbands hC hG hP hB,ht.eventually_ge_atTop 16,ht.eventually_ge_atTop C₀,
    eventually_block_start (eventually_fibre_marks hκ hκ₁ Nbands),eventually_ge_atTop (4:ℕ),
    eventually_short_above]
    with Y hfar h16 h0 hb hy hsc x X hx D flip M N R L hMN hnX hbox hR hL T hT hne α hα H hbig
  obtain ⟨c,r,hc,hr,hl⟩ := hfar x X hx flip M N R L hMN hnX hbox hR hL T hT hne α hα hbig
  have hxY := hx.le.trans hx.end_le
  have hM : 2 ≤ M := by
    have hm := hsc x X hx M hbox.1
    have hu : 1 < (Y:ℝ)^((1:ℝ)/10) := Real.one_lt_rpow (by exact_mod_cast
      (show 1 < Y by omega)) (by norm_num)
    have : 1 < M := by exact_mod_cast hu.trans_le hm
    omega
  have hd := hb x X hx T hT hne
  have hd' : ∀ d ∈ markingProducts (localBands κ x) T, 2 ≤ d ∧ d ≤ 2^(Nat.log 2 Y+1) := by
    intro d h
    obtain ⟨h1,h2⟩ := hd d h
    exact ⟨by omega,h2.trans (hxY.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y).le)⟩
  let c' (m : ℕ) := c m * rough (roughCut κ x) m
  have hi := hbox.2.2.2.1
  rw [fibre_to_rect hM (hi.trans (Nat.mul_le_mul_left 8 hxY)) _ _ _ _ _ _ (fun d h => (hd d h).1),
    fibre_decomp _ _ c' r hd'] at hl
  obtain ⟨j,_,hj⟩ := large_dyadic (by omega : 0 < Y) (by linarith) hl
  have hpos : 0 < (2:ℕ)^j := by positivity
  obtain ⟨hs,hb',he⟩ := large_fibre hM hpos h16 hbox.2.2.1 hi (fun d h => (hd d h).2)
    (fun h => (gamma_bound _ _ _ _ _ h).trans ((hg Y hy).trans h0)) hj
  refine ⟨2^j,c',r,hpos,hb',hs,?_,?_,hr,he⟩
  · intro m hm
    unfold c'
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by unfold rough; split <;> simp)).trans (hc m hm)
  · intro m hm; simp [c',rough,hm]

end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def modelKernel (ψ : ℝ → ℝ) (B : ℕ) (D : ℝ) (b a u v : ℕ) : ℂ :=
  let z : ℤ := ((b*u:ℕ):ℤ) - ((a*v:ℕ):ℤ)
  (ψ ((z:ℝ)/B):ℂ) * arc (majorSet B D) z b a

def tentWeight (B i p : ℕ) : ℂ := (tent (((i*p:ℕ):ℝ)/B):ℂ)

theorem tent_norm (B i p : ℕ) : ‖tentWeight B i p‖ ≤ 1 := by
  have ht := tent_bounds (by positivity : (0:ℝ) ≤ ((i*p:ℕ):ℝ)/B)
  rw [tentWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact ht.2

variable {B M N Z : ℕ} {S A : Finset ℕ} {s : ℕ → Finset ℕ} {c r : ℕ → ℂ}

theorem reindex_mark (h : Set.BijOn markValue (S.sigma s) (sliceMarks A B))
    (f : ℕ → ℕ × ℕ → ℂ) :
    (∑ i ∈ c5Full S s M N Z, f (mark id i) i.2) =
      ∑ p ∈ fibreSet M N Z, ∑ a ∈ sliceMarks A B, f a p := by
  rw [c5Full,sum_product,sum_comm]
  apply sum_congr rfl
  intro p _
  exact sum_bij (fun i _ => markValue i) (fun _ hi => h.1 hi)
    (fun _ hi _ hj e => h.2.1 hi hj e) (fun b hb => by obtain ⟨i,hi,he⟩ := h.2.2 hb; exact ⟨i,hi,he⟩) (fun _ _ => rfl)

def sliced (A : Finset ℕ) (B M N Z : ℕ) (c r : ℕ → ℂ) (K : ℕ → ℕ → ℕ → ℕ → ℂ) :=
  ∑ p ∈ fibreSet M N Z, ∑ a ∈ sliceMarks A B,
  ∑ q ∈ fibreSet M N Z, ∑ b ∈ sliceMarks A B,
    fibreCoef B c r p b * conj (fibreCoef B c r q a) * K b a (fibreProd p) (fibreProd q)

theorem slice_reorder (A : Finset ℕ) (B M N Z : ℕ) (c r : ℕ → ℂ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ p ∈ fibreSet M N Z, ∑ b ∈ sliceMarks A B,
      ∑ q ∈ fibreSet M N Z, ∑ a ∈ sliceMarks A B,
        fibreCoef B c r p b * conj (fibreCoef B c r q a) * K b a (fibreProd p) (fibreProd q)) =
      sliced A B M N Z c r K := by
  unfold sliced
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_comm

set_option maxHeartbeats 650000 in
theorem major_slice (h : Set.BijOn markValue (S.sigma s) (sliceMarks A B))
    (ψ : ℝ → ℝ) (D : ℝ) :
    majorPair B M N Z S id s (tentWeight B) (tentWeight B) c c r ψ D =
      sliced A B M N Z c r (modelKernel ψ B D) := by
  let F (b : ℕ) (p : ℕ × ℕ) (a : ℕ) (q : ℕ × ℕ) :=
    fibreCoef B c r p b * conj (fibreCoef B c r q a) *
      modelKernel ψ B D b a (fibreProd p) (fibreProd q)
  rw [← slice_reorder]
  calc
    _ = ∑ i ∈ c5Full S s M N Z, ∑ j ∈ c5Full S s M N Z,
      F (mark id i) i.2 (mark id j) j.2 := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [mul_assoc (c5Weight _ _ _ i * _)]
        rfl
    _ = ∑ p ∈ fibreSet M N Z, ∑ b ∈ sliceMarks A B,
      ∑ j ∈ c5Full S s M N Z, F b p (mark id j) j.2 :=
        reindex_mark h (fun b p => ∑ j ∈ c5Full S s M N Z, F b p (mark id j) j.2)
    _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun b _ => reindex_mark h (F b p)

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual TransitionMarkFibre
open scoped Classical ComplexConjugate
noncomputable section

def fibreForm (M N Z : ℕ) (A : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) :=
  ∑ p ∈ fibreSet M N Z, ∑ a ∈ sliceMarks A B, ∑ q ∈ fibreSet M N Z, ∑ b ∈ sliceMarks A B,
    fibreCoef B c r p b * conj (fibreCoef B c r q a) * K b a (fibreProd p) (fibreProd q)

def exactMark (b a u v : ℕ) : ℂ :=
  if b*(u-1)=a*(v-1) ∧ a ∣ u-1 then 1 else 0

def detMark (b a u v : ℕ) : ℂ :=
  if b*u + a = a*v + b then 1 else 0

theorem eq_det {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    b*(u-1)=a*(v-1) ↔ b*u+a=a*v+b := by
  have h1 : b*u = b*(u-1)+b := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel hu]
    rw [Nat.mul_add,Nat.mul_one]
  have h2 : a*v = a*(v-1)+a := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel hv]
    rw [Nat.mul_add,Nat.mul_one]
  omega

theorem exactMark_coprime {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hab : a.Coprime b) :
    exactMark b a u v = detMark b a u v := by
  have he : b*(u-1)=a*(v-1) → a ∣ u-1 :=
    fun h => hab.dvd_of_dvd_mul_left ⟨v-1,h⟩
  simp only [exactMark,detMark,← eq_det hu hv,and_iff_left_of_imp he]
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual TransitionMarkFibre
open scoped Classical ComplexConjugate
noncomputable section

theorem find_common {u v a b H : ℕ} (ha : 0 < a) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hub : u ≤ a*H+1) :
    (b*(u-1)=a*(v-1) ∧ a ∣ u-1) ↔ ∃ h ∈ Icc 1 H, a*h+1=u ∧ b*h+1=v := by
  constructor
  · rintro ⟨he,hdiv⟩
    obtain ⟨h,hh⟩ := hdiv
    rw [hh,mul_left_comm] at he
    have hq := Nat.eq_of_mul_eq_mul_left ha he
    refine ⟨h,mem_Icc.mpr ⟨?_,?_⟩,by omega,by omega⟩
    · by_contra! h0; rw [show h=0 by omega,mul_zero] at hh; omega
    · exact le_of_mul_le_mul_left (by omega : a*h ≤ a*H) ha
  · rintro ⟨h,_,hh,hk⟩
    rw [← hh,← hk,Nat.add_sub_cancel,Nat.add_sub_cancel,mul_left_comm]
    exact ⟨rfl,dvd_mul_right _ _⟩

theorem exact_count {u v a b H : ℕ} (ha : 0 < a) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hub : u ≤ a*H+1) (z : ℂ) :
    (∑ h ∈ Icc 1 H, if a*h+1=u ∧ b*h+1=v then z else 0) = z * exactMark b a u v := by
  unfold exactMark
  split_ifs with he
  · obtain ⟨j,hj,ha',hb'⟩ := (find_common (b:=b) ha hu hv hub).mp he
    rw [sum_eq_single_of_mem j hj,ite_eq_left (And.intro ha' hb'),mul_one]
    intro i _ hij
    exact ite_eq_right (fun hi => hij (atMostOne ha hi.1 ha'))
  · rw [mul_zero]
    exact sum_eq_zero fun h hh => ite_eq_right
      (fun h' => he ((find_common ha hu hv hub).mpr ⟨h,hh,h'⟩))

theorem fibre_swap (B : ℕ) (c r : ℕ → ℂ) (p q : ℕ × ℕ) (a b : ℕ) :
    fibreCoef B c r p a * star (fibreCoef B c r q b) =
    fibreCoef B c r p b * conj (fibreCoef B c r q a) := by
  change _ * conj _ = _
  simp only [fibreCoef,map_mul,Complex.conj_ofReal]
  ring

theorem fibre_exact {M N Z B : ℕ} (hM : 2 ≤ M) (hB : 0 < B)
    (A : Finset ℕ) (c r : ℕ → ℂ) :
    fibreEnergy M N Z A c r B = (fibreForm M N Z A c r B exactMark).re := by
  unfold fibreEnergy fibreForm
  simp_rw [fibre_sq,← Complex.re_sum]
  apply congrArg Complex.re
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have hab := (mem_filter.mp ha).2.1
  obtain ⟨h1,h2⟩ := fibre_range hM p hp
  have he : M*N ≤ B*(M*N/B+1) := by
    have := Nat.div_add_mod (M*N) B
    have := Nat.mod_lt (M*N) hB
    rw [Nat.mul_add,Nat.mul_one]; omega
  have hu := (h2.trans he).trans (Nat.mul_le_mul_right (M*N/B+1) hab)
  rw [exact_count (hB.trans_le hab) h1 (fibre_range hM q hq).1 (Nat.le_succ_of_le hu),fibre_swap]

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical ComplexConjugate
noncomputable section

def markPair (M N Z : ℕ) (c r : ℕ → ℂ) (B : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℂ) (a b : ℕ) :=
  ∑ p ∈ fibreSet M N Z, ∑ q ∈ fibreSet M N Z,
    fibreCoef B c r p b * conj (fibreCoef B c r q a) * K b a (fibreProd p) (fibreProd q)

def goodMarks (A : Finset ℕ) (B : ℕ) :=
  ((sliceMarks A B) ×ˢ (sliceMarks A B)).filter (fun z => z.1.Coprime z.2)
def badMarks (A : Finset ℕ) (B : ℕ) :=
  ((sliceMarks A B) ×ˢ (sliceMarks A B)).filter (fun z => ¬ z.1.Coprime z.2)

theorem fibreForm_split (M N Z : ℕ) (A : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) :
    fibreForm M N Z A c r B K =
      (∑ z ∈ goodMarks A B, markPair M N Z c r B K z.1 z.2) +
       ∑ z ∈ badMarks A B, markPair M N Z c r B K z.1 z.2 := by
  unfold goodMarks badMarks fibreForm markPair
  rw [sum_filter_add_sum_filter_not,sum_product,sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s:=sliceMarks A B)]
  exact sum_congr rfl (fun p _ => sum_comm)

theorem sliceMarks_bounds {A : Finset ℕ} {B : ℕ} (hB : 0 < B) :
    sliceMarks A B ⊆ Ioc 0 (4*B) := by
  intro a ha
  have h := (mem_filter.mp ha).2
  exact mem_Ioc.mpr ⟨hB.trans_le h.1,h.2⟩

theorem badMarks_row {U : ℕ → Finset ℕ} {T : Finset ℕ} {a B : ℕ} {W : ℝ}
    (hB : 0 < B) (hp : PrimeBands U) (hW : 0 < W)
    (hw : ∀ i ∈ T, ∀ p ∈ U i, W ≤ (p:ℝ)) (ha : a ∈ markingProducts U T) :
    (((sliceMarks (markingProducts U T) B).filter (fun b => ¬ a.Coprime b)).card:ℝ) ≤
      T.card * ((4:ℝ)*B/W) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  let E (i : T) := (Ioc 0 (4*B)).filter (fun b => (f i:ℕ) ∣ b)
  have he : (sliceMarks (markingProducts U T) B).filter (fun b =>
      ¬ (markedProduct T (fun i => f i)).Coprime b) ⊆ univ.biUnion E := by
    intro b hb
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    by_contra hn
    apply hc
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    exact (hp.prime _ _ (f i).property).coprime_iff_not_dvd.mpr fun h =>
      hn (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨sliceMarks_bounds hB hb,h⟩⟩)
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g:=fun _ => (4:ℝ)*B/W) ?_).trans_eq ?_
  · intro i _
    refine (count_pos_multiples_le _ _ (hp.prime _ _ (f i).property).pos).trans ?_
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hW (hw _ i.property _ (f i).property)
  · simp
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5 ArithmeticFunction
open scoped BigOperators ComplexConjugate Classical
noncomputable section

theorem prime_product_card {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) :
    (∏ i ∈ S, p i).divisors.card ≤ 2^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ,mul_comm (2^S.card)]
    have hprod : 0 < ∏ j ∈ S, p j := prod_pos fun j _ => (hp j).pos
    apply (divisors_card_mul_le (hp i).pos hprod).trans
    apply Nat.mul_le_mul _ ih
    rw [(hp i).divisors,card_insert_of_notMem (by simpa using (hp i).ne_one.symm)]
    simp

theorem mark_divisor_count {bands : ℕ → Finset ℕ} {T : Finset ℕ} {N a : ℕ}
    (hp : PrimeBands bands) (ht : T ⊆ range N) (ha : a ∈ markingProducts bands T) :
    a.divisors.card ≤ 2^N := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  have he := prime_product_card univ (fun i : ↥T => (f i:ℕ)) (fun i => hp.prime _ _ (f i).property)
  rw [card_univ,Fintype.card_coe] at he
  exact he.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((card_le_card ht).trans_eq (card_range _)))

def muC (n : ℕ) : ℂ := ((moebius n:ℤ):ℂ)
def oneC (_ : ℕ) : ℂ := 1

def mask (c : ℕ → ℂ) (n : ℕ) (θ : Torus) :=
  ∑ d ∈ n.divisors, c d * fourier d θ

theorem muC_norm (n : ℕ) : ‖muC n‖ ≤ 1 := by
  rw [muC,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)

theorem mask_bound {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) (n : ℕ) (θ : Torus) :
    ‖mask c n θ‖ ≤ (n.divisors.card:ℝ) := by
  refine (norm_sum_le_of_le _ (n:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro i _
  rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one]
  exact hc _

theorem mask_cont (c : ℕ → ℂ) (n : ℕ) : Continuous (mask c n) := by
  unfold mask
  fun_prop

theorem mask_pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∫ θ, mask muC b θ * conj (mask oneC a θ) ∂μT) =
      if a.Coprime b then (1:ℂ) else 0 := by
  have cint {f : Torus → ℂ} (hf : Continuous f) : Integrable f μT :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (θ : Torus) : mask muC b θ * conj (mask oneC a θ) =
      ∑ d ∈ b.divisors, ∑ e ∈ a.divisors, muC d * fourier ((d:ℤ)-(e:ℤ)) θ := by
    unfold mask oneC
    simp only [one_mul,map_sum,sum_mul,mul_sum,sub_eq_add_neg,fourier_add,fourier_neg,mul_assoc]
    exact sum_comm
  have hdiv : b.divisors.filter (fun d => d ∈ a.divisors) = (a.gcd b).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,ha.ne',hb.ne',
      (Nat.gcd_pos_of_pos_left b ha).ne',ne_eq,not_false_eq_true,and_true]
    tauto
  have hinner (d : ℕ) : (∫ θ, ∑ e ∈ a.divisors, muC d * fourier ((d:ℤ)-(e:ℤ)) θ ∂μT) =
      if d ∈ a.divisors then muC d else 0 := by
    rw [integral_finsetSum]
    all_goals try exact fun e _ => cint (by fun_prop)
    simp only [integral_const_mul,ortho,sub_eq_zero,Int.natCast_inj,mul_ite,mul_one,mul_zero,
      sum_ite_eq]
  simp_rw [hp]
  rw [integral_finsetSum]
  all_goals try exact fun d _ => cint (by fun_prop)
  simp_rw [hinner]
  rw [← sum_filter,hdiv]
  have hmu : (∑ d ∈ (a.gcd b).divisors, moebius d) =
      if a.Coprime b then (1:ℤ) else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  unfold muC
  rw [← Int.cast_sum,hmu]
  split <;> simp


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {B M N Z : ℕ} {S A : Finset ℕ} {s : ℕ → Finset ℕ} {c r : ℕ → ℂ}
    {ψ : ℝ → ℝ} {D : ℝ}

def weightV (B : ℕ) (w : ℕ → ℂ) (i p : ℕ) := tentWeight B i p * w (i*p)

def weightedModel (M N Z : ℕ) (A : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) (u v : ℕ → ℂ) :=
  ∑ z ∈ sliceMarks A B ×ˢ sliceMarks A B,
    markPair M N Z c r B K z.1 z.2 * (u z.2 * conj (v z.1))

set_option maxHeartbeats 750000 in
theorem weighted_exact (h : Set.BijOn markValue (S.sigma s) (sliceMarks A B))
    (u v : ℕ → ℂ) :
    majorPair B M N Z S id s (weightV B u) (weightV B v) c c r ψ D =
      weightedModel M N Z A c r B (modelKernel ψ B D) u v := by
  let F (b : ℕ) (p : ℕ × ℕ) (a : ℕ) (q : ℕ × ℕ) :=
    (fibreCoef B c r p b * conj (fibreCoef B c r q a) *
      modelKernel ψ B D b a (fibreProd p) (fibreProd q)) * (u b * conj (v a))
  calc
    _ = ∑ i ∈ c5Full S s M N Z, ∑ j ∈ c5Full S s M N Z,
      F (mark id i) i.2 (mark id j) j.2 := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        have he (w : ℕ → ℂ) (i : Triple ℕ) : c5Weight (weightV B w) c r i =
            fibreCoef B c r i.2 (mark id i) * w (mark id i) := by
          unfold c5Weight weightV fibreCoef mark tentWeight
          simp only [id_eq]
          ring
        rw [he,he,map_mul]
        have hk : modelKernel ψ B D (mark id i) (mark id j) (fibreProd i.2) (fibreProd j.2) =
            (ψ ((det id i j:ℝ)/B):ℂ)*arc (majorSet B D) (det id i j) (mark id i) (mark id j) := rfl
        unfold F
        rw [hk]
        ring
    _ = ∑ p ∈ fibreSet M N Z, ∑ b ∈ sliceMarks A B,
      ∑ j ∈ c5Full S s M N Z, F b p (mark id j) j.2 :=
        reindex_mark h (fun b p => ∑ j ∈ c5Full S s M N Z, F b p (mark id j) j.2)
    _ = ∑ p ∈ fibreSet M N Z, ∑ b ∈ sliceMarks A B,
      ∑ q ∈ fibreSet M N Z, ∑ a ∈ sliceMarks A B, F b p a q :=
        sum_congr rfl fun p _ => sum_congr rfl fun b _ => reindex_mark h (F b p)
    _ = _ := by
      unfold weightedModel markPair
      rw [sum_product,sum_comm,sum_comm (s:=sliceMarks A B) (t:=sliceMarks A B)]
      apply sum_congr rfl
      intro b _
      simp only [sum_mul]
      rw [sum_comm (s:=sliceMarks A B) (t:=fibreSet M N Z)]
      apply sum_congr rfl
      intro p _
      exact sum_comm

def maskedModel (M N Z : ℕ) (A : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) (θ : Torus) :=
  weightedModel M N Z A c r B K (fun b => mask muC b θ) (fun a => mask oneC a θ)

theorem masked_integral (hb : 0 < B) (K : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∫ θ, maskedModel M N Z A c r B K θ ∂μT) =
      ∑ z ∈ goodMarks A B, markPair M N Z c r B K z.1 z.2 := by
  unfold maskedModel weightedModel goodMarks
  rw [integral_finsetSum,sum_filter]
  · apply sum_congr rfl
    intro z hz
    obtain ⟨ha,hb'⟩ := mem_product.mp hz
    rw [integral_const_mul,mask_pair _ _ (hb.trans_le (mem_filter.mp ha).2.1)
      (hb.trans_le (mem_filter.mp hb').2.1),mul_ite,mul_one,mul_zero]
  · intro z _
    have hh : Continuous (fun θ : Torus => markPair M N Z c r B K z.1 z.2 *
        (mask muC z.2 θ * conj (mask oneC z.1 θ))) :=
      continuous_const.mul ((mask_cont _ _).mul (mask_cont _ _).star)
    exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem masked_scale {H : ℝ} (hh : 0 < H) (u v : ℕ → ℂ) (K : ℕ → ℕ → ℕ → ℕ → ℂ) :
    weightedModel M N Z A c r B K u v =
      (H:ℂ)^2 * weightedModel M N Z A c r B K (fun b => u b/H) (fun a => v a/H) := by
  unfold weightedModel
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [map_div₀,Complex.conj_ofReal]
  field_simp [show (H:ℂ) ≠ 0 by exact_mod_cast hh.ne']

set_option maxHeartbeats 750000 in
theorem coprime_model (hb : 0 < B)
    (h : Set.BijOn markValue (S.sigma s) (sliceMarks A B))
    {H E : ℝ} (hh : 0 < H) (hdiv : ∀ a ∈ sliceMarks A B, (a.divisors.card:ℝ) ≤ H)
    (hmaj : ∀ v v' : ℕ → ℕ → ℂ, (∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) →
      (∀ i ∈ S, ∀ p ∈ s i, ‖v' i p‖ ≤ 1) →
      ‖majorPair B M N Z S id s v v' c c r ψ D‖ ≤ E) :
    ‖∑ z ∈ goodMarks A B, markPair M N Z c r B (modelKernel ψ B D) z.1 z.2‖ ≤ H^2*E := by
  rw [← masked_integral hb]
  have hf (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (θ : Torus) :
      ∀ i ∈ S, ∀ p ∈ s i, ‖weightV B (fun n => mask w n θ/H) i p‖ ≤ 1 := by
    intro i hi p hp
    have hj : (⟨i,p⟩ : Σ _ : ℕ, ℕ) ∈ S.sigma s := mem_sigma.mpr ⟨hi,hp⟩
    have hmem : i*p ∈ sliceMarks A B := h.1 hj
    rw [weightV,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    exact (mul_le_of_le_one_left (by positivity) (tent_norm _ _ _)).trans
      ((div_le_one hh).mpr ((mask_bound hw _ _).trans (hdiv _ hmem)))
  have hh' (θ : Torus) : ‖maskedModel M N Z A c r B (modelKernel ψ B D) θ‖ ≤ H^2*E := by
    unfold maskedModel
    rw [masked_scale hh,← weighted_exact h,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left
      (hmaj _ _ (hf muC muC_norm θ) (hf oneC (by simp [oneC]) θ)) (sq_nonneg _)
  have hint : Integrable (fun _ : Torus => H^2*E) μT := integrable_const _
  exact (norm_integral_le_of_norm_le hint (Eventually.of_forall hh')).trans_eq (by simp)

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def GoodModel (Y M N Z : ℕ) (marks : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ) (U H A W R₀ : ℝ) :=
  ∀ ψ ψ' ψ'' : ℝ → ℝ, (∀ x, R₀ ≤ |x| → ψ x=0) →
    (∀ x, HasDerivAt ψ (ψ' x) x) → (∀ x, HasDerivAt ψ' (ψ'' x) x) →
    (∀ x, ‖ψ'' x‖ ≤ W) → (∀ x, ‖ψ x‖ ≤ A) →
    ‖∑ z ∈ goodMarks marks B, markPair M N Z c r B
      (modelKernel ψ B ((log Y)^H)) z.1 z.2‖ ≤ (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U)

theorem dominated_good {Y M N Z K B : ℕ} {bands : ℕ → Finset ℕ} {T : Finset ℕ}
    {c r : ℕ → ℂ} {U H A W R₀ : ℝ}
    (hb : 0 < B) (hby : B ≤ Y) (hp : PrimeBands bands) (ht : T ⊆ range K)
    (hl : ((2:ℝ)^K)^2 ≤ log Y)
    (hc : ∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y)
    (h : Dominated Y M N Z r (markingProducts bands T) (U+1) H A W R₀) :
    GoodModel Y M N Z (markingProducts bands T) c r B U H A W R₀ := by
  intro ψ ψ' ψ'' hz h₁ h₂ hW hA
  have hL : 0 < log Y := lt_of_lt_of_le (by positivity) hl
  obtain ⟨S,s,_,hbij,hm⟩ := h B hb hby
  have hdiv (a) (ha : a ∈ sliceMarks (markingProducts bands T) B) :
      (a.divisors.card:ℝ) ≤ 2^K := by
    exact_mod_cast mark_divisor_count hp ht (mem_filter.mp ha).1
  refine (coprime_model hb hbij (by positivity) hdiv
    (fun v v' hv hv' => hm v v' c c hv hv' hc hc ψ ψ' ψ'' hz h₁ h₂ hW hA)).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  rw [neg_add_rev,add_comm (-(1:ℝ)),Real.rpow_add hL,Real.rpow_neg_one]
  field_simp

set_option maxHeartbeats 1650000 in



theorem eventual_fibre_model {A κ η σ ρ Q U H W R₀ Aψ : ℝ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hH : 0 ≤ H) (hR : 0 ≤ R₀) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      let Z := roughCut ρ x
      let marks := markingProducts (localBands κ x) T
      ∃ (B : ℕ) (c r : ℕ → ℂ), 0 < B ∧ B ≤ x ∧ (sliceMarks marks B).Nonempty ∧
        (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) ∧
        (∀ k, ¬ Rough (roughCut κ x) k → c k=0) ∧
        (∀ n ∉ longSet N Z, r n=0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ)*(log Y)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(targetE (U+1) H+3)) ∧
        GoodModel Y M N Z marks c r B U H Aψ W R₀ ∧
        (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-fibreCost A Q) < fibreEnergy M N Z marks c r B := by
  let U' := U+1
  let G := targetD U' H+1
  have hd : 0 ≤ targetD U' H := by
    unfold targetD requiredD targetE targetP requiredP classTarget corrCost U'
    linarith
  have hg : 1 ≤ G := by unfold G; linarith
  have hh : H ≤ G := by
    unfold G targetD requiredD targetE targetP requiredP classTarget corrCost U'
    linarith
  have hp : 0 ≤ targetP U' H := by unfold targetP requiredP classTarget U'; linarith
  have hκ0 : 0 < κ := by linarith
  have hκ2 : κ < 1 := by linarith
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (((2:ℝ)^Nbands)^2),
    eventually_block_start (eventually_localBands_bounds hκ0 hκ2 Nbands),
    eventual_slice_marks hκ hκ₁ Nbands,
    eventual_major_bound (ι:=ℕ) (A:=Aψ) (W:=W) (U:=U') (P:=targetP U' H)
      (F:=2) (E:=targetE U' H) (C:=1) (G:=G) hH hd le_rfl le_rfl le_rfl hR,
    eventual_fibre_obstruction (ι:=ℕ) hA hκ0 hκ2 hη hη₁ hκσ hκρ hρ₁ hρσ hg hQ Nbands
      (C:=1) (G:=G) (B:=targetE U' H) le_rfl hg hp le_rfl] with
    Y h1 h2 hbands hmarks hmaj hfar x X hx D flip M N hmn hnx hbox T hT hne α hα H₀ hbig Z marks
  have hu := Real.rpow_nonneg (Real.log_natCast_nonneg Y) H
  have hc₀ := (Nat.floor_le hu).trans (Real.rpow_le_rpow_of_exponent_le h1 hh)
  obtain ⟨B,c,r,hb,hbx,hne',hc,hcz,hr,hbad⟩ :=
    hfar x X hx flip M N _ _ hmn hnx hbox hc₀ le_rfl T hT hne α hα hbig
  refine ⟨B,c,r,hb,hbx,hne',hc,hcz,hr.1,?_,?_,?_,hbad⟩
  · simpa only [Real.rpow_one] using hr.2.1
  · simpa only [show 2*(1:ℝ)+targetE U' H+1=targetE U' H+3 by ring] using hr.2.2.1
  · apply dominated_good hb (hbx.trans (hx.le.trans hx.end_le)) (hbands x X hx).1 hT h2 hc
    intro b hb hby
    obtain ⟨S,s,hs,hi,hbij⟩ := hmarks x X hx T hT hne b hb hby
    refine ⟨S,s,hs,hbij,?_⟩
    obtain ⟨hm,hn,_⟩ := ordered_far_scale hmn hbox
    have hmy := hbox.2.2.2.1.trans (Nat.mul_le_mul_left 8 (hx.le.trans hx.end_le))
    simpa only [Real.rpow_one] using hmaj b M N Z hb hby hm hn hmy r hr S id s hs hi

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical ComplexConjugate

theorem badMarks_count {U : ℕ → Finset ℕ} {T : Finset ℕ} {B : ℕ} {W : ℝ}
    (hB : 0 < B) (hp : PrimeBands U) (hW : 0 < W)
    (hw : ∀ i ∈ T, ∀ p ∈ U i, W ≤ (p:ℝ)) :
    ((badMarks (markingProducts U T) B).card:ℝ) ≤
      (B:ℝ)^2 * (16*T.card/W) := by
  let S := sliceMarks (markingProducts U T) B
  have hs : S.card ≤ 4*B := by
    simpa using card_le_card (sliceMarks_bounds (A:=markingProducts U T) hB)
  have he : ((badMarks (markingProducts U T) B).card:ℝ) =
      ∑ a ∈ S, ((S.filter (fun b => ¬ a.Coprime b)).card:ℝ) := by
    simp only [badMarks,S,← sum_boole, sum_product]
  rw [he]
  refine (sum_le_sum (fun a ha => badMarks_row hB hp hW hw (mem_filter.mp ha).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem eventually_badMarks {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (N : ℕ) (U : ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N, ∀ B : ℕ, 0 < B →
    ((badMarks (markingProducts (localBands κ x) T) B).card:ℝ) ≤
      (B:ℝ)^2*(log Y)^(-U) := by
  have ht : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),
    eventually_block_start (eventually_exp_lower hκ (show 2 ≤ |U|+2 by simp) 1),
    tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    eventually_block_start (ht.eventually_ge_atTop (16*N*2^|U|))]
    with Y hb hbig hsc hl x X hx T hT B hB
  have hw : 0 ≤ bandWidth κ x := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hlow : ∀ i ∈ T, ∀ p ∈ localBands κ x i, exp (bandWidth κ x) ≤ (p:ℝ) := by
    intro i _ p hp
    exact (Real.exp_le_exp.mpr (le_canonicalBandScale hw i)).trans (mem_canonicalBand.mp hp).2.1.le
  refine (badMarks_count hB (hb x X hx).1 (Real.exp_pos _) hlow).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  obtain ⟨_,h1,h2,h3,_⟩ := hsc x hx.lower (by exact_mod_cast hx.le.trans hx.end_le)
  have h0 := zero_lt_one.trans_le h1
  have hy := h0.trans_le h2
  have hc : (T.card:ℝ) ≤ N := by exact_mod_cast (card_le_card hT).trans_eq (card_range N)
  have he := hbig x X hx
  rw [pow_one, Real.rpow_add h0,Real.rpow_two] at he
  rw [Real.rpow_neg hy.le,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ 16*N*(2*log x)^|U| := by
      have : (log Y)^U ≤ (2*log x)^|U| :=
        (Real.rpow_le_rpow_of_exponent_le (h1.trans h2) (le_abs_self U)).trans
          (Real.rpow_le_rpow hy.le h3 (abs_nonneg _))
      gcongr
    _ = 16*N*2^|U| *(log x)^|U| := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) h0.le]; ring
    _ ≤ log x*(log x)^|U| := mul_le_mul_of_nonneg_right (hl x X hx) (by positivity)
    _ ≤ _ := by
      refine le_trans ?_ he
      nlinarith [mul_le_mul_of_nonneg_right (show log x ≤ 4*(log x)^2 by nlinarith)
        (show 0 ≤ (log x)^|U| by positivity)]

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical ComplexConjugate
noncomputable section
variable {M N Z B a b : ℕ} {c r : ℕ → ℂ}

def singleMark (M N Z : ℕ) (c r : ℕ → ℂ) (B d u : ℕ) :=
  ∑ p ∈ (fibreSet M N Z).filter (fun p => fibreProd p=u), fibreCoef B c r p d

theorem markPair_expand (hM : 2 ≤ M) (hB : 0 < B) (ha : B ≤ a) {H : ℕ}
    (hH : M*N ≤ B*H) :
    markPair M N Z c r B exactMark a b =
      ∑ h ∈ Icc 1 H, singleMark M N Z c r B b (a*h+1) *
        conj (singleMark M N Z c r B a (b*h+1)) := by
  unfold markPair singleMark
  simp only [map_sum,sum_mul]
  simp only [mul_sum]
  simp only [sum_filter]
  rw [sum_comm (s:=Icc 1 H)]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h1,h2⟩ := fibre_range hM p hp
  have hu := (h2.trans hH).trans (Nat.mul_le_mul_right H ha)
  have he (h : ℕ) : (if fibreProd p=a*h+1 then
      ∑ q ∈ fibreSet M N Z, if fibreProd q=b*h+1 then
        fibreCoef B c r p b * conj (fibreCoef B c r q a) else 0 else 0) =
      ∑ q ∈ fibreSet M N Z, if a*h+1=fibreProd p ∧ b*h+1=fibreProd q then
        fibreCoef B c r p b * conj (fibreCoef B c r q a) else 0 := by
    by_cases h' : fibreProd p=a*h+1
    · simp only [h',ite_true,true_and]; apply sum_congr rfl; intro q _; simp only [eq_comm]
    · simp [h',Ne.symm h']
  simp_rw [he]
  rw [sum_comm (s:=Icc 1 H)]
  exact sum_congr rfl fun q hq =>
    (exact_count (hB.trans_le ha) h1 (fibre_range hM q hq).1 (Nat.le_succ_of_le hu) _).symm

theorem fibreProd_card (S : Finset (ℕ × ℕ)) {u : ℕ} (hu : 0 < u) :
    (S.filter (fun p => fibreProd p=u)).card ≤ u.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hu.ne'⟩
  · intro p hp q hq h
    have hp' : p.1*p.2=u := (mem_filter.mp hp).2
    have hq' : q.1*q.2=u := (mem_filter.mp hq).2
    have hm : 0 < p.1 := Nat.pos_of_ne_zero fun hz => hu.ne' (by rw [← hp',hz,zero_mul])
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hm (by rw [hp',h,hq']))

theorem singleMark_bound {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ C) (hr : ∀ n ∈ longSet N Z, ‖r n‖ ≤ D)
    (B d : ℕ) {u : ℕ} (hu : 0 < u) :
    ‖singleMark M N Z c r B d u‖ ≤ (u.divisors.card:ℝ)*(C*D) := by
  refine (norm_sum_le_of_le _ (n:=fun _ => C*D) ?_).trans ?_
  · intro p hp
    obtain ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp hp).1
    have ht := tent_bounds (by positivity : 0 ≤ (d:ℝ)/B)
    rw [fibreCoef,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) ht.2).trans
      (mul_le_mul (hc p.1 hm) (hr p.2 hn) (norm_nonneg _) hC)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fibreProd_card _ hu)) (by positivity)

theorem markPair_bound {C D : ℝ} (hM : 2 ≤ M) (hB : 0 < B) (ha : B ≤ a)
    (ha' : a ≤ 4*B) (hb' : b ≤ 4*B) (hsmall : 17^3*B^4 ≤ M*N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ C) (hr : ∀ n ∈ longSet N Z, ‖r n‖ ≤ D) :
    let H := 4*(M*N)/B
    ‖markPair M N Z c r B exactMark a b‖ ≤ 8*(H:ℝ)*(1+log H)^3*(C*D)^2 := by
  intro H
  have hBX : B ≤ M*N := le_trans (by
    simpa using pow_le_pow_right₀ hB (show 1 ≤ 4 by decide) : B ≤ B^4)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 17^3)).trans hsmall)
  have hH : M*N ≤ B*H := by
    have ht := Nat.div_add_mod (4*(M*N)) B
    have := Nat.mod_lt (4*(M*N)) hB
    unfold H
    omega
  rw [markPair_expand hM hB ha hH]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (D1.progression_divisors_mixed_log_box hB (hB.trans_le hBX) ha' hb' hsmall) (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro h _
  rw [norm_mul,Complex.norm_conj]
  refine (mul_le_mul (singleMark_bound hC hD hc hr B b (Nat.succ_pos (a*h)))
    (singleMark_bound hC hD hc hr B a (Nat.succ_pos (b*h))) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical ComplexConjugate

theorem badPair_price {H B X L u E : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hX : 0 ≤ X) (hL : 1024 ≤ L) (hHX : H*B ≤ 4*X) (hlog : 1+log H ≤ 3*L) :
    B^2 * L^(-(u+2*(1+E)+4)) * (8*H*(1+log H)^3*(L*L^E)^2) ≤ B*X*L^(-u) := by
  have h0 : 0 < L := by linarith
  have e : L^(-(u+2*(1+E)+4))*(L*L^E)^2*L^4 = L^(-u) := by
    have e' : L*L^E = L^(1+E) := by rw [Real.rpow_add h0,Real.rpow_one]
    rw [e',← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0,
      ← Real.rpow_natCast (x:=L) (n:=4),← Real.rpow_add h0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ B^2 * L^(-(u+2*(1+E)+4)) * (8*H*(3*L)^3*(L*L^E)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left ((Odd.pow_le_pow (by decide : Odd 3)).mpr hlog) (by positivity)
    _ = B*(H*B)*(216*L^3)* (L^(-(u+2*(1+E)+4))*(L*L^E)^2) := by ring
    _ ≤ B*(4*X)*(216*L^3)* (L^(-(u+2*(1+E)+4))*(L*L^E)^2) := by gcongr
    _ = B*X*(L^(-(u+2*(1+E)+4))*(L*L^E)^2)*(864*L^3) := by ring
    _ ≤ B*X*(L^(-(u+2*(1+E)+4))*(L*L^E)^2)*L^4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ' L 3]
      exact mul_le_mul_of_nonneg_right (by linarith : 864 ≤ L) (by positivity)
    _ = _ := by rw [mul_assoc,e]

theorem eventually_small_slice {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ T ⊆ range N, T.Nonempty →
      ∀ B : ℕ, (sliceMarks (markingProducts (localBands κ x) T) B).Nonempty →
      17^3*B^4 ≤ x := by
  filter_upwards [eventually_markingProducts_bounds hκ hκ₁ N (show (0:ℝ)<1/8 by norm_num),
    (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num) |>.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (17^3)]
    with x h h0 T hT hne B hb
  obtain ⟨d,hd⟩ := hb
  obtain ⟨hd,hlo,_⟩ := mem_filter.mp hd
  have hu : (B:ℝ) ≤ (x:ℝ)^((1:ℝ)/8) := (Nat.cast_le.mpr hlo).trans (h T hT hne d hd).2
  change 17^3 ≤ (x:ℝ)^((1:ℝ)/2) at h0
  have he : (17:ℝ)^3*B^4 ≤ (x:ℝ) := by
    calc
      _ ≤ (x:ℝ)^((1:ℝ)/2)*((x:ℝ)^((1:ℝ)/8))^4 := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
        have hx : 0 < (x:ℝ) := by
          by_contra! h'
          have hx0 : (x:ℝ)=0 := le_antisymm h' (Nat.cast_nonneg _)
          rw [hx0,Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] at h0
          norm_num at h0
        rw [← Real.rpow_add hx]; norm_num
  exact_mod_cast he
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical ComplexConjugate

theorem fibre_remove {M N Z B : ℕ} (hM : 2 ≤ M) (hB : 0 < B)
    (A : Finset ℕ) (c r : ℕ → ℂ) :
    fibreEnergy M N Z A c r B =
      (∑ z ∈ goodMarks A B, markPair M N Z c r B detMark z.1 z.2).re +
      (∑ z ∈ badMarks A B, markPair M N Z c r B exactMark z.1 z.2).re := by
  rw [fibre_exact hM hB,fibreForm_split,Complex.add_re]
  congr 2
  apply sum_congr rfl
  intro z hz
  unfold markPair
  refine sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => ?_))
  rw [exactMark_coprime (Nat.zero_lt_of_lt (fibre_range hM p hp).1)
    (Nat.zero_lt_of_lt (fibre_range hM q hq).1) (mem_filter.mp hz).2]

set_option maxHeartbeats 800000 in
theorem eventually_coprime_removal {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (Nbands : ℕ) (U E : ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range Nbands, T.Nonempty →
      let A := markingProducts (localBands κ x) T
      ∀ B M N Z : ℕ, 0 < B → (sliceMarks A B).Nonempty → 2 ≤ M → M*N ≤ 8*x → x ≤ M*N →
      ∀ c r : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ log Y) →
      (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^E) →
      |fibreEnergy M N Z A c r B -
        (∑ z ∈ goodMarks A B, markPair M N Z c r B detMark z.1 z.2).re| ≤
          (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_badMarks hκ hκ₁ Nbands (U+2*(1+E)+4),
    eventually_block_start (eventually_small_slice hκ hκ₁ Nbands),
    ht.eventually_ge_atTop 1024,eventually_ge_atTop (32:ℕ)]
    with Y hbad hsm h1024 hy x X hx T hT hne A B M N Z hB hs hM hhi hlo c r hc hr
  rw [fibre_remove hM hB,add_sub_cancel_left]
  let H := 4*(M*N)/B
  have h0 : 0 < log Y := by linarith
  have hsmall := (hsm x X hx T hT hne B hs).trans hlo
  have hH : H ≤ Y^2 := by
    have hp := hhi.trans (Nat.mul_le_mul_left 8 (hx.le.trans hx.end_le))
    exact (Nat.div_le_self _ _).trans (by nlinarith)
  have hlog : 1+log H ≤ 3*log Y := by
    by_cases hz : H=0
    · simp only [hz,Nat.cast_zero,Real.log_zero]; linarith
    have he := Real.log_le_log (by positivity : 0 < (H:ℝ)) (by exact_mod_cast hH :
      (H:ℝ) ≤ (Y:ℝ)^2)
    rw [Real.log_pow] at he
    push_cast at he
    linarith
  have hcost := badPair_price (u:=U) (E:=E) (Nat.cast_nonneg H)
    (Nat.cast_nonneg B) (Nat.cast_nonneg (M*N)) h1024
    (by exact_mod_cast (Nat.div_mul_le_self (4*(M*N)) B)) hlog
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le_of_le _ (n:=fun _ => 8*(H:ℝ)*(1+log H)^3*(log Y*(log Y)^E)^2) ?_).trans ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
    exact markPair_bound hM hB (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
      (mem_filter.mp hb).2.2 hsmall h0.le (by positivity) hc hr
  · rw [sum_const,nsmul_eq_mul]
    have hh := Real.log_natCast_nonneg H
    exact (mul_le_mul_of_nonneg_right (hbad x X hx T hT B hB) (by positivity)).trans hcost

end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

def signedGap (ψ : ℝ → ℝ) (B : ℕ) (D : ℝ) (b a u v : ℕ) :=
  detMark b a u v - modelKernel ψ B D b a u v

def signedForm (M N Z : ℕ) (marks : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (ψ : ℝ → ℝ) (D : ℝ) : ℂ :=
  ∑ z ∈ goodMarks marks B, markPair M N Z c r B (signedGap ψ B D) z.1 z.2

theorem signed_exact (M N Z : ℕ) (marks : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (ψ : ℝ → ℝ) (D : ℝ) :
    signedForm M N Z marks c r B ψ D =
    (∑ z ∈ goodMarks marks B, markPair M N Z c r B detMark z.1 z.2) -
    ∑ z ∈ goodMarks marks B, markPair M N Z c r B (modelKernel ψ B D) z.1 z.2 := by
  simp only [signedForm,signedGap,markPair,mul_sub,sum_sub_distrib]

theorem signed_large {E L V W : ℝ} {a b : ℂ} (hL : 4 ≤ L) (hV : 0 ≤ V)
    (hE : V*L^(-W) < E) (ha : |E-a.re| ≤ V*L^(-(W+1))) (hb : ‖b‖ ≤ V*L^(-(W+1))) :
    V*L^(-(W+1)) < ‖a-b‖ := by
  have hp : 0 < L := by linarith
  have h : V*L^(-W) = L*(V*L^(-(W+1))) := by
    rw [show -(W+1) = -W-1 by ring,Real.rpow_sub hp,Real.rpow_one]
    field_simp
  have hv : 0 ≤ V*L^(-(W+1)) := by positivity
  have hr := (le_abs_self _).trans (Complex.abs_re_le_norm (a-b))
  rw [Complex.sub_re] at hr
  have hx := (le_abs_self _).trans ((Complex.abs_re_le_norm b).trans hb)
  linarith only [h,hE,(abs_le.mp ha).2,hx,hr,mul_le_mul_of_nonneg_right hL hv,hv]

def signedCost (A Q : ℝ) := fibreCost A Q+1

set_option maxHeartbeats 1400000 in


theorem eventual_signed_obstruction {A κ η σ ρ Q H W R₀ Aψ : ℝ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hR : 0 ≤ R₀) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      let Z := roughCut ρ x
      let marks := markingProducts (localBands κ x) T
      let U := signedCost A Q
      ∃ (B : ℕ) (c r : ℕ → ℂ), 0 < B ∧ B ≤ x ∧ (sliceMarks marks B).Nonempty ∧
        (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) ∧
        (∀ k, ¬ Rough (roughCut κ x) k → c k=0) ∧
        (∀ n ∉ longSet N Z, r n=0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ)*(log Y)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(targetE (U+1) H+3)) ∧
        ∀ ψ ψ' ψ'' : ℝ → ℝ, (∀ z, R₀ ≤ |z| → ψ z=0) →
        (∀ z, HasDerivAt ψ (ψ' z) z) → (∀ z, HasDerivAt ψ' (ψ'' z) z) →
        (∀ z, ‖ψ'' z‖ ≤ W) → (∀ z, ‖ψ z‖ ≤ Aψ) →
        (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) <
          ‖signedForm M N Z marks c r B ψ ((log Y)^H)‖ := by
  have hu : 0 ≤ signedCost A Q := by unfold signedCost fibreCost rectCost; linarith
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 4,eventually_ge_atTop (4:ℕ),eventually_short_above,
    eventual_fibre_model (W:=W) (Aψ:=Aψ) hA hκ hκ₁ hη hη₁ hκσ hκρ hρ₁ hρσ hQ hu hH hR Nbands,
    eventually_coprime_removal (κ:=κ) (by linarith) (by linarith) Nbands (signedCost A Q)
      (targetE (signedCost A Q+1) H+3)] with
    Y h4 hy hsc hfar hremove x X hx D flip M N hmn hnx hbox T hT hne α hα H₀ hbig Z marks U
  obtain ⟨B,c,r,hb,hbx,hne',hc,hcz,hrz,hre,hr,hmodel,hbad⟩ :=
    hfar x X hx flip M N hmn hnx hbox T hT hne α hα hbig
  have hM : 2 ≤ M := by
    have hm := hsc x X hx M hbox.1
    have hv : 1 < (Y:ℝ)^((1:ℝ)/10) := Real.one_lt_rpow (by exact_mod_cast
      (show 1 < Y by omega)) (by norm_num)
    have : 1 < M := by exact_mod_cast hv.trans_le hm
    omega
  have ha := hremove x X hx T hT hne B M N Z hb hne' hM hbox.2.2.2.1 hbox.2.2.1 c r hc hr
  refine ⟨B,c,r,hb,hbx,hne',hc,hcz,hrz,hre,hr,?_⟩
  intro ψ ψ' ψ'' hz h₁ h₂ hW hA'
  rw [signed_exact]
  exact signed_large h4 (by positivity) hbad ha (hmodel ψ ψ' ψ'' hz h₁ h₂ hW hA')

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def imbalance (b a u v : ℕ) := ((b*u:ℕ):ℤ) - ((a*v:ℕ):ℤ)
def slotEdge (ψ : ℝ → ℝ) (B : ℕ) (D : ℝ) (b a u v : ℕ) :=
  entry (majorSet B D) (fun t => ψ ((t:ℝ)/B)) (imbalance b a u v) b a

theorem slotEdge_eq (ψ : ℝ → ℝ) (B : ℕ) (D : ℝ) (b a u v : ℕ) :
    slotEdge ψ B D b a u v = detMark b a u v - modelKernel ψ B D b a u v := by
  have he : imbalance b a u v = (b:ℤ) - a ↔ b*u+a=a*v+b := by unfold imbalance; omega
  simp only [slotEdge,entry,he,detMark,modelKernel]
  rfl

theorem good_difference (M N Z : ℕ) (A : Finset ℕ) (c r : ℕ → ℂ) (B : ℕ)
    (ψ : ℝ → ℝ) (D : ℝ) :
    (∑ z ∈ goodMarks A B, markPair M N Z c r B detMark z.1 z.2) -
      (∑ z ∈ goodMarks A B, markPair M N Z c r B (modelKernel ψ B D) z.1 z.2) =
    ∑ z ∈ goodMarks A B, markPair M N Z c r B (slotEdge ψ B D) z.1 z.2 := by
  simp only [markPair,slotEdge_eq,mul_sub,sum_sub_distrib]

def firstLift (d b : ℕ) (p q : ℕ × ℕ) : ℤ × ℤ := (((d*b*p.1:ℕ):ℤ),q.2)

theorem lift_det (d b a : ℕ) (p q : ℕ × ℕ) :
    det (firstLift d b p q) (firstLift d a q p) =
      (d:ℤ)*imbalance b a (fibreProd p) (fibreProd q) := by
  unfold L5Kernel.det firstLift imbalance fibreProd
  push_cast
  ring

theorem lift_scaled (ψ : ℝ → ℝ) (B : ℕ) (D : ℝ) {d : ℕ} (hd : 0 < d)
    (b a : ℕ) (p q : ℕ × ℕ) :
    slotEdge ψ B D b a (fibreProd p) (fibreProd q) =
    entry (majorSet B D) (fun t => ψ ((t:ℝ)/B))
      (det (firstLift d b p q) (firstLift d a q p) / (d:ℤ)) b a := by
  rw [lift_det,Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
  rfl

theorem slotEdge_small {ψ : ℝ → ℝ} {B : ℕ} {D : ℝ} {b a u v R : ℕ}
    (hB : 0 < B) (hR : 4 ≤ R) (ha : a ≤ 4*B) (hb : b ≤ 4*B)
    (hz : ∀ y, (R:ℝ) ≤ |y| → ψ y=0) (he : slotEdge ψ B D b a u v ≠ 0) :
    (imbalance b a u v).natAbs ≤ R*B := by
  have h4 : 4*B ≤ R*B := Nat.mul_le_mul_right _ hR
  by_contra! h
  have hn : imbalance b a u v ≠ (b:ℤ)-a := by omega
  have hl : (R:ℝ) ≤ |(imbalance b a u v:ℝ)/B| := by
    rw [abs_div,Nat.abs_cast,le_div_iff₀ (by positivity),← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h.le
  exact he (by simp [slotEdge,entry,hn,hz _ hl])
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem rough_coprime {Z n d : ℕ} (h : Rough Z n) (hd : 0 < d) (hz : d ≤ Z) :
    d.Coprime n := by
  change d.gcd n=1
  by_contra hc
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hc
  exact (not_le.mpr (h p hp (hg.trans (Nat.gcd_dvd_right d n))))
    ((Nat.le_of_dvd hd (hg.trans (Nat.gcd_dvd_left d n))).trans hz)

theorem edge_nonzero {a b m n v Z : ℕ} (ha : 2 ≤ a) (hz : a ≤ Z)
    (hc : a.Coprime b) (hm : Rough Z m) (hn : Rough Z n) :
    imbalance b a (m*n) v ≠ 0 := by
  intro he
  have he' : b*(m*n)=a*v := by unfold imbalance at he; omega
  have hd : a ∣ m*n := hc.dvd_of_dvd_mul_left ⟨v,he'⟩
  have hq := (rough_coprime hm (by omega : 0 < a) hz).mul_right
    (rough_coprime hn (by omega : 0 < a) hz)
  have := hq.eq_one_of_dvd hd
  omega

theorem imbalance_primitive {m n s r b a Z : ℕ} (hs : Rough Z s)
    (hn : imbalance b a (m*n) (r*s) ≠ 0)
    (hb : (imbalance b a (m*n) (r*s)).natAbs ≤ Z) :
    (b*m).Coprime s := by
  have h : Nat.gcd (b*m) s ∣ (imbalance b a (m*n) (r*s)).natAbs := by
    apply Int.natCast_dvd.mp
    unfold imbalance
    apply dvd_sub
    · rw [← Nat.mul_assoc]
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    · rw [← Nat.mul_assoc]
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  exact ((rough_coprime hs (Int.natAbs_pos.mpr hn) hb).of_dvd_left h).eq_one_of_dvd
    (Nat.gcd_dvd_right _ _)

theorem edge_primitive {ψ : ℝ → ℝ} {B : ℕ} {D : ℝ} {a b m n r s R Z d : ℕ}
    (hB : 0 < B) (hR : 4 ≤ R) (ha : a ≤ 4*B) (hb : b ≤ 4*B)
    (hz : ∀ y, (R:ℝ) ≤ |y| → ψ y=0) (he : slotEdge ψ B D b a (m*n) (r*s) ≠ 0)
    (ha2 : 2 ≤ a) (hZ : R*B ≤ Z) (hc : a.Coprime b)
    (hm : Rough Z m) (hn : Rough Z n) (hs : Rough Z s) (hdn : d.Coprime n) (hds : d.Coprime s) :
    imbalance b a (m*n) (r*s) ≠ 0 ∧ (d*b*m).Coprime s ∧ (d*a*r).Coprime n := by
  have hu := edge_nonzero (v:=r*s) ha2 (ha.trans ((Nat.mul_le_mul_right _ hR).trans hZ)) hc hm hn
  have hl := (slotEdge_small hB hR ha hb hz he).trans hZ
  have hw : imbalance a b (r*s) (m*n) = - imbalance b a (m*n) (r*s) := by
    unfold imbalance; ring
  have hq := imbalance_primitive hs hu hl
  have hp := imbalance_primitive (m:=r) (n:=s) (r:=m) (b:=a) (a:=b) hn
    (by rw [hw]; exact neg_ne_zero.mpr hu) (by rw [hw,Int.natAbs_neg]; exact hl)
  rw [Nat.mul_assoc d b m,Nat.mul_assoc d a r]
  exact ⟨hu,hds.mul_left hq,hdn.mul_left hp⟩
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual
open scoped Classical ComplexConjugate

theorem product_width {x N : ℕ} {κ : ℝ} (_hx : 2 ≤ x)
    {T : Finset ℕ} (hT : T ⊆ range N) {d : ℕ} (hd : d ∈ markingProducts (localBands κ x) T) :
    (d:ℝ) ≤ exp (N*(2*16^N)*bandWidth κ x) := by
  let w := bandWidth κ x
  let C := 2*(16:ℝ)^N
  have hw : 0 ≤ w := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hd
  have hparam (i : ↥T) : 2 * canonicalBandScale w i ≤ C*w := by
    have hiN := Finset.mem_range.mp (hT i.property)
    have hpow : (16 : ℝ) ^ (i : ℕ) ≤ (16 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hiN.le
    unfold C canonicalBandScale
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hw) (by norm_num)
  have hcard : (T.card : ℝ) ≤ N := by
    have hcard := Finset.card_le_card hT
    rw [Finset.card_range] at hcard
    exact_mod_cast hcard
  calc
    _ = ∏ i : ↥T, ((f i : ℕ) : ℝ) := by simp only [markedProduct, Nat.cast_prod]
    _ ≤ ∏ _i : ↥T, Real.exp (C*w) := by
      refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => ?_)
      exact (mem_canonicalBand.mp (f i).property).2.2.trans (Real.exp_le_exp.mpr (hparam i))
    _ = Real.exp (∑ _i : ↥T, C*w) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      rw [Real.exp_le_exp, sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by unfold C; positivity)) hw

theorem eventually_label_scale {κ ρ : ℝ} (hκ : 0 < κ) (hκρ : κ < 1-ρ)
    (N R : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ T ⊆ range N, ∀ d ∈ markingProducts (localBands κ x) T,
      R*d ≤ roughCut ρ x := by
  let C : ℝ := N*(2*16^N)
  filter_upwards [(tendsto_bandWidth_atTop (sub_pos.mpr hκρ)).eventually_ge_atTop (R+C),
    (tendsto_bandWidth_atTop hκ).eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with x h h1 h2 T hT d hd
  have hl := Real.log_pos (by exact_mod_cast h2 : 1 < (x:ℝ))
  have he : bandWidth (1-ρ-κ) x * bandWidth κ x = bandWidth (1-ρ) x := by
    unfold bandWidth
    rw [← Real.rpow_add hl,sub_add_cancel]
  have hu : (R:ℝ)+C*bandWidth κ x ≤ bandWidth (1-ρ) x := by
    rw [← he]
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ bandWidth κ x by linarith)]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ exp R * exp (C*bandWidth κ x) :=
      mul_le_mul (by linarith [Real.add_one_le_exp (R:ℝ)]) (product_width h2 hT hd)
        (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hu

theorem eventually_slot_scale {κ ρ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hκρ : κ < 1-ρ)
    (hρ : κ ≤ ρ) (N R : ℕ) :
    ∀ᶠ x : ℕ in atTop, roughCut ρ x ≤ roughCut κ x ∧
      ∀ T ⊆ range N, T.Nonempty → ∀ B, (sliceMarks (markingProducts (localBands κ x) T) B).Nonempty →
        R*B ≤ roughCut ρ x ∧ ∀ a ∈ sliceMarks (markingProducts (localBands κ x) T) B, 2 ≤ a := by
  filter_upwards [eventually_label_scale hκ hκρ N R,eventually_fibre_marks hκ hκ₁ N,
    eventually_ordered_support hρ hκ] with x hs hm hr
  refine ⟨hr.2,?_⟩
  intro T hT hne B hB
  obtain ⟨d,hd⟩ := hB
  obtain ⟨hd,hdb,_⟩ := mem_filter.mp hd
  exact ⟨(Nat.mul_le_mul_left _ hdb).trans (hs T hT d hd),fun a ha =>
    le_trans (by decide : 2 ≤ 8) (hm T hT hne a (mem_filter.mp ha).1).1⟩
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def physEdge (ψ : ℝ → ℝ) (B : ℕ) (D : ℝ) (d b a : ℕ) (p q : ℕ × ℕ) :=
  entry (majorSet B D) (fun t => ψ ((t:ℝ)/B))
      (L5Kernel.det (firstLift d b p q) (firstLift d a q p) / (d:ℤ)) b a

def edgeOK (R B d b a : ℕ) (p q : ℕ × ℕ) : Prop :=
  let t := imbalance b a (fibreProd p) (fibreProd q)
  t ≠ 0 ∧ t.natAbs ≤ R*B ∧ (d*b*p.1).Coprime q.2 ∧ (d*a*q.1).Coprime p.2

def physSum (M N Z : ℕ) (marks : Finset ℕ) (c r : ℕ → ℂ) (B R d : ℕ)
    (ψ : ℝ → ℝ) (D : ℝ) :=
  ∑ z ∈ goodMarks marks B, ∑ p ∈ fibreSet M N Z, ∑ q ∈ fibreSet M N Z,
    if edgeOK R B d z.2 z.1 p q then
      fibreCoef B c r p z.2 * conj (fibreCoef B c r q z.1) *
        physEdge ψ B D d z.2 z.1 p q else 0

theorem signed_phys {M N Z B R d : ℕ} {marks : Finset ℕ} {c r : ℕ → ℂ}
    {ψ : ℝ → ℝ} (D : ℝ) (hB : 0 < B) (hR : 4 ≤ R) (hZ : R*B ≤ Z)
    (ha : ∀ a ∈ sliceMarks marks B, 2 ≤ a)
    (hc : ∀ m, ¬ Rough Z m → c m=0)
    (hz : ∀ y, (R:ℝ) ≤ |y| → ψ y=0)
    (hd : 0 < d) (hdz : d ≤ Z) :
    signedForm M N Z marks c r B ψ D = physSum M N Z marks c r B R d ψ D := by
  rw [signed_exact,good_difference]
  apply sum_congr rfl
  intro z hz'
  obtain ⟨hab,hcop⟩ := mem_filter.mp hz'
  obtain ⟨hu,hv⟩ := mem_product.mp hab
  refine sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => ?_))
  have hn := (mem_filter.mp (mem_product.mp hp).2).2
  have hs := (mem_filter.mp (mem_product.mp hq).2).2
  have he : physEdge ψ B D d z.2 z.1 p q =
      slotEdge ψ B D z.2 z.1 (fibreProd p) (fibreProd q) :=
    (lift_scaled _ _ _ hd _ _ _ _).symm
  rw [he]
  by_cases hm : Rough Z p.1
  · by_cases hslot : slotEdge ψ B D z.2 z.1 (fibreProd p) (fibreProd q) = 0
    · simp [hslot]
    have hu' := (mem_filter.mp hu).2.2
    have hv' := (mem_filter.mp hv).2.2
    obtain ⟨ht,h1,h2⟩ := edge_primitive hB hR hu' hv' hz
      (r:=q.1) hslot (ha _ hu) hZ hcop hm hn hs (rough_coprime hn hd hdz) (rough_coprime hs hd hdz)
    exact (ite_eq_left (show edgeOK R B d z.2 z.1 p q from
      ⟨ht,slotEdge_small hB hR hu' hv' hz hslot,h1,h2⟩)).symm
  · simp [fibreCoef,hc _ hm]

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic
open scoped Classical ComplexConjugate
noncomputable section

set_option maxHeartbeats 1200000 in
theorem eventual_physical_obstruction {A κ η σ ρ Q H W Aψ : ℝ} {R₀ : ℕ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hR : 4 ≤ R₀) (hgap : κ < 1-ρ) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      let Z := roughCut ρ x
      let marks := markingProducts (localBands κ x) T
      let U := signedCost A Q
      ∃ (B : ℕ) (c r : ℕ → ℂ), 0 < B ∧ B ≤ x ∧ (sliceMarks marks B).Nonempty ∧
        (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) ∧
        (∀ k, ¬ Rough (roughCut κ x) k → c k=0) ∧
        (∀ n ∉ longSet N Z, r n=0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ)*(log Y)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(targetE (U+1) H+3)) ∧
        R₀*B ≤ Z ∧
        ∀ ψ ψ' ψ'' : ℝ → ℝ, (∀ z, (R₀:ℝ) ≤ |z| → ψ z=0) →
        (∀ z, HasDerivAt ψ (ψ' z) z) → (∀ z, HasDerivAt ψ' (ψ'' z) z) →
        (∀ z, ‖ψ'' z‖ ≤ W) → (∀ z, ‖ψ z‖ ≤ Aψ) →
        ∀ d : ℕ, 0 < d → d ≤ Z →
        (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) <
          ‖physSum M N Z marks c r B R₀ d ψ ((log Y)^H)‖ := by
  filter_upwards [eventual_signed_obstruction (W:=W) (Aψ:=Aψ) hA hκ hκ₁ hη hη₁ hκσ
    hκρ hρ₁ hρσ hQ hH (Nat.cast_nonneg R₀) Nbands,
    eventually_block_start (eventually_slot_scale (show 0 < κ by linarith) (by linarith)
      hgap hκρ Nbands R₀)] with
    Y ho hscale x X hx D flip M N hmn hnx hbox T hT hne α hα H₀ hbig Z marks U
  obtain ⟨B,c,r,hB,hbx,hne',hc,hs,hr,he,hpt,hslot⟩ :=
    ho x X hx flip M N hmn hnx hbox T hT hne α hα hbig
  obtain ⟨hzz,hlabel⟩ := hscale x X hx
  obtain ⟨hsize,ha⟩ := hlabel T hT hne B hne'
  have hrough : ∀ m, ¬ Rough Z m → c m=0 := by
    intro m hm
    exact hs m (fun h => hm (fun p hp hpm => hzz.trans_lt (h p hp hpm)))
  refine ⟨B,c,r,hB,hbx,hne',hc,hs,hr,he,hpt,hsize,?_⟩
  intro ψ ψ' ψ'' hz h1 h2 hw ha' d hd hd'
  rw [← signed_phys _ hB hR hsize ha hrough hz hd hd']
  exact hslot ψ ψ' ψ'' hz h1 h2 hw ha'

end
end SmoothPred.L5Box

end
