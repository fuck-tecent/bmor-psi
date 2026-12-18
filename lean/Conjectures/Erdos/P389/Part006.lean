import Conjectures.Erdos.P389.Part005


               
section
open Filter Topology Finset

variable {w : E396Window} {H K c : ℕ → ℕ} {d : ℕ}

                                                                    
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.shrink (hH : w.superScale H) (k : ℕ) :
    ∃ K : ℕ → ℕ, w.superScale K ∧
      ∀ᶠ X in w.base, K X * ((Nat.log 2 X)^k * K X + 1) ≤ H X := by
  let L (X : ℕ) := Nat.log 2 X
  have ht : ∀ᶠ X in w.base, 2 ≤ L X := by
    filter_upwards [w.cofinal (eventually_ge_atTop (2^2 : ℕ))] with X hX
    exact Nat.le_log_of_pow_le (by decide) hX
  let R (j X : ℕ) := (L X)^j * ((L X)^k * (L X)^j + 1) ≤ H X
  have hR : ∀ j, ∀ᶠ X in w.base, R j X := by
    intro j
    filter_upwards [ht,hH.1 (j+(k+j+1))] with X hX hle
    have hu : 0 < L X ^ k * L X ^ j := by
      have : 0 < L X := by omega
      positivity
    have hv : L X ^ k * L X ^ j + 1 ≤ L X ^ k * L X ^ j * L X := by
      exact (show _ ≤ L X ^ k * L X ^ j * 2 by omega).trans (Nat.mul_le_mul_left _ hX)
    refine (Nat.mul_le_mul_left _ hv).trans ?_
    simpa only [pow_add,pow_one] using hle
  obtain ⟨j,hj,hbound⟩ := w.diagonal R hR
  let K (X : ℕ) := (L X)^(j X)
  refine ⟨K,⟨?_,?_⟩,hbound⟩
  · intro a
    filter_upwards [ht,hj.eventually (eventually_ge_atTop a)] with X hx ha
    exact Nat.pow_le_pow_right (by omega : 0 < L X) ha
  filter_upwards [hbound,hH.2] with X hk hX
  have hle : K X ≤ H X := (Nat.le_mul_of_pos_right (K X) (Nat.succ_pos _)).trans hk
  exact (Nat.pow_le_pow_left hle 4).trans hX

                                                                         
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Dual.stretch_mem {z : w.A}
    (hz : w.Dual d (fun L => L=H) z) (hb : w.bounded z)
    (hK : Tendsto K w.base atTop)
    (hl : ∀ᶠ X in w.base, K X * (c X * K X + 1) ≤ H X) :
    w.varStretch c z hb ∈ w.tests d (fun L => L=K) := by
  obtain ⟨s,L,g,hL,hg,he⟩ := hz
  have hL' : L = H := hL
  subst L
  apply E396Window.mem_tests_of_orth (fun X n => by
    change |z.val X (c X*n)| ≤ 1
    rw [he]
    exact e396_dual_le_one _ _ _ (hg X) _)
  intro x horth
  have hm : w.moments x.val := x.property
  obtain ⟨C,hC⟩ := hm 1 0
  simp only [pow_one,add_zero] at hC
  have hδ := (((tendsto_natCast_atTop_atTop.comp hK).const_div_atTop (2:ℝ)).const_mul
    (d:ℝ)).mul_const C
  rw [mul_zero,zero_mul] at hδ
  refine tendsto_nhds_unique (w.limit _) (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [hC,hK.eventually (eventually_gt_atTop 0),hl,hδ.eventually
    (gt_mem_nhds (half_pos hε)),w.dual_uniform_subset d (fun L => L=K)
    K rfl x horth _ (half_pos hε)] with X hc' hk hx ht hu
  rw [Real.dist_eq,sub_zero]
  change |w.avg X (fun n => x.val X n * z.val X (c X*n))| < ε
  simp_rw [he]
  exact (w.dual_vary_bound X x s _ _ _ hk hx (g X) (hg X) hc' (hu s)).trans_lt
    ((add_lt_add_left ht _).trans_eq (add_halves ε))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.duals_stretch_mem (w : E396Window) (hK : Tendsto K w.base atTop)
    (hl : ∀ᶠ X in w.base, K X * (c X * K X + 1) ≤ H X)
    (z : w.A) (hz : z ∈ w.duals d (fun L => L=H)) :
    w.varStretch c z (w.duals_bdd d _ z hz) ∈ w.tests d (fun L => L=K) := by
  let T := w.tests d (fun L => L=K)
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    exact (show w.Dual d (fun L => L=H) a from ha).stretch_mem _ hK hl
  | algebraMap r => exact T.algebraMap_mem r
  | add a b _ _ ha hb => exact T.add_mem ha hb
  | mul a b _ _ ha hb => exact T.mul_mem ha hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.stretch (hH : w.superScale H) {k : ℕ}
    (hc : ∀ᶠ X in w.base, c X ≤ (Nat.log 2 X)^k)
    (z : w.A) (hz : z ∈ w.duals d (fun L => L=H)) :
    ∃ K : ℕ → ℕ, w.superScale K ∧ w.varStretch c z (w.duals_bdd d _ z hz) ∈
      w.tests d (fun L => L=K) := by
  obtain ⟨K,hK,hl⟩ := hH.shrink k
  refine ⟨K,hK,w.duals_stretch_mem hK.tendsto ?_ z hz⟩
  filter_upwards [hc,hl] with X hcX hlX
  exact (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcX) _)).trans hlX
end

              
section
open Filter Topology Finset Function

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.PrimeBand (w : E396Window) (P : ℕ → Finset ℕ) : Prop where
  prime : ∀ᶠ X in w.base, ∀ p ∈ P X, p.Prime
  grow : ∀ H : ℕ, ∀ᶠ X in w.base, ∀ p ∈ P X, H < p
  small : ∀ k : ℕ, ∀ᶠ X in w.base, ∀ p ∈ P X, p^k ≤ X
  mass : ∃ C : ℝ, ∀ᶠ X in w.base, (∑ p ∈ P X, (p:ℝ)⁻¹) ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_pcount (P : ℕ → Finset ℕ) (X : ℕ) (n : ℤ) : ℕ :=
  ((P X).filter (fun p : ℕ => (p:ℤ) ∣ n)).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_pmass (P : ℕ → Finset ℕ) (X : ℕ) : ℝ :=
  ∑ p ∈ P X, (p:ℝ)⁻¹

variable {ι : Type*} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_crt (q : ι → ℕ) (h : ι → ℤ)
    (hp : ∀ i, (q i).Prime) (hq : Injective q) :
    ∃! k : ℕ, k ∈ range (∏ i, q i) ∧ ∀ i, (q i : ℤ) ∣ (k : ℤ) + h i := by
  let a := fun i => (-h i % (q i : ℤ)).toNat
  have hn : ∀ i ∈ univ, q i ≠ 0 := fun i _ => (hp i).ne_zero
  have hcop : (↑(univ : Finset ι) : Set ι).Pairwise (onFun Nat.Coprime q) :=
    fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hq.ne hij)
  let k := Nat.chineseRemainderOfFinset a q univ hn hcop
  have hk : (k : ℕ) < ∏ i, q i := Nat.chineseRemainderOfFinset_lt_prod a q hn hcop
  have hd : ∀ i, (q i : ℤ) ∣ ((k : ℕ) : ℤ) + h i := by
    intro i
    have hh := Int.natCast_modEq_iff.mpr (k.property i (mem_univ i))
    have hq0 : (q i : ℤ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
    have he : (a i : ℤ) ≡ -h i [ZMOD (q i : ℤ)] := by
      unfold a Int.ModEq
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq0), Int.emod_emod]
    simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp (hh.trans he).symm
  refine ⟨k, ⟨mem_range.mpr hk,hd⟩, ?_⟩
  rintro t ⟨ht,hd'⟩
  have hcop' : (↑(univ : Finset ι) : Set ι).Pairwise (onFun IsCoprime (fun i => (q i : ℤ))) := by
    intro i hi j hj hij
    change IsCoprime (q i : ℤ) (q j : ℤ)
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using
      (show Nat.Coprime (q i) (q j) from hcop hi hj hij)
  have he : ((∏ i, q i : ℕ) : ℤ) ∣ (t : ℤ) - (k : ℕ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime hcop' ?_
    intro i _
    simpa only [add_sub_add_right_eq_sub] using dvd_sub (hd' i) (hd i)
  have ht' := mem_range.mp ht
  have hz := Int.eq_zero_of_abs_lt_dvd he (abs_lt.mpr ⟨by omega,by omega⟩)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_period {A B P : ℕ} (hA : 0 < A) (hab : A ≤ B)
    (hH : 1 ≤ lowDigitHarm A B) (hP : 0 < P) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) (hs : ∀ n, (∑ k ∈ range P, f (n+k)) = 1) :
    |lowDigitRAvg A B f - (P:ℝ)⁻¹| ≤ (P:ℝ) * (2 / A) := by
  have hstep : ∀ k : ℕ, |lowDigitRAvg A B f - lowDigitRAvg A B (fun n => f (n+k))| ≤
      k * (2 / (A:ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (abs_sub_le _ (lowDigitRAvg A B (fun n => f (n+k))) _).trans (add_le_add ih ?_)
      have ht := e396_harm_shift_step hA hab (fun n => f (n+k)) (fun _ => hf _)
      simp only [add_assoc,add_comm 1 k] at ht
      refine ht.trans ?_
      unfold lowDigitWeightAB
      rw [div_eq_mul_inv (2:ℝ) A]
      exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hH) (by norm_num)
  have hsum : ∑ k ∈ range P, lowDigitRAvg A B (fun n => f (n+k)) = 1 := by
    simp only [lowDigitRAvg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hs,mul_one]
    exact lowDigitWeightAB_sum (by linarith)
  have hP' : (0 : ℝ) < P := by positivity
  apply (mul_le_mul_iff_right₀ hP').mp
  conv_lhs => lhs; rw [← abs_of_pos hP']
  rw [← abs_mul, mul_sub, mul_inv_cancel₀ hP'.ne', ← hsum]
  rw [show (P:ℝ) * lowDigitRAvg A B f = ∑ _k ∈ range P, lowDigitRAvg A B f by simp,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_range,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (range P) (fun k => |lowDigitRAvg A B f -
      lowDigitRAvg A B (fun n => f (n+k))|) ((P:ℝ)*(2/A))
      (fun k hk => (hstep k).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hk).le) (by positivity)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_count_test (q : ι → ℕ) (h : ι → ℤ) (n : ℤ) : ℝ :=
  if ∀ i, (q i : ℤ) ∣ n + h i then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_count_mass (q : ι → ℕ) : ℝ := ∏ i, (q i : ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_mass_nn (q : ι → ℕ) : 0 ≤ e396_count_mass q :=
  prod_nonneg (fun _ _ => by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_est {A B : ℕ} (hA : 0 < A) (hab : A ≤ B)
    (hH : 1 ≤ lowDigitHarm A B) (q : ι → ℕ) (h : ι → ℤ)
    (hp : ∀ i, (q i).Prime) (hq : Injective q) :
    |lowDigitRAvg A B (fun n => e396_count_test q h n) - e396_count_mass q| ≤
      ((∏ i, q i : ℕ):ℝ) * (2 / A) := by
  have he : e396_count_mass q = ((∏ i, q i : ℕ):ℝ)⁻¹ := by
    rw [e396_count_mass,Nat.cast_prod,prod_inv_distrib]
  rw [he]
  refine e396_count_period hA hab hH (prod_pos fun i _ => (hp i).pos) _ ?_ ?_
  · intro n
    unfold e396_count_test
    split <;> norm_num
  intro n
  obtain ⟨k,⟨hk,hd⟩,hu⟩ := e396_count_crt q (fun i => (n:ℤ) + h i) hp hq
  have he' : ∀ t : ℕ, (∀ i, (q i:ℤ) ∣ ((n+t:ℕ):ℤ) + h i) ↔
      (∀ i, (q i:ℤ) ∣ (t:ℤ) + ((n:ℤ) + h i)) := by
    intro t
    simp only [Nat.cast_add,add_assoc,add_left_comm (n:ℤ)]
  rw [Finset.sum_eq_single_of_mem k hk]
  · exact ite_eq_left ((he' k).mpr hd)
  intro t ht hne
  exact ite_eq_right (fun h => hne (hu t ⟨ht,(he' t).mp h⟩))
end

               
section
open Filter Topology Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_pair_bound (P : ι → Finset ℕ) {H C : ℝ} (hH : 0 < H) (hC : 1 ≤ C)
    (hlo : ∀ i, ∀ p ∈ P i, H ≤ (p:ℝ)) (hhi : ∀ i, (∑ p ∈ P i, (p:ℝ)⁻¹) ≤ C)
    (i j : ι) (hne : i ≠ j) :
    (∑ q ∈ (Fintype.piFinset P).filter (fun q => q i = q j), e396_count_mass q) ≤
      H⁻¹ * C ^ Fintype.card ι := by
  let Q : ι → Finset ℕ := fun a => if a = i then {1} else P a
  let r : (ι → ℕ) → ι → ℕ := fun q a => if a = i then 1 else q a
  let T := (Fintype.piFinset P).filter (fun q => q i = q j)
  have hr : Set.InjOn r (↑T : Set (ι → ℕ)) := by
    intro q hq t ht hqt
    have hu : ∀ a, a ≠ i → q a = t a := fun a ha => by
      simpa only [r,ite_eq_right ha] using congrFun hqt a
    funext a
    by_cases hai : a = i
    · rw [hai,(mem_filter.mp hq).2,(mem_filter.mp ht).2,hu j hne.symm]
    exact hu _ hai
  have hm : T.image r ⊆ Fintype.piFinset Q := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    apply Fintype.mem_piFinset.mpr
    intro a
    by_cases hai : a = i
    · simp [Q,r,hai]
    simpa [Q,r,hai] using Fintype.mem_piFinset.mp (mem_filter.mp hq).1 a
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  calc
    _ ≤ ∑ t ∈ Fintype.piFinset Q, H⁻¹ * e396_count_mass t := by
      refine Finset.sum_le_sum_of_injOn r hr hm ?_
        (fun _ _ _ => mul_nonneg (by positivity) (e396_count_mass_nn _))
      intro q hq
      have hq' := hlo i _ (Fintype.mem_piFinset.mp (mem_filter.mp hq).1 i)
      have he : e396_count_mass (r q) = ∏ a ∈ univ.erase i, (q a : ℝ)⁻¹ := by
        unfold e396_count_mass
        rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
        simp only [r,ite_true,Nat.cast_one,inv_one,one_mul]
        exact prod_congr rfl fun a ha => by simp [(mem_erase.mp ha).1]
      rw [he,e396_count_mass,← Finset.mul_prod_erase _ _ (mem_univ i)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hH hq') (prod_nonneg fun _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum,show (∑ t ∈ Fintype.piFinset Q, e396_count_mass t) =
        ∏ a, ∑ p ∈ Q a, (p:ℝ)⁻¹ from (Finset.prod_univ_sum Q (fun _ p => (p:ℝ)⁻¹)).symm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← card_univ, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) ?_
      intro a _
      by_cases hai : a = i
      · simpa [Q,hai] using hC
      simpa [Q,hai] using hhi a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_count_tuples (P : ι → Finset ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset P).filter Injective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_mem {P : ι → Finset ℕ} {q : ι → ℕ} :
    q ∈ e396_count_tuples P ↔ (∀ i, q i ∈ P i) ∧ Injective q := by
  classical
  simp [e396_count_tuples,Fintype.mem_piFinset]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_mass_bound (P : ι → Finset ℕ) {H C : ℝ} (hH : 0 < H) (hC : 1 ≤ C)
    (hlo : ∀ i, ∀ p ∈ P i, H ≤ (p:ℝ)) (hhi : ∀ i, (∑ p ∈ P i, (p:ℝ)⁻¹) ≤ C) :
    |(∑ q ∈ e396_count_tuples P, e396_count_mass q) - ∏ i, ∑ p ∈ P i, (p:ℝ)⁻¹| ≤
      ((Fintype.card ι:ℝ) ^ 2 * C ^ Fintype.card ι) / H := by
  classical
  let U := Fintype.piFinset P
  let V := e396_count_tuples P
  let b := fun (q : ι → ℕ) (i j : ι) => if i ≠ j ∧ q i = q j then e396_count_mass q else 0
  have hb : ∀ q i j, 0 ≤ b q i j := by
    intro q i j
    unfold b
    split
    · exact e396_count_mass_nn _
    · exact le_rfl
  have hs : V ⊆ U := filter_subset _ _
  rw [Finset.prod_univ_sum,abs_sub_comm]
  change |(∑ q ∈ U, e396_count_mass q) - ∑ q ∈ V, e396_count_mass q| ≤ _
  rw [← sum_sdiff_eq_sub hs, abs_of_nonneg (sum_nonneg fun _ _ => e396_count_mass_nn _)]
  calc
    _ ≤ ∑ q ∈ U, ∑ i, ∑ j, b q i j := by
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
        sdiff_subset (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hb _ _ _))
      intro q hq
      obtain ⟨hU,hV⟩ := mem_sdiff.mp hq
      have hn : ¬ Injective q := fun h => hV (mem_filter.mpr ⟨hU,h⟩)
      simp only [Injective] at hn
      push Not at hn
      obtain ⟨i,j,hij,hne⟩ := hn
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, b q i j)
        (fun _ _ => sum_nonneg fun _ _ => hb _ _ _) (mem_univ i))
      simpa only [b,ite_eq_left (And.intro hne hij)] using
        single_le_sum (f := b q i) (fun _ _ => hb _ _ _) (mem_univ j)
    _ ≤ ∑ _i : ι, ∑ _j : ι, H⁻¹ * C ^ Fintype.card ι := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · have : 0 ≤ C := zero_le_one.trans hC
        simp only [b,hij,ne_eq,not_true,false_and,ite_false,sum_const_zero]
        positivity
      simpa only [sum_filter,b,U,hij,ne_eq,not_false_eq_true,true_and] using
        e396_count_pair_bound P hH hC hlo hhi i j hij
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ]; ring
end

                 
section
open Filter Topology Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_uniform {X B H : ℕ} (hX : 0 < X) (hXB : X ≤ B) (hB : 1 ≤ lowDigitHarm X B)
    (P : ι → Finset ℕ) (h : ι → ℤ)
    (hp : ∀ i, ∀ p ∈ P i, p.Prime) (hH : 0 < H) (hHX : H^(2*Fintype.card ι+1) ≤ X)
    (hs : ∀ i, ∀ p ∈ P i, p^(2*Fintype.card ι+1) ≤ X) :
    |lowDigitRAvg X B (fun n => ∑ q ∈ e396_count_tuples P, e396_count_test q h n) -
      ∑ q ∈ e396_count_tuples P, e396_count_mass q| ≤ 2/(H:ℝ) := by
  let U := insert H (univ.biUnion P)
  have hu : U.Nonempty := ⟨H, mem_insert_self _ _⟩
  let T := U.max' hu
  have ht : H ≤ T := le_max' _ _ (mem_insert_self _ _)
  have hpT : ∀ i, ∀ p ∈ P i, p ≤ T :=
    fun i p h => le_max' _ _ (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
  have hTX : T^(2*Fintype.card ι+1) ≤ X := by
    rcases mem_insert.mp (show T ∈ U from max'_mem _ _) with he|he
    · rwa [he]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact hs i T hi
  have hcard : (e396_count_tuples P).card ≤ T^Fintype.card ι := by
    refine le_trans (card_le_card (show e396_count_tuples P ⊆ Fintype.piFinset P from
      filter_subset _ _)) ?_
    rw [Fintype.card_piFinset,← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
    intro i _
    have hu : P i ⊆ Icc 1 T :=
      fun p h => mem_Icc.mpr ⟨(hp i p h).pos, hpT i p h⟩
    simpa using card_le_card hu
  have hh : lowDigitRAvg X B (fun n => ∑ q ∈ e396_count_tuples P, e396_count_test q h n) =
      ∑ q ∈ e396_count_tuples P, lowDigitRAvg X B (fun n => e396_count_test q h n) := by
    simp only [lowDigitRAvg, mul_sum]
    rw [sum_comm]
  rw [hh, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let k := Fintype.card ι
  calc
    _ ≤ ∑ _q ∈ e396_count_tuples P, (T:ℝ)^k * (2/X) := by
      refine sum_le_sum ?_
      intro q hq
      obtain ⟨hq,hqi⟩ := e396_count_mem.mp hq
      refine (e396_count_est hX hXB hB q h (fun i => hp _ _ (hq i)) hqi).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have htq : (∏ i, q i) ≤ T^k := by
        unfold k
        rw [← card_univ, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hpT _ _ (hq i))
      exact_mod_cast htq
    _ ≤ (T:ℝ)^k * ((T:ℝ)^k * (2/X)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 2 / (H:ℝ) := by
      have hh : (T:ℝ)^k * T^k * H ≤ X := by
        rw [← pow_add, ← two_mul]
        exact_mod_cast (Nat.mul_le_mul_left _ ht).trans (by rw [←pow_succ]; exact hTX)
      field_simp
      linarith

variable {w : E396Window} {B : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.tuples {P : ι → ℕ → Finset ℕ} (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (P i)) (h : ι → ℤ) :
    Tendsto (fun X => w.avg X (fun n =>
      ∑ q ∈ e396_count_tuples (fun i => P i X), e396_count_test q h n) -
      ∏ i, e396_pmass (P i) X) w.base (𝓝 0) := by
  choose C hC using (fun i => (hP i).mass)
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  let M := max 1 D
  have hm : 1 ≤ M := le_max_left _ _
  let A := (Fintype.card ι:ℝ)^2 * M ^ Fintype.card ι
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,hH⟩ := exists_nat_gt ((2 + A) / ε)
  have hH0 : 0 < H := by
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
    have hA : 0 ≤ A := by unfold A; positivity
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ (2 + A) / ε) hH)
  have hH' : 0 < (H:ℝ) := by positivity
  have herr : 2 / (H:ℝ) + A / H < ε := by
    rw [← add_div,div_lt_iff₀ hH', mul_comm]
    exact (div_lt_iff₀ hε).mp hH
  filter_upwards [hw, w.cofinal hB.le, w.cofinal (eventually_gt_atTop 0),
    w.cofinal (hB.eventually (eventually_ge_atTop 1)),
    w.cofinal (eventually_ge_atTop (H^(2*Fintype.card ι+1))), Filter.eventually_all.mpr hC,
    Filter.eventually_all.mpr (fun i => (hP i).small (2*Fintype.card ι+1)),
    Filter.eventually_all.mpr (fun i => (hP i).prime),
    Filter.eventually_all.mpr (fun i => (hP i).grow H)] with X hwX hXB hX hBX hHX hc hs hp hlo
  rw [Real.dist_eq, sub_zero,hwX]
  refine lt_of_le_of_lt ((abs_sub_le _
    (∑ q ∈ e396_count_tuples (fun i => P i X), e396_count_mass q) _).trans
    (add_le_add (e396_count_uniform hX hXB hBX (fun i => P i X) h hp hH0 hHX hs) ?_)) herr
  refine e396_count_mass_bound (fun i => P i X) hH' hm ?_ ?_
  · intro i p h
    exact_mod_cast (hlo i p h).le
  · intro i
    exact (hc i).trans ((hD ⟨i,rfl⟩).trans (le_max_right _ _))
end

               
section
open Filter Topology Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_factorial_expand (P : ι → ℕ → Finset ℕ) (k : ι → ℕ)
    (X : ℕ) (h : ι → ℤ) (n : ℤ)
    (hsep : ∀ i j p, p ∈ P i X → p ∈ P j X → (p:ℤ) ∣ n + h i → (p:ℤ) ∣ n + h j → i = j) :
    (∏ i, ((e396_pcount (P i) X (n+h i)).descFactorial (k i) : ℝ)) =
    ∑ q ∈ e396_count_tuples (fun t : Σ i, Fin (k i) => P t.1 X),
      e396_count_test q (fun t => h t.1) n := by
  classical
  let S := fun i => (P i X).filter (fun p : ℕ => (p:ℤ) ∣ n+h i)
  let V := (e396_count_tuples (fun t : Σ i, Fin (k i) => P t.1 X)).filter
    (fun q => ∀ t, (q t : ℤ) ∣ n + h t.1)
  have he (q : (Σ i, Fin (k i)) → ℕ) :
      q ∈ V ↔ (∀ t, q t ∈ S t.1) ∧ Injective q := by
    simp only [V,S,mem_filter,e396_count_mem,forall_and]
    tauto
  let e : (∀ i, Fin (k i) ↪ S i) ≃ V := {
    toFun := fun f => ⟨fun t => f t.1 t.2, (he _).mpr ⟨fun t => (f t.1 t.2).property, by
      rintro ⟨i,a⟩ ⟨j,b⟩ hj
      change ((f i a):ℕ) = ((f j b):ℕ) at hj
      have hi := mem_filter.mp (f i a).property
      have hj' := mem_filter.mp (f j b).property
      rw [← hj] at hj'
      have hij := hsep _ _ _ hi.1 hj'.1 hi.2 hj'.2
      subst j
      rw [(f i).injective (Subtype.ext hj)]⟩⟩
    invFun := fun q i => {
      toFun := fun a => ⟨q.val ⟨i,a⟩, ((he _).mp q.property).1 _⟩
      inj' := by
        intro a b hab
        have hq : (Sigma.mk i a : Σ i, Fin (k i)) = ⟨i,b⟩ :=
          ((he _).mp q.property).2 (congrArg Subtype.val hab)
        cases hq
        rfl }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  simp only [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin] at hc
  simp only [e396_count_test,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change _ = (V.card:ℝ)
  rw [← hc,Nat.cast_prod]
  rfl

variable {w : E396Window} {B : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.factorial_moment {P : ι → ℕ → Finset ℕ} (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (P i)) (h : ι → ℤ) (k : ι → ℕ)
    (hd : ∀ i j, i ≠ j → h i = h j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X)) :
    Tendsto (fun X => w.avg X (fun n =>
      ∏ i, ((e396_pcount (P i) X (n+h i)).descFactorial (k i) : ℝ)) -
      ∏ i, (e396_pmass (P i) X)^(k i)) w.base (𝓝 0) := by
  classical
  have he : ∀ᶠ X in w.base, ∀ n : ℤ, ∀ i j p, p ∈ P i X → p ∈ P j X →
      (p:ℤ) ∣ n + h i → (p:ℤ) ∣ n + h j → i = j := by
    have hu : ∀ᶠ X in w.base, ∀ i j, ∀ n : ℤ, ∀ p : ℕ, p ∈ P i X → p ∈ P j X →
        (p:ℤ) ∣ n + h i → (p:ℤ) ∣ n + h j → i = j := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ _ _ _ _ _ => hij
      by_cases hh : h i = h j
      · filter_upwards [hd i j hij hh] with X hX
        exact fun _ _ hi hj _ _ => (disjoint_left.mp hX hi hj).elim
      filter_upwards [(hP i).grow (h i - h j).natAbs] with X hX
      intro n p hi hj hdi hdj
      have hd' : (p:ℤ) ∣ h i - h j := by simpa using dvd_sub hdi hdj
      have hu' : |h i - h j| < (p:ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hX _ hi
      exact (hh (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd' hu'))).elim
    filter_upwards [hu] with X hX
    exact fun n i j => hX i j n
  refine (hw.tuples hB (P := fun t : Σ i, Fin (k i) => P t.1)
    (fun t => hP t.1) (fun t => h t.1)).congr' ?_
  filter_upwards [he] with X hX
  simp_rw [e396_count_factorial_expand P k X h _ (hX _)]
  rw [Fintype.prod_sigma]
  simp
end

                
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.single (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (h : ℤ) :
    Tendsto (fun X => w.avg X (fun n =>
      ((e396_pcount P X (n+h)).descFactorial k : ℝ)) - (e396_pmass P X)^k)
      w.base (𝓝 0) := by
  simpa only [Fintype.prod_unique] using
    hw.factorial_moment (ι := Unit) (P := fun _ => P) hB (fun _ => hp) (fun _ => h)
      (fun _ => k) (fun i j hij => (hij (Subsingleton.elim i j)).elim)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_power (n k : ℕ) :
    (n:ℝ)^k ≤ 2^(k-1) * ((n.descFactorial k:ℝ) + (k:ℝ)^k) := by
  have hn : (n:ℝ) ≤ ((n+1-k:ℕ):ℝ) + k := by exact_mod_cast (show n ≤ n+1-k+k by omega)
  refine (pow_le_pow_left₀ (by positivity) hn k).trans
    ((add_pow_le (by positivity) (by positivity) k).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast Nat.pow_sub_le_descFactorial n k)
    le_rfl) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.moments (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) : w.moments (fun X n => (e396_pcount P X n:ℝ)) := by
  intro k h
  obtain ⟨C,hC⟩ := hp.mass
  refine ⟨2^(k-1) * ((1+C^k) + (k:ℝ)^k),?_⟩
  filter_upwards [hC,(hp.single hw hB k h).eventually (ge_mem_nhds zero_lt_one)] with X hc hs
  have hm : 0 ≤ e396_pmass P X := sum_nonneg fun _ _ => by positivity
  let a := fun n => ((e396_pcount P X (n+h)).descFactorial k:ℝ)
  let b := fun _ : ℤ => (k:ℝ)^k
  have ha : w.avg X a ≤ 1 + C^k := by
    exact (sub_le_iff_le_add.mp hs).trans (add_le_add le_rfl (pow_le_pow_left₀ hm hc k))
  calc
    _ ≤ w.avg X (((2:ℝ)^(k-1)) • (a+b)) := by
      apply w.mono
      intro n
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact e396_count_power _ _
    _ ≤ _ := by
      rw [map_smul,map_add,smul_eq_mul,show w.avg X b = (k:ℝ)^k from w.const_avg _ _]
      exact mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.array (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) : w.A :=
  ⟨fun X n => (e396_pcount P X n:ℝ),hp.moments hw hB⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.fall (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) : w.A :=
  ⟨fun X n => ((e396_pcount P X n).descFactorial k:ℝ),by
    change w.moments (fun X n => ((e396_pcount P X n).descFactorial k:ℝ))
    intro d h
    obtain ⟨C,hC⟩ := hp.moments hw hB (k*d) h
    refine ⟨C,?_⟩
    filter_upwards [hC] with X hc
    refine le_trans (w.mono X ?_) hc
    intro n
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.descFactorial_le_pow _ _) d⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.mass_tendsto (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) :
    Tendsto (e396_pmass P) w.base (𝓝 (w.E (hp.array hw hB))) := by
  have ht := (w.limit (hp.array hw hB)).sub (hp.single hw hB 1 0)
  rw [sub_zero] at ht
  refine ht.congr (fun X => ?_)
  simp [array]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_fall (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) :
    w.E (hp.fall hw hB k) = w.E (hp.array hw hB) ^ k := by
  have ht := (hp.single hw hB k 0).add ((hp.mass_tendsto hw hB).pow k)
  rw [zero_add] at ht
  refine tendsto_nhds_unique (w.limit _) (ht.congr fun X => ?_)
  simp [fall]

variable {ι : Type*} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_fall {Q : ι → ℕ → Finset ℕ} (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (Q i)) (h : ι → ℤ) (k : ι → ℕ)
    (hd : ∀ i j, i ≠ j → h i = h j → ∀ᶠ X in w.base, Disjoint (Q i X) (Q j X)) :
    w.E (∏ i, w.T (h i) ((hP i).fall hw hB (k i))) =
      ∏ i, w.E ((hP i).fall hw hB (k i)) := by
  classical
  simp_rw [E396Window.PrimeBand.E_fall]
  have ht := (hw.factorial_moment hB hP h k hd).add
    (tendsto_finsetProd univ (fun i _ => ((hP i).mass_tendsto hw hB).pow (k i)))
  rw [zero_add] at ht
  refine tendsto_nhds_unique (w.limit _) (ht.congr fun X => ?_)
  rw [sub_add_cancel]
  congr 1
  funext n
  rw [w.eval_prod]
  rfl
end

            
section
open Filter Topology Finset

variable {w : E396Window} {B M : ℕ → ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_sampleRaw (P : ℕ → Finset ℕ) (S : ℕ → ℤ → ℝ)
    (X : ℕ) (n : ℤ) : ℝ :=
  ∑ p ∈ P X, if (p:ℤ) ∣ n then S X (n / (p:ℤ)) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sampleRaw_bounds (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) (X : ℕ) (n : ℤ) :
    0 ≤ e396_sampleRaw P S.val X n ∧ e396_sampleRaw P S.val X n ≤ (e396_pcount P X n : ℝ) := by
  have h0 : (0 : ℕ → ℤ → ℝ) ≤ S.val := hs.1
  have h1 : S.val ≤ (1 : ℕ → ℤ → ℝ) := hs.2
  unfold e396_sampleRaw e396_pcount
  rw [← sum_filter]
  constructor
  · exact sum_nonneg fun p _ => h0 X _
  · exact (sum_le_sum (s := (P X).filter (fun p : ℕ => (p:ℤ) ∣ n))
      (g := fun _ => (1:ℝ)) (fun p _ => h1 X _)).trans (by simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.sampleRaw (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) : w.A :=
  ⟨e396_sampleRaw P S.val, by
    change w.moments (e396_sampleRaw P S.val)
    intro k t
    obtain ⟨C,hC⟩ := hp.moments hw h k t
    refine ⟨C,?_⟩
    filter_upwards [hC] with X hc
    refine le_trans (w.mono X ?_) hc
    intro n
    obtain ⟨ha,hb⟩ := e396_sampleRaw_bounds (P := P) S hs X (n+t)
    dsimp only
    rw [abs_of_nonneg ha,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact pow_le_pow_left₀ ha hb k⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.sample (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) : w.A :=
  (w.E (hp.array hw h))⁻¹ • hp.sampleRaw hw h S hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_apply (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) (X : ℕ) (n : ℤ) :
    (hp.sample hw h S hs).val X n = (w.E (hp.array hw h))⁻¹ *
      ∑ p ∈ P X, if (p:ℤ) ∣ n then S.val X (n / (p:ℤ)) else 0 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_bounds (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) :
    0 ≤ hp.sample hw h S hs ∧ hp.sample hw h S hs ≤ (w.E (hp.array hw h))⁻¹ • hp.array hw h := by
  have h0 : 0 ≤ hp.array hw h := by
    change (0 : ℕ → ℤ → ℝ) ≤ (hp.array hw h).val
    exact fun _ _ => Nat.cast_nonneg _
  have hE : 0 ≤ (w.E (hp.array hw h))⁻¹ := inv_nonneg.mpr (by simpa using w.E_mono h0)
  constructor
  · change (0 : ℕ → ℤ → ℝ) ≤ (hp.sample hw h S hs).val
    exact fun X n => mul_nonneg hE (e396_sampleRaw_bounds (P := P) S hs X n).1
  · change (hp.sample hw h S hs).val ≤ ((w.E (hp.array hw h))⁻¹ • hp.array hw h).val
    exact fun X n => mul_le_mul_of_nonneg_left (e396_sampleRaw_bounds (P := P) S hs X n).2 hE


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_samplePrefix {A p : ℕ} (hA : 0 < A) (hp : 0 < p) (S : ℤ → ℝ) :
    (∑ n ∈ range A, (n : ℝ)⁻¹ * (if (p:ℤ) ∣ (n:ℤ) then S (n / (p:ℤ)) else 0)) =
      (p:ℝ)⁻¹ * ∑ m ∈ range ((A-1)/p+1), (m:ℝ)⁻¹ * S m := by
  simp only [Int.natCast_dvd_natCast,← Int.natCast_ediv,mul_ite,mul_zero]
  rw [← sum_filter,mul_sum]
  symm
  refine sum_bij (fun m _ => m*p) ?_ ?_ ?_ ?_
  · intro m hm
    have hm' := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ (mem_range.mp hm))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_left _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_right hp he
  · intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    obtain ⟨m,rfl⟩ := hb
    refine ⟨m,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr ?_)),mul_comm _ _⟩
    rw [mul_comm]
    exact Nat.le_sub_one_of_lt (mem_range.mp ha)
  · intro m _
    rw [Nat.cast_mul,mul_inv_rev,Nat.mul_div_cancel _ hp,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sampleEndpoint {A p : ℕ} (hA : 0 < A) (hp : 0 < p) :
    lowDigitHarm ((A-1)/p + 1) A ≤ 1 + Real.log p := by
  let k := (A-1)/p
  have hk : k+1 ≤ A := by have := Nat.div_le_self (A-1) p; unfold k; omega
  have hlog := Real.log_le_log (show (0:ℝ) < A by positivity)
    (show (A:ℝ) ≤ p * ((k+1:ℕ):ℝ) from by
      exact_mod_cast (show A ≤ p * (k+1) by
        have := Nat.lt_mul_div_succ (A-1) hp
        unfold k
        omega))
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hhi := harmonic_le_one_add_log A
  have hlo := log_add_one_le_harmonic k
  rw [harmonic_eq_sum_Icc,← Ico_add_one_right_eq_Icc] at hhi hlo
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hhi hlo
  rw [← sum_Ico_consecutive _ (Nat.le_add_left 1 k) (by omega : k+1 ≤ A+1)] at hhi
  have hu : lowDigitHarm (k+1) A ≤ ∑ j ∈ Ico (k+1) (A+1), (j:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.le_succ A)) (fun _ _ _ => by positivity)
  change lowDigitHarm (k+1) A ≤ _
  linarith only [hhi,hlo,hlog,hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sample_bound {A B p : ℕ} (hA : 0 < A) (hab : A ≤ B) (hp : 0 < p)
    (S : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hS : ∀ n, |S n| ≤ C) :
    |lowDigitRAvg A B (fun n => if (p:ℤ) ∣ (n:ℤ) then S (n / (p:ℤ)) else 0) -
      (p:ℝ)⁻¹ * lowDigitRAvg A B (fun n => S n)| ≤
      (p:ℝ)⁻¹ * (2*C*((1 + Real.log p) / lowDigitHarm A B)) := by
  let T (a : ℕ) := ∑ m ∈ Ico ((a-1)/p + 1) a, (m:ℝ)⁻¹ * S m
  have ht (a : ℕ) (ha : 0 < a) : |T a| ≤ C * (1+Real.log p) := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_
      (mul_le_mul_of_nonneg_left (e396_sampleEndpoint ha hp) hC))
    unfold lowDigitHarm
    rw [mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹),mul_comm]
    exact mul_le_mul_of_nonneg_right (hS m) (by positivity)
  have he (f : ℕ → ℝ) : lowDigitRAvg A B f =
      (∑ n ∈ Ico A B, (n:ℝ)⁻¹ * f n) / lowDigitHarm A B := by
    unfold lowDigitRAvg lowDigitWeightAB
    simp only [div_mul_eq_mul_div,sum_div]
  have hb : 0 < B := hA.trans_le hab
  have ht' (a : ℕ) (ha : 0 < a) :
      T a = (∑ m ∈ range a, (m:ℝ)⁻¹ * S m) -
        ∑ m ∈ range ((a-1)/p+1), (m:ℝ)⁻¹ * S m :=
    sum_Ico_eq_sub _ (by have := Nat.div_le_self (a-1) p; omega)
  rw [he,he,sum_Ico_eq_sub _ hab,sum_Ico_eq_sub _ hab,e396_samplePrefix hb hp S,
    e396_samplePrefix hA hp S,← mul_div_assoc,← sub_div]
  have hr : |T A - T B| ≤ 2*C*(1+Real.log p) := by
    refine le_trans (abs_sub _ _) (le_trans (add_le_add (ht A hA) (ht B hb)) ?_)
    exact le_of_eq (by ring)
  rw [ht' A hA,ht' B hb] at hr
  rw [abs_div,abs_of_nonneg (lowDigitHarm_nonneg A B),← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (lowDigitHarm_nonneg A B)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [← abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹),← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
  exact le_of_eq (congrArg abs (by ring))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_change (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (T : ℕ → ℕ → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ n : ℤ, |T p X n| ≤ C)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) :
    Tendsto (fun X =>
      w.avg X (fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0) -
      ∑ p ∈ P X, (p:ℝ)⁻¹ * w.avg X (T p X)) w.base (𝓝 0) := by
  have hd : Tendsto (fun X => lowDigitHarm X (B X)) w.base atTop := h.mono_left w.cofinal
  have ht := (hp.mass_tendsto hw h).mul (((hd.const_div_atTop 1).add hsize).const_mul (2*C))
  simp only [add_zero,mul_zero,← add_div] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hw,hT,hM,hp.prime,w.cofinal (eventually_gt_atTop 0),
    w.cofinal h.le] with X hwX htX hmX hpX hx hxb
  have he : w.avg X (fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0) =
      ∑ p ∈ P X, w.avg X (fun n => if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0) := by
    rw [← map_sum]
    congr 1
    ext n
    rw [Finset.sum_apply]
  rw [Real.norm_eq_abs,he,← sum_sub_distrib,e396_pmass,sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun p hP => ?_)
  rw [hwX,hwX]
  refine le_trans (e396_sample_bound hx hxb (hpX p hP).pos (T p X) hC (htX p hP)) ?_
  have hmp : (p:ℝ) ≤ (M X:ℝ) + 1 := (Nat.cast_le.mpr (hmX p hP)).trans
    (le_add_of_nonneg_right zero_le_one)
  have hl := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast (hpX p hP).pos) hmp
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by gcongr) (lowDigitHarm_nonneg _ _)) (by positivity)) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_const (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : w.bounded S) (_hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) :
    Tendsto (fun X => w.avg X
      (fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then S.val X (n / (p:ℤ)) else 0))
      w.base (𝓝 (w.E (hp.array hw h) * w.E S)) := by
  obtain ⟨C,hC⟩ := hs
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have ha := hp.sample_change hw h (fun _ => S.val) hc
    (Eventually.of_forall fun X _ _ => hC X) hsize hM
  have hb := ha.add ((hp.mass_tendsto hw h).mul (w.limit S))
  simpa only [e396_pmass,sum_mul,sub_add_cancel,zero_add] using hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_sample (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) :
    w.E (hp.sample hw h S hs) = w.E S := by
  have h0 : (0 : ℕ → ℤ → ℝ) ≤ S.val := hs.1
  have h1 : S.val ≤ (1 : ℕ → ℤ → ℝ) := hs.2
  have hb : w.bounded S :=
    ⟨1,fun X n => by rw [abs_of_nonneg (h0 X n)]; exact h1 X n⟩
  have hraw : w.E (hp.sampleRaw hw h S hs) = w.E (hp.array hw h) * w.E S :=
    tendsto_nhds_unique (w.limit _) (hp.sample_const hw h S hb hL hsize hM)
  rw [sample,map_smul,hraw,smul_eq_mul,inv_mul_cancel_left₀ hL.ne']


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Y_dvd (w : E396Window) {u X p n : ℕ} (hp : p.Prime) (hx : p^u ≤ X)
    (hd : (p:ℤ) ∣ (n:ℤ)) : (w.Y u).val X (n:ℤ) = (w.Y u).val X (n / (p:ℤ)) := by
  obtain ⟨m,rfl⟩ := Int.natCast_dvd_natCast.mp hd
  rw [← Int.natCast_ediv,Nat.mul_div_cancel_left _ hp.pos]
  have he : e396_SmoothAt u X (p*m) ↔ e396_SmoothAt u X m := by
    by_cases hm : m = 0
    · simp [hm]
    unfold e396_SmoothAt
    rw [Nat.primeFactors_mul hp.ne_zero hm,hp.primeFactors]
    constructor
    · exact fun hq q hq' => hq q (mem_union_right _ hq')
    · intro h q hq
      rcases mem_union.mp hq with hq|hq
      · rwa [mem_singleton.mp hq]
      · exact h q hq
  simp only [E396Window.Y,Int.toNat_natCast]
  by_cases hm : e396_SmoothAt u X m
  · rw [ite_eq_left (he.mpr hm),ite_eq_left hm]
  · rw [ite_eq_right (he.not.mpr hm),ite_eq_right hm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_Y_sample (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (S : w.A) (hs : 0 ≤ S ∧ S ≤ 1) (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) (u : ℕ) :
    w.E (w.Y u * hp.sample hw h S hs) = w.E (w.Y u * S) := by
  have hys : 0 ≤ w.Y u * S ∧ w.Y u * S ≤ 1 :=
    ⟨mul_nonneg (w.Y_unit u).1 hs.1,(mul_le_mul (w.Y_unit u).2 hs.2 hs.1 zero_le_one).trans
      (one_mul _).le⟩
  rw [← hp.E_sample hw h (w.Y u * S) hys hL hsize hM]
  refine tendsto_nhds_unique ((hw.limit _).congr' ?_) (hw.limit _)
  filter_upwards [hp.prime,hp.small u] with X hpX hsX
  unfold lowDigitRAvg
  refine sum_congr rfl fun n _ => ?_
  simp only [Subalgebra.coe_mul,Pi.mul_apply,hp.sample_apply]
  rw [mul_left_comm ((w.Y u).val X n),mul_sum]
  congr 2
  refine sum_congr rfl fun p hP => ?_
  by_cases hd : (p:ℤ) ∣ (n:ℤ)
  · rw [ite_eq_left hd,ite_eq_left hd,w.Y_dvd (hpX p hP) (hsX p hP) hd]
  · rw [ite_eq_right hd,ite_eq_right hd,mul_zero]
end

                  
section
open Filter Topology Finset

section

variable {w : E396Window} {B M : ℕ → ℕ} {ι : Type}

                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slot_slow (w : E396Window) {f : ℕ → ℝ}
    (hf : Tendsto f w.base (𝓝 0)) :
    ∃ t : ℕ → ℝ, Tendsto t w.base atTop ∧ Tendsto (fun X => t X * f X) w.base (𝓝 0) := by
  let R (k X : ℕ) := |(k:ℝ) * f X| < ((k:ℝ)+1)⁻¹
  have hr (k : ℕ) : ∀ᶠ X in w.base, R k X := by
    have hu := hf.const_mul (k:ℝ)
    rw [mul_zero] at hu
    simpa only [R,Real.dist_eq,sub_zero] using
      Metric.tendsto_nhds.mp hu (((k:ℝ)+1)⁻¹) (by positivity)
  obtain ⟨k,hk,hkR⟩ := w.diagonal R hr
  have ht : Tendsto (fun X => (k X:ℝ)) w.base atTop := tendsto_natCast_atTop_atTop.comp hk
  refine ⟨fun X => (k X:ℝ),ht,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hg := (tendsto_atTop_add_const_right w.base 1 ht).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [hkR] with X hX
  rw [Real.norm_eq_abs]
  exact hX.le

                                                                           
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slot_cut (w : E396Window) {t : ℕ → ℝ} (ht : Tendsto t w.base atTop)
    (x z : w.A) : Tendsto (fun X =>
      w.avg X (fun n => (if |x.val X n| ≤ t X then x.val X n else 0) * z.val X n)
       - w.avg X (fun n => x.val X n * z.val X n)) w.base (𝓝 0) := by
  have hm : w.moments (x^2*z).val := (x^2*z).property
  obtain ⟨C,hC⟩ := hm 1 0
  simp only [add_zero,pow_one] at hC
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu := ht.const_div_atTop C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hC,ht.eventually (eventually_gt_atTop 0)] with X hc hX
  rw [Real.norm_eq_abs,le_div_iff₀ hX,mul_comm,← abs_of_pos hX,← abs_mul,abs_of_pos hX,
    ← map_sub,← smul_eq_mul (t X),← map_smul]
  apply le_trans _ hc
  have he (n : ℤ) : |t X * ((if |x.val X n| ≤ t X then x.val X n else 0) * z.val X n -
      x.val X n * z.val X n)| ≤ |(x^2*z).val X n| := by
    split
    · simp; positivity
    · rename_i hn
      simp only [zero_mul,zero_sub,abs_mul,abs_neg,abs_of_pos hX,Subalgebra.coe_mul,
        Pi.mul_apply,sq]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (not_le.mp hn).le (abs_nonneg _)) (abs_nonneg _)
  apply abs_le'.mpr
  constructor
  · exact w.mono X (fun n => (le_abs_self _).trans (he n))
  · rw [← map_neg]
    exact w.mono X (fun n => (neg_le_abs _).trans (he n))

                                                                       
                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slot_sum [Nonempty ι] (w : E396Window) (S : ℕ → Finset ι)
    (D : ι → ℕ) {K : ℝ} (hmass : ∀ᶠ X in w.base, (∑ i ∈ S X, (D i:ℝ)⁻¹) ≤ K)
    (g : ℕ → ι → ℝ)
    (hg : ∀ i : ℕ → ι, (∀ᶠ X in w.base, i X ∈ S X) →
      Tendsto (fun X => g X (i X)) w.base (𝓝 0)) :
    Tendsto (fun X => ∑ i ∈ S X, (D i:ℝ)⁻¹ * g X i) w.base (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := ε / (|K|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hall : ∀ᶠ X in w.base, ∀ i ∈ S X, |g X i| ≤ δ := by
    by_contra hn
    have hu := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    let i := fun X => Classical.epsilon (fun j => j ∈ S X ∧ δ < |g X j|)
    have hi : ∀ᶠ X in w.base, i X ∈ S X ∧ δ < |g X (i X)| := by
      filter_upwards [hu] with X hb
      push Not at hb
      exact Classical.epsilon_spec hb
    obtain ⟨X,hX,hX'⟩ :=
      (hi.and (Metric.tendsto_nhds.mp (hg i (hi.mono fun _ hx => hx.1)) δ hδ)).exists
    rw [Real.dist_eq,sub_zero] at hX'
    exact (not_lt_of_ge hX'.le) hX.2
  filter_upwards [hmass,hall] with X hm hh
  rw [Real.dist_eq,sub_zero]
  calc
    _ ≤ ∑ i ∈ S X, |(D i:ℝ)⁻¹ * g X i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S X, (D i:ℝ)⁻¹ * δ := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D i:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hh i hi) (by positivity)
    _ < ε := by
      rw [← sum_mul]
      have hK : (∑ i ∈ S X, (D i:ℝ)⁻¹) < |K|+1 :=
        hm.trans_lt ((le_abs_self _).trans_lt (lt_add_one _))
      exact (mul_lt_mul_of_pos_right hK hδ).trans_eq
        (mul_div_cancel₀ _ (by positivity : |K|+1 ≠ 0))

                                                                            
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.slot_change (hw : w.harmonic B) (h : lowDigitLong id B)
    (D : ℕ → ℕ) {t : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ht : Tendsto t w.base atTop)
    (hslow : Tendsto (fun X => t X * ((1 + 2 * Real.log ((M X:ℝ)+1)) /
      lowDigitHarm X (B X))) w.base (𝓝 0))
    (hD : ∀ᶠ X in w.base, 0 < D X ∧ D X ≤ M X ^ 2)
    (F : ℕ → ℤ → ℝ) (hf : ∀ᶠ X in w.base, ∀ n : ℤ, |F X n| ≤ t X * C) :
    Tendsto (fun X => D X * w.avg X (fun n =>
      if (D X:ℤ) ∣ n then F X (n / (D X:ℤ)) else 0) - w.avg X (F X)) w.base (𝓝 0) := by
  have he := hslow.const_mul (2*C)
  rw [mul_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hw,ht.eventually (eventually_gt_atTop 0),hD,hf,
    w.cofinal (eventually_gt_atTop 0),w.cofinal h.le] with X hwX htX hd hfX hx hxb
  have hd' : 0 < (D X:ℝ) := by exact_mod_cast hd.1
  have hlog : Real.log (D X:ℝ) ≤ 2 * Real.log ((M X:ℝ)+1) := by
    have hu : (D X:ℝ) ≤ ((M X:ℝ)+1)^2 :=
      (show (D X:ℝ) ≤ (M X:ℝ)^2 by exact_mod_cast hd.2).trans (by gcongr; linarith)
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hd' hu
  have hh := e396_sample_bound hx (show X ≤ B X from hxb) hd.1 (F X) (by positivity) hfX
  have hu := mul_le_mul_of_nonneg_left hh hd'.le
  rw [mul_inv_cancel_left₀ hd'.ne', ← abs_of_pos hd',← abs_mul,abs_of_pos hd',mul_sub,
    mul_inv_cancel_left₀ hd'.ne'] at hu
  rw [Real.norm_eq_abs,hwX,hwX]
  refine hu.trans ?_
  calc
    _ ≤ 2 * (t X * C) * ((1 + 2 * Real.log ((M X:ℝ)+1)) / lowDigitHarm X (B X)) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by gcongr) (lowDigitHarm_nonneg _ _)) (by positivity)
    _ = _ := by ring

                                                                           
                                                                        
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.slot_exchange (hw : w.harmonic B) (h : lowDigitLong id B)
    {ι : Type} [Nonempty ι] (S : ℕ → Finset ι) (D : ι → ℕ) (F : ι → ℕ → ℤ → ℝ)
    {C : ℝ} (hF : ∀ i X n, |F i X n| ≤ C)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ i ∈ S X, 0 < D i ∧ D i ≤ M X ^ 2)
    {K : ℝ} (hmass : ∀ᶠ X in w.base, (∑ i ∈ S X, (D i:ℝ)⁻¹) ≤ K) (x Z : w.A)
    (hZ : ∀ᶠ X in w.base, ∀ n : ℤ,
      Z.val X n = ∑ i ∈ S X, if (D i:ℤ) ∣ n then F i X (n / (D i:ℤ)) else 0)
    (hdec : ∀ i : ℕ → ι, (∀ᶠ X in w.base, i X ∈ S X) →
      ∃ v : w.A, (∀ᶠ X in w.base, ∀ n : ℤ, x.val X (D (i X) * n) = v.val X n) ∧
        Tendsto (fun X => w.avg X (fun n => v.val X n * F (i X) X n)) w.base (𝓝 0)) :
    w.E (x * Z)=0 := by
  classical
  have hc : 0 ≤ C := (abs_nonneg _).trans (hF (Classical.arbitrary ι) 0 0)
  have hh : Tendsto (fun X => lowDigitHarm X (B X)) w.base atTop := h.mono_left w.cofinal
  have hg := (hh.const_div_atTop 1).add (hsize.const_mul 2)
  simp only [mul_zero,add_zero,← mul_div_assoc,← add_div] at hg
  obtain ⟨t,ht,ht'⟩ := w.slot_slow hg
  let U := fun X n => if |x.val X n| ≤ t X then x.val X n else 0
  let W := fun (X : ℕ) (i : ι) (n : ℤ) =>
    if (D i:ℤ) ∣ n then U X n * F i X (n / (D i:ℤ)) else 0
  have hs : Tendsto (fun X => ∑ i ∈ S X, (D i:ℝ)⁻¹ * ((D i:ℝ) * w.avg X (W X i)))
      w.base (𝓝 0) := by
    refine w.slot_sum S D hmass (fun X i => (D i:ℝ) * w.avg X (W X i)) ?_
    intro i hi
    let d := fun X => D (i X)
    let G := fun X n => F (i X) X n
    let H := fun X (n : ℤ) => U X (d X * n) * G X n
    have hd : ∀ᶠ X in w.base, 0 < d X ∧ d X ≤ M X ^ 2 := by
      filter_upwards [hM,hi] with X hm hx
      exact hm _ hx
    have hb : ∀ᶠ X in w.base, ∀ n, |H X n| ≤ t X * C := by
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with X hx n
      simp only [H,U,abs_mul]
      exact mul_le_mul (by split; assumption; simp [hx.le]) (hF _ _ _) (abs_nonneg _) hx.le
    have hchange := hw.slot_change h d hc ht ht' hd H hb
    obtain ⟨v,hv,hv'⟩ := hdec i hi
    let g : w.A := ⟨G,w.bdd (f := G) C (fun X n => hF _ _ _)⟩
    have hH : Tendsto (fun X => w.avg X (H X)) w.base (𝓝 0) := by
      have hl := (w.slot_cut ht v g).add hv'
      change Tendsto (fun X => _ - w.avg X (fun n => v.val X n * g.val X n) +
        w.avg X (fun n => v.val X n * g.val X n)) _ _ at hl
      simp only [sub_add_cancel,zero_add] at hl
      apply hl.congr'
      filter_upwards [hv] with X hx
      dsimp only [H,U,d]
      simp only [hx]
      rfl
    have he := hchange.add hH
    simp only [sub_add_cancel,zero_add] at he
    apply he.congr'
    apply Eventually.of_forall
    intro X
    dsimp only [W,H,G,d]
    congr 2
    funext n
    split
    · rename_i hn
      rw [Int.mul_ediv_cancel' hn]
    · rfl
  have hu : Tendsto (fun X => w.avg X (fun n => U X n * Z.val X n)) w.base (𝓝 0) := by
    apply hs.congr'
    filter_upwards [hM,hZ] with X hm hz
    calc
      _ = ∑ i ∈ S X, w.avg X (W X i) := by
        apply sum_congr rfl
        intro i hi
        exact inv_mul_cancel_left₀ (by exact_mod_cast (hm i hi).1.ne' : (D i:ℝ) ≠ 0) _
      _ = _ := by
        rw [← map_sum]
        congr 1
        funext n
        simp only [Finset.sum_apply,W,hz,mul_sum,mul_ite,mul_zero]
  have he := (w.slot_cut ht x Z).add (w.limit (x*Z))
  change Tendsto (fun X => w.avg X (fun n => U X n * Z.val X n)
    - w.avg X (fun n => x.val X n * Z.val X n) + w.avg X (fun n => x.val X n * Z.val X n))
    w.base (𝓝 (0 + w.E (x*Z))) at he
  simp only [sub_add_cancel,zero_add] at he
  exact tendsto_nhds_unique he hu

end
end

               
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {ι : Type*} {Q : ι → ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.Xscalar (w : E396Window) (a : w.A) : Prop :=
  ∀ X n, a.val X n = a.val X 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Xscalar.one (w : E396Window) : w.Xscalar 1 := fun _ _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Xscalar.mul {a b : w.A} (ha : w.Xscalar a) (hb : w.Xscalar b) :
    w.Xscalar (a*b) := by
  intro X n
  change a.val X n * b.val X n = a.val X 0 * b.val X 0
  rw [ha,hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Xscalar.T {a : w.A} (ha : w.Xscalar a) (h : ℤ) : w.T h a = a := by
  apply Subtype.ext
  funext X n
  exact (ha X (n+h)).trans (ha X n).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Xscalar.E_mul {a : w.A} (ha : w.Xscalar a) (b : w.A) :
    w.E (a*b) = w.E a * w.E b := by
  refine tendsto_nhds_unique (w.limit _) (((w.limit a).mul (w.limit b)).congr fun X => ?_)
  have haX : a.val X = fun _ => a.val X 0 := funext (ha X)
  have he : (a*b).val X = a.val X 0 • b.val X := by
    funext n
    change a.val X n * b.val X n = a.val X 0 * b.val X n
    rw [ha]
  rw [he,map_smul,smul_eq_mul,haX,w.const_avg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Xscalar.prod {s : Finset ι} {f : ι → w.A}
    (hf : ∀ i ∈ s, w.Xscalar (f i)) : w.Xscalar (∏ i ∈ s, f i) := by
  intro X n
  rw [w.eval_prod,w.eval_prod]
  exact prod_congr rfl fun i hi => hf i hi X n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Xscalar.E_prod {s : Finset ι} {f : ι → w.A}
    (hf : ∀ i ∈ s, w.Xscalar (f i)) : w.E (∏ i ∈ s, f i) = ∏ i ∈ s, w.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.E_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,(hf i (mem_insert_self _ _)).E_mul]
    rw [ih (fun j hj => hf j (mem_insert_of_mem hj))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.fall_zero (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) : hp.fall hw hB 0 = 1 := by
  apply Subtype.ext
  funext X n
  change ((e396_pcount P X n).descFactorial 0 : ℝ) = 1
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.fall_mul (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) :
    hp.array hw hB * hp.fall hw hB k = hp.fall hw hB (k+1) + (k:ℝ) • hp.fall hw hB k := by
  apply Subtype.ext
  funext X n
  let t := e396_pcount P X n
  change (t:ℝ) * (t.descFactorial k:ℝ) =
    (t.descFactorial (k+1):ℝ) + (k:ℝ) * (t.descFactorial k:ℝ)
  rw [Nat.descFactorial_succ]
  by_cases hk : k ≤ t
  · rw [Nat.cast_mul,Nat.cast_sub hk]
    ring
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hk)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.harmonic.primePoly (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (Q i)) : Subalgebra ℝ w.A :=
  Algebra.adjoin ℝ {x | w.Xscalar x ∨ ∃ i, x = (hP i).array hw hB}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_mem (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (Q i)) (i : ι) :
    (hP i).array hw hB ∈ hw.primePoly hB hP :=
  Algebra.subset_adjoin (show w.Xscalar _ ∨ ∃ j, (hP i).array hw hB = (hP j).array hw hB
    from Or.inr ⟨i,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_scalar (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (Q i)) {a : w.A} (ha : w.Xscalar a) :
    a ∈ hw.primePoly hB hP :=
  Algebra.subset_adjoin (show w.Xscalar a ∨ ∃ j, a = (hP j).array hw hB from Or.inl ha)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.fall_prod_mul [Fintype ι] [DecidableEq ι] (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (Q i)) (k : ι → ℕ) (j : ι) :
    (hP j).array hw hB * (∏ i, (hP i).fall hw hB (k i)) =
      (∏ i, (hP i).fall hw hB (update k j (k j + 1) i)) +
      (k j:ℝ) • (∏ i, (hP i).fall hw hB (k i)) := by
  let f := fun i b => (hP i).fall hw hB b
  have he : (∏ i ∈ univ.erase j, f i (update k j (k j + 1) i)) =
      ∏ i ∈ univ.erase j, f i (k i) := by
    exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
  unfold f at he
  rw [← mul_prod_erase _ (fun i => (hP i).fall hw hB (k i)) (mem_univ j),
    ← mul_prod_erase _ (fun i => (hP i).fall hw hB (update k j (k j + 1) i)) (mem_univ j),
    update_self,he,← mul_assoc,PrimeBand.fall_mul,add_mul,smul_mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_induction [Fintype ι] (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (Q i))
    (D : w.A → Prop)
    (hbase : ∀ (c : w.A), w.Xscalar c → ∀ k : ι → ℕ, D (c * ∏ i, (hP i).fall hw hB (k i)))
    (hzero : D 0) (hadd : ∀ x y, D x → D y → D (x+y))
    (hsmul : ∀ (r : ℝ) x, D x → D (r • x))
    (x : w.A) (hx : x ∈ hw.primePoly hB hP) : D x := by
  classical
  let S := {x : w.A | w.Xscalar x ∨ ∃ i, x = (hP i).array hw hB}
  let F := fun k : ι → ℕ => ∏ i, (hP i).fall hw hB (k i)
  have aux : ∀ y ∈ Submonoid.closure S, ∀ c : w.A, w.Xscalar c → ∀ k : ι → ℕ,
      D (y * (c * F k)) := by
    intro y hy
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro c hc k
      rw [one_mul]
      exact hbase c hc k
    | mul_left z hz y _ ih =>
      intro c hc k
      rcases (show w.Xscalar z ∨ ∃ i, z = (hP i).array hw hB from hz) with hz|⟨j,rfl⟩
      · rw [mul_comm z y,mul_assoc,← mul_assoc z]
        exact ih (z*c) (hz.mul hc) k
      · rw [mul_comm _ y,mul_assoc,mul_left_comm _ c,show (hP j).array hw hB * F k =
          F (update k j (k j + 1)) + (k j : ℝ) • F k from hw.fall_prod_mul hB hP k j,
          mul_add,mul_add,mul_smul_comm,mul_smul_comm]
        exact hadd _ _ (ih c hc _) (hsmul _ _ (ih c hc _))
  change x ∈ (Algebra.adjoin ℝ S).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    simpa [F,PrimeBand.fall_zero] using aux y hy 1 (Xscalar.one w) (fun _ => 0)
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx
end

                    
section
open Filter Topology Finset Function

                                                                              
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.shift_prod_le (w : E396Window) (hs : w.stationary) (d : ℕ)
    [NeZero d] (x : w.A) (v : Finset (Fin d) → ℤ) :
    w.E (∏ T, w.T (v T) x) ≤ 2 ^ d * w.E (x ^ (2 ^ d)) := by
  let z (T : Finset (Fin d)) := w.T (v T) x
  have hh : (∏ T, z T) ≤ (∑ T, z T ^ (2 ^ d)) := by
    change (∏ T, z T).val ≤ (∑ T, z T ^ (2 ^ d)).val
    intro i n
    change w.ev i n (∏ T, z T) ≤ w.ev i n (∑ T, z T ^ (2 ^ d))
    simp only [map_prod, map_sum, map_pow]
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image univ
      (fun T => |w.ev i n (z T)|) univ_nonempty
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax).trans ?_
    rw [prod_const, card_univ, Fintype.card_finset, Fintype.card_fin]
    rw [e396_abs_pow_two _ d (NeZero.ne d)]
    refine Finset.single_le_sum (f := fun T => w.ev i n (z T) ^ (2 ^ d)) ?_ hm
    intro T _
    rw [← e396_abs_pow_two _ d (NeZero.ne d)]
    positivity
  refine (w.E_mono hh).trans_eq ?_
  simp only [z, map_sum, ← map_pow, w.T_invariant hs, sum_const, card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

                                                                     
                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.shift_prod_limit (w : E396Window) (x : w.A)
    {δ : Type*} [Fintype δ] (v : δ → ℤ) :
    Tendsto (fun i => w.avg i (fun n => ∏ T, x.val i (n+v T))) w.base
      (𝓝 (w.E (∏ T, w.T (v T) x))) := by
  refine (w.limit _).congr ?_
  intro i
  congr 1
  funext n
  exact w.eval_prod univ (fun T => w.T (v T) x) i n

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_eventually_shifts {β δ : Type*} [Fintype δ] {l : Filter β}
    (P : β → (δ → ℤ) → Prop) (h : ∀ v, ∀ᶠ i in l, P i v) (I : Finset ℤ) :
    ∀ᶠ i in l, ∀ v, (∀ T, v T ∈ I) → P i v := by
  classical
  have he : ∀ᶠ i in l, ∀ v : δ → I, P i (fun T => (v T).val) :=
    Filter.eventually_all.mpr fun _ => h _
  filter_upwards [he] with i hi v hv
  exact hi (fun T => ⟨v T, hv T⟩)

                                                                            
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.orth_of_distinct (w : E396Window) (hs : w.stationary) (d : ℕ)
    [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    (x : w.A) (h : ∀ v : Finset (Fin d) → ℤ, Function.Injective v →
        w.E (∏ T, w.T (v T) x) = 0) : ∀ z ∈ w.tests d R, w.E (x*z) = 0 := by
  apply w.orth d R x
  intro κ _ z hz
  unfold E396Window.Dual at hz
  choose s L g hL hg he using hz
  let y := x * ∏ j, z j
  let M := |(2:ℝ) ^ d * w.E (x ^ (2 ^ d))| + 1
  refine tendsto_nhds_unique (w.limit y) (e396_distinct_correlation_tendsto
    w.base w.avg (Eventually.of_forall w.mono) (Eventually.of_forall w.norm)
    s (fun i j => L j i) (fun j => hR _ (hL j))
    (fun i n b => x.val i (n+b)) (fun i n j T t => g j i T (n+t))
    (Eventually.of_forall fun i n j T _ t => hg j i T (n+t)) M
    (by unfold M; positivity) ?_ ?_ _ ?_)
  · intro H _
    apply e396_eventually_shifts
    intro v
    have hu := (w.shift_prod_le hs d x v).trans (le_abs_self _)
    have hu' : w.E (∏ T, w.T (v T) x) < M := lt_add_of_le_of_pos hu zero_lt_one
    exact ((w.shift_prod_limit x v).eventually (gt_mem_nhds hu')).mono fun _ hc => hc.le
  · intro H _ η hη
    apply e396_eventually_shifts
    intro v
    by_cases hv : Function.Injective v
    · have ht := w.shift_prod_limit x v
      rw [h v hv] at ht
      exact (ht.eventually (gt_mem_nhds hη)).mono fun _ hc _ => hc.le
    exact Eventually.of_forall fun _ h' => (hv h').elim
  · intro b _
    have ht := (w.limit y).sub (w.limit (w.T b y))
    rw [w.T_invariant hs b y, sub_self] at ht
    refine ht.congr ?_
    intro i
    congr 2
    funext n
    change x.val i (n+b) * (∏ j, z j).val i (n+b) = _
    simp only [w.eval_prod, he, e396_interval_dual, add_assoc]
end

                      
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {κ : Type*} [Fintype κ]
    {ι : κ → Type*} [∀ i, Fintype (ι i)] {Q : (i : κ) → ι i → ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_word (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i j, w.PrimeBand (Q i j)) (h : κ → ℤ)
    (hd : ∀ i j : Σ i, ι i, i ≠ j → h i.1 = h j.1 →
      ∀ᶠ X in w.base, Disjoint (Q i.1 i.2 X) (Q j.1 j.2 X))
    (c : κ → w.A) (hc : ∀ i, w.Xscalar (c i)) (k : ∀ i, ι i → ℕ) :
    w.E (∏ i, w.T (h i) (c i * ∏ j, (hP i j).fall hw hB (k i j))) =
      ∏ i, w.E (c i * ∏ j, (hP i j).fall hw hB (k i j)) := by
  classical
  have he := hw.E_fall hB (Q := fun t : Σ i, ι i => Q t.1 t.2)
    (fun t => hP t.1 t.2) (fun t => h t.1) (fun t => k t.1 t.2) hd
  rw [Fintype.prod_sigma,Fintype.prod_sigma] at he
  have hi : ∀ i, w.E (∏ j, (hP i j).fall hw hB (k i j)) =
      ∏ j, w.E ((hP i j).fall hw hB (k i j)) := by
    intro i
    have hu := hw.E_fall hB (hP i) (fun _ => 0) (k i) (by
      intro a b hab _
      exact hd ⟨i,a⟩ ⟨i,b⟩ (by intro e; cases e; contradiction) rfl)
    have hT : ∀ y : w.A, w.T 0 y = y := by
      intro y
      apply Subtype.ext
      funext X n
      simp only [w.T_apply,add_zero]
    simpa only [hT] using hu
  simp_rw [map_mul,map_prod,fun i => (hc i).T,fun i => (hc i).E_mul,hi]
  rw [prod_mul_distrib,prod_mul_distrib]
  rw [(Xscalar.prod (s:=univ) (f:=c) (fun i _ => hc i)).E_mul]
  rw [Xscalar.E_prod (fun i _ => hc i),he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_primePoly (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i j, w.PrimeBand (Q i j)) (h : κ → ℤ)
    (hd : ∀ i j : Σ i, ι i, i ≠ j → h i.1 = h j.1 →
      ∀ᶠ X in w.base, Disjoint (Q i.1 i.2 X) (Q j.1 j.2 X))
    (x : κ → w.A) (hx : ∀ i, x i ∈ hw.primePoly hB (hP i)) :
    w.E (∏ i, w.T (h i) (x i)) = ∏ i, w.E (x i) := by
  classical
  let D := fun (i : κ) (z : w.A) => ∃ c : w.A, w.Xscalar c ∧
    ∃ k : ι i → ℕ, z = c * ∏ j, (hP i j).fall hw hB (k j)
  suffices hall : ∀ s : Finset κ, ∀ y : κ → w.A, (∀ i ∈ s, y i ∈ hw.primePoly hB (hP i)) →
      (∀ i ∉ s, D i (y i)) → w.E (∏ i, w.T (h i) (y i)) = ∏ i, w.E (y i) from
    hall univ x (fun i _ => hx i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y _ hy
    choose c hc k hk using (fun i => hy i (notMem_empty _))
    simp_rw [hk]
    exact hw.E_word hB hP h hd c hc k
  | @insert a s ha ih =>
    intro y hy he
    let A := ∏ i ∈ univ.erase a, w.T (h i) (y i)
    let L := ∏ i ∈ univ.erase a, w.E (y i)
    have hm : ∀ z : w.A, D a z → w.E (w.T (h a) z * A) = w.E z * L := by
      intro z hz
      have hh := ih (update y a z) (by
        intro i hi
        have hne : i ≠ a := fun e => ha (e ▸ hi)
        rw [update_of_ne hne]
        exact hy i (mem_insert_of_mem hi)) (by
        intro i hi
        by_cases hia : i = a
        · simpa [hia] using hz
        rw [update_of_ne hia]
        exact he i (by simp [hia,hi]))
      rw [← mul_prod_erase _ (fun i => w.T (h i) (update y a z i)) (mem_univ a),
          ← mul_prod_erase _ (fun i => w.E (update y a z i)) (mem_univ a),update_self] at hh
      have hA : (∏ i ∈ univ.erase a, w.T (h i) (update y a z i)) = A := by
        exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
      have hL : (∏ i ∈ univ.erase a, w.E (update y a z i)) = L := by
        exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
      rwa [hA,hL] at hh
    rw [← mul_prod_erase _ (fun i => w.T (h i) (y i)) (mem_univ a),
        ← mul_prod_erase _ (fun i => w.E (y i)) (mem_univ a)]
    refine hw.primePoly_induction hB (hP a) (fun z => w.E (w.T (h a) z * A) = w.E z * L)
      (fun c hc k => hm _ ⟨c,hc,k,rfl⟩) ?_ ?_ ?_ _ (hy _ (mem_insert_self _ _))
    · simp
    · intro u v hu hv
      rw [map_add,add_mul,map_add,hu,hv,map_add,add_mul]
    · intro r u hu
      rw [map_smul,smul_mul_assoc,map_smul,hu,map_smul,smul_mul_assoc]
end

               
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_distinct (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (h : κ → ℤ) (hh : Injective h)
    (x : κ → w.A) (hx : ∀ i, x i ∈ hw.primePoly hB hP) :
    w.E (∏ i, w.T (h i) (x i)) = ∏ i, w.E (x i) := by
  refine hw.E_primePoly (ι := fun _ => ι) (Q := fun _ => P) hB (fun _ => hP) h ?_ x hx
  rintro ⟨i,a⟩ ⟨j,b⟩ hne he
  have hij := hh he
  dsimp only at hij
  subst j
  exact hd a b (by intro hab; apply hne; rw [hab])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_orth (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    (x : w.A) (hx : x ∈ hw.primePoly hB hP) (hzero : w.E x = 0) :
    ∀ z ∈ w.tests d R, w.E (x*z) = 0 := by
  refine w.orth_of_distinct (hw.stationary hB) d R hR x ?_
  intro v hv
  rw [hw.E_distinct hB hP hd v hv (fun _ => x) (fun _ => hx)]
  simp [hzero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_centered (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto L w.base atTop)
    (ν : w.A) (hν : ν ∈ hw.primePoly hB hP) (hnorm : w.E ν = 1) :
    ∀ z ∈ w.tests d R, w.E ((ν-1)*z) = 0 := by
  exact hw.primePoly_orth hB hP hd d R hR _ ((hw.primePoly hB hP).sub_mem hν
    (hw.primePoly hB hP).one_mem) (by rw [map_sub,hnorm,w.E_one,sub_self])
end

                 
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ} {ι : Type*} [Fintype ι]
    {P : ι → ℕ → Finset ℕ} {Q : ℕ → Finset ℕ} {a : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_indep_fall (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (hQ : w.PrimeBand Q) (hdQ : ∀ i, ∀ᶠ X in w.base, Disjoint (P i X) (Q X))
    (ν : w.A) (hν : ν ∈ hw.primePoly hB hP) (b : ℕ) :
    w.E (ν * hQ.fall hw hB b) = w.E ν * w.E (hQ.fall hw hB b) := by
  refine hw.primePoly_induction hB hP (fun z =>
    w.E (z * hQ.fall hw hB b) = w.E z * w.E (hQ.fall hw hB b)) ?_ ?_ ?_ ?_ ν hν
  · intro c hc k
    let R : Option ι → ℕ → Finset ℕ := fun e => e.elim Q P
    have hr : ∀ e, w.PrimeBand (R e) := by
      rintro (_|i)
      · exact hQ
      exact hP i
    have hT : ∀ y : w.A, w.T 0 y = y := by
      intro y
      apply Subtype.ext
      funext X n
      simp only [w.T_apply,add_zero]
    have hu := hw.E_fall hB hr (fun _ => 0) (fun e => e.elim b k) (by
      rintro (_|i) (_|j) hne _
      · contradiction
      · exact (hdQ j).mono (fun _ h => h.symm)
      · exact hdQ i
      · exact hd i j (fun e => hne (congrArg some e)))
    have hv := hw.E_fall hB hP (fun _ => 0) k (fun i j h _ => hd i j h)
    simp only [hT,Fintype.prod_option] at hu hv
    rw [mul_assoc,hc.E_mul,hc.E_mul,hv,mul_assoc]
    rw [mul_comm _ (hQ.fall _ _ b),mul_comm _ (w.E (hQ.fall _ _ b))]
    exact congrArg (w.E c * ·) hu
  · simp
  · intro x y hx hy
    rw [add_mul,map_add,hx,hy,map_add,add_mul]
  · intro r x hx
    rw [smul_mul_assoc,map_smul,hx,map_smul,smul_mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.fall_one (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) : hQ.fall hw hB 1 = hQ.array hw hB := by
  apply Subtype.ext
  funext X n
  change ((e396_pcount Q X n).descFactorial 1 : ℝ) = (e396_pcount Q X n:ℝ)
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.array_sq (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) :
    hQ.array hw hB ^ 2 = hQ.fall hw hB 2 + hQ.fall hw hB 1 := by
  rw [sq,← hQ.fall_one,show 2=1+1 from rfl]
  simpa only [hQ.fall_one,Nat.cast_one,one_smul] using hQ.fall_mul hw hB 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.recip (_hQ : w.PrimeBand Q) (ha : 0 < a)
    (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X) : w.A :=
  ⟨fun X _ => (e396_pmass Q X)⁻¹, by
    intro k h
    refine ⟨(a⁻¹)^k,?_⟩
    filter_upwards [hl] with X hX
    rw [w.const_avg]
    have hp : 0 < e396_pmass Q X := ha.trans_le hX
    rw [abs_of_pos (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ ha hX) k⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.W (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X) : w.A :=
  hQ.recip ha hl * hQ.array hw hB

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.recip_scalar (hQ : w.PrimeBand Q) (ha : 0 < a)
    (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X) : w.Xscalar (hQ.recip ha hl) :=
  fun _ _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_recip (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X) :
    w.E (hQ.recip ha hl) = (w.E (hQ.array hw hB))⁻¹ := by
  have ht := hQ.mass_tendsto hw hB
  have hpos := ha.trans_le (ge_of_tendsto ht hl)
  refine tendsto_nhds_unique (w.limit _) ((ht.inv₀ hpos.ne').congr fun X => ?_)
  exact (w.const_avg _ _).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_W (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X) :
    w.E (hQ.W hw hB ha hl) = 1 := by
  rw [W,(hQ.recip_scalar ha hl).E_mul,hQ.E_recip hw hB ha hl]
  exact inv_mul_cancel₀ (ha.trans_le (ge_of_tendsto (hQ.mass_tendsto hw hB) hl)).ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.W_mem (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X) :
    hQ.W hw hB ha hl ∈ hw.primePoly hB (Q := fun _ : Unit => Q) (fun _ => hQ) := by
  let H := fun _ : Unit => hQ
  exact (hw.primePoly hB (Q := fun _ : Unit => Q) H).mul_mem
    (hw.primePoly_scalar hB H (hQ.recip_scalar ha hl))
    (hw.primePoly_mem hB H ())

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.W_orth (hQ : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto L w.base atTop) :
    ∀ z ∈ w.tests d R, w.E ((hQ.W hw hB ha hl - 1)*z) = 0 := by
  exact hw.primePoly_centered hB (P := fun _ : Unit => Q) (fun _ => hQ)
    (fun i j h => (h (Subsingleton.elim _ _)).elim) d R hR _
    (hQ.W_mem hw hB ha hl) (hQ.E_W hw hB ha hl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_weight_sq (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (hQ : w.PrimeBand Q) (hdQ : ∀ i, ∀ᶠ X in w.base, Disjoint (P i X) (Q X))
    (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X)
    (ν : w.A) (hν : ν ∈ hw.primePoly hB hP) (hnorm : w.E ν = 1) :
    w.E (ν * (hQ.W hw hB ha hl)^2) = 1 + (w.E (hQ.array hw hB))⁻¹ := by
  have he := hw.E_indep_fall hB hP hd hQ hdQ ν hν
  have hs := hQ.recip_scalar ha hl
  have hs' : w.Xscalar ((hQ.recip ha hl)^2) := by rw [sq]; exact hs.mul hs
  have hu : w.E ((hQ.recip ha hl)^2) = ((w.E (hQ.array hw hB))⁻¹)^2 := by
    rw [sq,hs.E_mul,hQ.E_recip hw hB ha hl,sq]
  rw [PrimeBand.W,mul_pow,mul_left_comm,hs'.E_mul,hu,hQ.array_sq,mul_add,map_add,
    he,he,hnorm,one_mul,one_mul,hQ.E_fall,hQ.E_fall,pow_one]
  have hpos := ha.trans_le (ge_of_tendsto (hQ.mass_tendsto hw hB) hl)
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_weight_sq_le (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (hQ : w.PrimeBand Q) (hdQ : ∀ i, ∀ᶠ X in w.base, Disjoint (P i X) (Q X))
    (ha : 0 < a) (hl : ∀ᶠ X in w.base, a ≤ e396_pmass Q X)
    (ν : w.A) (hν : ν ∈ hw.primePoly hB hP) (hnorm : w.E ν = 1) :
    w.E (ν * (hQ.W hw hB ha hl)^2) ≤ 1 + 1 / a := by
  rw [hw.E_weight_sq hB hP hd hQ hdQ ha hl ν hν hnorm,one_div]
  exact add_le_add le_rfl (inv_anti₀ ha (ge_of_tendsto (hQ.mass_tendsto hw hB) hl))
end

               
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.nu (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M : ℕ) : w.A :=
  ((w.E (hu.array hw h))⁻¹ ^ M) • hu.fall hw h M

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_apply (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M X : ℕ) (n : ℤ) :
    (hu.nu hw h M).val X n =
      ((w.E (hu.array hw h))⁻¹ ^ M) * ((e396_pcount U X n).descFactorial M : ℝ) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_nonneg (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M : ℕ) : 0 ≤ hu.nu hw h M := by
  have hm : 0 ≤ w.E (hu.array hw h) := ge_of_tendsto (hu.mass_tendsto hw h)
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity)
  change (0 : ℕ → ℤ → ℝ) ≤ (hu.nu hw h M).val
  intro X n
  rw [Pi.zero_apply, Pi.zero_apply,hu.nu_apply]
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_nu (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (M : ℕ) :
    w.E (hu.nu hw h M) = 1 := by
  rw [nu,map_smul,smul_eq_mul,hu.E_fall,← mul_pow,inv_mul_cancel₀ hU.ne',one_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_zero (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) : hu.nu hw h 0 = 1 := by
  rw [nu,pow_zero,one_smul,hu.fall_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_mem (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M : ℕ) :
    hu.nu hw h M ∈ hw.primePoly h (Q := fun _ : Unit => U) (fun _ => hu) := by
  let R := hw.primePoly h (Q := fun _ : Unit => U) (fun _ => hu)
  apply R.smul_mem
  induction M with
  | zero => rw [hu.fall_zero]; exact R.one_mem
  | succ k ih =>
    rw [eq_sub_iff_add_eq.mpr (hu.fall_mul hw h k).symm]
    exact R.sub_mem (R.mul_mem (hw.primePoly_mem (Q := fun _ : Unit => U) h
      (fun _ => hu) ()) ih) (R.smul_mem ih _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_orth (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (M : ℕ)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto L w.base atTop) :
    ∀ z ∈ w.tests d R, w.E ((hu.nu hw h M - 1)*z) = 0 := by
  exact hw.primePoly_centered h (P := fun _ : Unit => U) (fun _ => hu)
    (fun i j h => (h (Subsingleton.elim _ _)).elim) d R hR _
    (hu.nu_mem hw h M) (hu.E_nu hw h hU M)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.shiftNu (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (t M : ℕ) : w.A :=
  ((w.E (hu.array hw h))⁻¹ ^ M) •
    (⟨fun X n => ((e396_pcount U X n-t).descFactorial M:ℝ),by
      intro k a
      obtain ⟨C,hC⟩ := hu.moments hw h (M*k) a
      refine ⟨C,?_⟩
      filter_upwards [hC] with X hc
      refine le_trans (w.mono X ?_) hc
      intro n
      simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      exact_mod_cast (Nat.descFactorial_le M (Nat.sub_le (e396_pcount U X (n+a)) t)).trans
        (Nat.descFactorial_le_pow _ _)⟩ : w.A)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_apply (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (t M X : ℕ) (n : ℤ) :
    (hu.shiftNu hw h t M).val X n =
      ((w.E (hu.array hw h))⁻¹ ^ M) * ((e396_pcount U X n-t).descFactorial M : ℝ) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_nonneg (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (t M : ℕ) : 0 ≤ hu.shiftNu hw h t M := by
  have hm : 0 ≤ w.E (hu.array hw h) := ge_of_tendsto (hu.mass_tendsto hw h)
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity)
  change (0 : ℕ → ℤ → ℝ) ≤ (hu.shiftNu hw h t M).val
  intro X n
  rw [Pi.zero_apply, Pi.zero_apply,hu.shiftNu_apply]
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_step (n M : ℕ) :
    n * (n-1).descFactorial M = n.descFactorial (M+1) := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_descFactorial_succ,Nat.succ_sub_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_step (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (M : ℕ) :
    hu.shiftNu hw h 1 M * hu.array hw h =
      w.E (hu.array hw h) • hu.nu hw h (M+1) := by
  apply Subtype.ext
  funext X n
  change (hu.shiftNu hw h 1 M).val X n * (e396_pcount U X n:ℝ) =
    w.E (hu.array hw h) * (hu.nu hw h (M+1)).val X n
  rw [hu.shiftNu_apply,hu.nu_apply,←e396_count_step,Nat.cast_mul,pow_succ]
  field_simp
end

                    
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.subset (hu : w.PrimeBand U) {V : ℕ → Finset ℕ}
    (hv : ∀ᶠ X in w.base, V X ⊆ U X) : w.PrimeBand V where
  prime := (hv.and hu.prime).mono fun _ hh p hp => hh.2 p (hh.1 hp)
  grow := fun H => (hv.and (hu.grow H)).mono fun _ hh p hp => hh.2 p (hh.1 hp)
  small := fun k => (hv.and (hu.small k)).mono fun _ hh p hp => hh.2 p (hh.1 hp)
  mass := by
    obtain ⟨C,hC⟩ := hu.mass
    refine ⟨C,?_⟩
    filter_upwards [hv,hC] with X hx hc
    exact (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => by positivity)).trans hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.eraseBand (hu : w.PrimeBand U) (p : ℕ → ℕ) :
    w.PrimeBand (fun X => (U X).erase (p X)) :=
  hu.subset (Eventually.of_forall fun _ => erase_subset _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_eraseBand (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (p : ℕ → ℕ) :
    w.E ((hu.eraseBand p).array hw h) = w.E (hu.array hw h) := by
  symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((hu.mass_tendsto hw h).sub ((hu.eraseBand p).mass_tendsto hw h)) ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ε⁻¹
  filter_upwards [hu.grow N] with X hX
  rw [Real.dist_eq,sub_zero,e396_pmass,e396_pmass]
  by_cases hp : p X ∈ U X
  · rw [← add_sum_erase (U X) (fun q => (q:ℝ)⁻¹) hp,add_sub_cancel_right,
      abs_of_nonneg (by positivity)]
    exact (inv_lt_comm₀ (by exact_mod_cast Nat.zero_lt_of_lt (hX _ hp)) hε).mpr
      (hN.trans (by exact_mod_cast hX _ hp))
  rw [erase_eq_of_notMem hp,sub_self,abs_zero]
  exact hε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_mul (U : ℕ → Finset ℕ) (X p : ℕ) (m : ℤ)
    (hp : p ∈ U X) (hprime : ∀ q ∈ U X, q.Prime) :
    e396_pcount U X (p*m) = e396_pcount (fun X => (U X).erase p) X m + 1 := by
  have he : (U X).filter (fun q : ℕ => (q:ℤ) ∣ p*m) =
      insert p (((U X).erase p).filter (fun q : ℕ => (q:ℤ) ∣ m)) := by
    ext q
    by_cases hqp : q = p
    · simp [hqp,hp]
    by_cases hq : q ∈ U X
    · have hnd : ¬ (q:ℤ) ∣ (p:ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact fun hd => hqp ((Nat.prime_dvd_prime_iff_eq (hprime q hq) (hprime p hp)).mp hd)
      simp [hq,hqp,(Nat.prime_iff_prime_int.mp (hprime q hq)).dvd_mul,hnd]
    simp [hq,hqp]
  rw [e396_pcount,e396_pcount,he,card_insert_of_notMem (by simp)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_mul (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M X p : ℕ) (m : ℤ)
    (hp : p ∈ U X) (hprime : ∀ q ∈ U X, q.Prime) :
    (hu.shiftNu hw h 1 M).val X (p*m) =
      ((w.E (hu.array hw h))⁻¹ ^ M) *
        ((e396_pcount (fun X => (U X).erase p) X m).descFactorial M : ℝ) := by
  rw [hu.shiftNu_apply,e396_count_mul U X p m hp hprime,Nat.add_sub_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.shiftNu_mul_mul (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (M X p q : ℕ) (m : ℤ)
    (hp : p ∈ U X) (hq : q ∈ U X) (hpq : p ≠ q) (hprime : ∀ r ∈ U X, r.Prime) :
    (hu.shiftNu hw h 2 M).val X ((p:ℤ)*q*m) =
      ((w.E (hu.array hw h))⁻¹ ^ M) *
        ((e396_pcount (fun X => ((U X).erase p).erase q) X m).descFactorial M : ℝ) := by
  rw [hu.shiftNu_apply,mul_assoc,e396_count_mul U X p _ hp hprime,
    e396_count_mul (fun X => (U X).erase p) X q m (mem_erase.mpr ⟨hpq.symm,hq⟩)
      (fun r hr => hprime _ (mem_erase.mp hr).2),Nat.add_assoc,Nat.add_sub_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_erase_of_not_dvd (U : ℕ → Finset ℕ) (X p : ℕ) (m : ℤ)
    (hnd : ¬(p:ℤ) ∣ m) :
    e396_pcount (fun X => (U X).erase p) X m = e396_pcount U X m := by
  unfold e396_pcount
  congr 1
  ext q
  by_cases hq : q = p
  · simp [hq,hnd]
  simp [hq]
end

             
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {d k : ℕ}

                                                                
                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.superOrth (w : E396Window) (d : ℕ) (x : w.A) : Prop :=
  ∀ H, w.superScale H → ∀ z ∈ w.tests d (fun L => L=H), w.E (x*z) = 0

                                                                         
                                                                        
                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_super_step (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log (((Nat.log 2 X:ℝ)^k)+1) /
      lowDigitHarm X (B X)) w.base (𝓝 0))
    (hmass : 0 < w.E (hp.array hw h))
    (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ (Nat.log 2 X)^k)
    (x : w.A) (hx : ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ n : ℤ, x.val X (p*n) = x.val X n)
    (M : ℕ)
    (ih : ∀ p : ℕ → ℕ, w.superOrth d ((hp.eraseBand p).nu hw h M * x)) :
    w.superOrth d (hp.nu hw h (M+1) * x) := by
  intro H hH
  apply w.orth
  intro κ _ y hy
  let z := ∏ j, y j
  have hz : z ∈ w.duals d (fun L => L=H) :=
    (w.duals d _).prod_mem (fun j _ => Algebra.subset_adjoin (hy j))
  obtain ⟨C,hC⟩ := w.duals_bdd d _ _ hz
  obtain ⟨D,hD⟩ := hp.mass
  let F (p X : ℕ) (n : ℤ) := z.val X (p*n)
  have hf : ∀ p X n, |F p X n| ≤ C := fun _ X _ => hC X _
  let T (X : ℕ) := (Nat.log 2 X)^k
  have ht : Tendsto (fun X => Real.log ((T X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0) := by
    simpa only [T,Nat.cast_pow] using hsize
  have hm : ∀ᶠ X in w.base, ∀ p ∈ P X, 0 < p ∧ p ≤ T X ^ 2 := by
    filter_upwards [hP,hp.prime] with X hu hpX p hpx
    exact ⟨(hpX p hpx).pos,(hu p hpx).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩
  have hzero : w.E ((hp.shiftNu hw h 1 M * x) * (hp.array hw h * z)) = 0 := by
    refine hw.slot_exchange h P id F hf ht hm hD _ _ ?_ ?_
    · refine Eventually.of_forall fun X n => ?_
      change (e396_pcount P X n:ℝ) * z.val X n =
        ∑ p ∈ P X, if (p:ℤ) ∣ n then z.val X (p*(n/(p:ℤ))) else 0
      rw [← sum_filter]
      refine Eq.trans ?_ (sum_congr rfl
        (f := fun _ : ℕ => z.val X n) (fun p hpx => ?_))
      · rw [sum_const,nsmul_eq_mul]; rfl
      · rw [Int.mul_ediv_cancel' (mem_filter.mp hpx).2]
    · intro p hpx
      let V := hp.eraseBand p
      refine ⟨V.nu hw h M * x,?_,?_⟩
      · filter_upwards [hpx,hp.prime,hx] with X hX hpX hxX n
        simp only [Subalgebra.coe_mul,Pi.mul_apply,id_eq,hxX _ hX,
          hp.shiftNu_mul hw h M X (p X) n hX hpX,V.nu_apply,
          show w.E (V.array hw h) = w.E (hp.array hw h) from hp.E_eraseBand hw h p]
        rfl
      · have hc : ∀ᶠ X in w.base, p X ≤ (Nat.log 2 X)^k :=
          (hpx.and hP).mono fun _ hX => hX.2 _ hX.1
        obtain ⟨K,hK,hz'⟩ := hH.stretch hc z hz
        have hv := ih p K hK _ hz'
        rw [← hv]
        exact w.limit _
  rw [show (hp.shiftNu hw h 1 M * x) * (hp.array hw h * z) =
    (hp.shiftNu hw h 1 M * hp.array hw h) * x * z by ring,
    hp.shiftNu_step hw h hmass,smul_mul_assoc,smul_mul_assoc,map_smul,smul_eq_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hmass.ne'



                                                                     
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_super (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log (((Nat.log 2 X:ℝ)^k)+1) /
      lowDigitHarm X (B X)) w.base (𝓝 0))
    (hmass : 0 < w.E (hp.array hw h))
    (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ (Nat.log 2 X)^k)
    (x : w.A) (hx : ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ n : ℤ, x.val X (p*n) = x.val X n)
    (hbase : w.superOrth d x) (M : ℕ) : w.superOrth d (hp.nu hw h M * x) := by
  induction M generalizing P with
  | zero => rw [hp.nu_zero,one_mul]; exact hbase
  | succ M ih =>
    refine hp.nu_super_step hw h hsize hmass hP x hx M (fun p => ?_)
    apply ih
    · rwa [hp.E_eraseBand]
    · filter_upwards [hP] with X hu q hq
      exact hu q (mem_erase.mp hq).2
    · filter_upwards [hx] with X hu q hq
      exact hu q (mem_erase.mp hq).2



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.Y_centered_mul (hp : w.PrimeBand P) (u : ℕ) (μ : ℝ) :
    ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ n : ℤ,
      (w.Y u - μ • (1:w.A)).val X (p*n) = (w.Y u - μ • (1:w.A)).val X n := by
  filter_upwards [hp.prime,hp.small u] with X hprime hsmall p hpx n
  change (w.Y u).val X (p*n) - μ * 1 = (w.Y u).val X n - μ * 1
  congr 1
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hu := w.Y_dvd (n := p*n) (hprime p hpx) (hsmall p hpx)
      (by rw [Nat.cast_mul]; exact dvd_mul_right _ _)
    rwa [Nat.cast_mul,Int.mul_ediv_cancel_left _
      (by exact_mod_cast (hprime p hpx).ne_zero : (p:ℤ) ≠ 0)] at hu
  · have hn' : n ≤ 0 := le_of_not_ge hn
    have hu : (p:ℤ)*n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    simp only [E396Window.Y]
    rw [Int.toNat_of_nonpos hn',Int.toNat_of_nonpos hu]

                                                                        
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_super_orth (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((Nat.log 2 X:ℝ)+1) /
      lowDigitHarm X (B X)) w.base (𝓝 0))
    (hmass : 0 < w.E (hp.array hw h))
    (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ Nat.log 2 X)
    (d u : ℕ) (μ : ℝ)
    (hbase : ∀ H, w.superScale H → ∀ z ∈ w.tests d (fun L => L=H),
      w.E ((w.Y u - μ • (1:w.A)) * z) = 0)
    (M : ℕ) (H : ℕ → ℕ) (hH : w.superScale H) (z : w.A) (hz : z ∈ w.tests d (fun L => L=H)) :
    w.E (hp.nu hw h M * (w.Y u - μ • (1:w.A)) * z) = 0 :=
  hp.nu_super (d := d) (k := 1) hw h (by simpa only [pow_one] using hsize) hmass
    (by simpa only [pow_one] using hP) _ (hp.Y_centered_mul u μ) hbase M H hH z hz



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_Y_super (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((Nat.log 2 X:ℝ)+1) /
      lowDigitHarm X (B X)) w.base (𝓝 0))
    (hmass : 0 < w.E (hp.array hw h))
    (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ Nat.log 2 X)
    (d : ℕ) [Nontrivial (Fin d)] (u : ℕ) (μ : ℝ)
    (hbase : ∀ H, w.superScale H → ∀ z ∈ w.tests d (fun L => L=H),
      w.E ((w.Y u - μ • (1:w.A)) * z) = 0)
    (M : ℕ) (H : ℕ → ℕ) (hH : w.superScale H) (z : w.A) (hz : z ∈ w.tests d (fun L => L=H)) :
    w.E (w.Y u * hp.nu hw h M * z) = μ * w.E z := by
  have : NeZero d := ⟨(Nat.zero_le _ |>.trans_lt (Classical.arbitrary (Fin d)).isLt).ne'⟩
  have h₀ := hp.nu_super_orth hw h hsize hmass hP d u μ hbase M H hH z hz
  have h₁ := hp.nu_orth hw h hmass M d (fun L => L=H) (by rintro _ rfl; exact hH.tendsto) z hz
  rw [sub_mul,one_mul,map_sub] at h₁
  rw [mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,
    sub_eq_zero.mp h₁, mul_comm (hp.nu hw h M) (w.Y u)] at h₀
  exact sub_eq_zero.mp h₀
end

            
section
open Filter Topology Finset

section

variable {w : E396Window} {A : ℕ → Finset ℕ} {B : ℕ → ℕ}

                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.tagSum (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) (z : w.A) (hz : w.bounded z) : w.A :=
  ⟨e396_sampleRaw A z.val, by
    change w.moments (e396_sampleRaw A z.val)
    obtain ⟨C,hC⟩ := hz
    have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
    intro k t
    obtain ⟨D,hD⟩ := ha.moments hw h k t
    refine ⟨C^k * D,?_⟩
    filter_upwards [hD] with X hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (pow_nonneg hc k))
    rw [← smul_eq_mul,← map_smul]
    apply w.mono
    intro n
    simp only [Pi.smul_apply,smul_eq_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),← mul_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold e396_sampleRaw e396_pcount
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply (sum_le_sum (g := fun _ => C) (fun _ _ => hC X _)).trans
    rw [sum_const,nsmul_eq_mul,mul_comm]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tagSum_apply (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) (z : w.A) (hz : w.bounded z) (X : ℕ) (n : ℤ) :
    (ha.tagSum hw h z hz).val X n = e396_sampleRaw A z.val X n := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tagSum_add (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {x y : w.A} (hx : w.bounded x) (hy : w.bounded y) :
    ha.tagSum hw h (x+y) (hx.add hy) = ha.tagSum hw h x hx + ha.tagSum hw h y hy := by
  apply Subtype.ext
  ext X n
  simp only [Subalgebra.coe_add,Pi.add_apply,ha.tagSum_apply,e396_sampleRaw,← sum_filter,
    sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tagSum_sub (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {x y : w.A}
    (hx : w.bounded x) (hy : w.bounded y) (hxy : w.bounded (x-y)) :
    ha.tagSum hw h (x-y) hxy = ha.tagSum hw h x hx - ha.tagSum hw h y hy := by
  apply Subtype.ext
  ext X n
  simp only [Subalgebra.coe_sub,Pi.sub_apply,ha.tagSum_apply,e396_sampleRaw,← sum_filter,
    sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tagSum_smul (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) (c : ℝ) {x : w.A}
    (hx : w.bounded x) (hcx : w.bounded (c • x)) :
    ha.tagSum hw h (c • x) hcx = c • ha.tagSum hw h x hx := by
  apply Subtype.ext
  ext X n
  simp only [Subalgebra.coe_smul,Pi.smul_apply,smul_eq_mul,ha.tagSum_apply,e396_sampleRaw,
    ← sum_filter,mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_tagSum (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {M : ℕ → ℕ}
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X) (z : w.A) (hz : w.bounded z) :
    w.E (ha.tagSum hw h z hz) = w.E (ha.array hw h) * w.E z := by
  obtain ⟨C,hC⟩ := hz
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have ht := ha.sample_change hw h (fun _ => z.val) hc
    (Eventually.of_forall fun X _ _ => hC X) hsize hM
  have hu := ht.add ((ha.mass_tendsto hw h).mul (w.limit z))
  apply tendsto_nhds_unique (w.limit _)
  change Tendsto (fun X => w.avg X (fun n => ∑ p ∈ A X,
    if (p:ℤ) ∣ n then z.val X (n / (p:ℤ)) else 0)) w.base _
  simpa only [e396_pmass,sum_mul,sub_add_cancel,zero_add] using hu

                                                                       
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tagSum_cs (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) (x z : w.A)
    (hz : w.bounded z) (hz2 : w.bounded (z^2)) :
    w.E (x * ha.tagSum hw h z hz)^2 ≤
      w.E (x^2 * ha.array hw h) * w.E (ha.tagSum hw h (z^2) hz2) := by
  have hp (r : ℝ) : 0 ≤ w.E (x^2 * ha.array hw h) * (r*r) +
      (2 * w.E (x * ha.tagSum hw h z hz)) * r + w.E (ha.tagSum hw h (z^2) hz2) := by
    have he : 0 ≤ (r*r) • (x^2 * ha.array hw h) + (2*r) • (x * ha.tagSum hw h z hz) +
        ha.tagSum hw h (z^2) hz2 := by
      change (0 : ℕ → ℤ → ℝ) ≤ _
      intro X n
      change 0 ≤ (r*r)*(x.val X n^2 * (e396_pcount A X n:ℝ)) +
        (2*r)*(x.val X n * e396_sampleRaw A z.val X n) + e396_sampleRaw A (z^2).val X n
      let S := (A X).filter (fun p : ℕ => (p:ℤ) ∣ n)
      have hs := sum_nonneg (s := S) (fun p _ => Erdos389Aux.rootSqNonnegative (r*x.val X n + z.val X (n / (p:ℤ))))
      simp only [add_sq,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at hs
      simp only [e396_sampleRaw,←sum_filter,Subalgebra.coe_pow,Pi.pow_apply]
      change 0 ≤ (r*r)*(x.val X n^2 * (S.card:ℝ)) +
        (2*r)*(x.val X n * ∑ p ∈ S, z.val X (n / (p:ℤ))) + ∑ p ∈ S, z.val X (n / (p:ℤ))^2
      linarith only [hs]
    have ht := w.E_mono he
    rw [map_zero,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
    linarith only [ht]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tagSum_bound (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {M : ℕ → ℕ}
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X) (x z : w.A) (hz : w.bounded z) :
    w.E (x * ha.tagSum hw h z hz)^2 ≤
      |w.E (x^2 * ha.array hw h) * w.E (ha.array hw h)| * w.E (z^2) := by
  have hz2 : w.bounded (z^2) := by rw [sq]; exact hz.mul hz
  have ht := ha.tagSum_cs hw h x z hz hz2
  rw [ha.E_tagSum hw h hsize hM,← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (w.E_sq z))

                                                                    
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tag_orth (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {M : ℕ → ℕ}
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (x y b : w.A) (hb : w.bounded b)
    (he : ∀ z, ∀ hz : z ∈ w.duals d R, w.E (x * ha.tagSum hw h z (w.duals_bdd d R z hz) +
      y * ha.tagSum hw h (z*b) ((w.duals_bdd d R z hz).mul hb)) = 0)
    (z : w.A) (hz : z ∈ w.tests d R) :
    w.E (x * ha.tagSum hw h z hz.1 +
      y * ha.tagSum hw h (z*b) ((show w.bounded z from hz.1).mul hb)) = 0 := by
  let T (v : w.A) (hv : w.bounded v) :=
    x * ha.tagSum hw h v hv + y * ha.tagSum hw h (v*b) (hv.mul hb)
  let N (u : w.A) := |w.E (u^2 * ha.array hw h) * w.E (ha.array hw h)|
  obtain ⟨C,hC⟩ := hb
  have hb' : w.bounded b := ⟨C,hC⟩
  let K := 2 * (N x + N y * C^2)
  have hk : 0 ≤ K := by unfold K N; positivity
  have ht (v : w.A) (hv : w.bounded v) : w.E (T v hv)^2 ≤ K * w.E (v^2) := by
    have hu := ha.tagSum_bound hw h hsize hM x v hv
    have hw' := ha.tagSum_bound hw h hsize hM y (v*b) (hv.mul hb')
    have he' : w.E ((v*b)^2) ≤ C^2 * w.E (v^2) := by
      rw [mul_comm]; exact w.E_mul_bound (x := b) C hC v
    have hq := hw'.trans (mul_le_mul_of_nonneg_left he' (abs_nonneg _))
    unfold T K N
    rw [map_add]
    linarith only [hu,hq,Erdos389Aux.rootSqNonnegative (w.E (x * ha.tagSum hw h v hv) -
      w.E (y * ha.tagSum hw h (v*b) (hv.mul hb')))]
  change w.E (T z hz.1) = 0
  by_contra hn
  have hp := sq_pos_of_ne_zero hn
  obtain ⟨a,ha',ha''⟩ := hz.2 (w.E (T z hz.1)^2/(K+1)) (by positivity)
  have hbz : w.bounded z := hz.1
  have hba := w.duals_bdd _ _ a ha'
  have hbza : w.bounded (z-a) := ((w.tests d R).sub_mem hz
    (show a ∈ w.tests d R from ⟨hba,E396Window.approx.mem ha'⟩)).1
  have hsub : ha.tagSum hw h ((z-a)*b) (hbza.mul hb') =
      ha.tagSum hw h (z*b) (hbz.mul hb') - ha.tagSum hw h (a*b) (hba.mul hb') := by
    apply Subtype.ext
    ext X n
    simp only [Subalgebra.coe_sub,Pi.sub_apply,ha.tagSum_apply,e396_sampleRaw,← sum_filter,
      Subalgebra.coe_mul,Pi.mul_apply,sub_mul,sum_sub_distrib]
  have het : T (z-a) hbza = T z hbz - T a hba := by
    unfold T
    rw [ha.tagSum_sub hw h hbz hba hbza,hsub,mul_sub,mul_sub]
    abel
  have h0 : w.E (T a hba) = 0 := he a ha'
  have hu := ht _ hbza
  rw [het,map_sub,h0,sub_zero] at hu
  linarith only [hu,(lt_div_iff₀ (by positivity : 0 < K+1)).mp ha'',w.E_sq (z-a)]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tag_orth_single (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {M : ℕ → ℕ}
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (x : w.A)
    (he : ∀ z, ∀ hz : z ∈ w.duals d R, w.E (x * ha.tagSum hw h z (w.duals_bdd d R z hz)) = 0)
    (z : w.A) (hz : z ∈ w.tests d R) :
    w.E (x * ha.tagSum hw h z hz.1) = 0 := by
  have ht := ha.tag_orth hw h hsize hM d R x 0 1 w.bdd_one
    (fun v hv => by rw [zero_mul,add_zero,he v hv]) z hz
  rwa [zero_mul,add_zero] at ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.tag_off_orth (ha : w.PrimeBand A)
    (hw : w.harmonic B) (h : lowDigitLong id B) {M : ℕ → ℕ}
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (x : w.A)
    (he : ∀ z, ∀ hz : z ∈ w.duals d R, ∀ v, ∀ hv : v ∈ w.duals d R,
      w.E (x * (ha.tagSum hw h z (w.duals_bdd d R z hz) * ha.tagSum hw h v (w.duals_bdd d R v hv)
        - ha.tagSum hw h (z*v) ((w.duals_bdd d R z hz).mul (w.duals_bdd d R v hv)))) = 0)
    (z : w.A) (hz : z ∈ w.tests d R) (v : w.A) (hv : v ∈ w.tests d R) :
    w.E (x * (ha.tagSum hw h z hz.1 * ha.tagSum hw h v hv.1 -
      ha.tagSum hw h (z*v) ((show w.bounded z from hz.1).mul hv.1))) = 0 := by
  let F (a : w.A) (ha' : w.bounded a) (b : w.A) (hb : w.bounded b) :=
    w.E (x * (ha.tagSum hw h a ha' * ha.tagSum hw h b hb - ha.tagSum hw h (a*b) (ha'.mul hb)))
  have hsym (a : w.A) (ha' : w.bounded a) (b : w.A) (hb : w.bounded b) :
      F a ha' b hb = F b hb a ha' := by
    have hc : ha.tagSum hw h (a*b) (ha'.mul hb) = ha.tagSum hw h (b*a) (hb.mul ha') := by
      apply Subtype.ext
      change e396_sampleRaw A (a*b).val = e396_sampleRaw A (b*a).val
      rw [mul_comm a b]
    unfold F
    rw [hc,mul_comm (ha.tagSum _ _ a _)]
  have hext (b : w.A) (hb : w.bounded b)
      (ho : ∀ a, ∀ ha' : a ∈ w.duals d R, F a (w.duals_bdd _ _ a ha') b hb = 0)
      (a : w.A) (ha' : a ∈ w.tests d R) : F a ha'.1 b hb = 0 := by
    have hform (u : w.A) (hu : w.bounded u) :
        w.E (x * ha.tagSum hw h b hb * ha.tagSum hw h u hu +
          (-x) * ha.tagSum hw h (u*b) (hu.mul hb)) = F u hu b hb := by
      unfold F
      congr 1
      ring
    rw [← hform]
    exact ha.tag_orth hw h hsize hM d R _ _ b hb
      (fun u hu => (hform _ _).trans (ho u hu)) a ha'
  change F z hz.1 v hv.1 = 0
  refine hext v hv.1 ?_ z hz
  intro a ha'
  rw [hsym]
  exact hext _ _ (fun b hb => (hsym _ _ _ _).trans (he a ha' b hb)) v hv

end
end
