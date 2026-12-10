import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorPrimeInterval

open Finset Filter

namespace KcShiftTuple

noncomputable def multiplierSet (k : ℕ) (B Q : ℝ) : Finset ℕ :=
  let dq := fun a : ℕ => ∃ f : Fin k → ℕ, (∀ i, (f i).Prime) ∧
    (∀ i : Fin k, 2*(Real.log Q)^((7:ℝ)^(i:ℕ)*B) < (f i:ℝ) ∧
      (f i:ℝ) ≤ 4*(Real.log Q)^((7:ℝ)^(i:ℕ)*B)) ∧ a = ∏ i, f i
  @Finset.filter ℕ dq (Classical.decPred dq)
    (range (⌈4^k*(Real.log Q)^(((7:ℝ)^k-1)*B/6)⌉₊+1))

/-- Lower bound in (10.3) for the dyadic intervals in the frozen statement. -/
theorem multiplier_family_card (k : ℕ) {B : ℝ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      (Real.log Q)^(((7:ℝ)^k-1)*B/6) ≤
        C*(Real.log (Real.log Q))^k*((multiplierSet k B Q).card:ℝ) := by
  classical
  let e : Fin k → ℝ := fun i => (7:ℝ)^(i:ℕ)*B
  have he (i) : 1 ≤ e i := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := (i:ℕ))
    dsimp [e]; nlinarith
  let C := ∏ i : Fin k, 4*(1+e i)
  refine ⟨C,prod_pos (fun i _ => by linarith [he i]),?_⟩
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp prime_interval_lower
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 Q₀))] with Q hQ
  let L := Real.log Q
  have hL : 4 ≤ L := (le_max_left _ _).trans hQ
  have ht : Q₀ ≤ L := (le_max_right _ _).trans hQ
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  let t := fun i : Fin k => 2*L^(e i)
  let S := fun i : Fin k => (Ioc ⌊t i⌋₊ ⌊2*t i⌋₊).filter Nat.Prime
  have hge (i) : L ≤ L^(e i) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (he i)
  have hpos (i) : 0 < t i := by dsimp [t]; positivity
  have hm (i) (p : ℕ) (hp : p ∈ S i) : p.Prime ∧ t i < p ∧ (p:ℝ) ≤ 2*t i :=
    ⟨(mem_filter.mp hp).2,(Nat.floor_lt (hpos i).le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1,
      (Nat.le_floor_iff (by linarith [hpos i])).mp (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have sep (i j : Fin k) (hij : i < j) : 2*t i ≤ t j := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) (show (i:ℕ)+1 ≤ (j:ℕ) from hij)
    rw [pow_succ] at h
    have hs : e i+1 ≤ e j := by
      have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ B by linarith)
      dsimp [e] at *; nlinarith [he i]
    have h' := Real.rpow_le_rpow_of_exponent_le hL1 hs
    rw [Real.rpow_add hLp, Real.rpow_one] at h'
    dsimp [t]; nlinarith [hge i]
  let F := Fintype.piFinset S
  have hinj : Set.InjOn (fun f : Fin k → ℕ => ∏ i, f i) (F : Set (Fin k → ℕ)) := by
    intro f hf g hg heq
    have hf' := Fintype.mem_piFinset.mp hf
    have hg' := Fintype.mem_piFinset.mp hg
    funext i
    have hp := (hm _ _ (hf' i)).1
    have hd := dvd_prod_of_mem f (mem_univ i)
    change f i ∣ ∏ j, f j at hd
    change (∏ j, f j) = ∏ j, g j at heq
    rw [heq] at hd
    obtain ⟨j,_,hj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    have heq' := ((hm _ _ (hg' j)).1.eq_one_or_self_of_dvd _ hj).resolve_left hp.ne_one
    rcases lt_trichotomy i j with hij | rfl | hij
    · linarith [(hm _ _ (hf' i)).2.2,(hm _ _ (hg' j)).2.1,sep i j hij,show (f i:ℝ) = g j by exact_mod_cast heq']
    · exact heq'
    · linarith [(hm _ _ (hg' j)).2.2,(hm _ _ (hf' i)).2.1,sep j i hij,show (f i:ℝ) = g j by exact_mod_cast heq']
  have hprod : (∏ i : Fin k, L^(e i)) = L^(((7:ℝ)^k-1)*B/6) := by
    rw [←Real.rpow_sum_of_pos hLp]
    congr 1
    dsimp [e]
    rw [Fin.sum_univ_eq_sum_range (fun j => (7:ℝ)^j*B) k,←sum_mul,geom_sum_eq (by norm_num)]
    ring
  have hsub : F.image (fun f : Fin k → ℕ => ∏ i, f i) ⊆ multiplierSet k B Q := by
    intro n hn
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    have hfi (i) := hm i _ (Fintype.mem_piFinset.mp hf i)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),f,fun i => (hfi i).1,?_,rfl⟩
    · have hh := prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun i _ => Nat.cast_nonneg (α := ℝ) (f i))
        (fun i _ => (hfi i).2.2)
      have hu : (∏ i, (f i:ℝ)) ≤ 4^k*L^(((7:ℝ)^k-1)*B/6) := by
        rw [←hprod, show (4:ℝ)^k = ∏ _ : Fin k, (4:ℝ) by simp]
        simpa only [t,←prod_mul_distrib,←mul_assoc,show (2:ℝ)*2=4 by norm_num] using hh
      exact_mod_cast (show (∏ i, (f i:ℝ)) ≤ (⌈4^k*L^(((7:ℝ)^k-1)*B/6)⌉₊:ℝ) from hu.trans (Nat.le_ceil _))
    · intro i
      exact ⟨(hfi i).2.1,by simpa only [t,←mul_assoc,show (2:ℝ)*2=4 by norm_num] using (hfi i).2.2⟩
  have hcard : (∏ i, ((S i).card:ℝ)) ≤ (multiplierSet k B Q).card := by
    have hh := card_le_card hsub
    rw [card_image_of_injOn hinj,Fintype.card_piFinset] at hh
    exact_mod_cast hh
  have each (i) : L^(e i) ≤ (4*(1+e i)*Real.log L)*((S i).card:ℝ) := by
    have h := hQ₀ (t i) (by dsimp [t]; linarith [hge i])
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ L by linarith)
    have hz : Real.log (t i) ≤ (1+e i)*Real.log L := by
      rw [show t i = _ from rfl,Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLp _).ne',Real.log_rpow hLp]
      linarith
    change t i ≤ 4*((S i).card:ℝ)*Real.log (t i) at h
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4*((S i).card:ℝ) by positivity)
    dsimp [t] at h
    nlinarith [Real.rpow_pos_of_pos hLp (e i)]
  have hh := prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun i _ => Real.rpow_nonneg hLp.le (e i)) (fun i _ => each i)
  change L^_ ≤ _* (Real.log L)^k * _ 
  rw [←hprod]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  have hC : 0 ≤ C := prod_nonneg fun i _ => by linarith [he i]
  apply le_trans _ (mul_le_mul_of_nonneg_left hcard (mul_nonneg hC (pow_nonneg (Real.log_nonneg hL1) k)))
  simpa only [C, prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hh


/-- With B large, the size of the family absorbs the diagonal logarithms. -/
theorem multiplier_power_card {k : ℕ} (hk : 1 ≤ k) {B d : ℝ} (hB : 2 ≤ B)
    (hBd : d+(k:ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      (Real.log Q)^d ≤ C*((multiplierSet k B Q).card:ℝ) := by
  obtain ⟨C,hC,hcard⟩ := multiplier_family_card k hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hcard,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with Q hc hL
  let L := Real.log Q
  let S := (multiplierSet k B Q).card
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have h7 : (7:ℝ) ≤ (7:ℝ)^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) hk
  have hd : d+(k:ℝ) ≤ ((7:ℝ)^k-1)*B/6 := by nlinarith [mul_nonneg (by linarith : 0 ≤ (7:ℝ)^k-7) (by linarith : 0 ≤ B)]
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hL1 hd).trans hc
  have hlog := pow_le_pow_left₀ (Real.log_nonneg hL1) (Real.log_le_self hL0.le) k
  have h₂ : C*(Real.log L)^k*(S:ℝ) ≤ C*(L^k)*(S:ℝ) := by gcongr
  have hh := h₁.trans h₂
  rw [Real.rpow_add hL0,Real.rpow_natCast] at hh
  exact (le_of_mul_le_mul_right (by linarith only [hh] : L^d*L^k ≤ (C*(S:ℝ))*L^k) (pow_pos hL0 k))

end KcShiftTuple
