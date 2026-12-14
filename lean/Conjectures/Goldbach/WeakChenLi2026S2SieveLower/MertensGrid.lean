import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.GridStrip

/-! A uniform lower bound for a reverse Rosser grid.
We apply the Euler product limit and large-divisor correction of
`PortWangSieveS1BaseCountLowerPremise.Density` and its dependencies at
an interior integer cutoff.  The strip estimates telescope with the same
small displacement added to both indices. -/
noncomputable section
namespace Wang2.Reverse
open Finset WangSieve Dyadic2k.RI Filter
open scoped Topology

private lemma density_le {P Q : Finset ℕ} (hP : ∀ p ∈ P, 2 < p) (hQ : Q ⊆ P) :
    rosserDensityProduct P ≤ rosserDensityProduct Q := by
  unfold rosserDensityProduct
  rw [← prod_sdiff hQ]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp =>
    sub_nonneg.mpr (phiWeight_bounds (hP p (hQ hp))).2) ?_
  exact prod_le_one₀ (fun p hp => sub_nonneg.mpr
      (phiWeight_bounds (hP p (mem_sdiff.mp hp).1)).2)
    (fun p hp => sub_le_self _ (phiWeight_bounds (hP p (mem_sdiff.mp hp).1)).1)

private lemma euler_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => goldbachEulerProduct ⌊(n : ℝ) ^ c⌋₊ / goldbachEulerProduct n)
      atTop (𝓝 (1/c)) := by
  let C := 2 * Real.exp (-Real.eulerMascheroniConstant) * universal
  have hC : 0 < C := by
    have hu : 0 < universal := by linarith [universal_half]
    unfold C
    positivity
  have ht : Tendsto (fun n : ℕ => Real.log n * goldbachEulerProduct n)
      atTop (𝓝 C) := goldbachEulerProduct_log_tendsto
  have h := ((ht.comp (floor_power_tendsto hc)).div ht hC.ne').div
    (log_floor_power hc) hc.ne'
  rw [div_self hC.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (floor_power_tendsto hc).eventually_gt_atTop 1]
    with n hn hn'
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hu := Real.log_pos (show (1:ℝ) < ⌊(n:ℝ) ^ c⌋₊ by exact_mod_cast hn')
  have hG := full_density_pos n
  simp only [Pi.div_apply,Function.comp_apply]
  field_simp

private lemma cut_density {N X Y : ℕ} (hN : 0 < N) (hXY : X ≤ Y)
    (hl : max 3 ⌊Real.log N⌋₊ ≤ X) {τ : ℝ}
    (hdiv : ∀ S ⊆ N.primeFactors, (∀ p ∈ S, max 3 ⌊Real.log N⌋₊ < p) →
      ∏ p ∈ S, ((p:ℝ)-1)/((p:ℝ)-2) ≤ 1+τ) :
    rosserDensityProduct ((oddPrimesUpTo Y \ oddPrimesUpTo X).filter (fun p => ¬ p ∣ N))
      ≤ goldbachEulerProduct Y / goldbachEulerProduct X * (1+τ) := by
  let Q := oddPrimesUpTo Y \ oddPrimesUpTo X
  let S := Q.filter (· ∣ N)
  have hx : ∀ p ∈ Q, X < p := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun hle => h' (oddPrime_mem.mpr ⟨hle,(oddPrime_mem.mp h).2⟩)
  have hS := hdiv S (by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨(oddPrime_mem.mp (mem_sdiff.mp hp).1).2.1,hd,hN.ne'⟩)
    (fun p hp => hl.trans_lt (hx p (mem_filter.mp hp).1))
  have hsub : oddPrimesUpTo X ⊆ oddPrimesUpTo Y := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := oddPrime_mem.mp hp
    exact oddPrime_mem.mpr ⟨h₁.trans hXY,h₂⟩
  have hQ : goldbachEulerProduct Y / goldbachEulerProduct X = rosserDensityProduct Q :=
    (div_eq_iff (full_density_pos X).ne').mpr (prod_sdiff hsub).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS
    (div_nonneg (full_density_pos Y).le (full_density_pos X).le))
  rw [hQ]
  have he : (Q.filter (fun p => ¬ p ∣ N)) = Q \ S := by
    ext p
    simp [S]
    tauto
  change rosserDensityProduct (Q.filter (fun p => ¬ p ∣ N)) ≤ _
  rw [he, rosserDensityProduct, rosserDensityProduct, ← prod_sdiff (show S ⊆ Q from filter_subset _ _),
    mul_assoc, ← prod_mul_distrib]
  have hunit : (∏ p ∈ S, (1 - 1 / ((p:ℝ) - 1)) * (((p:ℝ)-1)/((p:ℝ)-2))) = 1 := by
    refine prod_eq_one ?_
    intro p hp
    have ht : (2:ℝ) < p := by
      exact_mod_cast (oddPrime_mem.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2.2
    have h₁ : (p:ℝ) - 1 ≠ 0 := by linarith
    have h₂ : (p:ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hunit,mul_one]

private lemma strip_density (K i : ℕ) (hK : 0 < K) (hi : 0 < i) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, δ ≤ v →
      rosserDensityProduct (strip N K (i+1) v) ≤ ((i:ℝ)+ε)/((i:ℝ)+1+ε) := by
  have hi' : 0 < (i:ℝ) := by positivity
  have hlt : ((i:ℝ)+1+ε)/((i:ℝ)+ε) < ((i:ℝ)+1)/(i:ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hi']
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  have hc1 : 1 < c :=
    lt_trans ((one_lt_div (by positivity)).mpr (by linarith)) hc
  have hc₀ : 0 < c := zero_lt_one.trans hc1
  have hgain : 1 < c * (((i:ℝ)+ε)/((i:ℝ)+1+ε)) := by
    rw [← mul_div_assoc, one_lt_div (by positivity)]
    exact (div_lt_iff₀ (by positivity)).mp hc
  obtain ⟨s,hs,hs'⟩ := exists_between hgain
  have hgoal : 1 / c * (1 + (s-1)) < ((i:ℝ)+ε)/((i:ℝ)+1+ε) := by
    rw [show (1:ℝ)+(s-1) = s by ring, div_mul_eq_mul_div, one_mul,
      div_lt_iff₀ hc₀, mul_comm]
    exact hs'
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (((euler_ratio hc₀).mul_const (1+(s-1))).eventually_lt_const hgoal)
  have hpow : 0 < δ * K / ((i:ℝ)+1) := by positivity
  filter_upwards [FIGold.upper_large_divisor_product (sub_pos.mpr hs),
    floor_power_above_log hpow, (floor_power_tendsto hpow).eventually_ge_atTop M,
    eventually_gt_atTop 1] with N hdiv hlog hfloor hn v hv
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hv₀ := hδ.trans_le hv
  let w := v * K / ((i:ℝ)+1)
  let X := ⌊(N:ℝ) ^ w⌋₊
  let Y := ⌊(X:ℝ) ^ c⌋₊
  have hx : ⌊(N:ℝ) ^ (δ * K / ((i:ℝ)+1))⌋₊ ≤ X :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn'.le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)))
  have hX := hlog.trans hx
  have h1X : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXY : X ≤ Y := Nat.le_floor (by
    calc
      (X:ℝ) = (X:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1X hc1.le)
  have hy : (Y:ℝ) < (N:ℝ) ^ (v*K/i) := by
    calc
      (Y:ℝ) ≤ (X:ℝ) ^ c := Nat.floor_le (by positivity)
      _ ≤ ((N:ℝ)^w) ^ c := Real.rpow_le_rpow (by positivity)
        (Nat.floor_le (by positivity)) hc₀.le
      _ = (N:ℝ)^(w*c) := (Real.rpow_mul hn₀.le w c).symm
      _ < _ := by
        apply Real.rpow_lt_rpow_of_exponent_lt hn'
        have hw : 0 < w := by unfold w; positivity
        refine (mul_lt_mul_of_pos_left hc' hw).trans_eq ?_
        unfold w
        field_simp
  refine le_trans (density_le (fun p hp => (band_gt (mem_filter.mp hp).1).2) ?_)
    ((cut_density (show 0 < N by omega) hXY hX hdiv).trans (hM X (hfloor.trans hx)).le)
  intro p hp
  obtain ⟨hp,hnd⟩ := mem_filter.mp hp
  obtain ⟨hp,hpx⟩ := mem_sdiff.mp hp
  obtain ⟨hpy,hpr,hgt⟩ := oddPrime_mem.mp hp
  have hlo : X < p := lt_of_not_ge fun hp' => hpx (oddPrime_mem.mpr ⟨hp',hpr,hgt⟩)
  have hhi : (p:ℝ) ≤ Y := by exact_mod_cast hpy
  rw [mem_strip, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact ⟨hpr,hpr.odd_of_ne_two (by omega), hnd,
    (Nat.floor_lt (show 0 ≤ (N:ℝ)^w by positivity)).mp hlo, hhi.trans_lt hy⟩

private lemma sum_earlier (S : Finset ℕ) :
    (∑ p ∈ S, phiWeight p * rosserDensityProduct (S.filter (· < p))) =
      1 - rosserDensityProduct S := by
  induction S using Finset.induction_on_max with
  | empty => simp [rosserDensityProduct]
  | insert p S ht ih =>
    have hn : p ∉ S := fun hp => lt_irrefl _ (ht p hp)
    have he : (insert p S).filter (· < p) = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem ht]
    have hf : ∀ q ∈ S, (insert p S).filter (· < q) = S.filter (· < q) := by
      intro q hq
      rw [filter_insert,ite_eq_right (ht q hq).not_gt]
    rw [sum_insert hn,he, sum_congr rfl (fun q hq => by rw [hf q hq]), ih]
    unfold rosserDensityProduct phiWeight
    rw [prod_insert hn]
    ring

private lemma strip_sum_aux {P S : Finset ℕ} (hP : ∀ p ∈ P, 2 < p) (hS : S ⊆ P) :
    rosserDensityProduct (P \ S) * (1 - rosserDensityProduct S)
    ≤ ∑ p ∈ S, phiWeight p * rosserDensityProduct (P.filter (· < p)) := by
  rw [← sum_earlier, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (phiWeight_bounds (hP p (hS hp))).1
  have hd : Disjoint (P \ S) (S.filter (· < p)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_filter.mp h₂).1
  change rosserDensityProduct (P \ S) * rosserDensityProduct (S.filter (· < p)) ≤ _
  unfold rosserDensityProduct
  rw [← prod_union hd]
  refine density_le ?_ ?_
  · intro q hq
    exact hP q ((mem_union.mp hq).elim (fun h => (mem_sdiff.mp h).1)
      (fun h => hS (mem_filter.mp h).1))
  · intro q hq
    obtain ⟨hq,hlt⟩ := mem_filter.mp hq
    by_cases h : q ∈ S
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨h,hlt⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hq,h⟩))

private lemma strip_lt {N K i j p q : ℕ} {v : ℝ} (hN : 1 ≤ N) (hv : 0 < v)
    (hi : 0 < i) (hij : i < j) (hp : p ∈ strip N K j v) (hq : q ∈ strip N K i v) :
    p < q := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : (i:ℝ) ≤ ((j-1:ℕ) : ℝ) := by exact_mod_cast (show i ≤ j-1 by omega)
  have hh := Real.rpow_le_rpow_of_exponent_le hn
    (div_le_div_of_nonneg_left (show 0 ≤ v*K by positivity)
      (show 0 < (i:ℝ) by positivity) he)
  have h := ((mem_strip.mp hp).2.2.2.2.trans_le hh).trans (mem_strip.mp hq).2.2.2.1
  exact_mod_cast h

private lemma strip_step {P S : Finset ℕ} {i : ℕ} {ε : ℝ}
    (hP : ∀ p ∈ P, 2 < p) (hS : S ⊆ P) (hε : 0 < ε)
    (hprod : rosserDensityProduct S ≤ ((i:ℝ)+ε)/((i:ℝ)+1+ε)) :
    rosserDensityProduct P / ((i:ℝ)+ε) ≤
      rosserDensityProduct (P \ S) / ((i:ℝ)+1+ε) := by
  have hnn : 0 ≤ rosserDensityProduct (P \ S) :=
    rosserDensityProduct_nonneg _ fun p hp => hP p (mem_sdiff.mp hp).1
  have he : rosserDensityProduct (P \ S) * rosserDensityProduct S = rosserDensityProduct P :=
    prod_sdiff hS
  rw [← he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hprod) hnn

private lemma strip_telescope {N K j : ℕ} {v ε : ℝ} (hN : 1 ≤ N) (hv : 0 < v)
    (hε : 0 < ε) (hj : j ≤ 8*K)
    (hprod : ∀ k ∈ Icc K (8*K), rosserDensityProduct (strip N K (k+1) v) ≤
      ((k:ℝ)+ε)/((k:ℝ)+1+ε))
    (m i : ℕ) (he : j = i+m+1) (hi : K ≤ i)
    (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p)
    (hS : ∀ k ∈ Ioc i (8*K), strip N K k v ⊆ P) :
    rosserDensityProduct P / ((i:ℝ)+ε) ≤
    ∑ p ∈ strip N K j v, phiWeight p * rosserDensityProduct (P.filter (· < p)) := by
  induction m generalizing i P with
  | zero =>
    simp only [Nat.add_zero] at he
    subst j
    have hs := hS (i+1) (mem_Ioc.mpr ⟨by omega,hj⟩)
    have hp := hprod i (mem_Icc.mpr ⟨hi,by omega⟩)
    refine (strip_step hP hs hε hp).trans (le_trans ?_ (strip_sum_aux hP hs))
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (rosserDensityProduct_nonneg _ fun p h =>
      hP p (mem_sdiff.mp h).1)
    rw [le_sub_iff_add_le]
    refine (add_le_add le_rfl hp).trans ?_
    rw [← add_div,div_le_one (by positivity)]
    linarith
  | succ m ih =>
    let S := strip N K (i+1) v
    have hs : S ⊆ P := hS (i+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
    have hp := hprod i (mem_Icc.mpr ⟨hi,by omega⟩)
    have hsub : ∀ k ∈ Ioc (i+1) (8*K), strip N K k v ⊆ P \ S := by
      intro k hk p hpk
      obtain ⟨hki,hk'⟩ := mem_Ioc.mp hk
      refine mem_sdiff.mpr ⟨hS k (mem_Ioc.mpr ⟨by omega,hk'⟩) hpk, ?_⟩
      exact fun he' => lt_irrefl p (strip_lt hN hv (by omega) hki hpk he')
    have hrec := ih (i+1) (by omega) (by omega) (P \ S)
      (fun p h => hP p (mem_sdiff.mp h).1) hsub
    rw [Nat.cast_add, Nat.cast_one] at hrec
    refine (strip_step hP hs hε hp).trans (hrec.trans_eq ?_)
    refine sum_congr rfl fun p hp' => ?_
    have heq : ((P \ S).filter (· < p)) = P.filter (· < p) := by
      ext q
      simp only [mem_filter,Finset.mem_sdiff]
      refine ⟨fun h => ⟨h.1.1,h.2⟩, fun ⟨hq,hqp⟩ => ⟨⟨hq,?_⟩,hqp⟩⟩
      exact fun h => hqp.not_ge (strip_lt hN hv (show 0 < i+1 by omega)
        (by omega) hp' h).le
    rw [heq]

theorem strip_bound (K : ℕ) (hK : 0 < K) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, δ ≤ v → ∀ i ∈ Icc K (8*K), ∀ j ∈ Ioc i (8*K),
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
      (∀ k ∈ Ioc i (8*K), strip N K k v ⊆ P) →
      (1-ε)/(i:ℝ)*rosserDensityProduct P ≤
        ∑ p ∈ strip N K j v, (1/((p:ℝ)-1))*rosserDensityProduct (P.filter (· < p)) := by
  have hd : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Icc K (8*K), ∀ v : ℝ, δ ≤ v →
      rosserDensityProduct (strip N K (i+1) v) ≤ ((i:ℝ)+ε)/((i:ℝ)+1+ε) :=
    (eventually_all_finset _).mpr fun i hi =>
      strip_density K i hK (hK.trans_le (mem_Icc.mp hi).1) hδ hε
  filter_upwards [hd,eventually_ge_atTop 1] with N hprod hN v hv i hi j hj P hP hS
  have hip := hK.trans_le (mem_Icc.mp hi).1
  obtain ⟨hij,hj⟩ := mem_Ioc.mp hj
  have hp : ∀ p ∈ P, 2 < p := fun p h => (hP p h).2
  refine le_trans ?_ (strip_telescope hN (hδ.trans_le hv) hε hj
    (fun k hk => hprod k hk v hv) (j-i-1) i (by omega) (mem_Icc.mp hi).1 P hp hS)
  rw [div_eq_mul_one_div (rosserDensityProduct P),mul_comm (rosserDensityProduct P)]
  refine mul_le_mul_of_nonneg_right ?_ (rosserDensityProduct_nonneg _ hp)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hip
  nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h1)]

end Wang2.Reverse
