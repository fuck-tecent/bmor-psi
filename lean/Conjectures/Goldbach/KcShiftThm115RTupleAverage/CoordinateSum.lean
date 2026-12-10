import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SimultaneousPrimes

open Finset

namespace KcShiftTuple

noncomputable def crossWeight {n : ℕ} (j : Fin (n+1)) (b : Fin n → ℕ)
    (f g : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∏ i : Fin n, if j.succAbove i < j then g (b i) q else f (b i) q

private theorem telescoping_product {n : ℕ} (a : Fin (n+1) → ℕ) (f g : ℕ → ℕ → ℝ) (q : ℕ) :
    (∏ i, f (a i) q)-(∏ i, g (a i) q) =
      ∑ j, crossWeight j (j.removeNth a) f g q*(f (a j) q - g (a j) q) := by
  let mix := fun m : ℕ => ∏ i : Fin (n+1), if i.val < m then g (a i) q else f (a i) q
  have h₀ : mix 0 = ∏ i, f (a i) q := by simp [mix]
  have hn : mix (n+1) = ∏ i, g (a i) q := by
    apply prod_congr rfl; intro i _; simp only [i.isLt,↓reduceIte]
  rw [←h₀,←hn,←sum_range_sub' mix,←Fin.sum_univ_eq_sum_range (fun j => mix j-mix (j+1))]
  apply sum_congr rfl
  intro j _
  have hleft : mix j = f (a j) q*crossWeight j (j.removeNth a) f g q := by
    unfold mix
    rw [Fin.prod_univ_succAbove _ j]
    simp [crossWeight,Fin.removeNth]
  have hright : mix (j.val+1) = g (a j) q*crossWeight j (j.removeNth a) f g q := by
    unfold mix
    rw [Fin.prod_univ_succAbove _ j]
    simp only [Nat.lt_succ_self,↓reduceIte,crossWeight,Fin.removeNth]
    congr 1
    apply prod_congr rfl
    intro i _
    have hn := Fin.val_ne_of_ne (j.succAbove_ne i)
    have he : (j.succAbove i).val < j.val+1 ↔ j.succAbove i < j := by
      change _ ↔ (j.succAbove i).val < j.val; omega
    simp only [he]
  rw [hleft,hright]; ring

private theorem sum_by_coordinate {n : ℕ} (D : Finset ℕ) (j : Fin (n+1))
    (F : (Fin (n+1) → ℕ) → ℝ) :
    (∑ a ∈ Fintype.piFinset (fun _ : Fin (n+1) => D), F a) =
    ∑ b ∈ Fintype.piFinset (fun _ : Fin n => D), ∑ t ∈ D, F (j.insertNth t b) := by
  classical
  have h := filter_piFinset_eq_map_insertNthEquiv (p := j) (fun _ : Fin (n+1) => D)
    (fun _ : Fin n → ℕ => True)
  simp at h
  rw [h,sum_map,sum_product,sum_comm]
  rfl

/-- The signed coordinate replacement of §15.5, over the distinct tuples.
The individual bound is needed only on the injective complementary tuple. -/
theorem tuple_replacement {n : ℕ} (D P : Finset ℕ) (ρ : ℕ → ℝ) (f g : ℕ → ℕ → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcol : ∀ j : Fin (n+1), ∀ b ∈ Fintype.piFinset (fun _ : Fin n => D), Function.Injective b →
      ∀ u : ℕ → ℝ, (∀ t ∈ D, |u t| ≤ 1) →
      |∑ q ∈ P, ρ q*crossWeight j b f g q*(∑ t ∈ D, u t*(f t q-g t q))| ≤ ε) :
    let T := (Fintype.piFinset (fun _ : Fin (n+1) => D)).filter Function.Injective
    (∑ a ∈ T, |∑ q ∈ P, ρ q*((∏ i, f (a i) q)-(∏ i, g (a i) q))|) ≤
      (n+1:ℕ)*(D.card:ℝ)^n*ε := by
  classical
  intro T
  let A := Fintype.piFinset (fun _ : Fin (n+1) => D)
  let B := Fintype.piFinset (fun _ : Fin n => D)
  let d := fun a : Fin (n+1) → ℕ => ∑ q ∈ P, ρ q*((∏ i, f (a i) q)-(∏ i, g (a i) q))
  let s := fun a : Fin (n+1) → ℕ => if Function.Injective a then (if 0 ≤ d a then (1:ℝ) else -1) else 0
  have hs (a : Fin (n+1) → ℕ) : |s a| ≤ 1 := by dsimp [s]; split_ifs <;> norm_num
  have he : (∑ a ∈ T, |d a|) = ∑ a ∈ A, s a*d a := by
    rw [show T = A.filter Function.Injective from rfl,sum_filter]
    apply sum_congr rfl
    intro a _
    dsimp only [s]
    split_ifs with hi hv <;> simp_all [abs_of_nonneg,abs_of_neg]
  let col := fun (j : Fin (n+1)) (a : Fin (n+1) → ℕ) =>
    ∑ q ∈ P, ρ q*crossWeight j (j.removeNth a) f g q*(s a*(f (a j) q-g (a j) q))
  have htel (a) : s a*d a = ∑ j, col j a := by
    simp only [d,telescoping_product,mul_sum,col]
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl; intros; ring
  have hbound (j : Fin (n+1)) (b : Fin n → ℕ) (hb : b ∈ B) :
      (∑ t ∈ D, col j (j.insertNth t b)) ≤ ε := by
    let u := fun t => s (j.insertNth t b)
    have eqn : (∑ t ∈ D, col j (j.insertNth t b)) =
        ∑ q ∈ P, ρ q*crossWeight j b f g q*(∑ t ∈ D, u t*(f t q-g t q)) := by
      dsimp only [col,u]
      rw [sum_comm]; apply sum_congr rfl; intro q _
      simp only [Fin.removeNth_insertNth,Fin.insertNth_apply_same,mul_sum]
    rw [eqn]
    by_cases hi : Function.Injective b
    · exact (le_abs_self _).trans (hcol j b hb hi u (fun t _ => hs _))
    · have hz (t : ℕ) : u t = 0 := by
        have hni : ¬ Function.Injective (j.insertNth (α := fun _ => ℕ) t b) := by
          intro hk; apply hi
          intro x y heq
          have hh : j.succAbove x = j.succAbove y := hk (by simpa only [Fin.insertNth_apply_succAbove] using heq)
          exact Fin.succAbove_right_injective hh
        simp [u,s,hni]
      simpa [hz] using hε
  change (∑ a ∈ T, |d a|) ≤ _
  rw [he]
  simp_rw [htel]
  rw [sum_comm]
  calc _ ≤ ∑ j : Fin (n+1), ∑ _ ∈ B, ε := by
           apply sum_le_sum; intro j _
           change (∑ a ∈ Fintype.piFinset (fun _ : Fin (n+1) => D), col j a) ≤ _
           rw [sum_by_coordinate D j]; exact sum_le_sum (hbound j)
       _ = _ := by simp [B,Fintype.card_piFinset]; ring


/-- The second moment of a coordinate product uses the count of the prime
coordinates only. The remaining coordinates may be any weights bounded by G. -/
theorem coordinate_second_moment (n : ℕ) {N : ℤ} (hN : N ≠ 0) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in Filter.atTop,
    let L := Real.log Q
    let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
    ∀ (j : Fin (n+1)) (b : Fin n → ℕ), Function.Injective b →
      (∀ i, 0 < b i ∧ (b i:ℝ) ≤ L^b₀) →
      ∀ (f g : ℕ → ℕ → ℝ) (G : ℝ), 1 ≤ G →
      (∀ i, ∀ q ∈ S, |g (b i) q| ≤ G ∧ |f (b i) q| ≤ 2*L ∧
        (f (b i) q ≠ 0 → Nat.Prime (((b i:ℤ)*q+N).toNat))) →
      (∀ q ∈ S, |crossWeight j b f g q| ≤ G^n*(2*L)^n) ∧
      (∑ q ∈ S, (crossWeight j b f g q)^2)/Q ≤ K*G^(2*n)*(L^n/L)*Real.log L := by
  classical
  choose A hA hcount using fun (s : Finset (Fin n)) => simultaneous_prime_count s.card hN hb₀
  let M := ∑ s : Finset (Fin n), A s
  have hM (s : Finset (Fin n)) : A s ≤ M := single_le_sum (fun t _ => (hA t).le) (mem_univ s)
  have hM0 : 0 < M := (hA ∅).trans_le (hM ∅)
  refine ⟨M*(2:ℝ)^(2*n),by positivity,?_⟩
  filter_upwards [Filter.eventually_all.mpr hcount,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1), Filter.eventually_gt_atTop (0:ℝ)]
    with Q hcount hL hQ
  intro L S j b hi hb f g G hG hfg
  let s := univ.filter (fun i : Fin n => ¬j.succAbove i < j)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  let a := fun i : Fin s.card => b (e i)
  let T := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter fun q : ℕ => q.Prime ∧ ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat)
  have hc : (T.card:ℝ) ≤ A s*Q/L^(s.card+1)*Real.log L :=
    hcount s a (hi.comp (Subtype.val_injective.comp e.injective)) (fun i => hb _)
  have hsn : s.card ≤ n := (card_le_card (subset_univ s)).trans_eq (by simp)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have htwo : 1 ≤ 2*L := by linarith
  have point (q : ℕ) (hq : q ∈ S) : |crossWeight j b f g q| ≤ G^n*(2*L)^s.card := by
    rw [crossWeight,abs_prod]
    calc _ ≤ ∏ i : Fin n, (G*(if i ∈ s then 2*L else 1)) := by
            apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
            intro i _
            by_cases hh : j.succAbove i < j
            · have hs : i ∉ s := fun h => (mem_filter.mp h).2 hh
              simpa only [hh,hs,↓reduceIte,mul_one] using (hfg i q hq).1
            · have hs : i ∈ s := mem_filter.mpr ⟨mem_univ _,hh⟩
              simpa only [hh,hs,↓reduceIte] using ((hfg i q hq).2.1.trans (le_mul_of_one_le_left (by linarith) hG))
         _ = _ := by rw [prod_mul_distrib,←prod_filter]; simp
  have zero (q : ℕ) (hq : q ∈ S) (h : q ∉ T) : crossWeight j b f g q = 0 := by
    by_contra hn
    apply h; obtain ⟨hqi,hqp⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqi,hqp,?_⟩
    intro i
    apply (hfg (e i) q hq).2.2
    intro hz; apply hn
    unfold crossWeight
    apply prod_eq_zero (mem_univ (e i).val)
    have hh := (mem_filter.mp (e i).property).2
    simp [hh,hz]
  refine ⟨fun q hq => (point q hq).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htwo hsn) (pow_nonneg hG0 _)),?_⟩
  have hsub : T ⊆ S := fun q h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hsum : (∑ q ∈ S, (crossWeight j b f g q)^2) ≤ (T.card:ℝ)*(G^n*(2*L)^s.card)^2 := by
    rw [←sum_subset hsub (fun q hq h => by rw [zero q hq h]; norm_num)]
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum; intro q hq
    simpa using pow_le_pow_left₀ (abs_nonneg _) (point q (hsub hq)) 2
  apply (div_le_iff₀ hQ).mpr
  have hh := hsum.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have halg (m : ℕ) : (A s*Q/L^(m+1)*Real.log L)*(G^n*(2*L)^m)^2 =
      A s*(2:ℝ)^(2*m)*G^(2*n)*(L^m/L)*Real.log L*Q := by
    rw [mul_pow (2:ℝ),pow_succ,show 2*m=m*2 by omega,show 2*n=n*2 by omega,pow_mul,pow_mul]
    field_simp [hL0.ne']
  rw [halg] at hh
  apply hh.trans
  gcongr
  · exact hM s
  · norm_num

end KcShiftTuple
