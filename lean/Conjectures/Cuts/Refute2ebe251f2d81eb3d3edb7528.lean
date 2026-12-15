import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.PrimeTuple
import Mathlib
namespace Band
open Finset Filter
def scale (m : ℕ) := 2^(10*m)
theorem hasShifts : ∃ S : Finset ℤ, S = Icc (-36) 36 := ⟨_,rfl⟩
noncomputable def shifts := Classical.choose hasShifts
lemma shifts_eq : shifts = Icc (-36) 36 := Classical.choose_spec hasShifts
def hits (m : ℕ) (H : Finset ℤ) :=
  (range (4*scale m)).filter fun i : ℕ => i < 2^m+37 ∨ ∀ j ∈ H, ((i:ℤ)+j).toNat.Prime

lemma small : ∀ᶠ m : ℕ in atTop, ((2^m+37:ℕ):ℝ)*(m:ℝ)^4 ≤ scale m := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1:ℝ)<512 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ)<1/38 by norm_num))] with m hm
  have h1 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have h2 : (m:ℝ)^4 / 512^m < 1/38 := hm
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h2
  unfold scale
  push_cast
  rw [pow_mul, show (2:ℝ)^10 = 2*512 by norm_num, mul_pow]
  calc
    _ ≤ (2^m*38)*(m:ℝ)^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def disc := Nat.factorial 72
noncomputable def loss : ℝ :=
  (∏ p ∈ disc.primeFactors.filter (fun p => ¬ p ∣ 1), (1 + 2 / (p:ℝ))) ^ 4

lemma sieve : ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
    ∀ H : Finset ℤ, H ⊆ shifts → H.card ≤ 4 →
      ((hits m H).card:ℝ)*(m:ℝ)^H.card ≤ K * scale m := by
  obtain ⟨C,hC,h⟩ := GBLin.tuple_sieve
  have hl : 0 ≤ loss := by unfold loss; positivity
  refine ⟨1+C*loss, by have : 0 < C := (by linarith); positivity, ?_⟩
  have ht : Tendsto scale atTop atTop := by
    unfold scale
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [small, ht.eventually (h 1 (by norm_num)), eventually_ge_atTop 1] with m hm hs hm1
  intro H hH hc
  let N := scale m
  have hn : (0:ℝ) < N := by unfold N scale; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hlog : (m:ℝ) ≤ Real.log N := by
    unfold N scale
    push_cast
    rw [Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have hp : (N:ℝ)^(1/10:ℝ) = 2^m := by
    unfold N scale
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num)]
    push_cast
    rw [show 10*(m:ℝ)*(1/10) = m by ring, Real.rpow_natCast]
  let s := fun z : ℤ => if z.toNat.Prime ∧ 2^m < z.toNat then (m:ℝ) else 0
  have hs0 : ∀ z, 0 ≤ s z := by intro z; unfold s; split <;> positivity
  have hs1 : ∀ z, s z ≠ 0 → z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
      s z ≤ ((Nat.totient 1:ℝ) / (1:ℕ)) * Real.log N := by
    intro z
    unfold s
    split
    · rename_i ha
      exact fun _ => ⟨ha.1, by rw [hp]; exact_mod_cast ha.2, by simpa using hlog⟩
    · simp
  have hd : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → (i-j).natAbs ∣ disc := by
    intro i hi j hj hij
    have hu := mem_Icc.mp (shifts_eq ▸ hH hi : i ∈ Icc (-36 : ℤ) 36)
    have hv := mem_Icc.mp (shifts_eq ▸ hH hj : j ∈ Icc (-36 : ℤ) 36)
    exact Nat.dvd_factorial (by omega) (by omega)
  have hu := hs s hs0 hs1 H hc disc (Nat.factorial_pos _) hd 0 (4*N) (by simp [N])
  let f := fun i : ℕ => ∏ j ∈ H, s ((i:ℤ)+j)
  have hf : ∀ i, 0 ≤ f i := fun i => prod_nonneg fun _ _ => hs0 _
  have hv : ∑ i ∈ range (4*N), f i ≤ C*loss*N := by
    have hw : 1/(N:ℝ) * (∑ i ∈ range (4*N), f i) ≤ C*loss := by
      simpa [f, N, loss] using hu
    rwa [one_div, inv_mul_eq_div, div_le_iff₀ hn] at hw
  let T := (hits m H).filter fun i => i < 2^m+37
  have ht' : T.card ≤ 2^m+37 := by
    rw [← card_range (2^m+37)]
    exact card_le_card fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have hb : (T.card:ℝ)*(m:ℝ)^H.card ≤ N :=
    le_trans (mul_le_mul (by exact_mod_cast ht') (pow_le_pow_right₀ hm' hc)
      (by positivity) (by positivity)) hm
  calc
    _ = ∑ _i ∈ hits m H, (m:ℝ)^H.card := by simp
    _ ≤ ∑ i ∈ hits m H, ((if i < 2^m+37 then (m:ℝ)^H.card else 0) + f i) := by
      apply sum_le_sum
      intro i hi
      split
      · exact le_add_of_nonneg_right (hf i)
      · rename_i hi'
        rw [zero_add, ← prod_const]
        apply le_of_eq
        apply prod_congr rfl
        intro j hj
        have hj' := mem_Icc.mp (shifts_eq ▸ hH hj : j ∈ Icc (-36 : ℤ) 36)
        rw [show s ((i:ℤ)+j) = m from if_pos ⟨(mem_filter.mp hi).2.resolve_left hi' j hj, by omega⟩]
    _ ≤ (N:ℝ) + C*loss*N := by
      rw [sum_add_distrib, ← sum_filter]
      apply add_le_add
      · simpa [T] using hb
      · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hf i)).trans hv
    _ = _ := by unfold N; ring

noncomputable def patterns := (shifts.powerset ×ˢ shifts.powerset).filter
  fun p => p.1.card + p.2.card = 4
noncomputable def pool (m : ℕ) := patterns.biUnion fun p => hits m p.1 ×ˢ hits m p.2

lemma upper : ∃ A : ℝ, ∀ᶠ m : ℕ in atTop,
    ((pool m).card:ℝ)*(m:ℝ)^4 ≤ A * (scale m:ℝ)^2 := by
  obtain ⟨K,hK,hs⟩ := sieve
  refine ⟨patterns.card*K^2, ?_⟩
  filter_upwards [hs] with m hm
  let f := fun p : Finset ℤ × Finset ℤ => hits m p.1 ×ˢ hits m p.2
  have hh : (pool m).card ≤ ∑ p ∈ patterns, (f p).card := card_biUnion_le
  calc
    _ ≤ (∑ p ∈ patterns, ((f p).card:ℝ))*(m:ℝ)^4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ ≤ ∑ _p ∈ patterns, (K*scale m)^2 := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      unfold patterns at hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      obtain ⟨hc,hd⟩ := mem_product.mp ha
      have h1 := hm _ (mem_powerset.mp hc) (by omega)
      have h2 := hm _ (mem_powerset.mp hd) (by omega)
      unfold f
      rw [card_product, Nat.cast_mul, ← hb, pow_add, mul_mul_mul_comm, sq]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Band
namespace Band
open Finset Filter
def r (h : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 6 ≤ i then min 2500 (999999 / (3049 - (1000*h (i-6) + r h (i-6))) + 1) else 1
termination_by i

lemma rb (h : ℕ → ℕ) (i : ℕ) : 0 < r h i ∧ r h i ≤ 2500 := by
  rw [r]
  split
  · exact ⟨lt_min (by norm_num) (Nat.succ_pos _), min_le_left _ _⟩
  · norm_num

lemma step (h : ℕ → ℕ) (i a p q : ℕ) (hi : 6 ≤ i)
    (ha : h (i-6) = a) (hp : r h (i-6) ≤ p)
    (hq : 1000000 + q * (1000*a+p) ≤ q*3049) : r h i ≤ q := by
  rw [r, if_pos hi, ha]
  apply le_trans (min_le_right _ _)
  apply Nat.succ_le_of_lt
  have hd : 1000*a+p < 3049 := by
    by_contra! hn
    have := Nat.mul_le_mul_left q hn
    omega
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left q (show 1000*a+r h (i-6) ≤ 1000*a+p by omega)
  omega

def mass (h : ℕ → ℕ) (i k : ℕ) := ∑ j ∈ range k, h (i-6*j)
lemma ms (h : ℕ → ℕ) (i k : ℕ) : mass h i (k+1) = h i + mass h (i-6) k := by
  unfold mass
  rw [sum_range_succ', add_comm]
  simp [Nat.mul_succ, Nat.sub_sub, add_comm]

lemma b10 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 6 ≤ i)
    (hm : mass h (i-6) 1 ≤ 0) : r h i ≤ 1822 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 := by omega
  rcases e with e
  · exact step h i 0 2500 1822 (by omega) e (rb h _).2 (by norm_num)
lemma b20 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 12 ≤ i)
    (hm : mass h (i-6) 2 ≤ 0) : r h i ≤ 815 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 := by omega
  rcases e with e
  · exact step h i 0 1822 815 (by omega) e (b10 h hh _ (by omega) (by omega)) (by norm_num)
lemma b30 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 18 ≤ i)
    (hm : mass h (i-6) 3 ≤ 0) : r h i ≤ 448 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 := by omega
  rcases e with e
  · exact step h i 0 815 448 (by omega) e (b20 h hh _ (by omega) (by omega)) (by norm_num)
lemma b31 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 18 ≤ i)
    (hm : mass h (i-6) 3 ≤ 1) : r h i ≤ 1822 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 ∨ h (i-6) = 1 := by omega
  rcases e with e | e
  · exact step h i 0 2500 1822 (by omega) e (rb h _).2 (by norm_num)
  · exact step h i 1 815 1822 (by omega) e (b20 h hh _ (by omega) (by omega)) (by norm_num)
lemma b40 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 24 ≤ i)
    (hm : mass h (i-6) 4 ≤ 0) : r h i ≤ 385 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 := by omega
  rcases e with e
  · exact step h i 0 448 385 (by omega) e (b30 h hh _ (by omega) (by omega)) (by norm_num)
lemma b41 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 24 ≤ i)
    (hm : mass h (i-6) 4 ≤ 1) : r h i ≤ 815 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 ∨ h (i-6) = 1 := by omega
  rcases e with e | e
  · exact step h i 0 1822 815 (by omega) e (b31 h hh _ (by omega) (by omega)) (by norm_num)
  · exact step h i 1 448 815 (by omega) e (b30 h hh _ (by omega) (by omega)) (by norm_num)
lemma b50 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 30 ≤ i)
    (hm : mass h (i-6) 5 ≤ 0) : r h i ≤ 376 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 := by omega
  rcases e with e
  · exact step h i 0 385 376 (by omega) e (b40 h hh _ (by omega) (by omega)) (by norm_num)
lemma b51 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 30 ≤ i)
    (hm : mass h (i-6) 5 ≤ 1) : r h i ≤ 601 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 ∨ h (i-6) = 1 := by omega
  rcases e with e | e
  · exact step h i 0 815 601 (by omega) e (b41 h hh _ (by omega) (by omega)) (by norm_num)
  · exact step h i 1 385 601 (by omega) e (b40 h hh _ (by omega) (by omega)) (by norm_num)
lemma b52 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 30 ≤ i)
    (hm : mass h (i-6) 5 ≤ 2) : r h i ≤ 1822 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 ∨ h (i-6) = 1 ∨ h (i-6) = 2 := by omega
  rcases e with e | e | e
  · exact step h i 0 2500 1822 (by omega) e (rb h _).2 (by norm_num)
  · exact step h i 1 815 1822 (by omega) e (b41 h hh _ (by omega) (by omega)) (by norm_num)
  · exact step h i 2 385 1822 (by omega) e (b40 h hh _ (by omega) (by omega)) (by norm_num)
lemma b60 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 36 ≤ i)
    (hm : mass h (i-6) 6 ≤ 0) : r h i ≤ 375 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 := by omega
  rcases e with e
  · exact step h i 0 376 375 (by omega) e (b50 h hh _ (by omega) (by omega)) (by norm_num)
lemma b61 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 36 ≤ i)
    (hm : mass h (i-6) 6 ≤ 1) : r h i ≤ 598 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 ∨ h (i-6) = 1 := by omega
  rcases e with e | e
  · exact step h i 0 601 598 (by omega) e (b51 h hh _ (by omega) (by omega)) (by norm_num)
  · exact step h i 1 376 598 (by omega) e (b50 h hh _ (by omega) (by omega)) (by norm_num)
lemma b62 (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 36 ≤ i)
    (hm : mass h (i-6) 6 ≤ 2) : r h i ≤ 1486 := by
  rw [ms] at hm
  have hh' := hh (i-6)
  have e : h (i-6) = 0 ∨ h (i-6) = 1 ∨ h (i-6) = 2 := by omega
  rcases e with e | e | e
  · exact step h i 0 1822 1486 (by omega) e (b52 h hh _ (by omega) (by omega)) (by norm_num)
  · exact step h i 1 601 1486 (by omega) e (b51 h hh _ (by omega) (by omega)) (by norm_num)
  · exact step h i 2 376 1486 (by omega) e (b50 h hh _ (by omega) (by omega)) (by norm_num)
lemma safe (h : ℕ → ℕ) (hh : ∀ j, h j ≤ 2) (i : ℕ) (hi : 36 ≤ i)
    (hm : mass h i 7 ≤ 3) : 1000*h i+r h i ≤ 2649 := by
  rw [ms] at hm
  have := hh i
  by_cases h0 : h i = 0
  · have := (rb h i).2
    omega
  by_cases h1 : h i = 1
  · have := b62 h hh i hi (by omega)
    omega
  have := b61 h hh i hi (by omega)
  omega

lemma pivot (h : ℕ → ℕ) (i : ℕ) (hs : 1000*h i+r h i ≤ 2649) :
    (r h i : ℚ)/1000 + 1000/(r h (i+6) : ℚ) + h i ≤ 3049/1000 := by
  have he : 1000000 ≤ r h (i+6) * (3049 - (1000*h i+r h i)) := by
    rw [r, if_pos (by omega), Nat.add_sub_cancel]
    have hd : 400 ≤ 3049 - (1000*h i+r h i) := by omega
    rw [min_mul]
    apply le_min
    · omega
    · exact Nat.div_lt_iff_lt_mul (by omega) |>.mp (Nat.lt_succ_self _)
  rw [Nat.mul_sub] at he
  have he' : 1000000 + r h (i+6) * (1000*h i+r h i) ≤ r h (i+6)*3049 := by omega
  have hc : (1000000:ℚ) + r h (i+6) * (1000*(h i:ℚ)+r h i) ≤ (r h (i+6):ℚ)*3049 := by
    exact_mod_cast he'
  have hp : (0:ℚ) < r h (i+6) := by exact_mod_cast (rb h _).1
  field_simp
  linarith only [hc]

lemma edge (a b u : ℚ) (hu : 0 < u) :
    (b-a)^2 ≤ (1+1000/u)*a^2 + (1+u/1000)*b^2 := by
  field_simp
  nlinarith only [sq_nonneg (1000*a+u*b)]

def bad (n : ℕ) (h : ℕ → ℕ) := (range n).filter fun i => i < 36 ∨ 4 ≤ mass h i 7

lemma energy (n : ℕ) (hn : 6 ≤ n) (h : ℕ → ℕ) (hh : ∀ i, h i ≤ 2)
    (x : ℕ → ℚ) (hx : ∀ i ∈ bad n h, x i = 0) :
    (∑ i ∈ range (n-6), (x (i+6)-x i)^2) + ∑ i ∈ range n, (h i:ℚ)*(x i)^2 ≤
      5049/1000 * ∑ i ∈ range n, (x i)^2 := by
  let f := fun i => (1+1000/(r h (i+6):ℚ))*(x i)^2
  let g := fun i => (1+(r h i:ℚ)/1000)*(x i)^2
  have ha : ∑ i ∈ range (n-6), (x (i+6)-x i)^2 ≤
      (∑ i ∈ range (n-6), f i) + ∑ i ∈ range (n-6), g (i+6) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => edge _ _ _ (by exact_mod_cast (rb h (i+6)).1)
  have hb : ∑ i ∈ range (n-6), f i ≤ ∑ i ∈ range n, f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by unfold f; positivity
  have hc : ∑ i ∈ range (n-6), g (i+6) ≤ ∑ i ∈ range n, g i := by
    have e := sum_range_add g 6 (n-6)
    rw [Nat.add_sub_of_le hn] at e
    rw [e]
    simp_rw [Nat.add_comm 6]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => by unfold g; positivity)
  refine le_trans (add_le_add (ha.trans (add_le_add hb hc)) (le_refl _)) ?_
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  unfold f g
  by_cases hb' : i ∈ bad n h
  · simp [hx i hb']
  have hs : ¬ (i < 36 ∨ 4 ≤ mass h i 7) := fun e => hb' (mem_filter.mpr ⟨hi,e⟩)
  linarith only [mul_le_mul_of_nonneg_right (pivot h i (safe h hh i (by omega) (by omega))) (sq_nonneg (x i))]

lemma dimension (n t : ℕ) (hn : 6 ≤ n) (h : ℕ → ℕ) (hh : ∀ i, h i ≤ 2)
    (W : ℕ → ℕ → ℚ)
    (hw : ∀ a : ℕ → ℚ, (∃ j < t, a j ≠ 0) →
          let x := fun i : ℕ => ∑ j ∈ range t, a j*W j i
          let B := ∑ i ∈ range n, (x i)^2
          let E := (∑ i ∈ range (n-6), (x (i+6)-x i)^2) +
            ∑ i ∈ range n, (h i:ℚ)*(x i)^2
          0 < B ∧ 101*B ≤ 20*E) : t ≤ (bad n h).card := by
  classical
  let F : (Fin t → ℚ) →ₗ[ℚ] (↥(bad n h) → ℚ) :=
    { toFun := fun a i => ∑ j : Fin t, a j * W j i
      map_add' := by intros; ext; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum, mul_assoc] }
  by_contra! hlt
  have hd : Module.finrank ℚ (↥(bad n h) → ℚ) < Module.finrank ℚ (Fin t → ℚ) := by
    simpa using hlt
  obtain ⟨a, ha, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hd)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp he
  let b := fun i => if hi : i < t then a ⟨i,hi⟩ else 0
  have hb := hw b ⟨j,j.isLt,by simpa [b] using hj⟩
  dsimp only at hb
  have hz : ∀ i ∈ bad n h, (∑ j ∈ range t, b j * W j i) = 0 := by
    intro i hi
    rw [Finset.sum_range]
    simpa [b] using (show (∑ j : Fin t, a j * W j i) = 0 from
      congrFun (LinearMap.mem_ker.mp ha) ⟨i,hi⟩)
  have hu := energy n hn h hh _ hz
  linarith only [hb.1, hb.2, hu]

end Band
namespace Band
open Finset Filter

def primes (n : ℕ) := (Ico 3 n).filter Nat.Prime
def load (n i : ℕ) := (if i ∈ primes n then 1 else 0 : ℕ) +
        (if n-i ∈ primes n then 1 else 0 : ℕ)
noncomputable def loc (i : ℕ) := shifts.filter fun j => ((i:ℤ)+j).toNat.Prime

lemma locate (n i : ℕ) (hi : 36 ≤ i) (hin : i < n) :
    mass (load n) i 7 ≤ (loc i).card + (loc (n-i)).card := by
  let U := (range 7).filter fun j => i-6*j ∈ primes n
  let V := (range 7).filter fun j => n-(i-6*j) ∈ primes n
  have ha : U.card ≤ (loc i).card := by
    apply card_le_card_of_injOn (fun j : ℕ => -6*(j:ℤ))
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have := mem_range.mp hj
      apply mem_filter.mpr
      rw [shifts_eq]
      refine ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      rw [show ((i:ℤ)+ -6*j).toNat = i-6*j by omega]
      exact (mem_filter.mp hp).2
    · intro a _ b _ e
      dsimp at e
      omega
  have hb : V.card ≤ (loc (n-i)).card := by
    apply card_le_card_of_injOn (fun j : ℕ => 6*(j:ℤ))
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have := mem_range.mp hj
      apply mem_filter.mpr
      rw [shifts_eq]
      refine ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      rw [show (((n-i:ℕ):ℤ)+6*j).toNat = n-(i-6*j) by omega]
      exact (mem_filter.mp hp).2
    · intro a _ b _ e
      dsimp at e
      omega
  unfold mass load
  rw [sum_add_distrib]
  simpa only [U,V,card_filter] using Nat.add_le_add ha hb

lemma cover (m n i : ℕ) (hn : n < 4*scale m) (hi : i ∈ bad n (load n)) :
    (i,n-i) ∈ pool m := by
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  have hin := mem_range.mp hi
  have hu : ∃ H : Finset ℤ, H ⊆ shifts ∧ ∃ J : Finset ℤ, J ⊆ shifts ∧
      H.card + J.card = 4 ∧ i ∈ hits m H ∧ n-i ∈ hits m J := by
    rcases lt_or_ge i 36 with h|h
    · obtain ⟨H,hH,he⟩ := exists_subset_card_eq (show 4 ≤ shifts.card by
        simp [shifts_eq, Int.card_Icc])
      refine ⟨H,hH,∅,empty_subset _,by simp [he],mem_filter.mpr ⟨mem_range.mpr (by omega),
        Or.inl (by have := Nat.zero_le (2^m); omega)⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr (by simp)⟩⟩
    have h4 := (hb.resolve_left (by omega)).trans (locate n i h hin)
    obtain ⟨H,hH,he⟩ := exists_subset_card_eq (min_le_left (loc i).card 4)
    obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (show 4-H.card ≤ (loc (n-i)).card by omega)
    refine ⟨H,hH.trans (filter_subset _ _),J,hJ.trans (filter_subset _ _),by omega,
      mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr fun j hmem => (mem_filter.mp (hH hmem)).2⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr fun j hmem => (mem_filter.mp (hJ hmem)).2⟩⟩
  obtain ⟨H,hH,J,hJ,he,h1,h2⟩ := hu
  unfold pool patterns
  exact mem_biUnion.mpr ⟨(H,J),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr hH, mem_powerset.mpr hJ⟩,he⟩, mem_product.mpr ⟨h1,h2⟩⟩

def num (m j : ℕ) := 2*(scale m+j)
def row (m j : ℕ) := bad (num m j) (load (num m j))
lemma total (m : ℕ) : ∑ j ∈ range (scale m), (row m j).card ≤ (pool m).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _j : ℕ, ℕ => (p.2,num m p.1-p.2))
  · rintro ⟨j,i⟩ h
    obtain ⟨hj,hi⟩ := mem_sigma.mp h
    have hj' : j < scale m := mem_range.mp hj
    exact cover m (num m j) i (by unfold num; omega) hi
  · rintro ⟨j,i⟩ h ⟨k,l⟩ g e
    have hi : i < num m j := mem_range.mp (mem_filter.mp (mem_sigma.mp h).2).1
    have hl : l < num m k := mem_range.mp (mem_filter.mp (mem_sigma.mp g).2).1
    simp only [Prod.mk.injEq,num] at e
    unfold num at hi hl
    obtain rfl : i = l := e.1
    obtain rfl : j = k := by omega
    rfl

end Band
open Band Finset Filter
theorem Conjectures.Cuts.Refute2ebe251f2d81eb3d3edb7528 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℕ) +
        (if n-i ∈ P then 1 else 0 : ℕ)
      let I := Finset.range n
      ∃ t : ℕ, n ≤ 2*k^3*t ∧ ∃ W : ℕ → ℕ → ℚ,
        ∀ a : ℕ → ℚ, (∃ j < t, a j ≠ 0) →
          let x := fun i : ℕ => ∑ j ∈ Finset.range t, a j*W j i
          let B := ∑ i ∈ I, (x i)^2
          let E := (∑ i ∈ Finset.range (n-6), (x (i+6)-x i)^2) +
            ∑ i ∈ I, (h i:ℚ)*(x i)^2
          0 < B ∧ 101*B ≤ 20*E) := by

  classical
  intro hall
  obtain ⟨A,hA⟩ := upper
  obtain ⟨m,hu,hm,hbig⟩ := (hA.and ((eventually_ge_atTop 2).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4394*A))))).exists
  have hn : 65536 ≤ scale m := by
    unfold scale
    exact le_trans (show 65536 ≤ 2^16 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hrow : ∀ j ∈ range (scale m), scale m ≤ 4394*m^3*(row m j).card := by
    intro j hj
    have hj' := mem_range.mp hj
    have hn' : 65536 ≤ num m j := by unfold num; omega
    obtain ⟨t,ht,W,hw⟩ := hall (num m j) hn' (even_two_mul _)
    have hh : ∀ i, load (num m j) i ≤ 2 := by
      intro i
      unfold load
      split_ifs <;> omega
    have hd : t ≤ (row m j).card := dimension _ t (by omega) _ hh W hw
    have hpow : num m j ≤ 2^(10*m+2) := by
      rw [pow_add]
      change num m j ≤ scale m * 4
      unfold num
      omega
    have hk := Nat.log_mono_right (b := 2) hpow
    rw [Nat.log_pow (by norm_num)] at hk
    have hk' : Nat.log 2 (num m j)+1 ≤ 13*m := by omega
    refine le_trans (show scale m ≤ num m j by unfold num; omega) (ht.trans ?_)
    apply Nat.mul_le_mul _ hd
    calc
      _ ≤ 2*(13*m)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' _)
      _ = _ := by ring
  have hlo : (scale m)^2 ≤ 4394*m^3*(pool m).card := by
    have hsum := sum_le_sum hrow
    rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at hsum
    rw [sq]
    exact hsum.trans (Nat.mul_le_mul_left _ (total m))
  have hreal : (scale m:ℝ)^2 ≤ 4394*(m:ℝ)^3*((pool m).card:ℝ) := by exact_mod_cast hlo
  have hn' : (0:ℝ) < scale m := by exact_mod_cast (show 0 < scale m by omega)
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hbig (pow_pos hn' 2)))
  calc
    _ ≤ (4394*(m:ℝ)^3*((pool m).card:ℝ))*m := by
      rw [mul_comm (m:ℝ)]
      exact mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = 4394*(((pool m).card:ℝ)*(m:ℝ)^4) := by ring
    _ ≤ 4394*(A*(scale m:ℝ)^2) := mul_le_mul_of_nonneg_left hu (by norm_num)
    _ = _ := by ring
