import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SignedWindow

/-!
Sub1. Exact signed Fourier replacement at the Huxley 131/416 target.
No absolute value inside the dyadic, frequency, or signed χ₄ circle sum.
Arithmetic jump control is one-way: each near point divides a *positive*
integer y near N. The elementary divisor subpower bound is proved here.
A discrete kernel with H=8K³, q=16K³ and h=1/(8K²) gives a signed real
sine polynomial with coefficient −(K−n)/(πKn) for positive frequencies.
At hot cells only two scalar tests per sampled N remain. This is an exact
equivalence, not a proof that the two pointwise sine sums are small.
-/

/- DivisorSubpower -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem small_prime_factor {δ : ℝ} (hd : 0 < δ) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (k:ℝ)+1 ≤ (1+1/((2:ℝ)^δ-1))*((p:ℝ)^k)^δ := by
  let t := (2:ℝ)^δ
  have ht : 1 < t := Real.one_lt_rpow (by norm_num) hd
  have ht0 : 0 < t-1 := by linarith
  have h1 : 1+(k:ℝ)*(t-1) ≤ t^k := by
    simpa only [add_sub_cancel] using one_add_mul_le_pow
      (show -2 ≤ t-1 by linarith) k
  have h2 : (k:ℝ) ≤ t^k/(t-1) := (le_div_iff₀ ht0).mpr (by linarith only [h1])
  have h3 : 1 ≤ t^k := one_le_pow₀ ht.le
  have h4 : t^k ≤ ((p:ℝ)^k)^δ := by
    unfold t
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm _ δ,
      Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hd.le) _
  have h5 : 0 ≤ 1+1/(t-1) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 h5)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith only [h2,h3]

theorem large_prime_factor {δ : ℝ} (hd : 0 < δ) {p : ℕ} (hp : (2:ℝ)^δ⁻¹ ≤ p) (k : ℕ) :
    (k:ℝ)+1 ≤ ((p:ℝ)^k)^δ := by
  have h2 : (2:ℝ) ≤ (p:ℝ)^δ := by
    simpa only [Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 2) hd.ne'] using
      Real.rpow_le_rpow (by positivity) hp hd.le
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm _ δ,
    Real.rpow_mul_natCast (by positivity)]
  exact le_trans (by exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self) :
    (k:ℝ)+1 ≤ (2:ℝ)^k) (pow_le_pow_left₀ (by norm_num) h2 k)

theorem divisor_subpower {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ := by
  let P := ⌈(2:ℝ)^δ⁻¹⌉₊
  let c := 1+1/((2:ℝ)^δ-1)
  have hc : 1 ≤ c := by
    have h0 : 0 < (2:ℝ)^δ-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
    unfold c;exact le_add_of_nonneg_right (by positivity)
  have hc0 : 0 < c := by linarith
  refine ⟨c^P,one_le_pow₀ hc,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n;simp [Real.zero_rpow hd.ne']
  let k := n.factorization
  have hprod (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
      (∏ p ∈ S, ((k p:ℝ)+1)) ≤ c^((S.filter (·<P)).card)*(∏ p ∈ S, (p:ℝ)^(k p))^δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hp2 := (Nat.prime_of_mem_primeFactors (hS (mem_insert_self p S))).two_le
      have h := ih (fun _ hq => hS (mem_insert_of_mem hq))
      have h0 : 0 ≤ ∏ q ∈ S, ((k q:ℝ)+1) := prod_nonneg fun _ _ => by positivity
      have h1 : 0 ≤ ∏ q ∈ S, (q:ℝ)^(k q) := prod_nonneg fun _ _ => by positivity
      rw [prod_insert hp,prod_insert hp,Real.mul_rpow (by positivity) h1,filter_insert]
      by_cases hp' : p < P
      · rw [ite_eq_left hp',card_insert_of_notMem (fun hh => hp (mem_filter.mp hh).1),pow_succ]
        exact (mul_le_mul (small_prime_factor hd hp2 (k p)) h h0
          (by change 0 ≤ c * _; positivity)).trans_eq (by unfold c;ring)
      · rw [ite_eq_right hp']
        have hh : (2:ℝ)^δ⁻¹ ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt hp'))
        exact (mul_le_mul (large_prime_factor hd hh (k p)) h h0 (by positivity)).trans_eq (by ring)
  have hcard : (n.primeFactors.filter (·<P)).card ≤ P := by
    refine (card_le_card (show n.primeFactors.filter (·<P) ⊆ range P from ?_)).trans
      (card_range _).le
    exact fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have he : (∏ p ∈ n.primeFactors, (p:ℝ)^(k p)) = n := by
    unfold k
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hh := hprod n.primeFactors (by exact subset_rfl)
  rw [he] at hh
  rw [Nat.card_divisors hn,Nat.cast_prod]
  push_cast
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hcard) (by positivity))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArithmeticEdge -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem sector_integer (s : Sector) :
    ∃ d c : ℤ, (d:ℝ) = den s ∧ (c:ℝ) = den s*shift s := by
  by_cases h2 : s = 2
  · exact ⟨4,1,by norm_num [den,h2],by norm_num [den,shift,h2]⟩
  by_cases h4 : s = 4
  · exact ⟨4,3,by norm_num [den,h4],by norm_num [den,shift,h4]⟩
  exact ⟨1,0,by norm_num [den,h2,h4],by norm_num [den,shift,h2,h4]⟩

/-- Necessary implication only. For the true nearest integer r, y = m*(d*r-c)
    lies between N/2 and 2N; in particular no divisor of zero is counted. -/
theorem nearest_multiple (s : Sector) {N m : ℕ} (hN : 16 ≤ N)
    (hm : 1 ≤ m) (hcap : m ≤ N.sqrt) :
    ∃ y : ℕ, N ≤ 2*y ∧ y ≤ 2*N ∧ m ∈ y.divisors ∧
      |(N:ℝ)-y| = den s * m * distToInt (arg s N m) := by
  obtain ⟨d,c,hd,hc⟩ := sector_integer s
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd0 : 0 < den s := by linarith
  have hm0 : (0:ℝ) < m := by positivity
  have hmN : 4*m ≤ N := by
    have h2 := (Nat.pow_le_pow_left hcap 2).trans (Nat.sqrt_le' N)
    by_cases h4 : 4 ≤ m
    · exact (Nat.mul_le_mul_right m h4).trans (by simpa only [sq] using h2)
    · omega
  let t : ℤ := d*round (arg s N m) - c
  have he : (N:ℝ)-(m:ℝ)*t = den s * m * (arg s N m - (round (arg s N m):ℝ)) := by
    unfold t
    push_cast
    rw [hd,hc]
    unfold arg hyperbolaPhase
    field_simp
    ring
  have he' : |(N:ℝ)-(m:ℝ)*t| = den s * m * distToInt (arg s N m) := by
    rw [he,abs_mul,abs_of_pos (show 0 < den s * (m:ℝ) by positivity)]
    rfl
  have hδ : |(N:ℝ)-(m:ℝ)*t| ≤ (N:ℝ)/2 := by
    rw [he']
    have h4 : 4*(m:ℝ) ≤ N := by exact_mod_cast hmN
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hd4 hm0.le)
      (distToInt_le_half _) (distToInt_nonneg _) (by positivity)).trans (by linarith)
  have ht0 : (0:ℝ) < t := by
    have hnp : (0:ℝ) < N := by positivity
    exact pos_of_mul_pos_right (by linarith only [hnp,(abs_le.mp hδ).2] :
      (0:ℝ) < (m:ℝ)*t) hm0.le
  have ht : 0 ≤ t := by exact_mod_cast ht0.le
  let y := m*t.toNat
  have hy : (y:ℝ) = (m:ℝ)*t := by
    unfold y
    rw [Nat.cast_mul,← Int.cast_natCast t.toNat,Int.toNat_of_nonneg ht]
  have hlo : N ≤ 2*y := by
    have hh : (N:ℝ) ≤ 2*(y:ℝ) := by linarith only [hy,(abs_le.mp hδ).2]
    exact_mod_cast hh
  have hhi : y ≤ 2*N := by
    have hh : (y:ℝ) ≤ 2*(N:ℝ) := by
      linarith only [hy,(abs_le.mp hδ).1,Nat.cast_nonneg (α:=ℝ) N]
    exact_mod_cast hh
  exact ⟨y,hlo,hhi,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by omega⟩,by rw [hy,he']⟩

def adjacent (N : ℕ) (u : ℝ) : Finset ℕ :=
  Icc (N-⌊u⌋₊) (N+⌊u⌋₊) ∩ Icc 1 (2*N)

theorem adjacent_size (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ((adjacent N u).card:ℝ) ≤ 2*u+1 := by
  have h : (adjacent N u).card ≤ 2*⌊u⌋₊+1 := by
    refine (card_le_card (show adjacent N u ⊆ Icc (N-⌊u⌋₊) (N+⌊u⌋₊) from inter_subset_left)).trans ?_
    rw [Nat.card_Icc];omega
  exact (Nat.cast_le.mpr h).trans (by push_cast; linarith [Nat.floor_le hu])

theorem adjacent_member {N y : ℕ} {u : ℝ} (hl : 1 ≤ y) (hh : y ≤ 2*N)
    (hu : |(N:ℝ)-y| ≤ u) : y ∈ adjacent N u := by
  refine mem_inter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_Icc.mpr ⟨hl,hh⟩⟩
  · by_cases hy : y ≤ N
    · exact Nat.sub_le_iff_le_add'.mpr (by
        have h : N-y ≤ ⌊u⌋₊ := Nat.le_floor (by
          rw [Nat.cast_sub hy];exact (abs_le.mp hu).2)
        omega)
    · omega
  · by_cases hy : N ≤ y
    · have h : y-N ≤ ⌊u⌋₊ := Nat.le_floor (by
        rw [Nat.cast_sub hy];linarith only [(abs_le.mp hu).1])
      omega
    · omega

theorem near_subset_divisors (s : Sector) {N a b : ℕ} {δ : ℝ}
    (hN : 16 ≤ N) (ha : 1 ≤ a) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt) (_hδ : 0 ≤ δ) :
    near (segment s a b) (arg s N) δ ⊆
      (adjacent N (8*(a:ℝ)*δ)).biUnion Nat.divisors := by
  intro m hm
  obtain ⟨h0,h1⟩ := mem_filter.mp hm
  obtain ⟨ham,hmb⟩ := mem_Icc.mp (mem_filter.mp h0).1
  obtain ⟨y,hl,hh,hd,h⟩ := nearest_multiple s hN (ha.trans ham) (hmb.trans hcap)
  refine mem_biUnion.mpr ⟨y,adjacent_member (by omega) hh ?_,hd⟩
  rw [h]
  apply mul_le_mul _ h1 (distToInt_nonneg _) (by positivity)
  have hm' : (m:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast (hmb.trans hb)
  exact (mul_le_mul (den_bounds s).2 hm' (by positivity) (by norm_num)).trans_eq (by ring)


def tauMajorant (N : ℕ) (D : ℝ) : Prop :=
  16 ≤ D ∧ ∀ y : ℕ, y ≤ 2*N → (y.divisors.card:ℝ) ≤ D

theorem tauMajorant_exists {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → tauMajorant N (C*(N:ℝ)^δ) := by
  obtain ⟨C,hC,h⟩ := divisor_subpower hd
  have hc : 0 < C := by linarith
  refine ⟨16+C*(2:ℝ)^δ,by linarith [show 0 ≤ C*(2:ℝ)^δ by positivity],fun N hN =>
    ⟨?_,fun y hy => ?_⟩⟩
  · exact le_trans (by linarith [show 0 ≤ C*(2:ℝ)^δ by positivity] :
      (16:ℝ) ≤ 16+C*(2:ℝ)^δ) (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hd.le))
  · calc
      _ ≤ C*(y:ℝ)^δ := h y
      _ ≤ C*(2*(N:ℝ))^δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy) hd.le) hc.le
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        linarith only [show 0 ≤ (N:ℝ)^δ by positivity]

theorem near_card (s : Sector) {N a b : ℕ} {δ D : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt) (hδ : 0 ≤ δ)
    (hD : tauMajorant N D) :
    ((near (segment s a b) (arg s N) δ).card:ℝ) ≤ (16*(a:ℝ)*δ+1)*D := by
  let S := adjacent N (8*(a:ℝ)*δ)
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  by_cases hN : 16 ≤ N
  · have hc : (near (segment s a b) (arg s N) δ).card ≤ ∑ y ∈ S, y.divisors.card :=
      (card_le_card (near_subset_divisors s hN ha hb hcap hδ)).trans card_biUnion_le
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _y ∈ S, D := sum_le_sum fun y hy =>
        hD.2 y (mem_Icc.mp (mem_inter.mp hy).2).2
      _ = (S.card:ℝ)*D := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((adjacent_size N (by positivity : 0 ≤ 8*(a:ℝ)*δ)).trans_eq (by ring)) hd
  · have h1 : (near (segment s a b) (arg s N) δ).card ≤ 16 := by
      apply (card_filter_le _ _).trans
      apply (card_filter_le _ _).trans
      rw [Nat.card_Icc]
      have h2 := Nat.sqrt_le_self N
      omega
    exact le_trans ((by exact_mod_cast h1 : ((near (segment s a b) (arg s N) δ).card:ℝ)
      ≤ 16).trans hD.1) (le_mul_of_one_le_left hd (le_add_of_nonneg_left (by positivity)))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArithmeticBlur -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem arithmetic_edge (s : Sector) {N a b : ℕ} {D u : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt) (hD : tauMajorant N D)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    |discrepancy (segment s a b) (arg s N) u - discrepancy (segment s a b) (arg s N) 0|
      ≤ D + 18*(a:ℝ)*D*min u (1-u) := by
  let δ := min u (1-u)
  have hδ : 0 ≤ δ := le_min hu (by linarith)
  have hc : ((segment s a b).card:ℝ) ≤ 2*(a:ℝ) := by
    exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
      (by rw [Nat.card_Icc];omega : (Icc a b).card ≤ 2*a))
  have h1 : 1 ≤ D := le_trans (by norm_num) hD.1
  have h2 := le_mul_of_one_le_right (show 0 ≤ (a:ℝ)*δ by positivity) h1
  unfold discrepancy
  simp only [add_zero,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => saw_edge (arg s N i) u hu hu1)).trans ?_
  rw [sum_add_distrib,← Finset.sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  change ((segment s a b).card:ℝ)*δ+(near (segment s a b) (arg s N) δ).card ≤ D+18*a*D*δ
  linarith only [mul_le_mul_of_nonneg_right hc hδ,h2,near_card s ha hb hcap hδ hD]

def blur (S : Finset ℕ) (t : ℕ → ℝ) (K q : ℕ) : ℝ :=
  ∑ j ∈ range q, kernel K q j * discrepancy S t (grid q j)

theorem arithmetic_blur (s : Sector) {N a b K q : ℕ} {D : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt) (hD : tauMajorant N D)
    (hK : 1 ≤ K) (hKq : K ≤ q) :
    |(K:ℝ)*q * discrepancy (segment s a b) (arg s N) 0 -
      blur (segment s a b) (arg s N) K q| ≤
      (K:ℝ)*q*D + 18*(a:ℝ)*D*((q:ℝ)/2*(1+Real.log q)) := by
  have hq : (0:ℝ) < q := by exact_mod_cast hK.trans hKq
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  unfold blur
  rw [← kernel_mass hKq, Finset.sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range q, (kernel K q j * D +
          (18*(a:ℝ)*D) * (kernel K q j * offset q j)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg K q j),abs_sub_comm]
      have hu : (0:ℝ) ≤ grid q j := by unfold grid;positivity
      have hu1 : grid q j < 1 := (div_lt_one hq).mpr (by exact_mod_cast (mem_range.mp hj))
      refine (mul_le_mul_of_nonneg_left (arithmetic_edge s ha hb hcap hD hu hu1)
        (kernel_nonneg K q j)).trans_eq ?_
      unfold offset
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (kernel_first_moment K q (hK.trans hKq)) (by positivity))

theorem projection_extended (S : Finset ℕ) (t : ℕ → ℝ) {K H q : ℕ}
    (hKH : K ≤ H) (hKq : K+H ≤ q) (h : ℝ) :
    projection ((range q) ×ˢ S) (fun ji => kernel K q ji.1)
      (fun ji => t ji.2 + (0 + grid q ji.1)) H h =
    (q:ℂ) * ∑ n ∈ Icc 1 K, multiplier K h n * freq S t n := by
  change (∑ n ∈ Icc 1 H, ((e (n*h)-1) * convolvedSum S t K q 0 n) /
    (↑((n:ℝ)^2):ℂ)) = _
  trans ∑ n ∈ Icc 1 K, ((e (n*h)-1) * convolvedSum S t K q 0 n) / (↑((n:ℝ)^2):ℂ)
  · symm
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc le_rfl hKH
    · intro n hn hn'
      simp only [mem_Icc] at hn hn'
      rw [convolvedSum_eq, kernel_high (by omega) (by omega),zero_mul,zero_mul,mul_zero,zero_div]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnK := (mem_Icc.mp hn).2
    rw [convolvedSum_eq,kernel_fourier_low (by omega) hnK,mul_zero,
      show e 0 = 1 by simp [e],mul_one,multiplier,weight,freq]
    push_cast
    ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SineKernel -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- The actual Fejér sine weight −(1−n/K)/(π n), including zero at n=K. -/
def sineCoeff (K n : ℕ) : ℝ := -weight K n * n / (Real.pi * K)

def sineMain (S : Finset ℕ) (t : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 K, sineCoeff K n * (freq S t n).im

theorem sineCoeff_eq {K n : ℕ} (hn : 1 ≤ n) :
    sineCoeff K n = -((K:ℝ)-n)/(Real.pi*K*n) := by
  have hn0 : (0:ℝ) < n := by positivity
  unfold sineCoeff weight
  ring_nf
  field_simp

theorem sineCoeff_le {K n : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) :
    |sineCoeff K n| ≤ 1/(n:ℝ) := by
  rw [sineCoeff_eq hn,abs_div,abs_neg,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnK)),
    abs_of_nonneg (by positivity : 0 ≤ Real.pi * (K:ℝ) * n)]
  have hk : (0:ℝ) < K := by exact_mod_cast (hn.trans hnK)
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have h : (K:ℝ)-n ≤ Real.pi*K := (sub_le_self _ (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) hpi)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem e_remainder {t : ℝ} (h : 8*|t| ≤ 1) :
    ‖e t-1-((2*Real.pi*t:ℝ):ℂ)*Complex.I‖ ≤ 64*t^2 := by
  let x := ((2*Real.pi*t:ℝ):ℂ)*Complex.I
  have hx : ‖x‖ ≤ 8*|t| := by
    unfold x
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
  have he : e t = Complex.exp x := by unfold e x;push_cast;rfl
  rw [he]
  refine (Complex.norm_exp_sub_one_sub_id_le (hx.trans h)).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by rw [mul_pow,sq_abs];ring)

theorem sine_linearize {K n : ℕ} {h : ℝ} (hn : 1 ≤ n) (hnK : n ≤ K)
    (hh : 8*(K:ℝ)*|h| ≤ 1) (z : ℂ) :
    |(multiplier K h n*z).re - 2*Real.pi^2*K*h*(sineCoeff K n*z.im)|
      ≤ 64*(K:ℝ)*h^2*‖z‖ := by
  have hk : (0:ℝ) < K := by exact_mod_cast (hn.trans hnK)
  have hn0 : (0:ℝ) < n := by positivity
  have hnk : (n:ℝ) ≤ K := by exact_mod_cast hnK
  have ht : 8*|(n:ℝ)*h| ≤ 1 := by
    rw [abs_mul,abs_of_pos hn0,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnk (by norm_num)) (abs_nonneg _)).trans hh
  let x := ((2*Real.pi*((n:ℝ)*h):ℝ):ℂ)*Complex.I
  have he : (((weight K n:ℂ) * x)*z).re = 2*Real.pi^2*K*h*(sineCoeff K n*z.im) := by
    unfold x sineCoeff
    rw [mul_assoc _ _ z,Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul,Complex.I_mul_re]
    field_simp [Real.pi_ne_zero]
  have hw : 0 ≤ weight K n := div_nonneg (sub_nonneg.mpr hnk) (sq_nonneg _)
  rw [← he,← Complex.sub_re,← sub_mul,multiplier,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (e_remainder ht) hw).trans ?_
  calc
    _ = 64*((K:ℝ)-n)*h^2 := by unfold weight;field_simp
    _ ≤ _ := by gcongr;exact sub_le_self _ (by positivity)

theorem sine_projection (S : Finset ℕ) (t : ℕ → ℝ) {K H q : ℕ} {h : ℝ}
    (hKH : K ≤ H) (hKq : K+H ≤ q) (hh : 8*(K:ℝ)*|h| ≤ 1) :
    |(projection ((range q) ×ˢ S) (fun ji => kernel K q ji.1)
      (fun ji => t ji.2 + (0 + grid q ji.1)) H h).re
        - 2*Real.pi^2*K*q*h*sineMain S t K| ≤ 64*(K:ℝ)^2*q*h^2*S.card := by
  rw [projection_extended S t hKH hKq,← Complex.ofReal_natCast q,Complex.re_ofReal_mul,Complex.re_sum]
  unfold sineMain
  rw [show 2*Real.pi^2*K*q*h = q*(2*Real.pi^2*K*h) by ring,
    mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_sum,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ (q:ℝ)*∑ _n ∈ Icc 1 K, 64*(K:ℝ)*h^2*S.card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun n hn => ?_
      refine (sine_linearize (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hh _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold freq
      exact (norm_sum_le _ _).trans_eq (by simp [norm_e])
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SineRadius -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation

theorem blur_squeeze (S : Finset ℕ) (t : ℕ → ℝ) {K H q : ℕ} {h : ℝ}
    (hH : 1 ≤ H) (hKH : K ≤ H) (hKq : K+H ≤ q)
    (hh : 0 < h) (h1 : h < 1) (hsmall : 8*(K:ℝ)*h ≤ 1) :
    |h*(blur S t K q - (K:ℝ)*q*sineMain S t K)| ≤
      S.card*((K:ℝ)*q)*((H:ℝ)⁻¹/Real.pi^2+h^2/2) + 64*(K:ℝ)^2*q*h^2*S.card := by
  let T := bernoulliKernelFourierSum H
  let R := (H:ℝ)⁻¹/Real.pi^2+h^2/2
  let J := (range q) ×ˢ S
  let w := fun ji : ℕ × ℕ => kernel K q ji.1
  let f := fun ji : ℕ × ℕ => t ji.2 + (0 + grid q ji.1)
  have hw : ∑ ji ∈ J, w ji = (S.card:ℝ)*((K:ℝ)*q) := by
    unfold J w
    rw [Finset.sum_product]
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,kernel_mass (by omega : K ≤ q)]
  have hd : ∑ ji ∈ J, w ji * saw (f ji) = blur S t K q := by
    unfold J f w blur
    rw [Finset.sum_product]
    simp only [discrepancy,Finset.mul_sum,zero_add]
  have hup := sum_le_sum (s := J) (fun i _ =>
    show h * (w i * saw (f i)) ≤ -(w i * (T (f i - h) - T (f i))) + w i * R by
      have hraw := mul_le_mul_of_nonneg_left (sawtooth_fourier_enclosure (f i) hH hh h1).2
        (kernel_nonneg K q i.1)
      dsimp only [T,R,saw,sawtooth,w] at *
      linarith only [hraw])
  have hlo := sum_le_sum (s := J) (fun i _ =>
    show w i * (T (f i + h) - T (f i)) - w i * R ≤ h * (w i * saw (f i)) by
      have hraw := mul_le_mul_of_nonneg_left (sawtooth_fourier_enclosure (f i) hH hh h1).1
        (kernel_nonneg K q i.1)
      dsimp only [T,R,saw,sawtooth,w] at *
      linarith only [hraw])
  rw [← mul_sum, sum_add_distrib, sum_neg_distrib, ← Finset.sum_mul,hw,hd] at hup
  rw [← mul_sum, sum_sub_distrib, ← Finset.sum_mul,hw,hd] at hlo
  let E := 64*(K:ℝ)^2*q*h^2*S.card
  have hproj (x : ℝ) (hx : |x| = h) :
      x*((K:ℝ)*q*sineMain S t K)-E ≤ ∑ i ∈ J, w i * (T (f i+x)-T (f i)) := by
    unfold T
    rw [projection_bernoulli]
    have he : -E ≤ (projection J w f H x).re - 2*Real.pi^2*K*q*x*sineMain S t K := by
      have hb := (abs_le.mp (sine_projection S t hKH hKq
        (show 8*(K:ℝ)*|x| ≤ 1 by rw [hx];exact hsmall))).1
      have hx2 : x^2 = h^2 := by rw [←sq_abs,hx]
      rw [hx2] at hb
      exact hb
    have hpi : 1 ≤ 2*Real.pi^2 := by nlinarith [Real.two_le_pi]
    have hE : 0 ≤ E := by unfold E;positivity
    rw [le_div_iff₀ (by positivity)]
    linarith only [he,le_mul_of_one_le_right hE hpi]
  have hp := hproj h (abs_of_pos hh)
  have hn := hproj (-h) (by rw [abs_neg,abs_of_pos hh])
  simp only [← sub_eq_add_neg] at hn
  change |h*(blur S t K q - (K:ℝ)*q*sineMain S t K)| ≤ S.card*((K:ℝ)*q)*R+E
  exact abs_le.mpr ⟨by linarith only [hp,hlo],by linarith only [hn,hup]⟩

theorem blur_radius (S : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} (hK : 2 ≤ K) :
    |blur S t K (16*K^3) - (K:ℝ)*((16*K^3:ℕ):ℝ)*sineMain S t K| ≤
      10*((16*K^3:ℕ):ℝ)*S.card := by
  let h := 1/(8*(K:ℝ)^2)
  have hk2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0:ℝ) < K := by positivity
  have hk1 : (1:ℝ) ≤ K := by linarith
  have hp : 0 < h := by unfold h; positivity
  have he : 8*(K:ℝ)*h = 1/(K:ℝ) := by unfold h; field_simp
  have h1 : h < 1 := by
    unfold h
    rw [div_lt_one (by positivity)]
    nlinarith only [one_le_pow₀ (n:=2) hk1]
  have hs : 8*(K:ℝ)*h ≤ 1 := by rw [he]; exact (div_le_one hk0).mpr hk1
  have h3 : K ≤ K^3 := le_self_pow₀ (by omega) (by decide)
  have hb := blur_squeeze S t (K:=K) (H:=8*K^3) (q:=16*K^3)
    (by omega) (by omega) (by omega) hp h1 hs
  rw [abs_mul,abs_of_pos hp] at hb
  apply le_of_mul_le_mul_left _ hp
  refine hb.trans ?_
  have ht : ((8*K^3:ℕ):ℝ)⁻¹/Real.pi^2+h^2/2 ≤ 2*h/K := by
    have hpi : 1 ≤ Real.pi^2 := by nlinarith [Real.two_le_pi]
    have h2 : h^2/2 ≤ h/K := by
      rw [div_le_div_iff₀ (by norm_num) hk0]
      linarith only [mul_le_mul_of_nonneg_left hs hp.le,hp]
    have h4 : ((8*K^3:ℕ):ℝ)⁻¹/Real.pi^2 ≤ h/K := by
      refine (div_le_self (by positivity) hpi).trans_eq ?_
      unfold h
      push_cast
      field_simp
    exact (add_le_add h4 h2).trans_eq (by ring)
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ (S.card:ℝ)*((K:ℝ)*((16*K^3:ℕ):ℝ)))) le_rfl).trans_eq ?_
  unfold h
  field_simp
  ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SineBlock -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem arithmetic_sine (s : Sector) {N a b K : ℕ} {D : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hD : tauMajorant N D) (hK : 2 ≤ K) :
    |(∑ m ∈ segment s a b, saw (arg s N m))-sineMain (segment s a b) (arg s N) K| ≤
      D+65*((a:ℝ)/K)*D*(1+Real.log K) := by
  let q := 16*K^3
  let S := segment s a b
  let t := arg s N
  have hk0 : (0:ℝ)<K := by positivity
  have hk2 : (2:ℝ)≤K := by exact_mod_cast hK
  have hq0 : (0:ℝ)<q := by unfold q;positivity
  have hd : 16 ≤ D := hD.1
  have hd0 : 0 ≤ D := by linarith
  have hKq : K ≤ q := by
    have h3 : K ≤ K^3 := le_self_pow₀ (by omega) (by decide)
    unfold q;omega
  have hl := Real.log_nonneg (by linarith : (1:ℝ) ≤ K)
  have hlog : 1+Real.log (q:ℝ) ≤ 7*(1+Real.log K) := by
    have h16 : ((16:ℝ)) = (2:ℝ)^4 := by norm_num
    unfold q
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,h16,Real.log_pow]
    push_cast
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hk2]
  have hc : (S.card:ℝ) ≤ 2*(a:ℝ) := by
    exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
      (by rw [Nat.card_Icc];omega : (Icc a b).card ≤ 2*a))
  have hh : 10*(S.card:ℝ) ≤ 2*(a:ℝ)*D*(1+Real.log K) := by
    have ht := mul_le_mul_of_nonneg_left hd (show 0 ≤ (a:ℝ) by positivity)
    have ht' := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hd0) hl
    linarith only [hc,ht,ht',Nat.cast_nonneg (α:=ℝ) a]
  have hs : discrepancy S t 0 = ∑ m ∈ S, saw (t m) := by simp [discrepancy]
  have hf := arithmetic_blur s ha hb hcap hD (by omega : 1 ≤ K) hKq
  have hg : |blur S t K q - (K:ℝ)*q*sineMain S t K| ≤ 10*(q:ℝ)*S.card :=
    blur_radius S t hK
  change |(∑ m ∈ S, saw (t m))-sineMain S t K| ≤ _
  rw [← hs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ)*q)
  calc
    _ = |(K:ℝ)*q*discrepancy S t 0-(K:ℝ)*q*sineMain S t K| := by
      rw [← mul_sub,abs_mul,abs_of_pos (show 0 < (K:ℝ)*q by positivity)]
    _ ≤ _ := (abs_sub_le _ (blur S t K q) _).trans (add_le_add hf hg)
    _ ≤ (K:ℝ)*q*D + 65*a*D*q*(1+Real.log K) := by
      change (K:ℝ)*q*D + 18*(a:ℝ)*D*(q/2*(1+Real.log (q:ℝ))) + 10*q*S.card ≤ _
      linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (a:ℝ)*D*q),
        mul_le_mul_of_nonneg_right hh hq0.le]
    _ = _ := by field_simp

def liveSine (s : Sector) (N a b : ℕ) : ℝ :=
  ∑ n ∈ live s N a (cut N a),
    sineCoeff (cut N a) n * (freq (segment s a b) (arg s N) n).im

theorem safe_sine_cost (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hua : U N ≤ a) (hk : 1 ≤ cut N a) :
    |sineMain (segment s a b) (arg s N) (cut N a) - liveSine s N a b| ≤
      200032*U N*(1+Real.log N) := by
  classical
  let K := cut N a
  let f := fun n => sineCoeff K n * (freq (segment s a b) (arg s N) n).im
  let Z := (Icc 1 K).filter (fun n => ¬inside s N a n)
  have hKN := (cut_bounds hN ((hab.trans hcap).trans (Nat.sqrt_le_self _))).1
  have hlog := Real.log_le_log (by exact_mod_cast hk : (0:ℝ)<K)
    (by exact_mod_cast hKN : (K:ℝ) ≤ N)
  have hu : 0 ≤ U N := by unfold U; positivity
  have he : sineMain (segment s a b) (arg s N) K - liveSine s N a b = ∑ n ∈ Z, f n := by
    rw [sub_eq_iff_eq_add,add_comm]
    exact (sum_filter_add_sum_filter_not (Icc 1 K) (inside s N a) f).symm
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Z, 200032*U N*(1/(n:ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
      obtain ⟨hn0,hnK⟩ := mem_Icc.mp hn1
      unfold f
      rw [abs_mul,mul_comm]
      exact mul_le_mul ((Complex.abs_im_le_norm _).trans (safe_sector s hN ha hab hb hcap hn0 hua hn2))
        (sineCoeff_le hn0 hnK) (abs_nonneg _) (by positivity)
    _ ≤ ∑ n ∈ Icc 1 K, 200032*U N*(1/(n:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_Icc_inv_le K hk).trans
        (add_le_add le_rfl hlog)) (by positivity)


theorem liveSine_small (s : Sector) {N a b : ℕ} (h : cut N a ≤ 1) :
    liveSine s N a b = 0 := by
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨⟨hl,hu⟩,_⟩ := mem_live.mp hn
  have he : n = cut N a := by omega
  simp [he,sineCoeff,weight]

theorem sine_block (s : Sector) {N a b : ℕ} {D : ℝ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hD : tauMajorant N D) :
    |(∑ m ∈ segment s a b, saw (arg s N m)) - liveSine s N a b| ≤
      201000*D*U N*(1+Real.log N) := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 1 ≤ U N := Real.one_le_rpow hx (by norm_num)
  have hu0 : 0 < U N := by linarith
  have hl := Real.log_nonneg hx
  have hd : 1 ≤ D := le_trans (by norm_num) hD.1
  have hd0 : 0 < D := by linarith
  have hlog : 1 ≤ 1+Real.log N := by linarith
  have hbase : 1 ≤ U N*(1+Real.log N) := one_le_mul_of_one_le_of_one_le hu hlog
  have hb1 := mul_le_mul_of_nonneg_left hbase hd0.le
  have hb2 := le_mul_of_one_le_left (show 0 ≤ U N*(1+Real.log N) by positivity) hd
  obtain ⟨hKN,haK⟩ := cut_bounds hN ((hab.trans hcap).trans (Nat.sqrt_le_self _))
  by_cases hk : 2 ≤ cut N a
  · have hk1 : (1:ℝ) ≤ cut N a := by exact_mod_cast (show 1 ≤ cut N a by omega)
    have hk0 : (0:ℝ) < cut N a := by linarith
    have hklog := Real.log_nonneg hk1
    have hlk := Real.log_le_log hk0 (by exact_mod_cast hKN : (cut N a:ℝ) ≤ N)
    have ha2 : 2 ≤ a := by
      have h : (cut N a:ℝ) ≤ a :=
        (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/U N)).trans (div_le_self (by positivity) hu)
      exact hk.trans (by exact_mod_cast h)
    have hua : U N ≤ a := (one_le_div hu0).mp
      (hk1.trans (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/U N)))
    have hr : (a:ℝ)/cut N a ≤ 2*U N := by
      rw [div_le_iff₀ hk0]
      linarith only [haK,mul_le_mul_of_nonneg_right hk1 hu0.le]
    have hcost : 65*((a:ℝ)/cut N a)*D*(1+Real.log (cut N a)) ≤
        65*(2*U N)*D*(1+Real.log N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) hd0.le)
        (add_le_add le_rfl hlk) (by positivity) (by positivity)
    refine (abs_sub_le _ (sineMain (segment s a b) (arg s N) (cut N a)) _).trans
      ((add_le_add (arithmetic_sine s ha hb hcap hD hk)
        (safe_sine_cost s hN ha2 hab hb hcap hua (by omega))).trans ?_)
    linarith only [hcost,hb1,hb2,hbase]
  · have h1 : (cut N a:ℝ) ≤ 1 := by exact_mod_cast (show cut N a ≤ 1 by omega)
    have h : (a:ℝ) < 2*U N := by
      linarith only [haK,mul_le_mul_of_nonneg_right h1 hu0.le]
    rw [liveSine_small s (by omega : cut N a ≤ 1),sub_zero]
    refine (short_segment_bound s N a b hb).trans ?_
    linarith only [h,hu,hb2,le_mul_of_one_le_right hu0.le hlog]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedPair -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- Fold all genuine signed sine contributions *before* taking absolute values. -/
def sinePartial (s : Sector) (N : ℕ) (M : ℕ) : ℝ :=
  if M = 0 then 0 else sinePartial s N (M/2) + liveSine s N (M/2+1) M
termination_by M
decreasing_by omega

def sineTotal (s : Sector) (N : ℕ) : ℝ := sinePartial s N N.sqrt

theorem partial_approx (s : Sector) {N : ℕ} {D : ℝ} (hN : 2 ≤ N)
    (hD : tauMajorant N D) :
    ∀ M : ℕ, M ≤ N.sqrt →
    |(∑ m ∈ Icc 1 M, if owns s m then saw (arg s N m) else 0) - sinePartial s N M|
      ≤ 201000*D*U N*(1+Real.log N)*((Nat.log 2 M:ℝ)+1) := by
  let f : ℕ → ℝ := fun m => if owns s m then saw (arg s N m) else 0
  let B := 201000*D*U N*(1+Real.log N)
  have hB : 0 ≤ B := by
    have hd : 0 ≤ D := le_trans (by norm_num) hD.1
    have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    unfold B U;positivity
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    change |(∑ m ∈ Icc 1 M, f m)-sinePartial s N M| ≤ B*((Nat.log 2 M:ℝ)+1)
    rw [sinePartial]
    by_cases h0 : M=0
    · subst M;simpa using hB
    rw [ite_eq_right h0]
    have h1 : |(∑ m ∈ Icc (M/2+1) M, f m)-liveSine s N (M/2+1) M| ≤ B := by
      simpa only [segment,sum_filter,f] using
        sine_block s hN (by omega : 1 ≤ M/2+1) (by omega) (by omega) hM hD
    by_cases h2 : M=1
    · subst M
      rw [show 1/2 = (0:ℕ) by norm_num,sinePartial]
      simpa using h1
    have hrec := ih (M/2) (by omega) (by omega)
    have hlog : (Nat.log 2 (M/2):ℝ)+1 ≤ Nat.log 2 M := by
      have h3 := Nat.log_pos (by norm_num : 1 < 2) (by omega : 2 ≤ M)
      exact_mod_cast (show Nat.log 2 (M/2)+1 ≤ Nat.log 2 M by rw [Nat.log_div_base];omega)
    have hU : Icc 1 M = Icc 1 (M/2) ∪ Icc (M/2+1) M := by
      ext m;simp only [mem_union,mem_Icc];omega
    have hdis : Disjoint (Icc 1 (M/2)) (Icc (M/2+1) M) := by
      rw [disjoint_left]
      intro m h3 h4
      simp only [mem_Icc] at h3 h4;omega
    rw [hU,sum_union hdis,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hrec h1).trans ?_)
    change B*((Nat.log 2 (M/2):ℝ)+1)+B ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog hB]

def sineCost : ℝ := 201000*(2/Real.log 2)
def sineScale (N : ℕ) (D : ℝ) := D*U N*(1+Real.log N)^2

theorem total_approx (s : Sector) {N : ℕ} {D : ℝ} (hN : 2 ≤ N)
    (hD : tauMajorant N D) :
    |oscillation s N - sineTotal s N| ≤ sineCost*sineScale N D := by
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : 0 ≤ U N := by unfold U;positivity
  have ht : (Nat.log 2 N.sqrt:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) := by
    refine (natLog_add_one_le N N.sqrt hN (Nat.sqrt_le_self _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold oscillation row sineTotal
  rw [sum_filter]
  refine ((partial_approx s hN hD N.sqrt le_rfl).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
  unfold sineScale sineCost;ring

def circleSine (N : ℕ) : ℝ :=
  -4*(sineTotal 1 N - sineTotal 3 N + sineTotal 4 N - sineTotal 2 N)

def divisorSine (N : ℕ) : ℝ := -2*sineTotal 0 N

def bothSines (N : ℕ) : ℝ := max |circleSine N| |divisorSine N|

def sineConst := 20+16*sineCost

theorem signed_pair_approx {N : ℕ} {D : ℝ} (hN : 2 ≤ N)
    (hD : tauMajorant N D) :
    |circleError N-circleSine N| ≤ sineConst*sineScale N D ∧
    |divisorError Real.eulerMascheroniConstant N-divisorSine N| ≤ sineConst*sineScale N D := by
  have h1 : 1 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hu : 1 ≤ U N := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_nonneg hx
  have hd : 1 ≤ D := le_trans (by norm_num) hD.1
  have hbase : 1 ≤ sineScale N D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hd hu) (one_le_pow₀ (by linarith))
  have g := fun s => total_approx s hN hD
  obtain ⟨h0,h0'⟩ := abs_le.mp (g 0)
  obtain ⟨h1a,h1'⟩ := abs_le.mp (g 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (g 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (g 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (g 4)
  have hc := circle_polar h1
  have hdel := abs_divisorError_add_sawSum_le N h1
  rw [plain_eq] at hdel
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hdel
  unfold sineConst circleSine divisorSine
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SineEquivalence -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem sine_error_eps {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      |bothErrors N-bothSines N| ≤ B*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨C,hC,ht⟩ := tauMajorant_exists hd
  have hc : 0 < C := by linarith
  have hs : 0 < sineConst := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold sineConst sineCost;positivity
  refine ⟨sineConst*C*(1+1/δ)^2,by positivity,fun N hN => ?_⟩
  have hx : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 0 < U N := by unfold U;positivity
  have hlg : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h1 hd.le) (Real.log_le_rpow_div hx.le hd)
  have hlog := Real.log_nonneg h1
  let D := C*(N:ℝ)^δ
  have hd0 : 0 < D := by unfold D; positivity
  obtain ⟨hc',hd'⟩ := signed_pair_approx hN (ht N hN)
  have hR := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hc')
  have hD := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hd')
  have herr : |bothErrors N-bothSines N| ≤ sineConst*sineScale N D := by
    unfold bothErrors bothSines D
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,add_max]
      apply max_le
      · exact le_trans (by linarith only [hR.1]) (le_max_left _ _)
      · exact le_trans (by linarith only [hD.1]) (le_max_right _ _)
    · rw [sub_le_iff_le_add,add_max]
      apply max_le
      · exact le_trans (by linarith only [hR.2]) (le_max_left _ _)
      · exact le_trans (by linarith only [hD.2]) (le_max_right _ _)
  refine herr.trans ?_
  unfold sineScale
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlg 2)
      (by positivity : 0 ≤ D * U N)) hs.le).trans_eq ?_
  have heq : ((N:ℝ)^δ)^3 = (N:ℝ)^ε := by
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hx.le]
    congr 1
    unfold δ;push_cast;ring
  unfold D U
  rw [Real.rpow_add hx,← heq]
  ring

/-- The two *real signed scalar* tests at a point, after summing all live
    frequencies, all halving blocks and the actual four-sector circle signs. -/
def SignedGridControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 → ∃ C : ℝ, 0 < C ∧
    ∀ k X : ℕ, X = 2^k → 16 ≤ X → ∀ j ∈ hotGrid X,
      bothSines (j*mesh X) ≤ C*((j*mesh X:ℕ):ℝ)^(((131:ℝ)/416)+ε)

theorem frozen_iff_signed_grid : Frozen ↔ SignedGridControl := by
  rw [frozen_iff_hotGridControl]
  constructor
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := sine_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hN : 2 ≤ j*mesh X := by omega
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ hN)).1]
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := sine_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hN : 2 ≤ j*mesh X := by omega
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ hN)).2]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
