import Conjectures.Erdos.P468.Collision

/-! ## Exact collisions in the first exceptional set -/

section P468BadOne

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Count exact equalities, ignoring m < AP only in this upper bound. -/
def matching (y j m : ℕ) :=
  (candidates (X y)).filter fun P => target y P j ∈ sums m

theorem target_injective {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    Function.Injective (fun P => target y P j) := by
  intro P Q he
  exact Nat.eq_of_mul_eq_mul_left (coeff_pos g hj) (Nat.add_left_cancel he)

theorem matching_bound {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) (m : ℕ) :
    (matching y j m).card ≤ (sums m).card := by
  apply card_le_card_of_injOn (fun P => target y P j)
  · exact fun P h => (mem_filter.mp h).2
  exact (target_injective g hj).injOn

theorem sums_card (m : ℕ) : (sums m).card ≤ m.divisors.card :=
  card_image_le.trans (card_filter_le _ _)

theorem count_exact {y : ℕ} (g : Regular y) :
    (bad₁ y).card ≤ K y * ∑ m ∈ exceptional y, (sums m).card := by
  let Z := fun j => (exceptional y).biUnion (matching y j)
  have hs : bad₁ y ⊆ (Icc 1 (K y)).biUnion Z := by
    intro P hp
    obtain ⟨hp,j,hj,m,hm,_,ht⟩ := mem_bad₁.mp hp
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨hp,ht⟩⟩⟩
  calc
    _ ≤ ∑ j ∈ Icc 1 (K y), (Z j).card := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _j ∈ Icc 1 (K y), ∑ m ∈ exceptional y, (sums m).card := by
      refine sum_le_sum fun j hj => ?_
      exact card_biUnion_le.trans (sum_le_sum fun m _ => matching_bound g hj m)
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

theorem bad₁_exact :
    ∀ᶠ y in atTop, (bad₁ y).card ≤ K y * ∑ m ∈ exceptional y, m.divisors.card := by
  filter_upwards [regular_eventually] with y g
  exact (count_exact g).trans (Nat.mul_le_mul_left _ (sum_le_sum fun m _ => sums_card m))

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Use the same cutoff T = A^20 for the two sparse algebraic families. -/
def squareTail (T n : ℕ) :=
  (Ioc T n).biUnion (fun v => (Ioc 0 n).filter (fun m => v^2 ∣ m))

theorem squareTail_bound {T : ℕ} (ht : 0 < T) (n : ℕ) :
    ((squareTail T n).card:ℝ) ≤ (n:ℝ) * (2/T) := by
  have h : (squareTail T n).card ≤ ∑ v ∈ Ioc T n, n / (v^2) := by
    unfold squareTail
    refine card_biUnion_le.trans ?_
    simp only [Nat.Ioc_filter_dvd_card_eq_div, le_refl]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_tail (M := n) ht) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc, mul_one, ← Nat.cast_pow]
  exact Nat.cast_div_le

theorem base_witness {b : ℕ} (hb : isBase b) :
    ∃ v : ℕ, 0 < v ∧ v^2 ∣ b ∧ b ≤ 2*v^2 := by
  obtain ⟨v,hv,h⟩ := hb
  refine ⟨v,hv,?_⟩
  rcases h with rfl | rfl
  · exact ⟨dvd_refl _,by omega⟩
  · exact ⟨dvd_mul_left _ _,le_rfl⟩

theorem mem_squareTail {m n b T : ℕ} (hm : m ∈ Ioc 0 n) (hb : isBase b)
    (hd : b ∣ m) (hbig : 2*T^2 < b) : m ∈ squareTail T n := by
  obtain ⟨v,hv,hv₁,hv₂⟩ := base_witness hb
  have hT : T < v := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    omega
  have hdv := hv₁.trans hd
  have hle : v ≤ n := (Nat.le_of_dvd (mem_Ioc.mp hm).1
    ((dvd_pow_self v (by decide : 2 ≠ 0)).trans hdv)).trans (mem_Ioc.mp hm).2
  exact mem_biUnion.mpr ⟨v,mem_Ioc.mpr ⟨hT,hle⟩,mem_filter.mpr ⟨hm,hdv⟩⟩

theorem exceptional_sub {y T : ℕ} (hT : (2*T^2)^4 ≤ N y) :
    exceptional y ⊆ (omegaBad y (N y) ∪ Ioc 0 (2*T^2)) ∪ squareTail T (N y) := by
  intro m hm
  obtain ⟨hi,h⟩ := mem_filter.mp hm
  rw [mem_union,mem_union]
  rcases h with hv | hb | ⟨b,q,hb,hh,_,_,he⟩
  · refine .inl (.inl ?_)
    unfold omegaBad
    rw [Nat.floor_natCast]
    exact mem_filter.mpr ⟨hi,hv⟩
  · rcases le_or_gt m (2*T^2) with hs | hs
    · exact .inl (.inr (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,hs⟩))
    · exact .inr (mem_squareTail hi hb (dvd_refl _) hs)
  · have hgt : 2*T^2 < b :=
      lt_of_not_ge fun h => (not_le.mpr hh) ((Nat.pow_le_pow_left h _).trans hT)
    exact .inr (mem_squareTail hi hb (by rw [he]; exact dvd_mul_right _ _) hgt)

theorem exceptional_card {y T : ℕ} (ht : 0 < T) (hT : (2*T^2)^4 ≤ N y)
    (hA : ((omegaBad y (N y)).card:ℝ) ≤ (N y:ℝ)/T) :
    ((exceptional y).card:ℝ) ≤ 4 * (N y:ℝ) / T := by
  have hsmall : 2*T^2*T ≤ N y := by
    have hbase : 0 < 2*T^2 := by positivity
    have h₁ : T ≤ T^2 := by simpa using (Nat.pow_le_pow_right ht (by decide : 1 ≤ 2))
    calc
      _ ≤ (2*T^2)*(2*T^2) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*T^2)^2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right hbase (by decide : 2 ≤ 4)).trans hT
  have hcnt : ((Ioc 0 (2*T^2)).card:ℝ) ≤ (N y:ℝ)/T := by
    rw [Nat.card_Ioc, Nat.sub_zero, le_div_iff₀ (by positivity)]
    exact_mod_cast hsmall
  have hsum := (card_le_card (exceptional_sub hT)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  apply (Nat.cast_le.mpr hsum).trans
  rw [Nat.cast_add,Nat.cast_add]
  refine (add_le_add (add_le_add hA hcnt) (squareTail_bound ht (N y))).trans_eq ?_
  ring

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem A_ge_y {y : ℕ} (hy : 1 ≤ y) : y ≤ A y :=
  (by simpa using (Nat.pow_le_pow_right hy (by decide : 1 ≤ 2)) : y ≤ y^2).trans
    (base_bounds hy).1

theorem A_top : Tendsto (fun y => (A y:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ)] with y hy
  exact_mod_cast A_ge_y hy

theorem cutoff_growth :
    ∀ᶠ y in atTop, (2*(A y ^ 20)^2)^4 ≤ N y := by
  filter_upwards [A_top.eventually_ge_atTop (16 * (Nat.factorial 81:ℝ))] with y hy
  have ha := A_pos y
  have hA₁ : (1:ℝ) ≤ A y := by exact_mod_cast ha
  have h₀ : (0:ℝ) < Nat.factorial 81 := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₂ : 16 * (Nat.factorial 81:ℝ) ≤ (A y:ℝ)^2 :=
    hy.trans (by nlinarith only [hA₁])
  have hX : (2*((A y:ℝ)^20)^2)^4 ≤ (X y:ℝ) := by
    calc
      _ ≤ ((A y:ℝ)^2)^81 / (Nat.factorial 81:ℝ) := by
        rw [le_div_iff₀ h₀]
        calc
          _ = (A y:ℝ)^160 * (16 * (Nat.factorial 81:ℝ)) := by ring
          _ ≤ (A y:ℝ)^160 * (A y:ℝ)^2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
          _ = _ := by ring
      _ ≤ exp ((A y:ℝ)^2) := pow_div_factorial_le_exp _ (by positivity) _
      _ ≤ _ := Nat.le_ceil _
  have h : (2*(A y ^ 20)^2)^4 ≤ X y := by exact_mod_cast hX
  exact h.trans (Nat.le_mul_of_pos_left (X y) (by positivity : 0 < 2*A y))

theorem exceptional_bound :
    ∀ᶠ y in atTop, ((exceptional y).card:ℝ) ≤ 4 * (N y:ℝ) / (A y:ℝ)^20 := by
  filter_upwards [cutoff_growth, appendixA 20 (by norm_num)] with y ht ha
  have hn : (1:ℝ) ≤ N y := by exact_mod_cast N_pos y
  have hA := A_pos y
  have h : ((omegaBad y (N y)).card:ℝ) ≤ (N y:ℝ) / ((A y^20:ℕ):ℝ) := by
    simpa only [Nat.cast_pow, rpow_ofNat] using ha (N y) hn
  simpa only [Nat.cast_pow] using exceptional_card (by positivity) ht h

theorem log_X_bounds (y : ℕ) :
    (A y:ℝ)^2 ≤ log (X y) ∧ log (X y) ≤ 2*(A y:ℝ)^2 := by
  have hl : exp ((A y:ℝ)^2) ≤ X y := Nat.le_ceil _
  have hu : (X y:ℝ) < exp ((A y:ℝ)^2) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have ha : (1:ℝ) ≤ A y := by exact_mod_cast A_pos y
  have he : 1 ≤ exp ((A y:ℝ)^2) := one_le_exp_iff.mpr (by positivity)
  have hx : (0:ℝ) < X y := (exp_pos _).trans_le hl
  constructor
  · simpa only [log_exp] using log_le_log (exp_pos _) hl
  · have h := log_le_log hx (by linarith : (X y:ℝ) ≤ 2 * exp ((A y:ℝ)^2))
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_N_bound (y : ℕ) : 1 + log (N y) ≤ 8*(A y:ℝ)^2 := by
  have ha : (1:ℝ) ≤ A y := by exact_mod_cast A_pos y
  have hA := A_pos y
  have hX := X_pos y
  rw [N,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity)]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_self (Nat.cast_nonneg (A y)),(log_X_bounds y).2]

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- An ordered pair of divisors a,b determines (gcd, a/gcd, b/gcd),
    whose product is their lcm. Keep m as the last coordinate. -/
abbrev PairData := Σ _m : ℕ, ℕ × ℕ
abbrev MultData := Σ _g : ℕ, Σ _a : ℕ, Σ _b : ℕ, ℕ

def divisorPairs (n : ℕ) : Finset PairData :=
  (Ioc 0 n).sigma fun m => m.divisors ×ˢ m.divisors

def multipleData (n : ℕ) : Finset MultData :=
  (Ioc 0 n).sigma fun g => (Ioc 0 n).sigma fun a => (Ioc 0 n).sigma fun b =>
    (Ioc 0 n).filter fun m => g*a*b ∣ m

def encodePair (t : PairData) : MultData :=
  let g := Nat.gcd t.2.1 t.2.2
  ⟨g,t.2.1 / g,t.2.2 / g,t.1⟩

def decodePair (t : MultData) : PairData :=
  ⟨t.2.2.2,t.1*t.2.1,t.1*t.2.2.1⟩

theorem decode_encode (t : PairData) : decodePair (encodePair t) = t := by
  rcases t with ⟨m,a,b⟩
  simp only [decodePair, encodePair, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

theorem gcd_div_prod {a b : ℕ} (ha : 0 < a) :
    a.gcd b * (a / a.gcd b) * (b / a.gcd b) = a.lcm b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b ha)
  rw [Nat.gcd_mul_lcm, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

theorem pair_maps (n : ℕ) :
    Set.MapsTo encodePair (divisorPairs n) (multipleData n) := by
  rintro ⟨m,a,b⟩ h
  simp only [Finset.mem_coe, divisorPairs, mem_sigma, mem_product] at h
  obtain ⟨hm,ha,hb⟩ := h
  obtain ⟨hm₀,hmn⟩ := mem_Ioc.mp hm
  have ha₀ := Nat.pos_of_mem_divisors ha
  have hb₀ := Nat.pos_of_mem_divisors hb
  have had := Nat.dvd_of_mem_divisors ha
  have hbd := Nat.dvd_of_mem_divisors hb
  have han := (Nat.le_of_dvd hm₀ had).trans hmn
  have hbn := (Nat.le_of_dvd hm₀ hbd).trans hmn
  have hg := Nat.gcd_pos_of_pos_left b ha₀
  have hga := Nat.le_of_dvd ha₀ (Nat.gcd_dvd_left a b)
  have hgb := Nat.le_of_dvd hb₀ (Nat.gcd_dvd_right a b)
  simp only [Finset.mem_coe, encodePair, multipleData, mem_sigma, mem_filter]
  rw [gcd_div_prod ha₀]
  exact ⟨mem_Ioc.mpr ⟨hg,hga.trans han⟩,
    mem_Ioc.mpr ⟨Nat.div_pos hga hg,(Nat.div_le_self _ _).trans han⟩,
    mem_Ioc.mpr ⟨Nat.div_pos hgb hg,(Nat.div_le_self _ _).trans hbn⟩,
    hm,Nat.lcm_dvd had hbd⟩

theorem tau_sq_count (n : ℕ) :
    (∑ m ∈ Ioc 0 n, m.divisors.card ^ 2) ≤
    ∑ g ∈ Ioc 0 n, ∑ a ∈ Ioc 0 n, ∑ b ∈ Ioc 0 n, n / (g*a*b) := by
  have hinj : Function.Injective encodePair :=
    Function.LeftInverse.injective (g := decodePair) decode_encode
  have hh := card_le_card_of_injOn encodePair (pair_maps n) hinj.injOn
  simpa only [divisorPairs, multipleData, card_sigma, card_product, sq,
    Nat.Ioc_filter_dvd_card_eq_div] using hh

theorem tau_sq_sum (n : ℕ) :
    (∑ m ∈ Ioc 0 n, (m.divisors.card:ℝ) ^ 2) ≤ (n:ℝ) * (harmonic n:ℝ)^3 := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (tau_sq_count n)
  push_cast at h
  refine h.trans ?_
  have hh : (harmonic n:ℝ) = ∑ i ∈ Ioc 0 n, (1:ℝ)/i := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum, ← Icc_add_one_left_eq_Ioc]
    simp only [zero_add, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hh,pow_succ,sq]
  simp only [mul_sum, sum_mul]
  refine sum_le_sum fun g _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  refine le_trans Nat.cast_div_le ?_
  push_cast
  exact le_of_eq (by ring)

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem tau_cauchy {n : ℕ} {T : Finset ℕ} (ht : T ⊆ Ioc 0 n) :
    (∑ m ∈ T, (m.divisors.card:ℝ))^2 ≤
      (T.card:ℝ) * ((n:ℝ) * (harmonic n:ℝ)^3) := by
  have hs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun m => (m.divisors.card:ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans (tau_sq_sum n))
    (Nat.cast_nonneg _))

theorem exceptional_tau {y : ℕ}
    (he : ((exceptional y).card:ℝ) ≤ 4 * (N y:ℝ) / (A y:ℝ)^20) :
    (∑ m ∈ exceptional y, (m.divisors.card:ℝ)) ≤ 64 * (N y:ℝ) / (A y:ℝ)^7 := by
  have hA := A_pos y
  have hN := N_pos y
  have hH : (harmonic (N y):ℝ) ≤ 8*(A y:ℝ)^2 :=
    (harmonic_le_one_add_log _).trans (log_N_bound y)
  have hH₀ : (0:ℝ) ≤ harmonic (N y) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  have hs := tau_cauchy (n := N y) (T := exceptional y) (filter_subset _ _)
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  calc
    _ ≤ (4 * (N y:ℝ) / (A y:ℝ)^20) * (N y * (8*(A y:ℝ)^2)^3) := by gcongr
    _ = 2048 * (N y:ℝ)^2 / (A y:ℝ)^14 := by field_simp; ring
    _ ≤ 4096 * (N y:ℝ)^2 / (A y:ℝ)^14 := by gcongr; norm_num
    _ = _ := by rw [div_pow,mul_pow,← pow_mul]; norm_num

theorem bad₁_bound :
    ∀ᶠ y : ℕ in atTop, ((bad₁ y).card:ℝ) ≤ 128 * (K y:ℝ) * X y / (A y:ℝ)^6 := by
  filter_upwards [bad₁_exact, exceptional_bound] with y hc he
  have hA := A_pos y
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul, Nat.cast_sum] at hc'
  refine hc'.trans ((mul_le_mul_of_nonneg_left (exceptional_tau he)
    (Nat.cast_nonneg (K y))).trans_eq ?_)
  rw [N,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

open Asymptotics

theorem bad₁_bigO :
    (fun y => ((bad₁ y).card : ℝ)) =O[atTop]
      (fun y => (K y:ℝ) * X y / (A y:ℝ)^6) := by
  apply IsBigO.of_bound 128
  filter_upwards [bad₁_bound] with y h
  rw [norm_of_nonneg (by positivity : 0 ≤ ((bad₁ y).card:ℝ)),
    norm_of_nonneg (by positivity : 0 ≤ (K y:ℝ) * X y / (A y:ℝ)^6)]
  exact h.trans_eq (by ring)

/-- Equation (11), with the same candidate scale as the dyadic prime lower bound. -/
theorem bad₁_littleO :
    (fun y => ((bad₁ y).card : ℝ)) =o[atTop]
      (fun y => (X y:ℝ) / log (X y)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [bad₁_bound,shape_eventually,A_top.eventually_ge_atTop (256/c)] with y h g hε
  have hA := A_pos y
  have hX := X_pos y
  have ha : (1:ℝ) ≤ A y := by exact_mod_cast hA
  have hK : (K y:ℝ) ≤ A y := by
    have := g.hdiv
    exact_mod_cast (show K y ≤ A y from le_trans (by omega) (A_ge_y (by have := g.hy; omega)))
  obtain ⟨hl,hu⟩ := log_X_bounds y
  have hl₀ : 0 < log (X y) := lt_of_lt_of_le (by positivity) hl
  have h₁ : (256:ℝ) ≤ c * (A y:ℝ)^3 := by
    have h₀ := (div_le_iff₀ hc).mp hε
    rw [mul_comm] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 3)) hc.le)
  rw [norm_of_nonneg (by positivity : 0 ≤ ((bad₁ y).card:ℝ)),
    norm_of_nonneg (by positivity : 0 ≤ (X y:ℝ) / log (X y))]
  refine h.trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hl₀]
  calc
    _ ≤ 128 * (A y:ℝ) * X y * (2 * (A y:ℝ)^2) := by gcongr
    _ = 256 * ((X y:ℝ) * (A y:ℝ)^3) := by ring
    _ ≤ (c * (A y:ℝ)^3) * ((X y:ℝ) * (A y:ℝ)^3) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

end P468Cover
end

end P468BadOne

