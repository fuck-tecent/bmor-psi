import Conjectures.Erdos.P468.BadOne
import Conjectures.Erdos.P468.SieveInput

/-! ## Summing the sieve bounds and selecting a surviving prime -/

section P468BadTwo

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Each divisor of a product admits a lift to a pair of divisors.
    No coprimality assumption is needed. -/
theorem tau_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun t => t.1 * t.2) := by
    intro d hd
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    exact mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,ha.ne'⟩,Nat.mem_divisors.mpr ⟨hv,hb.ne'⟩⟩,he⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

theorem tau_sq_le {u : ℕ} (hu : 0 < u) :
    (u^2).divisors.card ≤ u.divisors.card ^ 2 := by
  rw [sq,sq]
  exact tau_mul_le hu hu

theorem tau_twice_le {u : ℕ} (hu : 0 < u) :
    (2*u).divisors.card ≤ 2 * u.divisors.card := by
  have h := tau_mul_le (by decide : 0 < 2) hu
  rw [Nat.prime_two.divisors,card_pair (by decide : (1:ℕ) ≠ 2)] at h
  exact h

def iw (a : ℕ) : ℝ := 1 / (a:ℝ)^2

theorem iw_nonneg (a : ℕ) : 0 ≤ iw a := by unfold iw; positivity

theorem iw_sum (n : ℕ) : (∑ i ∈ Ioc 0 n, iw i) ≤ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_Ioc_consecutive iw (by decide : 0 ≤ 1) hn]
  have hs : (∑ i ∈ Ioc 0 1, iw i) = 1 := by
    rw [show Ioc 0 1 = ({1} : Finset ℕ) by decide, sum_singleton]
    norm_num [iw]
  rw [hs]
  have he : (∑ i ∈ Ioc 1 n, iw i) ≤ 2 := by
    simpa only [iw, Nat.cast_one, div_one] using (square_tail (y := 1) (M := n) (by decide))
  linarith

theorem iw_multiples (n d : ℕ) :
    (∑ m ∈ Ioc 0 n with d ∣ m, iw m) ≤ ∑ v ∈ Ioc 0 n, iw d * iw v := by
  have hinj : Set.InjOn (fun m : ℕ => m / d) ↑((Ioc 0 n).filter fun m => d ∣ m) := by
    intro a ha b hb he
    have h := congrArg (fun x => x*d) he
    simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2,
      Nat.div_mul_cancel (mem_filter.mp hb).2] using h
  refine sum_le_sum_of_injOn (fun m => m / d) hinj ?_ ?_
    (fun i _ _ => mul_nonneg (iw_nonneg _) (iw_nonneg _))
  · rintro _ hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) (Nat.pos_of_dvd_of_pos hd h₁),
      (Nat.div_le_self _ _).trans h₂⟩
  · intro m h
    have hd := (mem_filter.mp h).2
    have e (a b : ℕ) : iw (a*b) = iw a * iw b := by
      rw [iw,iw,iw,Nat.cast_mul,mul_pow]; ring
    exact le_of_eq ((congrArg iw (Nat.mul_div_cancel' hd)).symm.trans (e d (m/d)))

/-- Reuse the divisor-pair encoding with weight 1/m², then bound all four
    independent finite sums. -/
theorem tau_sq_weighted (n : ℕ) :
    (∑ m ∈ Ioc 0 n, (m.divisors.card:ℝ)^2 * iw m) ≤ 81 := by
  have hinj : Function.Injective encodePair :=
    Function.LeftInverse.injective (g := decodePair) decode_encode
  have hi : (divisorPairs n).image encodePair ⊆ multipleData n :=
    image_subset_iff.mpr fun _ h => pair_maps n h
  calc
    _ = ∑ t ∈ divisorPairs n, iw t.1 := by
      rw [divisorPairs,sum_sigma]
      simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq]
    _ ≤ ∑ t ∈ multipleData n, iw t.2.2.2 :=
      sum_le_sum_of_injOn encodePair hinj.injOn hi (fun _ _ => le_rfl) (fun _ _ _ => iw_nonneg _)
    _ ≤ ∑ g ∈ Ioc 0 n, ∑ a ∈ Ioc 0 n, ∑ b ∈ Ioc 0 n, ∑ v ∈ Ioc 0 n,
          iw (g*a*b) * iw v := by
      simp only [multipleData, sum_sigma]
      exact sum_le_sum fun g _ => sum_le_sum fun a _ => sum_le_sum fun b _ => iw_multiples n _
    _ = (∑ m ∈ Ioc 0 n, iw m)^4 := by
      rw [show (∑ m ∈ Ioc 0 n, iw m)^4 =
        (∑ m ∈ Ioc 0 n, iw m) * ((∑ m ∈ Ioc 0 n, iw m) *
        ((∑ m ∈ Ioc 0 n, iw m) * (∑ m ∈ Ioc 0 n, iw m))) by ring]
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun v _ => ?_
      simp only [iw, Nat.cast_mul]
      ring
    _ ≤ 81 := (pow_le_pow_left₀ (sum_nonneg (fun i _ => iw_nonneg i)) (iw_sum n) 4).trans_eq
      (by norm_num)

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Keep precisely the base and nonzero-offset restrictions for the sieve. -/
def bases (y : ℕ) :=
  (Ioc 0 (N y)).filter fun b => isBase b ∧ b^4 ≤ N y ∧ offset y b ≠ 0

theorem mem_bases {y b : ℕ} :
    b ∈ bases y ↔ isBase b ∧ b^4 ≤ N y ∧ offset y b ≠ 0 := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨hb,hbn,hd⟩
    have hb₀ := isBase_pos hb
    have hle : b ≤ b^4 := by simpa using Nat.pow_le_pow_right hb₀ (by decide : 1 ≤ 4)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb₀,hle.trans hbn⟩,hb,hbn,hd⟩

def tauWeight (b : ℕ) := (b.divisors.card:ℝ) / b

theorem tauWeight_nonneg (b : ℕ) : 0 ≤ tauWeight b := by unfold tauWeight; positivity

theorem square_weight {u : ℕ} (hu : 0 < u) :
    tauWeight (u^2) ≤ (u.divisors.card:ℝ)^2 * iw u := by
  rw [tauWeight,iw,← mul_div_assoc,mul_one,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast tau_sq_le hu) (by positivity)

theorem twice_square_weight {u : ℕ} (hu : 0 < u) :
    tauWeight (2*u^2) ≤ (u.divisors.card:ℝ)^2 * iw u := by
  refine le_trans ?_ (square_weight hu)
  unfold tauWeight
  have ht : ((2*u^2).divisors.card:ℝ) ≤ 2 * ((u^2).divisors.card:ℝ) := by
    exact_mod_cast tau_twice_le (by positivity : 0 < u^2)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2 * ((u^2:ℕ):ℝ))).trans_eq
    (by field_simp)

theorem base_weight (y : ℕ) :
    (∑ b ∈ bases y, tauWeight b) ≤ 162 := by
  let S := Ioc 0 (N y)
  let T := S.image (fun u => u^2)
  let U' := S.image (fun u => 2*u^2)
  have sub : bases y ⊆ T ∪ U' := by
    intro b hb
    have hbn := (mem_Ioc.mp (mem_filter.mp hb).1).2
    obtain ⟨u,hu,he⟩ := (mem_bases.mp hb).1
    have h₁ : u ≤ u^2 := by simpa using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
    have hus : u ∈ S := mem_Ioc.mpr ⟨hu,by rcases he with h|h <;> omega⟩
    rcases he with h | h
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨u,hus,h.symm⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨u,hus,h.symm⟩))
  have hs (f : ℕ → ℕ) (hf : ∀ u : ℕ, 0 < u →
      tauWeight (f u) ≤ (u.divisors.card:ℝ)^2 * iw u) :
      (∑ b ∈ S.image f, tauWeight b) ≤ 81 := by
    refine (sum_image_le_of_nonneg (fun b _ => tauWeight_nonneg b)).trans ?_
    exact (sum_le_sum fun u h => hf u (mem_Ioc.mp h).1).trans (tau_sq_weighted _)
  have ht : (∑ b ∈ T, tauWeight b) ≤ 81 := hs _ (fun _ => square_weight)
  have hu : (∑ b ∈ U', tauWeight b) ≤ 81 := hs _ (fun _ => twice_square_weight)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => tauWeight_nonneg b)).trans ?_
  have hi : 0 ≤ ∑ b ∈ T ∩ U', tauWeight b := sum_nonneg fun b _ => tauWeight_nonneg b
  linarith only [ht,hu,hi,sum_union_inter (s₁ := T) (s₂ := U') (f := tauWeight)]

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- Keep the signed offset in the equation. -/
def solutions (y j b B q : ℕ) :=
  (candidates (X y)).filter fun P : ℕ =>
    (coeff y j : ℤ) * P = (B:ℤ) * q + offset y b

theorem solution_unique {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) (b B q : ℕ) :
    (solutions y j b B q).card ≤ 1 := by
  have hc : (coeff y j:ℤ) ≠ 0 := by exact_mod_cast (coeff_pos g hj).ne'
  refine card_le_one.mpr fun P hP Q hQ => ?_
  exact Int.natCast_inj.mp (mul_left_cancel₀ hc
    ((mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm))

/-- The unions may overlap. Only admissible nonzero offsets appear in the b-sum. -/
theorem bad₂_fiber_count :
    ∀ᶠ y in atTop, (bad₂ y).card ≤
      ∑ j ∈ Icc 1 (K y), ∑ b ∈ bases y, ∑ B ∈ sums b, (fiber y j b B).card := by
  filter_upwards [bad₂_fiber, regular_eventually] with y h g
  let F := fun j b B => (fiber y j b B).biUnion (solutions y j b B)
  let E := fun j b => (sums b).biUnion (F j b)
  let T := fun j => (bases y).biUnion (E j)
  have hs : bad₂ y ⊆ (Icc 1 (K y)).biUnion T := by
    intro P hp
    obtain ⟨j,hj,b,hb,hbn,B,hB,hd,q,hq,he⟩ := h P hp
    have hs : P ∈ solutions y j b B q := mem_filter.mpr ⟨(mem_bad₂.mp hp).1, he⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨b,mem_bases.mpr ⟨hb,hbn,hd⟩,
      mem_biUnion.mpr ⟨B,hB,mem_biUnion.mpr ⟨q,hq,hs⟩⟩⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum fun j hj => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun b _ => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun B _ => ?_)
  exact (card_biUnion_le_card_mul _ _ 1 (fun q _ => solution_unique g hj b B q)).trans_eq
    (Nat.mul_one _)

def sieveScale (y : ℕ) : ℝ :=
  (N y:ℝ) * (log (log (N y)))^4 / (log (N y))^2

theorem bad₂_sieve_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in atTop, ((bad₂ y).card:ℝ) ≤ C * K y * sieveScale y := by
  obtain ⟨c,hc,hf⟩ := fiber_bound
  refine ⟨162*c, by positivity, ?_⟩
  filter_upwards [bad₂_fiber_count,hf] with y hcount hf'
  have h₀ : 0 ≤ sieveScale y := by unfold sieveScale; positivity
  have hb (j) (hj : j ∈ Icc 1 (K y)) (b) (h : b ∈ bases y) :
      (∑ B ∈ sums b, ((fiber y j b B).card:ℝ)) ≤ tauWeight b * (c * sieveScale y) := by
    obtain ⟨hb,hbn,hd⟩ := mem_bases.mp h
    calc
      _ ≤ ∑ _B ∈ sums b, c * sieveScale y / b := by
        refine sum_le_sum fun B hB => (hf' j hj b hb hbn hd B hB).trans_eq ?_
        unfold sieveScale
        ring
      _ = ((sums b).card:ℝ) * (c * sieveScale y / b) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (b.divisors.card:ℝ) * (c * sieveScale y / b) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sums_card b)) (by positivity)
      _ = _ := by unfold tauWeight; ring
  have ht (j) (hj : j ∈ Icc 1 (K y)) :
      (∑ b ∈ bases y, ∑ B ∈ sums b, ((fiber y j b B).card:ℝ)) ≤ 162 * (c * sieveScale y) := by
    refine (sum_le_sum (hb j hj)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (base_weight y) (by positivity)
  have hh := Nat.cast_le (α := ℝ) |>.mpr hcount
  simp only [Nat.cast_sum] at hh
  refine (hh.trans (sum_le_sum ht)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

open Asymptotics

theorem logA_top : Tendsto (fun y => log (A y)) atTop atTop :=
  tendsto_log_atTop.comp A_top

theorem logN_lower (y : ℕ) : (A y:ℝ)^2 ≤ log (N y) := by
  have hx := X_pos y
  have hxn : X y ≤ N y := by have := two_X_le_N y; omega
  exact (log_X_bounds y).1.trans (log_le_log (by positivity) (Nat.cast_le.mpr hxn))

theorem sieveScale_bound {y : ℕ} (hl : 1 ≤ log (A y)) :
    sieveScale y ≤ 20000 * X y * (log (A y))^4 / (A y:ℝ)^3 := by
  have ha := A_pos y
  have ha' : (1:ℝ) ≤ A y := by exact_mod_cast ha
  have hl₁ : 1 ≤ log (N y) := (one_le_pow₀ ha').trans (logN_lower y)
  have hl₂ := log_nonneg hl₁
  have hlog : log (log (N y)) ≤ 10 * log (A y) := by
    have h := log_le_log (zero_lt_one.trans_le hl₁)
      (show log (N y) ≤ 8*(A y:ℝ)^2 by linarith only [log_N_bound y])
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at h
    linarith only [h,hl,log_le_self (by norm_num : (0:ℝ) ≤ 8)]
  calc
    _ ≤ (N y:ℝ) * (10 * log (A y))^4 / ((A y:ℝ)^2)^2 := by
      unfold sieveScale
      exact div_le_div₀ (by positivity) (by gcongr) (by positivity)
        (pow_le_pow_left₀ (sq_nonneg _) (logN_lower y) 2)
    _ = _ := by
      rw [N, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring

theorem bad₂_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℕ in atTop, ((bad₂ y).card:ℝ) ≤
      C * ((K y:ℝ) * X y * (log (A y))^4 / (A y:ℝ)^3) := by
  obtain ⟨c,hc,h⟩ := bad₂_sieve_bound
  refine ⟨20000*c,by positivity,?_⟩
  filter_upwards [h,logA_top.eventually_ge_atTop 1] with y hy hl
  refine hy.trans ((mul_le_mul_of_nonneg_left (sieveScale_bound hl)
    (by positivity : 0 ≤ c * K y)).trans_eq ?_)
  ring

theorem bad₂_bigO :
    (fun y => ((bad₂ y).card : ℝ)) =O[atTop]
      (fun y => (K y:ℝ) * X y * (log (A y))^4 / (A y:ℝ)^3) := by
  obtain ⟨c,_,h⟩ := bad₂_bound
  apply IsBigO.of_bound c
  filter_upwards [h] with y hy
  rw [norm_of_nonneg (by positivity : 0 ≤ ((bad₂ y).card:ℝ)),
    norm_of_nonneg (by positivity : 0 ≤ (K y:ℝ) * X y * (log (A y))^4 / (A y:ℝ)^3)]
  exact hy

theorem bad_estimates : P468Spec.badEstimates bad₁ bad₂ :=
  ⟨bad₁_bigO, bad₂_bigO⟩

end P468Cover
end

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

open Asymptotics Topology

theorem K_top : Tendsto K atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/4)).comp L_top)

theorem X_top : Tendsto X atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (show Tendsto (fun x : ℕ => x) atTop atTop from tendsto_id)
  filter_upwards [X_growth,eventually_ge_atTop (1:ℕ)] with y hx hy
  change y ≤ X y
  have h₁ := (size_X hx).1
  have h₂ := A_ge_y hy
  omega

theorem logX_pos (y : ℕ) : 0 < log (X y) := by
  have ha := A_pos y
  exact lt_of_lt_of_le (by positivity) (log_X_bounds y).1

theorem K_log_ratio :
    Tendsto (fun y => (K y:ℝ) * (log (A y))^4 / (A y:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun y => (log (A y))^5 / (A y:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 5 (by norm_num)).comp A_top
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [shape_eventually] with y g
  have hu := g.hU
  have hy := g.hy
  have hy₀ : 1 ≤ y := by omega
  have hk : (K y:ℝ) ≤ log (A y) := by
    calc
      _ ≤ (K y:ℝ) + 1 := by linarith
      _ ≤ ((K y:ℝ)+1) * U y^2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
      _ ≤ L y := g.hKU
      _ ≤ _ := log_le_log (by positivity) (Nat.cast_le.mpr (A_ge_y hy₀))
  rw [pow_succ' (log (A y)) 4]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)

theorem second_scale_littleO :
    (fun y => (K y:ℝ) * X y * (log (A y))^4 / (A y:ℝ)^3) =o[atTop]
      (fun y => (X y:ℝ) / log (X y)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [K_log_ratio.eventually_le_const (half_pos hc)] with y h
  have ha := A_pos y
  have hx := X_pos y
  have hl := logX_pos y
  have hk := (div_le_iff₀ (by positivity : (0:ℝ) < A y)).mp h
  rw [norm_of_nonneg (by positivity : 0 ≤ (K y:ℝ)*X y*(log (A y))^4/(A y:ℝ)^3),
    norm_of_nonneg (by positivity : 0 ≤ (X y:ℝ)/log (X y)), ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hl]
  calc
    _ ≤ (K y:ℝ) * X y * (log (A y))^4 * (2*(A y:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (log_X_bounds y).2 (by positivity)
    _ = ((K y:ℝ) * (log (A y))^4) * (X y * (2*(A y:ℝ)^2)) := by ring
    _ ≤ (c/2 * (A y:ℝ)) * (X y * (2*(A y:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

theorem bad₂_littleO :
    (fun y => ((bad₂ y).card:ℝ)) =o[atTop] (fun y => (X y:ℝ)/log (X y)) :=
  bad₂_bigO.trans_isLittleO second_scale_littleO

/-- A factor 1/8 for both bad sets together leaves a strict margin against 1/4. -/
theorem candidate_margin :
    ∀ᶠ y : ℕ in atTop, (bad₁ y).card + (bad₂ y).card < (candidates (X y)).card := by
  have h := (bad₁_littleO.add bad₂_littleO).def (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [h,X_top.eventually dyadic_lower] with y hbad hgood
  have hx := X_pos y
  have hl := logX_pos y
  rw [norm_of_nonneg (by positivity : 0 ≤ ((bad₁ y).card:ℝ) + (bad₂ y).card),
    norm_of_nonneg (by positivity : 0 ≤ (X y:ℝ) / log (X y))] at hbad
  have hm : 1/8 * ((X y:ℝ) / log (X y)) < (X y:ℝ) / (4*log (X y)) := by
    field_simp
    norm_num
  exact_mod_cast (hbad.trans_lt (hm.trans_le hgood))

end P468Cover
end

end P468BadTwo

