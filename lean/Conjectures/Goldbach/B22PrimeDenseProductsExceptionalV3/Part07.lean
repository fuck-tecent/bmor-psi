import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part06

namespace B22V3Proof

/- Source unit DirectLarge.lean -/
section UnitDirectLarge
/- Keep the same continuous frequency interval and the strict cutoff of
   (45). Only the moment used to estimate its exceptional set changes. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 MeasureTheory
open scoped Classical

lemma larger_area {a : ℕ → ℂ} {N r : ℕ} {C U V : ℝ} (h : SupportedDir a N 2 (2*C) U)
    (hc : 0 < C) (K m : ℕ) (hv : 0 < V) :
    ((largeList a N r V (C/logs N^K)).card:ℝ) *
      (1/(4*logs N^(K+3)) * ((C/logs N^K)/2)^m) ≤
    ∑ χ ∈ primList r, ∫ t in -(V+1)..V+1, ‖charPoly a N χ (-t)‖^m := by
  have hl := logs_pos N
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show largeList a N r V (C/logs N^K) ⊆ primList r from filter_subset _ _) (fun _ _ _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)))
  refine sum_le_sum fun χ hχ => ?_
  obtain ⟨t,ht,hp⟩ := (mem_filter.mp hχ).2
  refine high_point_area m (continuous_charPoly_neg a N χ) (h.variation χ t)
    (by positivity) (by positivity) (by positivity) ?_ ?_ ht hp
  · exact (one_div_le_one_div_of_le (by positivity)
      (by linarith [pow_pos hl (K+3)] : 2*logs N^(K+3) ≤ 4*logs N^(K+3))).trans (window_info N K).2
  · rw [pow_add _ K 3]
    exact le_of_eq (by norm_num; field_simp; norm_num)

lemma divide_area {X C L A : ℝ} (hC : 0 < C) (hL : 0 < L)
    (K m d : ℕ) (h : X * (1/(4*L^(K+3)) * ((C/L^K)/2)^m) ≤ A*(2*C)^m*L^d) :
    X ≤ A * 4^(m+1) * L^(K*(m+1)+3+d) := by
  have he : (1/(4*L^(K+3)) * ((C/L^K)/2)^m) =
      C^m / ((4*2^m)*L^(K*(m+1)+3)) := by
    rw [div_pow,div_pow,Nat.mul_succ,pow_add L (K*m+K),pow_add L (K*m),
      pow_mul,pow_add _ K 3]
    ring
  rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hC m)).mp
  refine h.trans ?_
  rw [pow_add L (K*(m+1)+3) d,mul_pow (2:ℝ) C,pow_succ (4:ℝ),
      show (4:ℝ)^m=2^m*2^m by rw [←mul_pow]; norm_num]
  exact le_of_eq (by ring)

/- Keep the moment constant symbolic when taking fixed high moments.
   Its exact value is used only in the area bound. -/
lemma moment_constant_exists (l : ℕ) : ∃ C : ℝ, C =
    8 * Real.pi^3 * (l+1:ℝ)^((2*l)*(2*l)+1) * 4^(2*l+1) ∧ 0 < C := by
  refine ⟨_, rfl, ?_⟩
  positivity

def sparseConst (l : ℕ) : ℝ := (moment_constant_exists l).choose

lemma sparseConst_eq (l : ℕ) : sparseConst l =
    8 * Real.pi^3 * (l+1:ℝ)^((2*l)*(2*l)+1) * 4^(2*l+1) := (moment_constant_exists l).choose_spec.1

lemma sparseConst_pos (l : ℕ) : 0 < sparseConst l := (moment_constant_exists l).choose_spec.2

theorem large_primitive {a : ℕ → ℂ} {N r : ℕ} {C U V : ℝ}
    (h : SupportedDir a N 2 (2*C) U) (hc : 0 < C) (K l : ℕ)
    (hr : 1 ≤ r) (hv : 0 < V) (hs : (r:ℝ)^2*(V+1) ≤ U^l) :
    ((largeList a N r V (C/logs N^K)).card:ℝ) ≤
      sparseConst l * logs N ^ (K*(2*l+1)+3+((2*l)*(2*l)+1)) := by
  have hh := h.moment l r (show 0 < V+1 by positivity)
  have hb := (larger_area h hc K (2*l) hv (r := r)).trans ((single_le_sum
    (f := fun q => ∑ χ ∈ primList q, ∫ t in -(V+1)..V+1, ‖charPoly a N χ (-t)‖^(2*l))
    (fun _ _ => sum_nonneg fun _ _ => intervalIntegral.integral_nonneg
      (by linarith) (fun _ _ => by positivity)) (mem_Icc.mpr ⟨hr,le_rfl⟩)).trans hh)
  have hu := h.U0
  have hl := logs_pos N
  have ha : 1+(r:ℝ)^2*(V+1)/U^l ≤ 2 := by
    linarith [(div_le_one (pow_pos hu l)).mpr hs]
  rw [sparseConst_eq]
  apply divide_area hc hl K (2*l) ((2*l)*(2*l)+1)
  refine hb.trans ?_
  have h' := pow_le_pow_left₀ (logs_pos _).le (logs_power N l) ((2*l)*(2*l)+1)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*Real.pi^3 by positivity))
    (show 0 ≤ (2*C)^(2*l) by positivity)) h' (by have := logs_pos (N^l); positivity)
    (by positivity)).trans ?_
  rw [mul_pow _ (logs N)]
  apply le_of_eq
  ring



end B22Direct
end
end UnitDirectLarge

/- Source unit DirectSpan.lean -/
section UnitDirectSpan
/- A lower order moment is enough when q is small. We do not change
   the character set at any point of the frequency interval. -/
noncomputable section
namespace B22Direct
open B22V2 Finset B22Finite
open scoped Classical

lemma span_two {N r h l : ℕ} {V : ℝ} (hl : 0 < l) (hd : l ≤ h) (hv : 0 < V)
    (hV : (↑(r*h:ℕ):ℝ)^2*(V+1) ≤ (N:ℝ)^(1/2:ℝ)) :
    (r:ℝ)^2*(V+1) ≤ ((N:ℝ)^(1/4:ℝ)/l)^2 := by
  rw [div_pow,le_div_iff₀ (by positivity),mul_right_comm,← mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)*l)
    (show (r:ℝ)*l ≤ ↑(r*h:ℕ) by exact_mod_cast Nat.mul_le_mul_left r hd)
    2) (by positivity : 0 ≤ V+1)).trans (hV.trans (le_of_eq ?_))
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma span_six {N Q r h l : ℕ} {V : ℝ} (_hr : 0 < r) (hl : 0 < l)
    (hd : l ≤ h) (hv : 0 < V) (hQ : (Q:ℝ) ≤ (N:ℝ)^(1/3:ℝ)) (hq : r*h ≤ Q)
    (hh : (h:ℝ) ≤ ((r*h:ℕ):ℝ)^(3/5:ℝ))
    (hV : (Q:ℝ)^2*(V+1) ≤ (N:ℝ)^(7/10:ℝ)) :
    (r:ℝ)^2*(V+1) ≤ ((N:ℝ)^(1/4:ℝ)/l)^6 := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have h₁ : (l:ℝ) ≤ (N:ℝ)^(1/5:ℝ) := by
    have he : ((r*h:ℕ):ℝ) ≤ (N:ℝ)^(1/3:ℝ) := le_trans (by exact_mod_cast hq) hQ
    refine (show (l:ℝ) ≤ h by exact_mod_cast hd).trans (hh.trans ?_)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) he (show (0:ℝ) ≤ 3/5 by norm_num)).trans ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hn : (0:ℝ) < N := by
    by_contra! hn
    have he : (N:ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [he,Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0)] at h₁
    linarith
  have h₂ : (r:ℝ)*l ≤ Q := by exact_mod_cast (Nat.mul_le_mul_left r hd).trans hq
  rw [div_pow,le_div_iff₀ (pow_pos hp _)]
  calc
    _ = ((r:ℝ)*l)^2*(V+1)*(l:ℝ)^4 := by ring
    _ ≤ (N:ℝ)^(7/10:ℝ)*((N:ℝ)^(1/5:ℝ))^4 :=
      mul_le_mul ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)).trans hV)
        (pow_le_pow_left₀ (by positivity) h₁ 4) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
      norm_num

def sparseMass (N K q : ℕ) :=
  (sparseConst 2 + sparseConst 6) * logs N^(K*5+20) * (q:ℝ)^(1/40:ℝ)

lemma sparseMass_pos (N K : ℕ) {q : ℕ} (hq : 0 < q) : 0 < sparseMass N K q := by
  have := logs_pos N
  have := sparseConst_pos 2
  have := sparseConst_pos 6
  unfold sparseMass
  positivity

lemma small_branch (N K : ℕ) {q : ℕ} (hq : 0 < q) :
    sparseConst 2 * logs N^(K*(2*2+1)+3+((2*2)*(2*2)+1)) ≤ sparseMass N K q := by
  have h₁ := sparseConst_pos 2
  have h₂ := sparseConst_pos 6
  have hl := logs_pos N
  have ht : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  unfold sparseMass
  rw [show K*(2*2+1)+3+((2*2)*(2*2)+1) = K*5+20 by omega]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂.le) (by positivity)).trans ?_
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht (by norm_num))

lemma large_branch {N K q : ℕ}
    (hs : logs N^(K*13+148) ≤ (N:ℝ)^(1/300:ℝ))
    (hq : (N:ℝ)^(2/15:ℝ) ≤ q) :
    sparseConst 6 * logs N^(K*(2*6+1)+3+((2*6)*(2*6)+1)) ≤ sparseMass N K q := by
  have h₁ := sparseConst_pos 2
  have h₂ := sparseConst_pos 6
  have hl := logs_pos N
  have he : logs N^(K*13+148) ≤ (q:ℝ)^(1/40:ℝ) := by
    refine hs.trans (le_trans ?_ (Real.rpow_le_rpow (by positivity) hq
      (by norm_num : (0:ℝ) ≤ 1/40)))
    rw [←Real.rpow_mul (by positivity)]
    norm_num
  rw [show K*(2*6+1)+3+((2*6)*(2*6)+1) = K*13+148 by omega]
  exact mul_le_mul ((le_add_of_nonneg_left h₁.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (logs_ge N)))) he
    (by positivity) (by positivity)



end B22Direct
end
end UnitDirectSpan

/- Source unit DirectCount.lean -/
section UnitDirectCount
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2
open scoped Classical

variable {a : ℕ → ℂ} {N r h q : ℕ} {V : ℝ}

theorem primitive_count (ha : SupportedDir a N 2 2 ((N:ℝ)^(1/4:ℝ))) (K : ℕ)
    (hr : 0 < r) (hh : 0 < h) (hn : 1 ≤ N) (hv : 0 < V)
    (hq : (↑(r*h:ℕ):ℝ) ≤ (N:ℝ)^(1/3:ℝ))
    (hV : (↑(r*h:ℕ):ℝ)^2*(V+1) ≤ (↑(r*h:ℕ):ℝ)*(N:ℝ)^(11/30:ℝ))
    (hs : logs N^(K*13+148) ≤ (N:ℝ)^(1/300:ℝ)) :
    ((primForbidden a N K r h V).card:ℝ) ≤
       ((r*h:ℕ):ℝ)^(2/5:ℝ) + divCount (r*h)^2 * sparseMass N K (r*h) := by
  have hpq := Nat.mul_pos hr hh
  have hst := sparseMass_pos N K hpq
  have hpN : (0:ℝ) < N := by exact_mod_cast hn
  unfold primForbidden
  split
  · next he =>
    apply le_add_of_nonneg_of_le (by positivity)
    refine (union_card_real _ _).trans ?_
    have h₀ : divCount h ≤ divCount (r*h) :=
      divCount_dvd hpq.ne' (dvd_mul_left h r)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (divCount_nonneg _) h₀ 2) hst.le)
    refine le_trans (sum_le_sum fun k hk => union_card_real k.divisors
      (fun l => largeList (extracted a N l (k/l)) N r V (divCount l / logs N^K))) ?_
    refine divisor_double_bound hst.le (fun k hk l hl => ?_)
    have hp := Nat.pos_of_mem_divisors hl
    have hd := (Nat.le_of_dvd (Nat.pos_of_mem_divisors hk) (Nat.dvd_of_mem_divisors hl)).trans
      (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hk))
    have ht := ha.extract hp (k/l)
    rcases le_total (↑(r*h:ℕ):ℝ) ((N:ℝ)^(2/15:ℝ)) with h₁ | h₂
    · have he' : (↑(r*h:ℕ):ℝ)^2*(V+1) ≤ (N:ℝ)^(1/2:ℝ) := by
        refine hV.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_)
        rw [← Real.rpow_add hpN]
        norm_num
      exact (large_primitive ht (divCount_pos hp) K 2 hr hv
        (span_two hp hd hv he')).trans (small_branch N K hpq)
    · have he' : (↑(r*h:ℕ):ℝ)^2*(V+1) ≤ (N:ℝ)^(7/10:ℝ) := by
        refine hV.trans ((mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_)
        rw [← Real.rpow_add hpN]
        norm_num
      exact (large_primitive ht (divCount_pos hp) K 6 hr hv
        (span_six hr hp hd hv hq le_rfl he he')).trans (large_branch hs h₂)
  · next he =>
    exact (prim_count hr).trans ((small_source hr hh he).trans (le_add_of_nonneg_right (by positivity)))

def spikeCap (N K q : ℕ) :=
  divCount q * (q:ℝ)^(2/5:ℝ) + divCount q^3 * sparseMass N K q

theorem count_spikes (ha : SupportedDir a N 2 2 ((N:ℝ)^(1/4:ℝ))) (K : ℕ)
    (hq : 0 < q) (hn : 1 ≤ N) (hv : 0 < V)
    (hu : (q:ℝ) ≤ (N:ℝ)^(1/3:ℝ))
    (hV : (q:ℝ)^2*(V+1) ≤ (q:ℝ)*(N:ℝ)^(11/30:ℝ))
    (hs : logs N^(K*13+148) ≤ (N:ℝ)^(1/300:ℝ)) :
    ((spikes a N K V q).card:ℝ) ≤ spikeCap N K q := by
  unfold spikes
  refine (union_card_real _ _).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ ((q:ℝ)^(2/5:ℝ)+divCount q^2*sparseMass N K q) ?_) ?_
  · intro r hr
    have hp := Nat.pos_of_mem_divisors hr
    have ht := Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hr)) hp
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    have hl := primitive_count ha K hp ht hn hv (by rw [he]; exact hu) (by rw [he]; exact hV) hs
    rwa [he] at hl
  · rw [nsmul_eq_mul]
    unfold spikeCap divCount
    exact le_of_eq (by ring)

end B22Direct
end
end UnitDirectCount

/- Source unit DirectRatio.lean -/
section UnitDirectRatio
/- The contributions of the small conductors and the large short
   polynomials are treated separately, even after taking matrix norms. -/
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite Filter Real
open scoped Classical

def sparseCoeff := sparseConst 2 + sparseConst 6

lemma coeff_pos : 0 < sparseCoeff := add_pos (sparseConst_pos _) (sparseConst_pos _)


lemma cap_bound (N K : ℕ) {q : ℕ} (hq : 0 < q)
    (hd : divCount q ≤ (q:ℝ)^(1/120:ℝ)) :
    spikeCap N K q ≤ (q:ℝ)^(5/12:ℝ) +
      sparseCoeff * logs N^(K*5+20) * (q:ℝ)^(1/20:ℝ) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hi := sparseMass_pos N K hq
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
    rw [←Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (divCount_nonneg _) hd 3) hi.le).trans ?_
    rw [sparseMass,←Real.rpow_mul_natCast hq0.le,mul_left_comm,←Real.rpow_add hq0]
    norm_num [sparseCoeff]

lemma power_from_level {L x t : ℝ} {J m : ℕ} (hl : 1 ≤ L) (ht : 0 ≤ t)
    (hx : L^J ≤ x) (he : (m:ℝ) ≤ (J:ℝ)*t) : L^m ≤ x^t := by
  have hp : 0 < L := by linarith
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hx ht)
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hl he

structure Level (K J m : ℕ) : Prop where
  first : 12*(m+3) ≤ J
  second : 20*(K*5+20+(m+3)) ≤ 9*J

lemma cap_at_level {N K J m q : ℕ} (hq : 0 < q)
    (hd : divCount q ≤ (q:ℝ)^(1/120:ℝ)) (hj : logs N^J ≤ (q:ℝ))
    (he : Level K J m) :
    spikeCap N K q * logs N^(m+3) ≤ (1+sparseCoeff)*√(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hc := coeff_pos
  have hl := logs_pos N
  have h₁ : logs N^(m+3) ≤ (q:ℝ)^(1/12:ℝ) := by
    apply power_from_level (logs_ge N) (by norm_num) hj
    rw [mul_one_div,le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast he.first
  have h₂ : logs N^(K*5+20+(m+3)) ≤ (q:ℝ)^(9/20:ℝ) := by
    apply power_from_level (logs_ge N) (by norm_num) hj
    rw [←mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm, mul_comm _ (9:ℝ)]
    exact_mod_cast he.second
  refine (mul_le_mul_of_nonneg_right (cap_bound N K hq hd) (by positivity)).trans ?_
  rw [add_mul,add_mul,one_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [←Real.rpow_add hp,Real.sqrt_eq_rpow]
    norm_num
  · rw [mul_right_comm _ ((q:ℝ)^(1/20:ℝ)),mul_assoc sparseCoeff _ (logs N^(m+3)),←pow_add]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hc.le)
      (by positivity)).trans ?_
    rw [mul_assoc,←Real.rpow_add hp,Real.sqrt_eq_rpow]
    norm_num

theorem cap_ratio {N K J m q : ℕ} (hq : 0 < q) (hN : q ≤ N)
    (hd : divCount q ≤ (q:ℝ)^(1/120:ℝ)) (hj : logs N^J ≤ (q:ℝ))
    (hc : 2*(1+sparseCoeff) ≤ logs N) (he : Level K J m) :
    spikeCap N K q * (2*√(q:ℝ)) / q.totient ≤ 1/logs N^m := by
  have hf := cap_at_level hq hd hj he
  have hL := logs_pos N
  have ht := totient_harmonic hq hN
  have hφ := tot_pos hq
  apply (le_div_iff₀ (pow_pos hL m)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hL 3)
  calc
    _ = (spikeCap N K q * logs N^(m+3)) * (2*√(q:ℝ)) / q.totient := by rw [pow_add]; ring
    _ ≤ (1+sparseCoeff)*√(q:ℝ) * (2*√(q:ℝ)) / q.totient :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
    _ = 2*(1+sparseCoeff) * ((q:ℝ)/q.totient) := by
      rw [mul_mul_mul_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
      ring
    _ ≤ logs N * logs N^2 := mul_le_mul hc ht (by positivity) hL.le
    _ = _ := by ring

end B22Direct
end
end UnitDirectRatio

/- Source unit DirectMatrix.lean -/
section UnitDirectMatrix
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite Filter Real
open scoped Classical

lemma Level.eventual_ratio {K J m : ℕ} (he : Level K J m) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → logs N^J ≤ (q:ℝ) →
      spikeCap N K q * (2*√(q:ℝ)) / q.totient ≤ 1/logs N^m := by
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.1
    (divisor_subpower (by norm_num : (0:ℝ)<1/120))
  filter_upwards [logs_tendsto.eventually (eventually_ge_atTop (2*(1+sparseCoeff))),
    logs_tendsto.eventually (eventually_ge_atTop (q₀:ℝ))] with N hc hN
  intro q hq hu hj
  have ht := he.first
  have hl : (q₀:ℝ) ≤ q :=
    hN.trans ((le_self_pow₀ (logs_ge N) (by omega : J ≠ 0)).trans hj)
  exact cap_ratio hq hu (hq₀ q (by exact_mod_cast hl) q (mem_Icc.mpr ⟨hq,le_rfl⟩)) hj hc he

lemma capped_sq {q N K : ℕ} {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : A ≤ spikeCap N K q) (hb : B ≤ spikeCap N K q)
    (he : spikeCap N K q * (2*√(q:ℝ)) / q.totient ≤ 1/M) :
    A * B * (2*q) / (q.totient:ℝ)^2 ≤ (1/M)^2 := by
  have hc := hA.trans ha
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [div_pow,mul_pow _ (2*√(q:ℝ)),mul_pow 2,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine mul_le_mul ?_ (by nlinarith [Nat.cast_nonneg (α := ℝ) q]) (by positivity) (sq_nonneg _)
  rw [sq]
  exact mul_le_mul ha hb hB hc

variable {q : ℕ} [NeZero q]

theorem capped_pair {p : ℕ} [Fact p.Prime] (hqp : q < p) {N K : ℕ} {M : ℝ}
    (he : spikeCap N K q * (2*√(q:ℝ)) / q.totient ≤ 1/M)
    (z w : X q → ℂ) (S T : Finset (X q))
    (hs : (S.card:ℝ) ≤ spikeCap N K q) (ht : (T.card:ℝ) ≤ spikeCap N K q)
    (hm : 0 < M) :
    ‖targetForm (selectCoord S z) (selectCoord T w) (-(↑(2*p:ℕ):ZMod q))‖ ≤
      (vectorMass univ z + vectorMass univ w)/M := by
  have h := target_sparse_sq hqp S T z w
  have hc := capped_sq (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs ht he
  rw [targetPieces,norm_div,Complex.norm_natCast]
  have hz := vectorMass_nonneg univ z
  have hw := vectorMass_nonneg univ w
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [mul_div_assoc]
  have h₁ : vectorMass S z * vectorMass T w ≤ (vectorMass univ z + vectorMass univ w)^2 := by
    refine (mul_le_mul (vectorMass_le S z) (vectorMass_le T w)
      (vectorMass_nonneg _ _) hz).trans ?_
    nlinarith [mul_nonneg hz hw]
  have h₂ := hc
  exact (mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)).trans (by rw [div_pow,one_pow,mul_one_div,div_pow])

theorem capped_quiet {p : ℕ} [Fact p.Prime] (hqp : q < p) {N K : ℕ} {M : ℝ}
    (he : spikeCap N K q * (2*√(q:ℝ)) / q.totient ≤ 1/M)
    (z w : X q → ℂ) (S T : Finset (X q))
    (hs : (S.card:ℝ) ≤ spikeCap N K q) (ht : (T.card:ℝ) ≤ spikeCap N K q)
    (hm : 0 < M) :
    ‖targetForm z w (-(↑(2*p:ℕ):ZMod q))‖ ≤
      M*vectorMass (univ \ S) z + 2/M*vectorMass univ z +
      (M*vectorMass (univ \ T) w + 2/M*vectorMass univ w) := by
  let d : ZMod q := -(↑(2*p:ℕ):ZMod q)
  have hl := target_contraction (selectCoord (univ \ S) z) w d
  have hr := target_contraction (selectCoord S z) (selectCoord (univ \ T) w) d
  change _ ≤ vectorMass univ (selectCoord (univ \ S) z) * vectorMass univ w at hl
  change _ ≤ vectorMass univ (selectCoord S z) * vectorMass univ (selectCoord (univ \ T) w) at hr
  rw [vectorMass_sel] at hl
  rw [vectorMass_sel,vectorMass_sel,mul_comm (vectorMass _ _)] at hr
  have h₁ := scaled_cauchy (vectorMass_nonneg _ _) (vectorMass_nonneg _ _) hm hl
  have h₂ := scaled_cauchy (vectorMass_nonneg _ _) (vectorMass_nonneg _ _) hm
    (hr.trans (mul_le_mul_of_nonneg_left (vectorMass_le _ _) (vectorMass_nonneg _ _)))
  have h₃ := capped_pair hqp he z w S T hs ht hm
  rw [targetSplit z w S T]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

lemma level_4000 : Level 297 4000 285 := by
  constructor <;> norm_num

lemma level_original : Level 1055 722800 285 := by
  constructor <;> norm_num

end B22Direct
end
end UnitDirectMatrix

/- Source unit DirectBand.lean -/
section UnitDirectBand
/- The block of (34), padded by zero only for the transforms.
   Multiplying by 2N recovers both original coefficient sequences. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 B22Smooth MeasureTheory B22Gamma
open scoped Classical

variable {n : ℕ}

structure Admissible (P : Band n) : Prop where
  low : ∀ i ∈ Icc 1 P.m, P.a i ≠ 0 → (n:ℝ)^(1/4:ℝ) ≤ i
  high : P.A ≤ B₂ n

def shortSide (P : Band n) (i : ℕ) : ℂ := if i ≤ P.m then P.a i / P.A else 0
def longSide (P : Band n) (j : ℕ) : ℂ := if j ≤ P.k then P.b j / (2*P.B) else 0

variable {P : Band n}

lemma Admissible.support (h : Admissible P) :
    SupportedDir (shortSide P) n 2 2 ((n:ℝ)^(1/4:ℝ)) := by
  have hp := P.short.positive
  have hn := P.npos
  refine ⟨by norm_num,by positivity,?_,?_⟩
  · intro i hi
    have ha := tau_nonneg 2 i
    have h₁ : 0 < (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    rw [shortSide]
    split
    · next hm =>
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      have h₂ := (Nat.cast_le.mpr hm).trans P.short.extent
      have h₃ := P.short.mag _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hm⟩)
      rw [one_mul] at h₃
      rw [div_le_div_iff₀ hp h₁]
      exact (mul_le_mul h₃ h₂ h₁.le ha).trans (le_of_eq (by ring))
    · rw [norm_zero]
      positivity
  · intro i hi hn
    rw [shortSide] at hn
    split at hn
    · next hm =>
      exact h.low i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hm⟩) (fun hf => hn (by rw [hf,zero_div]))
    · contradiction

lemma long_support (P : Band n) :
    SupportedDir (longSide P) n 2 (logs n) P.B := by
  have hp := P.long.positive
  have hl := logs_pos n
  refine ⟨hl.le,hp,?_,?_⟩
  · intro i hi
    have ha := tau_nonneg 2 i
    have h₁ : 0 < (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    rw [longSide]
    split
    · next hm =>
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
        show ‖(2:ℂ)‖ = 2 by norm_num,div_le_div_iff₀ (by positivity) h₁]
      have h₂ := (Nat.cast_le.mpr hm).trans P.long.extent
      have h₃ := P.long.mag _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hm⟩)
      exact mul_le_mul h₃ h₂ h₁.le (by positivity)
    · rw [norm_zero]
      positivity
  · intro i hi hn
    rw [longSide] at hn
    split at hn
    · next hm =>
      exact P.low_b i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hm⟩) (fun hf => hn (by rw [hf,zero_div]))
    · contradiction

def sM (P : Band n) (q : ℕ) (χ : X q) (t : ℝ) :=
  (2*(P.len:ℂ) * power P.len t) * freqCoord (shortSide P) (longSide P) n q χ (-t)

lemma sM_cont (P : Band n) (q : ℕ) (χ : X q) : Continuous (sM P q χ) :=
  (continuous_const.mul (continuous_power P.positive)).mul
    ((continuous_coord _ _ _ _ _).comp continuous_neg)

lemma sM_norm (P : Band n) (q : ℕ) (χ : X q) (t : ℝ) :
    ‖sM P q χ t‖^2 = (2*P.len)^2 * ‖freqCoord (shortSide P) (longSide P) n q χ (-t)‖^2 := by
  rw [sM,norm_mul,norm_mul,power_unit P.positive,mul_one,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.positive,mul_pow]

lemma score_eq (P : Band n) (t : ℝ) (i j : ℕ) (hi : i ≤ P.m) (hj : j ≤ P.k) :
    (2*(P.len:ℂ) * power P.len t) * freqAtom (shortSide P) (longSide P) i j t = P.atom i j t := by
  have ha := P.short.positive
  have hb := P.long.positive
  rw [freqAtom,shortSide,longSide,ite_eq_left hi,ite_eq_left hj,Band.atom,iPower_mul]
  unfold Band.len
  rw [Complex.ofReal_mul]
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  field_simp

theorem sM_row (P : Band n) (q : ℕ) [NeZero q] (χ : X q) (t : ℝ) :
    sM P q χ t = uAn (fun c => ∑ i ∈ Icc 1 P.m, ∑ j ∈ Icc 1 P.k,
      P.atom i j t * ZMod.stdAddChar ((↑(i*j):ZMod q) * c)) χ := by
  rw [sM,coord_eq,uAn,uAn,←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [←mul_assoc,freqRow,neg_neg,mul_sum]
  congr 1
  symm
  apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl P.short.small)
  · intro i hi
    have hn : ¬i ≤ P.m := fun h => (mem_sdiff.mp hi).2
      (mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hi).1).1,h⟩)
    simp [freqAtom,shortSide,hn]
  · intro i hi
    rw [mul_sum]
    apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl P.long.small)
    · intro j hj
      have hn : ¬j ≤ P.k := fun h => (mem_sdiff.mp hj).2
        (mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hj).1).1,h⟩)
      simp [freqAtom,longSide,hn]
    · intro j hj
      rw [←mul_assoc,score_eq _ _ _ _ (mem_Icc.mp hi).2 (mem_Icc.mp hj).2]

end B22Direct
end
end UnitDirectBand

/- Source unit DirectCoeff.lean -/
section UnitDirectCoeff
/- Combining equal product frequencies is essential. The length of
   the polynomial may exceed n, and can be as large as 4n. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 B22Gamma MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n : ℕ} (P : Band n)

def coeff : ℕ → ℂ := dirProd P.a P.b P.m P.k
def physical : ℝ → ℂ := series (P.m*P.k) (coeff P)
def osc (t : ℝ) (x : ℕ) := coeff P x * (power P.len t * imaginaryPower x t)
def spectrum (t : ℝ) : ℝ → ℂ := series (P.m*P.k) (osc P t)

lemma combine (g : ℕ → ℂ) :
    (∑ x ∈ Icc 1 (P.m*P.k), coeff P x * g x) =
      ∑ i ∈ Icc 1 P.m, ∑ j ∈ Icc 1 P.k, P.a i * P.b j * g (i*j) := by
  rw [← pairs_sum P.m P.k (fun d e => P.a d * P.b e * g (d*e))]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff,dirProd,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [(pairs_mem (mem_Icc.mp hj).1 hd).2.2]

lemma extent : P.m*P.k ≤ 4*n := by
  have ht := P.short.positive
  have he := mul_le_mul P.short.extent P.long.extent (Nat.cast_nonneg _) (by positivity)
  have hh : (P.m:ℝ)*P.k ≤ 4*n :=
    he.trans ((le_of_eq (by ring : 2*P.A*(2*P.B)=4*(P.A*P.B))).trans
      (mul_le_mul_of_nonneg_left P.upper (by norm_num)))
  exact_mod_cast hh

lemma coeff_bound {x : ℕ} (hx : 1 ≤ x) : ‖coeff P x‖ ≤ logs n * tau 4 x := by
  unfold coeff dirProd
  refine (norm_sum_le _ _).trans ?_
  rw [tau_add 2 2 x,mul_sum]
  have hl := logs_pos n
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show factPairs P.m P.k x ⊆ x.divisors from filter_subset _ _)
    (fun d _ _ => mul_nonneg hl.le (mul_nonneg (tau_nonneg _ _) (tau_nonneg _ _))))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨ha,hb,_⟩ := pairs_mem hx hd
  rw [norm_mul]
  exact (mul_le_mul (P.short.mag _ ha) (P.long.mag _ hb)
    (norm_nonneg _) (mul_nonneg zero_le_one (tau_nonneg _ _))).trans (le_of_eq (by ring))

include P in
lemma logs_four : logs (4*n) ≤ 5*logs n := by
  have hn := P.npos
  unfold logs
  rw [Nat.cast_mul,Real.log_mul (by norm_num) hn.ne']
  norm_num
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4), Real.log_natCast_nonneg n]

def energyConst : ℝ := 4*5^15
lemma energyConst_pos : 0 < energyConst := by unfold energyConst; positivity

theorem coeff_energy : energy (P.m*P.k) (coeff P) ≤ energyConst*n * logs n^17 := by
  have hl := logs_pos n
  have hu := (logs_mono (extent P)).trans (logs_four P)
  have he : energy (P.m*P.k) (coeff P) ≤
      logs n^2 * ∑ j ∈ Icc 1 (P.m*P.k), tau 16 j := by
    rw [energy,mul_sum]
    refine sum_le_sum fun j hj => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound P (mem_Icc.mp hj).1) 2).trans ?_
    rw [mul_pow,sq (tau 4 j)]
    exact mul_le_mul_of_nonneg_left (tau_pointwise 4 4 j) (sq_nonneg _)
  have ht := logs_pos (P.m*P.k)
  have hp := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr (extent P))
    (pow_le_pow_left₀ ht.le hu 15) (by positivity) (by positivity)
  refine he.trans ((mul_le_mul_of_nonneg_left ((tau_sum 15 _).trans hp)
    (sq_nonneg _)).trans (le_of_eq ?_))
  unfold energyConst
  push_cast
  ring

lemma osc_energy (t : ℝ) : energy (P.m*P.k) (osc P t) = energy (P.m*P.k) (coeff P) := by
  refine sum_congr rfl fun x hx => ?_
  simp only [osc,norm_mul,power_unit P.positive,iPower_norm (mem_Icc.mp hx).1,mul_one]

end B22Direct
end
end UnitDirectCoeff

/- Source unit DirectRows.lean -/
section UnitDirectRows
/- Put sᴹ and s on the same unit group, with the same normalization. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 MeasureTheory B22Gamma
open B22Smooth (Band Cutoff output)
open scoped Classical

variable {n : ℕ} (P : Band n)

lemma spectrum_atoms (t θ : ℝ) :
    spectrum P t θ =
      ∑ i ∈ Icc 1 P.m, ∑ j ∈ Icc 1 P.k, P.atom i j t * E (↑(i*j:ℕ)*θ) := by
  unfold spectrum series osc
  simp_rw [mul_assoc (coeff P _) _ (E _)]
  rw [combine]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Band.atom,iPower_mul,mul_assoc (P.a i * P.b j)]

lemma physical_atoms (τ θ : ℝ) :
    physical P (τ/n+θ) =
      ∑ i ∈ Icc 1 P.m, ∑ j ∈ Icc 1 P.k, P.a i * P.b j *
        E (τ*((i:ℝ)*j)/n) * E (↑(i*j:ℕ)*θ) := by
  rw [physical,series,combine]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_add,E_add,Nat.cast_mul,show (i:ℝ)*j*(τ/n)=τ*(i*j)/n by ring,mul_assoc (P.a i*P.b j)]

lemma rational_phase (x : ℕ) {q : ℕ} [NeZero q] (c : ZMod q) :
    E ((x:ℝ)*((c.val:ℝ)/q)) = ZMod.stdAddChar ((x:ZMod q) * c) := by
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using E_std (q := q) (x:ℤ) c.val

def analysis (q : ℕ) (F : ℝ → ℂ) (χ : X q) :=
  if h : q ≠ 0 then
    let _ : NeZero q := ⟨h⟩
    uAn (fun c => F ((c.val:ℝ)/q)) χ
  else 0

lemma analysis_eq {q : ℕ} [NeZero q] (F : ℝ → ℂ) (χ : X q) :
    analysis q F χ = uAn (fun c => F ((c.val:ℝ)/q)) χ := by
  simp only [analysis,dite_eq_left (NeZero.ne q)]

lemma sM_eq (q : ℕ) (χ : X q) (t : ℝ) :
    sM P q χ t = analysis q (spectrum P t) χ := by
  by_cases hq : q = 0
  · simp [sM,analysis,freqCoord,hq]
  let _ : NeZero q := ⟨hq⟩
  rw [sM_row,analysis_eq]
  simp_rw [spectrum_atoms,rational_phase]

def sP (q : ℕ) (χ : X q) (τ : ℝ) :=
  analysis q (fun θ => physical P (τ/n+θ)) χ

lemma sP_cont (q : ℕ) (χ : X q) : Continuous (sP P q χ) := by
  by_cases hq : q = 0
  · rw [show sP P q χ = fun _ => (0:ℂ) by funext τ; simp [sP,analysis,hq]]
    exact continuous_const
  let _ : NeZero q := ⟨hq⟩
  unfold sP
  simp_rw [analysis_eq,uAn]
  exact Continuous.div_const (continuous_finsetSum _ fun c _ =>
    ((series_cont _ _).comp ((continuous_id'.div_const _).add continuous_const)).mul
    continuous_const) _

lemma analysis_energy (q : ℕ) [NeZero q] (F : ℝ → ℂ) :
    vectorMass univ (analysis q F) = ∑ c ∈ reduced q, ‖F ((c:ℝ)/q)‖^2 := by
  rw [show analysis q F = uAn (fun c => F ((c.val:ℝ)/q)) by funext χ; exact analysis_eq F χ,
    vectorMass, u_energy, reduced, sum_filter]
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt) ?_ ?_ ?_
  · intro a _ b _ h
    exact ZMod.val_injective q h
  · intro b hb
    exact ⟨(b : ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hb)⟩
  · intro a _
    simp only [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]

lemma spectrum_integrable {W : ℝ → ℂ} (h : Cutoff W) (s θ : ℝ) :
    Integrable fun t => B22Smooth.Phi W s t * spectrum P t θ := by
  simp_rw [spectrum_atoms,mul_sum]
  refine integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => ?_
  simp_rw [←mul_assoc]
  exact (P.atom_int h s hi hj).mul_const _

lemma recover_at {W : ℝ → ℂ} (h : Cutoff W) (hw : ∀ x ∈ Set.Icc (1:ℝ) 4, W x = 1) (τ θ : ℝ) :
    output W (fun t => spectrum P t θ) (P.scale*τ) = physical P (τ/n+θ) := by
  have hi (i : ℕ) (hi : i ∈ Icc 1 P.m) (j : ℕ) (hj : j ∈ Icc 1 P.k) :=
    (P.atom_int h (P.scale*τ) hi hj).mul_const (E (↑(i*j:ℕ)*θ))
  rw [physical_atoms]
  unfold output
  simp_rw [spectrum_atoms,mul_sum,← mul_assoc (B22Smooth.Phi W _ _)]
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hi i hi')),mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (hi i hi'),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_mul_const,←mul_assoc]
  exact congrArg (· * E (↑(i*j:ℕ)*θ)) (P.atom_eq h hw τ hi' hj)

theorem recover_coord {W : ℝ → ℂ} (h : Cutoff W) (hw : ∀ x ∈ Set.Icc (1:ℝ) 4, W x = 1)
    (q : ℕ) (χ : X q) (τ : ℝ) :
    output W (sM P q χ) (P.scale*τ) = sP P q χ τ := by
  by_cases hq : q = 0
  · simp [output,sM,sP,analysis,freqCoord,hq]
  let _ : NeZero q := ⟨hq⟩
  unfold sP output
  simp_rw [sM_eq,analysis_eq,uAn,←mul_div_assoc,mul_sum,
    ←mul_assoc (B22Smooth.Phi W _ _)]
  rw [integral_div,integral_finsetSum _ (fun c _ =>
    (spectrum_integrable P h (P.scale*τ) ((c.val:ℝ)/q)).mul_const (χ⁻¹ c)),←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [integral_mul_const,←mul_assoc]
  exact congrArg (· * χ⁻¹ c) (recover_at P h hw τ ((c.val:ℝ)/q))

end B22Direct
end
end UnitDirectRows

/- Source unit Direct40.lean -/
section UnitDirect40
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n Q : ℕ} (P : Band n)

lemma origin_sieve (a : ℕ → ℂ) (m Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ c ∈ reduced q, ‖series m a ((c:ℝ)/q)‖^2) ≤
      ((m:ℝ)+3*(Q:ℝ)^2) * energy m a := by
  have h : Ioc 0 m = Icc 1 m := by ext i; simp; omega
  simpa only [poly,zero_add,h,series,energy] using additive_sieve a 0 m Q

lemma cap_sq (hu : Q ≤ B₂ n) (hn : 1 ≤ n) : (Q:ℝ)^2 ≤ n := by
  have hq := (Nat.cast_le.mpr hu).trans (B₂_le n)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (pow_le_pow_left₀ (by positivity) hq 2).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_self_of_one_le hp (by norm_num)

lemma cap_le (hu : Q ≤ B₂ n) (hn : 1 ≤ n) : Q ≤ n := by
  have ht : Q^2 ≤ n := by exact_mod_cast cap_sq hu hn
  exact (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) Q).trans ht

def allConst : ℝ := 7*energyConst
lemma allConst_pos : 0 < allConst := mul_pos (by norm_num) energyConst_pos

/-- All characters and all moduli in (40), uniformly for every real t. -/
theorem review_40 (hu : Q ≤ B₂ n) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ χ : X q, ‖sM P q χ t‖^2) ≤ allConst*n^2*logs n^17 := by
  have hn : 1 ≤ n := by exact_mod_cast P.npos
  have eq (q : ℕ) (hq : q ∈ Icc 1 Q) : (∑ χ : X q, ‖sM P q χ t‖^2) =
      ∑ c ∈ reduced q, ‖spectrum P t ((c:ℝ)/q)‖^2 := by
    let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    simp_rw [sM_eq]
    exact analysis_energy q _
  rw [sum_congr rfl eq]
  refine (origin_sieve (osc P t) (P.m*P.k) Q).trans ?_
  rw [osc_energy]
  have h₁ : ((P.m*P.k:ℕ):ℝ) ≤ 4*n := by exact_mod_cast extent P
  have h₂ : ((P.m*P.k:ℕ):ℝ)+3*(Q:ℝ)^2 ≤ 7*n := by linarith [cap_sq hu hn]
  refine (mul_le_mul h₂ (coeff_energy P) (energy_nonneg _ _) (by positivity)).trans ?_
  unfold allConst
  exact le_of_eq (by ring)

def massAt (I : Finset ℕ) (S : (q : ℕ) → Finset (X q))
    (z : (q : ℕ) → X q → ℝ → ℂ) (t : ℝ) :=
  ∑ q ∈ I, ∑ χ ∈ S q, ‖z q χ t‖^2

lemma submass {I : Finset ℕ} (hi : I ⊆ Icc 1 Q) (hu : Q ≤ B₂ n)
    (S : (q : ℕ) → Finset (X q)) (t : ℝ) :
    massAt I S (sM P) t ≤ allConst*n^2*logs n^17 := by
  refine le_trans ?_ (review_40 P hu t)
  exact (sum_le_sum fun q _ => vectorMass_le (S q) (fun χ => sM P q χ t)).trans
    (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => vectorMass_nonneg _ _))

end B22Direct
end
end UnitDirect40

/- Source unit DirectVector.lean -/
section UnitDirectVector
/- A single vector is indexed by the disjoint union of all selected
   characters over all moduli in the band. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 MeasureTheory
open B22Smooth (Band Cutoff output rows coord review_truncation)
open scoped Classical

variable {n Q : ℕ} (I : Finset ℕ) (S : (q : ℕ) → Finset (X q))

def joined (P : Band n) (t : ℝ) : EuclideanSpace ℂ (I.sigma S) :=
  WithLp.toLp 2 (fun x => sM P x.val.1 x.val.2 t)

lemma joined_cont (P : Band n) : Continuous (joined I S P) :=
  (PiLp.continuous_toLp 2 (fun _ : (I.sigma S) => ℂ)).comp
    (continuous_pi fun _ => sM_cont P _ _)

lemma joined_sq (P : Band n) (t : ℝ) : ‖joined I S P t‖^2 = massAt I S (sM P) t := by
  rw [EuclideanSpace.norm_sq_eq,massAt,sum_sigma']
  exact sum_coe_sort (I.sigma S) (fun x => ‖sM P x.1 x.2 t‖^2)

lemma joined_out {W : ℝ → ℂ} (h : Cutoff W) (hw : ∀ x ∈ Set.Icc (1:ℝ) 4, W x = 1)
    (P : Band n) (τ : ℝ) :
    rows W (joined I S P) (P.scale*τ) = massAt I S (sP P) τ := by
  rw [B22Smooth.rows,massAt,sum_sigma']
  refine Eq.trans ?_ (sum_coe_sort (I.sigma S) (fun x => ‖sP P x.1 x.2 τ‖^2))
  refine sum_congr rfl fun x _ => ?_
  exact congrArg (fun z : ℂ => ‖z‖^2) (recover_coord P h hw x.val.1 x.val.2 τ)

def bandEnergy (z : (q : ℕ) → X q → ℝ → ℂ) (R : ℕ → ℝ) :=
  ∑ q ∈ I, ∫ t in -R q..R q, vectorMass (S q) (fun χ => z q χ t)

lemma vector_cont {q : ℕ} {z : X q → ℝ → ℂ} (hz : ∀ χ, Continuous (z χ)) :
    Continuous (fun t => vectorMass (S q) (fun χ => z χ t)) :=
  continuous_finsetSum _ fun χ _ => (hz χ).norm.pow _

lemma mass_cont {z : (q : ℕ) → X q → ℝ → ℂ} (hz : ∀ q χ, Continuous (z q χ)) :
    Continuous (massAt I S z) :=
  continuous_finsetSum _ fun q _ => vector_cont S (hz q)

lemma band_interval {z : (q : ℕ) → X q → ℝ → ℂ} (hz : ∀ q χ, Continuous (z q χ)) (T : ℝ) :
    bandEnergy I S z (fun _ => T) = ∫ t in -T..T, massAt I S z t := by
  exact integral_sum_cont I (fun q t => vectorMass (S q) (fun χ => z q χ t))
    (fun q => vector_cont S (hz q))

lemma band_mono {z : (q : ℕ) → X q → ℝ → ℂ} (hz : ∀ q χ, Continuous (z q χ))
    {R U : ℕ → ℝ} (hr : ∀ q ∈ I, 0 ≤ R q ∧ R q ≤ U q) :
    bandEnergy I S z R ≤ bandEnergy I S z U := by
  refine sum_le_sum fun q hq => ?_
  have h := hr q hq
  exact intervalIntegral.integral_mono_interval (neg_le_neg h.2)
    (neg_le_self h.1) h.2 (ae_of_all _ fun _ => vectorMass_nonneg _ _)
    ((vector_cont S (hz q)).intervalIntegrable _ _)

lemma band_total {I' : Finset ℕ} (hi : I ⊆ I')
    {z : (q : ℕ) → X q → ℝ → ℂ} {R : ℕ → ℝ} (hr : ∀ q, 0 ≤ R q) :
    bandEnergy I S z R ≤ bandEnergy I' S z R :=
  sum_le_sum_of_subset_of_nonneg hi fun _ _ _ =>
    intervalIntegral.integral_nonneg (neg_le_self (hr _)) fun _ _ => vectorMass_nonneg _ _

/-- Apply the vector estimate with the constants outside all discrete,
    dimensional and analytic parameters, including the selected sets. -/
theorem truncation (k : ℕ) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ (n Q : ℕ) (I : Finset ℕ) (S : (q : ℕ) → Finset (X q))
      (P : Band n) (T V : ℝ), I ⊆ Icc 1 Q → Q ≤ B₂ n → 0 < T → 100*T ≤ V →
      bandEnergy I S (sP P) (fun _ => T) ≤
        D/P.scale * bandEnergy I S (sM P) (fun _ => V) +
          4*T*(C/V^(k+1))^2*(allConst*n^2*logs n^17) := by
  obtain ⟨W,h,hw⟩ := B22Smooth.plateau
  obtain ⟨D,C,hD,hC,hg⟩ := review_truncation h k
  refine ⟨D,C,hD,hC,?_⟩
  intro n Q I S P T V hi hu ht hv
  have hp := allConst_pos
  have hl := logs_pos n
  have hV : 0 < V := by linarith
  let M := allConst*n^2*logs n^17
  have hm : 0 ≤ M := by unfold M; positivity
  have hb (t : ℝ) : ‖joined I S P t‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [joined_sq]
    exact submass P hi hu S t
  have he := (hg V T P.scale _ hV hv ht.le P.lengths (joined I S P) (joined_cont I S P) hb).2
  simp_rw [joined_out I S h hw,joined_sq] at he
  rw [band_interval I S (sP_cont P),band_interval I S (sM_cont P),
    intervalIntegral.integral_of_le (neg_le_self ht.le),intervalIntegral.integral_of_le (neg_le_self hV.le),
    ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc]
  rw [mul_pow _ (Real.sqrt M),Real.sq_sqrt hm,←mul_assoc (4*T)] at he
  exact he

end B22Direct
end
end UnitDirectVector

/- Source unit Direct39.lean -/
section UnitDirect39
/- Heights (39) and (44) for arbitrary subfamilies of one dyadic band. -/
noncomputable section
namespace B22Direct
open Finset B22V2 Real Filter

def radius (n q : ℕ) := (H n:ℝ) / q

lemma radius_nn (n q : ℕ) : 0 ≤ radius n q := by unfold radius; positivity

structure Range (n : ℕ) (I : Finset ℕ) (Q : ℕ) (T V : ℝ) : Prop where
  sub : I ⊆ Icc 1 Q
  top : Q ≤ B₂ n
  one : 1 ≤ T
  span : (Q:ℝ)*T ≤ 2*H n
  inside : ∀ q ∈ I, radius n q ≤ T
  height : V = 100*logs n*T

variable {n Q : ℕ} {T V : ℝ} {I : Finset ℕ}

lemma dyadic_range {P₀ : ℝ} (hp : 0 < P₀) (hu : P₀ ≤ B₂ n) (hq : Q ≤ B₂ n)
    (hm : (Q:ℝ) ≤ 2*P₀) (hi : ∀ q ∈ I, P₀ ≤ q ∧ q ≤ Q) :
    Range n I Q (H n/P₀) (100*logs n*(H n/P₀)) := by
  refine ⟨?_,hq,?_,?_,?_,rfl⟩
  · intro q hq
    exact mem_Icc.mpr ⟨by exact_mod_cast hp.trans_le (hi q hq).1,(hi q hq).2⟩
  · exact (one_le_div hp).mpr (hu.trans (Nat.cast_le.mpr (H_lower n)))
  · refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (H n:ℝ)/P₀)).trans ?_
    exact le_of_eq (by field_simp)
  · intro q hq
    exact div_le_div_of_nonneg_left (by positivity) hp (hi q hq).1

def heightCost : ℝ := 202 * 256 * (2 / Real.log 2)^2

lemma heightCost_pos : 0 < heightCost := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold heightCost
  positivity

lemma Range.pos (h : Range n I Q T V) : 0 < T := zero_lt_one.trans_le h.one

lemma Range.vpos (h : Range n I Q T V) : 0 < V := by
  have := h.pos
  have := logs_pos n
  rw [h.height]
  positivity

lemma Range.lower (h : Range n I Q T V) : 100*T ≤ V := by
  rw [h.height]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (logs_ge n)) h.pos.le

lemma Range.penalty (h : Range n I Q T V) : logs n*T ≤ V := by
  rw [h.height]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (logs_pos n).le (by norm_num)) h.pos.le

theorem Range.linear (h : Range n I Q T V) (hn : 1 ≤ n) :
    (Q:ℝ)*(V+1) ≤ heightCost*(n:ℝ)^(1/3:ℝ)*logs n^3 := by
  have hl := logs_pos n
  have ht := h.pos
  have hv : V+1 ≤ 101*(logs n*T) := by
    rw [h.height]
    nlinarith [one_le_mul_of_one_le_of_one_le (logs_ge n) h.one]
  refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg Q)).trans ?_
  rw [show (Q:ℝ)*(101*(logs n*T)) = (101*logs n)*((Q:ℝ)*T) by ring]
  refine (mul_le_mul_of_nonneg_left
    (h.span.trans (mul_le_mul_of_nonneg_left (height_bound hn) (by norm_num)))
    (by positivity : 0 ≤ 101*logs n)).trans (le_of_eq ?_)
  unfold heightCost
  ring

theorem Range.review_39 (h : Range n I Q T V) (hn : 1 ≤ n) :
    (Q:ℝ)^2 * V ≤ heightCost*(n:ℝ)^(2/3:ℝ)*logs n^3 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv := h.vpos
  have hq := (Nat.cast_le.mpr h.top).trans (B₂_le n)
  rw [sq,mul_assoc]
  refine (mul_le_mul hq ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _)).trans (h.linear hn)) (by positivity) (by positivity)).trans ?_
  rw [show (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3:ℝ) by
    rw [←Real.rpow_add hp]; norm_num]
  exact le_of_eq (by ring)

theorem eventual_height :
    ∀ᶠ n : ℕ in atTop, heightCost*logs n^3 ≤ (n:ℝ)^(1/30:ℝ) := by
  filter_upwards [logs_tendsto.eventually (eventually_ge_atTop heightCost),
    logs_lt_power (by norm_num : (0:ℝ)<1/30) 4] with n hc hp
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (logs_pos n).le 3)).trans
    ((le_of_eq (by ring : logs n * logs n^3 = logs n^4)).trans hp)

lemma Range.source (h : Range n I Q T V) (hn : 1 ≤ n)
    (hs : heightCost*logs n^3 ≤ (n:ℝ)^(1/30:ℝ)) {q : ℕ} (hq : q ≤ Q) :
    (q:ℝ)^2*(V+1) ≤ q*(n:ℝ)^(11/30:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv := h.vpos
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (by positivity)).trans
    (h.linear hn)).trans ?_
  rw [mul_comm heightCost,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [←Real.rpow_add hp]
  norm_num

end B22Direct
end
end UnitDirect39

/- Source unit Direct48.lean -/
section UnitDirect48
/- No loss of a power of the lower product cutoff in (48) or (49). -/
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n Q : ℕ} {I : Finset ℕ} {V T : ℝ}

def quietSet (P : Band n) (K : ℕ) (V : ℝ) :=
  quiet (shortSide P) n K V

lemma fourier_energy (P : Band n) (S : (q : ℕ) → Finset (X q)) (V : ℝ) :
    bandEnergy I S (sM P) (fun _ => V) =
      (2*P.len)^2 * ∑ q ∈ I, ∑ χ ∈ S q, freqInt (shortSide P) (longSide P) n V q χ := by
  rw [bandEnergy,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  change (∫ t in -V..V, ∑ χ ∈ S q, ‖sM P q χ t‖^2) = _
  rw [intervalIntegral.integral_finsetSum (s := S q) (f := fun χ t => ‖sM P q χ t‖^2) (fun χ _ =>
    ((sM_cont P q χ).norm.pow 2).intervalIntegrable _ _),mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  simp_rw [sM_norm]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg
    (fun t => ‖freqCoord (shortSide P) (longSide P) n q χ t‖^2),neg_neg,freqInt]

lemma quiet_freq (P : Band n) (K : ℕ) (h : Range n I Q T V) :
    bandEnergy I (quietSet P K V) (sM P) (fun _ => V) ≤
      (2*P.len)^2 * average n Q V P.B (1/logs n^K) := by
  have hn : 1 ≤ n := by exact_mod_cast P.npos
  rw [fourier_energy]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg h.sub (fun _ _ _ =>
    sum_nonneg fun _ _ => freqInt_nonneg _ _ _ h.vpos.le _ _)).trans
    (weighted_average (long_support P) (quiet_control _ _ _ K V) (cap_le h.top hn) h.vpos)

lemma short_height {P : Band n} (hp : Admissible P) (h : Range n I Q T V) :
    P.A*((Q:ℝ)^2*V) ≤ heightCost*n*logs n^3 := by
  have hv := h.vpos
  have h₁ := hp.high.trans (B₂_le n)
  have hn : 1 ≤ n := by exact_mod_cast P.npos
  have h₂ := P.npos
  refine (mul_le_mul h₁ (h.review_39 hn) (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc,mul_left_comm _ heightCost,←Real.rpow_add h₂]
  norm_num

def energy48 : ℝ := 16*Real.pi^3*(1+heightCost*2^25)
lemma energy48_pos : 0 < energy48 := by
  have := heightCost_pos
  unfold energy48
  positivity

lemma cost48 {P : Band n} (hp : Admissible P) (h : Range n I Q T V) (b : ℝ) :
    P.scale⁻¹ * ((2*P.len)^2 * average n Q V P.B b) ≤
      energy48*n^2 * logs n^34 * b^2 := by
  have hs := P.positive
  have hb := P.long.positive
  have hn := P.npos
  have hl := logs_pos n
  have hc := heightCost_pos
  have hu : P.len * (logs n^25 + (Q:ℝ)^2*V/P.B * 2^25) ≤
      (1+heightCost*2^25)*n*logs n^25 := by
    have he := (short_height hp h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (logs_ge n) (by decide : 3 ≤ 25)) (by positivity))
    rw [mul_add, show P.len*((Q:ℝ)^2*V/P.B * 2^25)=P.A*((Q:ℝ)^2*V)*2^25 by
      unfold Band.len; field_simp]
    exact (add_le_add (mul_le_mul_of_nonneg_right P.upper (by positivity : 0 ≤ logs n^25))
      (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^25))).trans (le_of_eq (by ring))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 16*Real.pi^3*n*logs n^9*b^2)).trans (le_of_eq ?_))
  · unfold Band.scale average
    field_simp
    exact le_of_eq (by ring)
  · unfold energy48
    ring

theorem normalized_48 {P : Band n} (hp : Admissible P) (h : Range n I Q T V) (K : ℕ) :
    P.scale⁻¹ * bandEnergy I (quietSet P K V) (sM P) (fun _ => V) ≤
      energy48*n^2 * logs n^34 * (1/logs n^K)^2 :=
  (mul_le_mul_of_nonneg_left (quiet_freq P K h) (inv_nonneg.mpr P.lengths.1.le)).trans
    (cost48 hp h _)

theorem review_48 {P : Band n} (hp : Admissible P) (h : Range n I Q T V) (K : ℕ) :
    bandEnergy I (quietSet P K V) (sM P) (fun _ => V) ≤
      energy48*n^2 * logs n^34 * (1/logs n^K)^2 := by
  refine le_trans ?_ (normalized_48 hp h K)
  refine le_mul_of_one_le_left ?_ ((one_le_inv₀ P.lengths.1).mpr P.lengths.2)
  rw [fourier_energy]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    freqInt_nonneg _ _ _ h.vpos.le _ _)

end B22Direct
end
end UnitDirect48

/- Source unit Direct49.lean -/
section UnitDirect49
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite
open B22Smooth (Band)
open scoped Classical

variable {n Q : ℕ} {I : Finset ℕ} {V T : ℝ}

lemma Range.small_tail (h : Range n I Q T V) (K : ℕ) :
    T * (1/V^(K+1))^2 ≤ (1/logs n^K)^2 := by
  have hl := logs_pos n
  have hv := h.vpos
  have hp := h.pos
  have hlv : logs n ≤ V :=
    (le_mul_of_one_le_right hl.le h.one).trans h.penalty
  have htv : T ≤ V :=
    (le_mul_of_one_le_left hp.le (logs_ge n)).trans h.penalty
  have ht : T ≤ V^2 :=
    htv.trans (le_self_pow₀ (h.one.trans htv) (by decide : 2 ≠ 0))
  rw [div_pow,one_pow,div_pow,one_pow,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ V K,mul_pow,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ hl.le hlv K) _) ht hp.le (by positivity)

lemma tail_cost (h : Range n I Q T V) (K : ℕ) (C : ℝ) :
    4*T*(C/V^(K+1))^2*(allConst*n^2*logs n^17) ≤
    (4*C^2*allConst)*n^2 * logs n^34 * (1/logs n^K)^2 := by
  have ha := allConst_pos
  have hl := logs_pos n
  have ht := h.pos
  have he := mul_le_mul (pow_le_pow_right₀ (logs_ge n) (by decide : 17 ≤ 34))
    (h.small_tail K) (by positivity) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 4*C^2*allConst*n^2)).trans (le_of_eq (by ring)))
  exact le_of_eq (by ring)

theorem direct_49 (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Q : ℕ} {I : Finset ℕ} {T V : ℝ} {P : Band n},
      Admissible P → Range n I Q T V →
      bandEnergy I (quietSet P K V) (sP P) (radius n) ≤
        C*n^2 * logs n^34 * (1/logs n^K)^2 := by
  obtain ⟨D,C,hD,hC,hg⟩ := truncation K
  have ha := allConst_pos
  have he := energy48_pos
  refine ⟨D*energy48 + 4*C^2*allConst,by positivity,?_⟩
  intro n Q I T V P hp h
  have hr := band_mono I (quietSet P K V) (sP_cont P) (U := fun _ => T)
    (fun q hq => And.intro (radius_nn n q) (h.inside q hq))
  refine hr.trans ((hg n Q I (quietSet P K V) P T V h.sub h.top h.pos h.lower).trans ?_)
  rw [div_eq_mul_inv D, mul_assoc D]
  refine (add_le_add (mul_le_mul_of_nonneg_left (normalized_48 hp h K) hD.le)
    (tail_cost h K C)).trans (le_of_eq ?_)
  ring

lemma choose_K {K R : ℕ} (hk : R+32 ≤ K) :
    logs n^34 * (1/logs n^K)^2 ≤ 1/logs n^(2*R+30) := by
  have hl := logs_pos n
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ (logs_ge n) (by omega)

theorem review_49 (K R : ℕ) (hk : R+32 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Q : ℕ} {I : Finset ℕ} {T V : ℝ} {P : Band n},
      Admissible P → Range n I Q T V →
      bandEnergy I (quietSet P K V) (sP P) (radius n) ≤ C*n^2/logs n^(2*R+30) := by
  obtain ⟨C,hC,hg⟩ := direct_49 K
  refine ⟨C,hC,?_⟩
  intro n Q I T V P hp h
  refine (hg hp h).trans ?_
  rw [mul_assoc (C*n^2),← mul_one_div (C*n^2)]
  exact mul_le_mul_of_nonneg_left (choose_K hk) (by positivity)

end B22Direct
end
end UnitDirect49

/- Source unit Direct53.lean -/
section UnitDirect53
/- Formula (53), including the wrapped arc at denominator one. -/
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n : ℕ}

lemma unwrap_real {f : ℝ → ℝ} (hn : WideRegular n) (hf : Continuous f)
    (hf' : Function.Periodic f 1) :
    (∫ θ in unitWide n, f θ) = ∑ q ∈ Icc 1 (B₂ n), ∑ a ∈ reduced q,
      ∫ b in -width n q..width n q, f (b+(a:ℝ)/q) := by
  have hp : Function.Periodic (fun x => (f x : ℂ)) 1 := fun x => by simp [hf' x]
  have he := unwrap_wide hn (Complex.continuous_ofReal.comp hf) hp
  apply Complex.ofReal_injective
  simpa only [Function.comp_def,integral_complex_ofReal,intervalIntegral.integral_ofReal,
    Complex.ofReal_sum] using he

lemma radius_width (n q : ℕ) : radius n q/n = width n q := by
  unfold radius width
  ring

lemma physical_period (P : Band n) : ContPeriod (physical P) :=
  series_period _ _

lemma energy_row (P : Band n) {q : ℕ} [NeZero q] :
    (∫ t in -radius n q..radius n q, vectorMass univ (fun χ => sP P q χ t)) =
      (n:ℝ) * ∑ c ∈ reduced q, ∫ b in -width n q..width n q,
        ‖physical P (b+(c:ℝ)/q)‖^2 := by
  have hp := (physical_period P).cont
  have he (t : ℝ) : vectorMass univ (fun χ => sP P q χ t) =
      ∑ c ∈ reduced q, ‖physical P (t/n+(c:ℝ)/q)‖^2 :=
    analysis_energy q (fun θ => physical P (t/n+θ))
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s := reduced q)
    (f := fun (c : ℕ) t => ‖physical P (t/n+(c:ℝ)/q)‖^2)
    (fun c _ => ((hp.comp (show Continuous (fun t : ℝ => t/n+(c:ℝ)/q) by fun_prop)).norm.pow
      2).intervalIntegrable _ _),mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hu := intervalIntegral.integral_comp_div (a := -radius n q) (b := radius n q)
    (fun t => ‖physical P (t+(c:ℝ)/q)‖^2) P.npos.ne'
  rw [neg_div,radius_width,smul_eq_mul] at hu
  exact hu

theorem full_energy (P : Band n) (hw : WideRegular n) :
    bandEnergy (Icc 1 (B₂ n)) (fun _ => univ) (sP P) (radius n) =
      (n:ℝ) * ∫ θ in unitWide n, ‖physical P θ‖^2 := by
  have hp := physical_period P
  rw [unwrap_real (f := fun θ => ‖physical P θ‖^2) hw (hp.cont.norm.pow 2)
    (fun θ => by simp only [hp.periodic θ]),mul_sum,bandEnergy]
  refine sum_congr rfl fun q hq => ?_
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  exact energy_row P

theorem review_53 (P : Band n) (hw : WideRegular n) {I : Finset ℕ} (hi : I ⊆ Icc 1 (B₂ n)) :
    bandEnergy I (fun _ => univ) (sP P) (radius n) ≤
      (n:ℝ) * unitMass (fun θ => ‖physical P θ‖^2) ∧
    (n:ℝ) * unitMass (fun θ => ‖physical P θ‖^2) ≤ energyConst*n^2 * logs n^17 := by
  constructor
  · refine (band_total I (fun _ => univ) hi (radius_nn n)).trans ?_
    rw [full_energy P hw,unitMass,intervalIntegral.integral_of_le zero_le_one]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (show IntervalIntegrable (fun θ => ‖physical P θ‖^2) volume 0 1 from
        ((physical_period P).cont.norm.pow 2).intervalIntegrable _ _)
    exact setIntegral_mono_set hi' (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => hx.1)
  · rw [physical,series_parseval]
    exact (mul_le_mul_of_nonneg_left (coeff_energy P) (Nat.cast_nonneg _)).trans
      (le_of_eq (by ring))

end B22Direct
end
end UnitDirect53

/- Source unit Direct50.lean -/
section UnitDirect50
/- Recover the target before taking the norm. In particular there is no
   conjugation on the second vector, even for different left/right blocks. -/
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n Q J K R p : ℕ} {I : Finset ℕ} {T V : ℝ}

def form (P P' : Band n) (θ : ℝ) :=
  wave n θ * physical P θ * physical P' θ

lemma form_period (P P' : Band n) : ContPeriod (form P P') :=
  ((show ContPeriod (wave n) from ⟨wave_cont n,wave_periodic n⟩).mul
    (physical_period P)).mul (physical_period P')

def merged (P P' : Band n) (q : ℕ) (τ : ℝ) :=
  ∑ c ∈ reduced q, form P P' (τ/n+(c:ℝ)/q)

lemma merged_cont (P P' : Band n) (q : ℕ) : Continuous (merged P P' q) :=
  continuous_finsetSum _ fun c _ => (form_period P P').cont.comp
    (show Continuous (fun τ : ℝ => τ/n+(c:ℝ)/q) by fun_prop)

theorem review_50 (P P' : Band n) (q : ℕ) [NeZero q] (τ : ℝ) :
    merged P P' q τ = E (-τ) *
      targetForm (fun χ => sP P q χ τ) (fun χ => sP P' q χ τ) (-(n:ZMod q)) := by
  have hn := P.npos
  simp_rw [sP,analysis_eq]
  rw [target_recovery,←range_to_zmod,mul_sum,merged,reduced,sum_filter]
  refine sum_congr rfl fun c hc => ?_
  simp only [ZMod.isUnit_iff_coprime,ZMod.val_natCast_of_lt (mem_range.mp hc)]
  split
  · rw [form,wave,mul_add,show -(n:ℝ)*(τ/n) = -τ by field_simp,
        E_add,E_neg_std]
    ring
  · rw [mul_zero]

theorem scale_integral (P P' : Band n) (hs : SeparatedArcs Q (fun q => radius n q/n) T)
    {q : ℕ} (hq : q ∈ Icc 1 Q) :
    (n:ℂ) * (∫ θ in band (fun q => radius n q/n) q, form P P' θ) =
      ∫ τ in -radius n q..radius n q, merged P P' q τ := by
  have hf := form_period P P'
  unfold merged
  rw [hs.unwrap hf.cont hf.periodic hq, mul_sum,
    intervalIntegral.integral_finsetSum (s := reduced q)
      (f := fun (c : ℕ) τ => form P P' (τ/n+(c:ℝ)/q))
      (fun c _ => (hf.cont.comp (show Continuous (fun τ : ℝ => τ/n+(c:ℝ)/q) by
        fun_prop)).intervalIntegrable _ _)]
  refine sum_congr rfl fun c _ => ?_
  have ht := intervalIntegral.integral_comp_div (a := -radius n q) (b := radius n q)
    (fun x => form P P' (x+(c:ℝ)/q)) P.npos.ne'
  rw [neg_div,Complex.real_smul,Complex.ofReal_natCast] at ht
  exact ht.symm

theorem scale_exact (P P' : Band n) (hs : WideRegular n) {q : ℕ}
    (hq : q ∈ Icc 1 (B₂ n)) :
    (n:ℂ) * (∫ θ in band (width n) q, form P P' θ) =
      ∫ τ in -radius n q..radius n q, merged P P' q τ := by
  have he : (fun q => radius n q/n) = width n := funext (radius_width n)
  rw [←he]
  exact scale_integral P P' (T := (H n:ℝ)/n) (by rw [he]; exact hs) hq

def density (P : Band n) (K : ℕ) (V M : ℝ) (q : ℕ) (τ : ℝ) :=
  M * vectorMass (quietSet P K V q) (fun χ => sP P q χ τ) +
    2/M * vectorMass univ (fun χ => sP P q χ τ)

lemma density_cont (P : Band n) (K : ℕ) (V M : ℝ) (q : ℕ) : Continuous (density P K V M q) :=
  (continuous_const.mul (vector_cont (quietSet P K V) (sP_cont P q))).add
    (continuous_const.mul (vector_cont (fun _ => univ) (sP_cont P q)))

structure Denominators (n K J R : ℕ) : Prop where
  scale : ScaleGood n
  arcs : WideRegular n
  cost : heightCost*logs n^3 ≤ (n:ℝ)^(1/30:ℝ)
  size : logs n^(K*13+148) ≤ (n:ℝ)^(1/300:ℝ)
  ratio : ∀ q : ℕ, 0 < q → q ≤ n → logs n^J ≤ (q:ℝ) →
    spikeCap n K q * (2*Real.sqrt (q:ℝ)) / q.totient ≤ 1/logs n^(R+20)

open Filter in
theorem Level.eventual_denominators (h : Level K J (R+20)) :
    ∀ᶠ n : ℕ in atTop, Denominators n K J R := by
  filter_upwards [eventual_scale,eventual_wide,eventual_height,
    logs_lt_power (by norm_num : (0:ℝ)<1/300) (K*13+148),h.eventual_ratio] with n hs hw hc hl hr
  exact ⟨hs,hw,hc,hl,hr⟩

theorem pointwise [Fact p.Prime] (hp : n = 2*p) (hd : Denominators n K J R)
    (h : Range n I Q T V) {P P' : Band n} (ha : Admissible P) (hb : Admissible P')
    {q : ℕ} (hq : q ∈ I) (hj : logs n^J ≤ (q:ℝ)) (τ : ℝ) :
    ‖merged P P' q τ‖ ≤ density P K V (logs n^(R+20)) q τ +
      density P' K V (logs n^(R+20)) q τ := by
  obtain ⟨hq0,hQ⟩ := mem_Icc.mp (h.sub hq)
  let _ : NeZero q := ⟨(show 0 < q from hq0).ne'⟩
  have hn := hd.scale.nat1
  have hq' := hQ.trans h.top
  have hu := (Nat.cast_le.mpr hq').trans (B₂_le n)
  have he := hd.ratio q hq0 (hQ.trans (cap_le h.top hn)) hj
  have hs := h.source hn hd.cost hQ
  have ht := capped_quiet (hq'.trans_lt (hd.scale.den_lt hp)) he
    (fun χ => sP P q χ τ) (fun χ => sP P' q χ τ) _ _
    (count_spikes ha.support K hq0 hn h.vpos hu hs hd.size)
    (count_spikes hb.support K hq0 hn h.vpos hu hs hd.size) (pow_pos (logs_pos _) _)
  rw [review_50,norm_mul,E_norm,one_mul]
  have eq_set (g : ℕ → ℂ) : (univ \ spikes g n K V q) = quiet g n K V q := by
    ext χ
    simp only [quiet,Finset.mem_sdiff]
  rw [← hp,eq_set (shortSide P),eq_set (shortSide P')] at ht
  exact ht

end B22Direct
end
end UnitDirect50

/- Source unit DirectLargeArc.lean -/
section UnitDirectLargeArc
/- Aggregate (49)–(53) for a single dyadic denominator range. No character
   has been removed from the physical product. -/
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite MeasureTheory Filter
open B22Smooth (Band)
open scoped Classical

variable {n Q K J R p : ℕ} {I : Finset ℕ} {T V : ℝ}

def bandValue (P P' : Band n) (q : ℕ) :=
  ∫ θ in band (width n) q, form P P' θ

def spent (P : Band n) (K : ℕ) (V M : ℝ) (q : ℕ) :=
  ∫ t in -radius n q..radius n q, density P K V M q t

lemma spent_sum (P : Band n) (K : ℕ) (V M : ℝ) (I : Finset ℕ) :
    (∑ q ∈ I, spent P K V M q) =
      M * bandEnergy I (quietSet P K V) (sP P) (radius n) +
        2/M * bandEnergy I (fun _ => univ) (sP P) (radius n) := by
  rw [bandEnergy,bandEnergy,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have hi (S : (q : ℕ) → Finset (X q)) := (vector_cont S (sP_cont P q)).intervalIntegrable
    (-radius n q) (radius n q) (μ := volume)
  unfold spent density
  rw [intervalIntegral.integral_add ((hi (quietSet P K V)).const_mul _)
    ((hi (fun _ => univ)).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma spent_bound {P : Band n} (hw : WideRegular n) (hi : I ⊆ Icc 1 (B₂ n))
    {C : ℝ} (hc : 0 < C) (hq : bandEnergy I (quietSet P K V) (sP P) (radius n) ≤
      C*n^2/logs n^(2*R+30)) :
    (∑ q ∈ I, spent P K V (logs n^(R+20)) q) ≤
      (C+2*energyConst)*n^2/logs n^(R+3) := by
  have hl := logs_pos n
  have hp := (review_53 P hw hi).1.trans (review_53 P hw hi).2
  rw [spent_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ logs n^(R+20)))
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2/logs n^(R+20)))).trans ?_
  rw [add_mul,add_div]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ C*n^2)
      (by positivity) (pow_le_pow_right₀ (logs_ge n) (by omega : R+3 ≤ R+10)))
    rw [show 2*R+30 = (R+20)+(R+10) by omega,pow_add (logs n) (R+20) (R+10)]
    exact le_of_eq (by field_simp)
  · rw [show R+20 = (R+3)+17 by omega,pow_add (logs n) (R+3) 17]
    field_simp

lemma merged_bound [Fact p.Prime] (hp : n = 2*p) (hd : Denominators n K J R)
    (h : Range n I Q T V) {P P' : Band n} (ha : Admissible P) (hb : Admissible P')
    {q : ℕ} (hq : q ∈ I) (hj : logs n^J ≤ (q:ℝ)) :
    (n:ℝ) * ‖bandValue P P' q‖ ≤
      spent P K V (logs n^(R+20)) q + spent P' K V (logs n^(R+20)) q := by
  have hq' := mem_Icc.mp (h.sub hq)
  have h₁ := density_cont P K V (logs n^(R+20)) q
  have h₂ := density_cont P' K V (logs n^(R+20)) q
  rw [←Complex.norm_natCast,←norm_mul,bandValue,
    scale_exact P P' hd.arcs (mem_Icc.mpr ⟨hq'.1,hq'.2.trans h.top⟩)]
  refine (intervalIntegral.norm_integral_le_of_norm_le (neg_le_self (radius_nn n q))
    (ae_of_all _ (fun t _ => pointwise hp hd h ha hb hq hj t))
    ((h₁.add h₂).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  exact le_rfl

theorem denominator_block (K J R : ℕ) (he : Level K J (R+20)) (hk : R+32 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], n = 2*p →
      ∀ {Q : ℕ} {I : Finset ℕ} {T V : ℝ} {P P' : Band n},
      Range n I Q T V → (∀ q ∈ I, logs n^J ≤ (q:ℝ)) → Admissible P → Admissible P' →
      (∑ q ∈ I, ‖bandValue P P' q‖) ≤ C*n/logs n^(R+3) := by
  obtain ⟨C,hC,hg⟩ := review_49 K R hk
  have hE := energyConst_pos
  refine ⟨2*(C+2*energyConst),by positivity,?_⟩
  filter_upwards [he.eventual_denominators] with n hd
  intro p _ hp Q I T V P P' h hj ha hb
  have hi := h.sub.trans (Icc_subset_Icc le_rfl h.top)
  have h₁ := spent_bound hd.arcs hi hC (hg ha h)
  have h₂ := spent_bound hd.arcs hi hC (hg hb h)
  apply le_of_mul_le_mul_left _ P.npos
  rw [mul_sum]
  refine (sum_le_sum (fun q hq => merged_bound hp hd h ha hb hq (hj q hq))).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end B22Direct
end
end UnitDirectLargeArc

/- Source unit DirectTwist.lean -/
section UnitDirectTwist
/- Handle the rational phase at small denominators using actual residue
   classes of the short variable. No additional absolute-value sum over
   long coefficients is needed. -/
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite MeasureTheory
open B22Smooth (Band)
open scoped Classical

variable {n q : ℕ} [NeZero q] (P P' : Band n)

def twist (v c : ZMod q) : Band n where
  a := maskL P.a v
  b := maskR P.b v c
  m := P.m
  k := P.k
  A := P.A
  B := P.B
  short := ⟨P.short.positive,P.short.nonneg,P.short.extent,P.short.small,fun i hi => by
    refine le_trans ?_ (P.short.mag i hi)
    unfold maskL
    split <;> simp [norm_nonneg]⟩
  long := ⟨P.long.positive,P.long.nonneg,P.long.extent,P.long.small,fun i hi => by
    simpa [maskR,ZMod.stdAddChar_apply] using P.long.mag i hi⟩
  low_a := fun i hi h => P.low_a i hi (fun e => h (by simp [maskL,e]))
  low_b := fun i hi h => P.low_b i hi (fun e => h (by simp [maskR,e]))
  upper := P.upper

lemma split_rational (c : ℕ) (τ : ℝ) :
    physical P (τ/n+(c:ℝ)/q) = ∑ v : ZMod q, (twist P v c).physical τ := by
  rw [physical_atoms]
  change _ = ∑ v : ZMod q, ∑ i ∈ Icc 1 P.m, ∑ j ∈ Icc 1 P.k,
    maskL P.a v i * maskR P.b v c j * E (τ*((i:ℝ)*j)/n)
  rw [←sum_out3 (Icc 1 P.m) (Icc 1 P.k) (univ : Finset (ZMod q))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (i:ZMod q) (mem_univ _)]
  · have he : E ((↑(i*j:ℕ):ℝ)*((c:ℝ)/q)) = ZMod.stdAddChar ((i:ZMod q)*(j:ZMod q)*(c:ZMod q)) := by
      rw [←Nat.cast_mul]
      simpa only [Int.cast_natCast] using E_std (q := q) (↑(i*j:ℕ):ℤ) c
    rw [he,maskL,ite_eq_left rfl,maskR]
    ring
  · intro v _ hv
    simp [maskL,Ne.symm hv]

def pulse (τ : ℝ) := E (-τ)*P.physical τ * P'.physical τ

lemma band_cont : Continuous P.physical := by
  unfold Band.physical
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (E_cont.comp (show Continuous (fun τ : ℝ => τ*((i:ℝ)*j)/n) by fun_prop))

lemma pulse_cont : Continuous (pulse P P') :=
  ((E_cont.comp continuous_neg).mul (band_cont P)).mul (band_cont P')

lemma split_form (q : ℕ) [NeZero q] (c : ℕ) (τ : ℝ) :
    form P P' (τ/n+(c:ℝ)/q) =
      E (-(n:ℝ)*((c:ℝ)/q)) *
        ∑ v : ZMod q, ∑ w : ZMod q, pulse (twist P v c) (twist P' w c) τ := by
  have hn := P.npos
  rw [form,wave,mul_add,show -(n:ℝ)*(τ/n) = -τ by field_simp,E_add,
    split_rational,split_rational]
  rw [mul_sum _ _ (E (-τ) * E (-(n:ℝ)*((c:ℝ)/q))),sum_mul,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun w _ => by unfold pulse; ring

theorem split_arc (q : ℕ) [NeZero q] (c : ℕ) (a b : ℝ) :
    (n:ℂ)⁻¹ * (∫ τ in a..b, form P P' (τ/n+(c:ℝ)/q)) =
      E (-(n:ℝ)*((c:ℝ)/q)) *
        ∑ v : ZMod q, ∑ w : ZMod q, B22Smooth.arc (twist P v c) (twist P' w c) a b := by
  have hi (v w : ZMod q) : IntervalIntegrable (pulse (twist P v c) (twist P' w c)) volume a b :=
    (pulse_cont _ _).intervalIntegrable _ _
  simp_rw [split_form P P' q]
  rw [intervalIntegral.integral_const_mul, mul_left_comm,
    intervalIntegral.integral_finsetSum (s := univ)
      (f := fun (v : ZMod q) τ => ∑ w : ZMod q, pulse (twist P v c) (twist P' w c) τ)
      (fun v _ => (continuous_finsetSum _ (fun w _ => pulse_cont _ _)).intervalIntegrable _ _),mul_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun w _ => hi v w),mul_sum]
  rfl

end B22Direct
end
end UnitDirectTwist

/- Source unit DirectAllLarge.lean -/
section UnitDirectAllLarge
noncomputable section
namespace B22Direct
open Finset B22V2 B22Finite MeasureTheory Filter
open B22Smooth (Band)
open scoped Classical

variable {n Q K J R p : ℕ} {I : Finset ℕ}

def bigDen (n J : ℕ) := Icc 1 (B₂ n) \ Icc 1 (centerQ n J)

lemma big_subset (n J : ℕ) : bigDen n J ⊆ Icc 1 (B₂ n) := sdiff_subset

lemma big_lower {q : ℕ} (h : q ∈ bigDen n J) : logs n^J ≤ (q:ℝ) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  have ht := logs_pos n
  have hh : centerQ n J < q := lt_of_not_ge fun hq =>
    hb (mem_Icc.mpr ⟨(mem_Icc.mp ha).1,hq⟩)
  exact ((Nat.floor_lt (by positivity : 0 ≤ logs n^J)).mp hh).le

lemma q_range (hi : I ⊆ Icc 1 (B₂ n)) {j : ℕ} (hj : (qBin I j).Nonempty) :
    Range n (qBin I j) (binCap n j) (H n/(2:ℝ)^j) (100*logs n*(H n/(2:ℝ)^j)) := by
  have hf (q : ℕ) (hq : q ∈ qBin I j) : (2:ℝ)^j ≤ q ∧ q ≤ binCap n j :=
    ⟨(bin_both (mem_Icc.mp (hi (mem_filter.mp hq).1)).1 (mem_filter.mp hq).2).1,
      (mem_Icc.mp (qBin_sub hi j hq)).2⟩
  obtain ⟨q,hq⟩ := hj
  exact dyadic_range (by positivity)
    ((hf q hq).1.trans (Nat.cast_le.mpr ((hf q hq).2.trans (binCap_le n j))))
    (binCap_le n j) (binCap_twice n j) hf

lemma sum_by_q (hi : I ⊆ Icc 1 (B₂ n)) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ q ∈ I, f q) = ∑ j ∈ logRange n, ∑ q ∈ qBin I j, f q := by
  have hm : ∀ q ∈ I, Nat.log 2 q ∈ logRange n := fun q hq => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_Icc.mp (hi hq)).2.trans (B₂_small hn))))
  exact (sum_fiberwise_of_maps_to hm _).symm

theorem large_denominators (K J R : ℕ) (he : Level K J (R+20)) (hk : R+32 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], n = 2*p →
      ∀ {P P' : Band n}, Admissible P → Admissible P' →
      (∑ q ∈ bigDen n J, ‖bandValue P P' q‖) ≤ C*n/logs n^(R+2) := by
  obtain ⟨C,hC,hg⟩ := denominator_block K J R he hk
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hg,eventually_ge_atTop 1] with n h hn
  intro p _ hp P P' ha hb
  have hl := logs_pos n
  have hs := big_subset n J
  rw [sum_by_q hs hn]
  refine (sum_log_bound (by positivity : 0 ≤ C*n/logs n^(R+3)) ?_).trans ?_
  · intro j
    rcases (qBin (bigDen n J) j).eq_empty_or_nonempty with hj | hj
    · rw [hj,sum_empty]
      positivity
    exact h p hp (q_range hs hj) (fun q hq => big_lower (mem_filter.mp hq).1) ha hb
  · rw [pow_succ (logs n) (R+2)]
    exact le_of_eq (by field_simp)

end B22Direct
end
end UnitDirectAllLarge

/- Source unit RealSizes.lean -/
section UnitRealSizes
/- With the square-root gain in (54), neither a lower cutoff on
   the product length nor T ≤ B is needed in (56). -/
noncomputable section
namespace B22Real
open B22V2 B22Smooth Real Set Filter

variable {W Z : ℝ → ℂ}

theorem weighted_root (h : Cutoff W) (g : Cutoff Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ T a b l r : ℝ, 1 ≤ T → a ≤ b →
      (∀ s ∈ Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) → l ∈ Ioc (0:ℝ) 1 → r ∈ Ioc (0:ℝ) 1 →
      ∀ (X Y : ℝ → ℂ) (M N : ℝ), Continuous X → Continuous Y →
        (∀ t, ‖X t‖ ≤ M) → (∀ u, ‖Y u‖ ≤ N) →
        ‖target W Z X Y l r a b‖ ≤ C / √(l*r*T) * (weightedMass T X * weightedMass T Y) := by
  obtain ⟨C,hC,hk⟩ := sqrt_pair_bound h g
  refine ⟨C,hC,?_⟩
  intro T a b l r hT hab hs hl hr X Y M N hx hy hm hn
  have ht : 0 < T := by linarith
  have he := target_tendsto h g hx hy hm hn
    (by rw [abs_of_pos hl.1]; exact hl.2) (by rw [abs_of_pos hr.1]; exact hr.2)
    ht hab (fun s hss => (hs s hss).2)
  apply le_of_tendsto he.norm
  filter_upwards [eventually_gt_atTop 0] with V hV
  have hh (t u : ℝ) := hk T a b l r t u hT hab hs hl hr
  exact (exchange_bound h g hx hy hV ht hh).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (lOne_le hx hm hV ht) (lOne_le hy hn hV ht)
      (lOne_nn ht hV.le _) (weighted_nn X ht)) (by positivity))

variable {A B T R n' : ℝ} {n : ℕ}

lemma all_lengths (ha : 0 < A) (hb : 0 < B) (ht : 0 < T) (hr : 0 < R)
    (hlow : R ≤ 2*A) (hhigh : A*R ≤ n') (htop : T*R ≤ n') (hprod : A*B ≤ n') :
    (A+T)*(B+T) ≤ 4*n'*(1+T/R) := by
  have hn := (mul_pos ha hb).trans_le hprod
  have hu : (A+B+T)*R ≤ 4*n' := by
    nlinarith [mul_le_mul_of_nonneg_right hlow hb.le]
  have hv := mul_le_mul_of_nonneg_right hu (div_nonneg ht.le hr.le)
  rw [mul_assoc,mul_div_cancel₀ _ hr.ne'] at hv
  linarith

structure Broad (P : Band n) (T R : ℝ) : Prop where
  short : R ≤ 2*P.A
  upper : P.A*R ≤ n
  height : T*R ≤ n

lemma Broad.root {P : Band n} (h : Broad P T R) (ht : 0 < T) (hr : 0 < R) :
    √(P.A*(P.A+T)*(P.B*(P.B+T))) ≤
      √P.scale * (2*n*√(1+T/R)) := by
  have ha := P.short.positive
  have hb := P.long.positive
  have hn := P.npos
  have hlen := P.positive
  have hs := all_lengths ha hb ht hr h.short h.upper h.height P.upper
  have hl := mul_le_mul_of_nonneg_left hs (mul_pos ha hb).le
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt P.lengths.1.le,mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) (hl.trans (le_of_eq ?_))
  · ring
  · unfold Band.scale Band.len
    field_simp
    ring

lemma Broad.mass {P : Band n} (h : Broad P T R) (ht : 0 < T) (hr : 0 < R) :
    weightedMass T P.spectrum ≤ √P.scale * sideCost n T R := by
  have hg := review_55 P.short P.long ht P.positive
  refine hg.trans ((mul_le_mul_of_nonneg_left (h.root ht hr)
    (by positivity : 0 ≤ 20*Real.pi^3*logs n^4)).trans (le_of_eq ?_))
  unfold sideCost
  ring

end B22Real
end
end UnitRealSizes

/- Source unit RealArc.lean -/
section UnitRealArc
/- (56) with no lower bound on either of the long lengths. -/
noncomputable section
namespace B22Real
open B22V2 B22Smooth Real Set

variable {n : ℕ} {T R a b : ℝ}

/-- The two lengths N and N' in (34) may now be arbitrarily small. -/
theorem all_56 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (T R a b : ℝ) (P Q : Band n),
      1 ≤ T → 0 < R → a ≤ b → (∀ s ∈ Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) →
      Broad P T R → Broad Q T R →
      ‖arc P Q a b‖ ≤ C*n*logs n^8*(1/√T + √T/R) := by
  obtain ⟨W,h,hW⟩ := plateau
  obtain ⟨C,hC,hg⟩ := weighted_root h h
  refine ⟨C*(40*Real.pi^3)^2,by positivity,?_⟩
  intro n T R a b P Q hT hr hab hs hp hq
  have ht : 0 < T := by linarith
  have he := hg T a b P.scale Q.scale hT hab hs P.lengths Q.lengths
    P.spectrum Q.spectrum _ _ P.cont Q.cont P.bounded Q.bounded
  have hu := cost_identity 0 C P.npos ht hr
  norm_num only [Nat.zero_add, Nat.mul_zero, pow_zero, mul_one, one_mul] at hu
  have hl := P.lengths.1
  have hr' := Q.lengths.1
  have hi := mul_le_mul (hp.mass ht hr) (hq.mass ht hr) (weighted_nn _ ht)
    (mul_nonneg (Real.sqrt_nonneg _) (side_nonneg n T R))
  rw [arc_eq h hW,← hu]
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ C / √(P.scale*Q.scale*T))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (mul_pos hl hr').le,Real.sqrt_mul hl.le]
  field_simp

lemma band_top (h : ScaleGood n) {x : ℝ} (hx : x ≤ H n) :
    x*(n:ℝ)^(1/4:ℝ) ≤ n := by
  have hn := h.real0
  have hi : x ≤ (n:ℝ)^(1/3:ℝ) * logs n^3 :=
    hx.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by linarith [Real.pi_gt_three])).trans h.top)
  have hh := (pow_le_pow_right₀ (logs_ge n) (by decide : 3 ≤ 5)).trans h.gap
  refine (mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ)))) (by positivity : 0 ≤ (n:ℝ)^(1/4:ℝ))).trans ?_
  rw [← Real.rpow_add hn,← Real.rpow_add hn]
  exact (Real.rpow_le_rpow_of_exponent_le h.real1
    (by norm_num : (1/3:ℝ)+2/15+1/4 ≤ 1)).trans (Real.rpow_one _).le

theorem all_height :
    ∃ C : ℝ, 0 < C ∧ ∀ (n J : ℕ) (T a b : ℝ) (P Q : Band n),
      ScaleGood n → logs n^(2*J) ≤ T → T ≤ H n → a ≤ b →
      (∀ s ∈ Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) →
      ((n:ℝ)^(1/4:ℝ) ≤ 2*P.A ∧ P.A ≤ H n) →
      ((n:ℝ)^(1/4:ℝ) ≤ 2*Q.A ∧ Q.A ≤ H n) →
      ‖arc P Q a b‖ ≤ C*n*logs n^9*(1/logs n^J + 1/(n:ℝ)^(1/12:ℝ)) := by
  obtain ⟨C,hC,he⟩ := all_56
  have hc := overhead_pos
  refine ⟨C*(1+overhead),by positivity,?_⟩
  intro n J T a b P Q hg ht hT hab hs hp hq
  have hn := hg.real0
  have hl := logs_pos n
  refine (he n T ((n:ℝ)^(1/4:ℝ)) a b P Q ((one_le_pow₀ (logs_ge n)).trans ht)
    (by positivity) hab hs ⟨hp.1,band_top hg hp.2,band_top hg hT⟩
    ⟨hq.1,band_top hg hq.2,band_top hg hT⟩).trans ?_
  refine (mul_le_mul_of_nonneg_left (height_sum hg.nat1 hT ht)
    (by positivity : 0 ≤ C*n*logs n^8)).trans (le_of_eq ?_)
  ring

end B22Real
end
end UnitRealArc

/- Source unit RealRetain.lean -/
section UnitRealRetain
/- A finite reindexing only. d will be selected after n, with a uniform
   bound for the entire separated expression independent of d. -/
noncomputable section
namespace B22Real
open B22V2 Finset Filter

theorem unchanged (n : ℕ) (hl : 1 < logs n) :
    ∃ d : ℕ, longStart n d ≤ 1 ∧ ∀ z : ℕ → ℂ, signal n z = retain n d z := by
  have hp := logs_pos n
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt ((n:ℝ)^(2/3:ℝ)) hl
  have h1 : longStart n d ≤ 1 := (div_le_one (pow_pos hp d)).mpr hd.le
  refine ⟨d,h1,fun z => funext fun x => ?_⟩
  refine sum_congr (rfl : atPos n x = _) fun a ha => ?_
  have h2 : U n < a.1 / a.2.1 :=
    ((mem_pool_iff n a.1 a.2.1 a.2.2).mp (mem_filter.mp ha).1).2.2.2.2.1
  have h3 : (1:ℝ) ≤ ↑(a.1 / a.2.1 : ℕ) :=
    by exact_mod_cast (show 1 ≤ a.1 / a.2.1 from Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt h2))
  exact (ite_eq_left (h1.trans h3)).symm

end B22Real
end
end UnitRealRetain

/- Source unit EveryBand.lean -/
section UnitEveryBand
/- Derived from DirectSmall.lean -/
section EveryDirectSmall
/- Charge each residue and numerator sum explicitly. -/
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite MeasureTheory Filter
open B22Smooth (Band)
open scoped Classical

variable {n q K J B : ℕ}

structure Proper (P : Band n) : Prop extends Admissible P where
  small : (n:ℝ)^(1/4:ℝ) ≤ 2*P.A

lemma Proper.twisted {P : Band n} (hp : Proper P) [NeZero q] (v c : ZMod q) :
    (n:ℝ)^(1/4:ℝ) ≤ 2*(twist P v c).A ∧ (twist P v c).A ≤ H n :=
  ⟨hp.small,hp.high.trans (Nat.cast_le.mpr (H_lower n))⟩

def timeExponent (J B : ℕ) := 2*(B+4*J+50)

def ArcBound (n J B : ℕ) (C : ℝ) := ∀ (a b T : ℝ) (P P' : Band n),
  logs n^(timeExponent J B) ≤ T → T ≤ H n → a ≤ b →
  (∀ s ∈ Set.Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) →
  ((n:ℝ)^(1/4:ℝ) ≤ 2*P.A ∧ P.A ≤ H n) → ((n:ℝ)^(1/4:ℝ) ≤ 2*P'.A ∧ P'.A ≤ H n) →
  ‖B22Smooth.arc P P' a b‖ ≤ C*n/logs n^(B+4*J+41)

theorem arc_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ J B : ℕ, ∀ᶠ n : ℕ in atTop, ArcBound n J B C := by
  obtain ⟨C,hC,hg⟩ := B22Real.all_height
  refine ⟨2*C,by positivity,fun J B => ?_⟩
  filter_upwards [eventual_scale,logs_lt_power (by norm_num : (0:ℝ)<1/12) (B+4*J+50)] with n hg0 hp
  intro a b T P P' ht hT hab hs hP hQ
  have hl := logs_pos n
  refine (hg n (B+4*J+50) T a b P P' hg0 ht hT hab hs hP hQ).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hp))
    (by positivity : 0 ≤ C*n*logs n^9)).trans (le_of_eq ?_)
  rw [show B+4*J+50 = B+4*J+41+9 by omega,pow_add (logs n) (B+4*J+41) 9]
  field_simp
  ring

lemma classes_le [NeZero q] {f : ZMod q → ZMod q → ℂ} {M : ℝ}
    (hf : ∀ v w, ‖f v w‖ ≤ M) : ‖∑ v, ∑ w, f v w‖ ≤ (q:ℝ)^2 * M := by
  refine (norm_sum_le _ _).trans ?_
  have he (v : ZMod q) : ‖∑ w, f v w‖ ≤ (q:ℝ)*M := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M (fun w _ => hf v w)).trans ?_)
    rw [nsmul_eq_mul,card_univ,ZMod.card]
  refine (sum_le_card_nsmul _ _ _ (fun v _ => he v)).trans ?_
  rw [nsmul_eq_mul,card_univ,ZMod.card,sq,mul_assoc]

lemma small_segment [NeZero q] {P P' : Band n} (hp : Proper P) (hp' : Proper P')
    {C : ℝ} (hc : 0 < C) (h : ArcBound n J B C) {a b T : ℝ}
    (ht : logs n^(timeExponent J B) ≤ T) (hT : T ≤ H n) (hab : a ≤ b)
    (hs : ∀ s ∈ Set.Icc a b, T ≤ |s| ∧ |s| ≤ 2*T) :
    ‖(n:ℂ)⁻¹ * (∫ τ in a..b, merged P P' q τ)‖ ≤
       (q:ℝ)^3 * (C*n/logs n^(B+4*J+41)) := by
  have hf := form_period P P'
  have hl := logs_pos n
  let M := C*n/logs n^(B+4*J+41)
  have hm : 0 ≤ M := by unfold M; positivity
  unfold merged
  rw [intervalIntegral.integral_finsetSum (s := B22V2.reduced q)
      (f := fun (c : ℕ) τ => form P P' (τ/n+(c:ℝ)/q))
      (fun c _ => (hf.cont.comp (show Continuous (fun τ : ℝ => τ/n+(c:ℝ)/q) by
        fun_prop)).intervalIntegrable _ _),mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul (B22V2.reduced q) _ ((q:ℝ)^2*M) ?_).trans ?_
  · intro c _
    rw [split_arc,norm_mul,E_norm,one_mul]
    exact classes_le (fun v w => h a b T _ _ ht hT hab hs
      (hp.twisted v c) (hp'.twisted w c))
  · rw [nsmul_eq_mul,show (q:ℝ)^3 = ↑q * (q:ℝ)^2 by ring,mul_assoc]
    have he : (B22V2.reduced q).card ≤ q := (card_le_card (filter_subset _ _)).trans (card_range _).le
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)

end B22Direct.Every
end
end EveryDirectSmall

/- Derived from DirectSide.lean -/
section EveryDirectSide
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite MeasureTheory Filter
open B22Smooth (Band)
open scoped Classical

variable {n q J B U : ℕ}

def centerValue (U : ℕ) (P P' : Band n) (q : ℕ) :=
  ∫ θ in band (fun _ => logs n^U/n) q, form P P' θ

def normalizedRow (P P' : Band n) (q : ℕ) (τ : ℝ) :=
  (n:ℂ)⁻¹ * merged P P' q τ

lemma normalize_band (P P' : Band n) {Q : ℕ} {r : ℕ → ℝ} {T A : ℝ}
    (h : SeparatedArcs Q r T) (hq : q ∈ Icc 1 Q) (hr : A/n = r q) :
    (∫ θ in band r q, form P P' θ) = ∫ τ in -A..A, normalizedRow P P' q τ := by
  have hf := form_period P P'
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast P.npos.ne')
  suffices (n:ℂ) * (∫ θ in band r q, form P P' θ) = ∫ τ in -A..A, merged P P' q τ by
    unfold normalizedRow
    rw [intervalIntegral.integral_const_mul,←this,inv_mul_cancel_left₀ hp]
  unfold merged
  rw [h.unwrap hf.cont hf.periodic hq,mul_sum,
    intervalIntegral.integral_finsetSum (s := B22V2.reduced q)
      (f := fun (c : ℕ) τ => form P P' (τ/n+(c:ℝ)/q))
      (fun c _ => (hf.cont.comp (show Continuous (fun τ : ℝ => τ/n+(c:ℝ)/q) by
        fun_prop)).intervalIntegrable _ _)]
  refine sum_congr rfl fun c _ => ?_
  have ht := intervalIntegral.integral_comp_div (a := -A) (b := A)
    (fun x => form P P' (x+(c:ℝ)/q)) P.npos.ne'
  rw [neg_div,hr,Complex.real_smul,Complex.ofReal_natCast] at ht
  exact ht.symm

lemma short_radius (hq : 1 ≤ q) : radius n q ≤ H n :=
  div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hq)

lemma height_n (hw : WideRegular n) (hn : 1 ≤ n) : (H n:ℝ) ≤ n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (1:ℝ) ≤ B₂ n := by
    have : 1 ≤ B₂ n := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    exact_mod_cast this
  exact (div_le_one hn').mp
    ((le_mul_of_one_le_left (by positivity : 0 ≤ (H n:ℝ)/n)
      (by linarith : (1:ℝ) ≤ 2*B₂ n)).trans hw.sep.le)

lemma cover_height (hw : WideRegular n) (hn : 1 ≤ n) (hq : 1 ≤ q) (U : ℕ) :
    radius n q ≤ (2:ℝ)^(Nat.log 2 n + 1)*logs n^U := by
  have ht : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) :=
    by exact_mod_cast (bin_upper n).le
  exact (short_radius hq).trans ((height_n hw hn).trans (ht.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (logs_ge _)))))

theorem small_one {P P' : Band n} (hp : Proper P) (hp' : Proper P')
    {C : ℝ} (hc : 0 < C) (h : ArcBound n J B C) (hu : timeExponent J B ≤ U)
    (hs : NestedCenter n J U) (hq : q ∈ Icc 1 (centerQ n J)) :
    ‖bandValue P P' q - centerValue U P P' q‖ ≤
      4*logs n*((q:ℝ)^3 * (C*n/logs n^(B+4*J+41))) := by
  obtain ⟨hq0,hq'⟩ := mem_Icc.mp hq
  let _ : NeZero q := ⟨(show 0 < q from hq0).ne'⟩
  have hl := logs_pos n
  have hh : logs n^U ≤ radius n q :=
    (le_div_iff₀ (by exact_mod_cast hq0 : (0:ℝ) < q)).mpr (hs.size q hq)
  have h₂ := cover_height hs.wide hs.pos hq0 U (n := n)
  have h₁ : Continuous (normalizedRow P P' q) :=
    continuous_const.mul (merged_cont P P' q)
  rw [bandValue,centerValue,normalize_band P P' hs.wide
    (mem_Icc.mpr ⟨hq0,hq'.trans hs.den⟩) (radius_width n q),
    normalize_band P P' hs.separated hq (rfl : logs n^U/n = logs n^U/n)]
  refine (two_tails (C := (q:ℝ)^3 * (C*n/logs n^(B+4*J+41))) h₁ (pow_pos hl U) hh (by positivity) (Nat.log 2 n+1) h₂ ?_).trans ?_
  · intro T a b hT ht hab hmem
    unfold normalizedRow
    rw [intervalIntegral.integral_const_mul]
    exact small_segment (q := q) hp hp' hc h ((pow_le_pow_right₀ (logs_ge _) hu).trans hT)
      (ht.trans (short_radius hq0)) hab hmem
  · have he := logRange_size n
    rw [logRange,card_range] at he
    exact mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)*↑(Nat.log 2 n + 1) ≤ 4*logs n) (by positivity)

end B22Direct.Every
end
end EveryDirectSide

/- Derived from DirectExterior.lean -/
section EveryDirectExterior
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite MeasureTheory Filter
open B22Smooth (Band)
open scoped Classical

variable {n q J B K U : ℕ}

theorem small_denominators (B J U : ℕ) (hu : timeExponent J B ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {P P' : Band n}, Proper P → Proper P' →
      (∑ q ∈ Icc 1 (centerQ n J), ‖bandValue P P' q - centerValue U P P' q‖) ≤
        C*n/logs n^(B+40) := by
  obtain ⟨C,hC,h⟩ := arc_bound
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h J B,eventual_nesting J U] with n hc hs
  intro P P' hp hp'
  have hl := logs_pos n
  let M := C*n/logs n^(B+4*J+41)
  have hm : 0 ≤ M := by unfold M; positivity
  have hq := centerQ_le n J
  refine (sum_le_card_nsmul _ _ (4*logs n*((logs n^J)^3*M)) ?_).trans ?_
  · intro q ht
    refine (small_one hp hp' hC hc hu hs ht).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr (mem_Icc.mp ht).2).trans hq) _) hm)
      (by positivity)
  · rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans (le_of_eq ?_)
    unfold M
    rw [show B+4*J+41 = (B+40)+(J+J*3+1) by omega,pow_add (logs n) (B+40),
      pow_succ (logs n) (J+J*3),pow_add (logs n) J (J*3),pow_mul (logs n) J 3]
    field_simp

def outsideBand (J U : ℕ) (P P' : Band n) :=
  ∫ θ in exteriorPart J U n, form P P' θ

theorem combine_arcs (h : NestedCenter n J U) (P P' : Band n) :
    outsideBand J U P P' =
      (∑ q ∈ bigDen n J, bandValue P P' q) +
      ∑ q ∈ Icc 1 (centerQ n J), (bandValue P P' q - centerValue U P P' q) := by
  have he : exteriorPart J U n = unitWide n \ centerPart J U n := by
    ext x
    simp only [exteriorPart,centerPart,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  have hs : Icc 1 (centerQ n J) ⊆ Icc 1 (B₂ n) :=
    Icc_subset_Icc le_rfl h.den
  have hi : IntegrableOn (form P P') (unitWide n) volume :=
    in_unit_integrable (form_period P P').cont Set.inter_subset_left
  have hc : centerPart J U n =
      ⋃ q ∈ Icc 1 (centerQ n J), band (fun _ => logs n^U/n) q := by
    rw [centerPart,unitWide,Set.inter_assoc,Set.inter_eq_self_of_subset_right h.included]
    simp only [centers,arcs,centerQ,band,clip,Set.inter_iUnion]
  rw [outsideBand,he,setIntegral_sdiff (center_measurable J U n) hi Set.inter_subset_left,
    unitWide_bands,h.wide.integral_bands (form_period P P').cont,hc,
    h.separated.integral_bands (form_period P P').cont,bigDen,sum_sdiff_eq_sub hs,
    sum_sub_distrib]
  unfold bandValue centerValue
  abel

theorem outside_bound (K J B U : ℕ) (he : Level K J (B+20+20))
    (hk : B+20+32 ≤ K) (hu : timeExponent J B ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], n = 2*p →
      ∀ {P P' : Band n}, Proper P → Proper P' →
      ‖outsideBand J U P P'‖ ≤ C*n/logs n^(B+22) := by
  obtain ⟨C,hC,hg⟩ := large_denominators K J (B+20) he hk
  obtain ⟨D,hD,hs⟩ := small_denominators B J U hu
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hg,hs,eventual_nesting J U] with n hl hw hn
  intro p _ hp P P' ha hb
  have hL := logs_pos n
  rw [combine_arcs hn,add_mul,add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans (hl p hp ha.toAdmissible hb.toAdmissible)
  · exact (norm_sum_le _ _).trans ((hw ha hb).trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_right₀ (logs_ge n) (by omega))))

end B22Direct.Every
end
end EveryDirectExterior

/- Derived from DirectGrid.lean -/
section EveryDirectGrid
/- Only the values N = A₀B₀ with N ≤ n can occur before Fourier
   separation. Empty blocks are removed at that stage, never afterwards. -/
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite Filter
open B22Smooth (Band)
open scoped Classical

variable {n d i m j k : ℕ}

def limit (n j : ℕ) := min n (binEnd j)
def fibre (n j : ℕ) := (Icc 1 n).filter (fun i => Nat.log 2 i = j)

lemma limit_le (n j : ℕ) : limit n j ≤ n := min_le_left _ _

lemma limit_size (n j : ℕ) : (limit n j:ℝ) ≤ 2*(2:ℝ)^j := by
  exact_mod_cast (min_le_right n (binEnd j)).trans
    (show binEnd j ≤ 2*2^j by rw [binEnd,pow_succ,mul_comm])

lemma fibre_limit (n j : ℕ) :
    fibre n j = (Icc 1 (limit n j)).filter (fun i => Nat.log 2 i = j) := by
  ext i
  simp only [fibre,mem_filter,mem_Icc,limit,le_min_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.1.2,by rw [←h.2]; exact (bin_upper i).le⟩,h.2⟩,
    fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩⟩

def Usable (n : ℕ) (u : ℕ × ℕ) : Prop :=
  (2:ℝ)^u.1 ≤ B₂ n ∧ (n:ℝ)^(1/4:ℝ) ≤ 2*2^u.1 ∧
  (2:ℝ)^u.1 * 2^u.2 ≤ n

def grid (n : ℕ) := (logRange n ×ˢ logRange n).filter (Usable n)

lemma grid_bound (n : ℕ) : ((grid n).card:ℝ) ≤ (2*logs n)^2 := by
  refine (Nat.cast_le.mpr (card_le_card
    (show grid n ⊆ logRange n ×ˢ logRange n from filter_subset _ _))).trans ?_
  rw [card_product,Nat.cast_mul,←sq]
  exact pow_le_pow_left₀ (by positivity) (logRange_size n) _

lemma supported_usable {z : ℕ → ℂ} {θ : ℝ}
    (hi : i ∈ fibre n j) (hm : m ∈ fibre n k) (h : plainAtom n d z i m θ ≠ 0) :
    Usable n (j,k) := by
  have ha : B₁ n < i ∧ i ≤ B₂ n := by
    by_contra h₀
    exact h (by simp [plainAtom,baseShort,h₀])
  have hc : i*m ≤ n := by
    by_contra h₀
    exact h (by simp [plainAtom,h₀])
  have h₁ := bin_both (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
  have h₂ := bin_both (mem_Icc.mp (mem_filter.mp hm).1).1 (mem_filter.mp hm).2
  have ht : (n:ℝ)^(1/4:ℝ) ≤ i :=
    ((Nat.lt_floor_add_one ((n:ℝ)^(1/4:ℝ))).trans_le
      (by exact_mod_cast (show B₁ n+1 ≤ i from ha.1))).le
  refine ⟨h₁.1.trans (Nat.cast_le.mpr ha.2),ht.trans h₁.2,?_⟩
  · exact (mul_le_mul h₁.1 h₂.1 (by positivity) (by positivity)).trans (by exact_mod_cast hc)

def cellValue (n d : ℕ) (z : ℕ → ℂ) (θ : ℝ) (u : ℕ × ℕ) :=
  ∑ i ∈ fibre n u.1, ∑ m ∈ fibre n u.2, plainAtom n d z i m θ

theorem grid_sum (hn : 1 ≤ n)
    (z : ℕ → ℂ) (θ : ℝ) :
    (∑ u ∈ grid n, cellValue n d z θ u) = series n (retain n d z) θ := by
  rw [series_plain hn]
  refine Eq.trans (b := ∑ u ∈ logRange n ×ˢ logRange n, cellValue n d z θ u) ?_ ?_
  · refine sum_subset (filter_subset _ _) fun u hu hx => ?_
    refine sum_eq_zero fun i hi => sum_eq_zero fun m hm => ?_
    by_contra h
    exact hx (mem_filter.mpr ⟨hu,supported_usable hi hm h⟩)
  · rw [sum_product,← bin_log_sum n]
    refine sum_congr rfl fun j _ => ?_
    change (∑ k ∈ logRange n, ∑ i ∈ fibre n j, ∑ m ∈ fibre n k, plainAtom n d z i m θ) = _
    rw [sum_comm]
    exact sum_congr rfl fun i _ => bin_log_sum n (fun m => plainAtom n d z i m θ)

end B22Direct.Every
end
end EveryDirectGrid

/- Derived from DirectBox.lean -/
section EveryDirectBox
/- The two Fourier gates from §6.1 cost at most 16 L² on one side.
   Only the idempotent masks and the rational phases enter the block. -/
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite
open B22Smooth (Band)
open scoped Classical

abbrev Mode (n : ℕ) := GateFreq n × GateFreq n
abbrev Cell (n : ℕ) := ↥(grid n)
abbrev Tile (n : ℕ) := Cell n × Mode n

variable {n : ℕ}

def multiplier (x : Mode n) := cutCoeff n n x.1 * cutCoeff n (n+1) x.2
def price (x : Tile n) := multiplier x.2

def alpha (z : ℕ → ℂ) (x : Mode n) (i : ℕ) :=
  baseShort n z i * cutChar x.1 (n/i) * cutChar x.2 (n-D n i)

def rho (d : ℕ) (x : Mode n) (m : ℕ) :=
  baseLong n d m * cutChar x.1 (n-m) * longTwist x.2 m

def grouped (f : ℕ → ℂ) (j i : ℕ) :=
  if Nat.log 2 i = j then f i else 0

lemma alpha_size {z : ℕ → ℂ} (hz : PhaseOK z) (x : Mode n) {i : ℕ} (hi : 1 ≤ i) :
    ‖alpha z x i‖ ≤ 1 * tau 2 i := by
  rw [alpha,norm_mul,norm_mul,cutChar_norm,cutChar_norm,mul_one,mul_one,one_mul,tau_two]
  unfold baseShort
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz i)).trans (short_abs n hi)
  · rw [norm_zero]; exact divCount_nonneg _

lemma rho_size (d : ℕ) (x : Mode n) {m : ℕ} (hm : m ≤ n) :
    ‖rho d x m‖ ≤ logs n * tau 2 m := by
  rw [rho,norm_mul,norm_mul,cutChar_norm,mul_one,tau_two,mul_comm (logs n)]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (longTwist_abs hm _)
  unfold baseLong
  split <;> simp

lemma alpha_low {z : ℕ → ℂ} {x : Mode n} {i j : ℕ} (hi : grouped (alpha z x) j i ≠ 0) :
    (n:ℝ)^(1/4:ℝ) ≤ i := by
  have ht : B₁ n < i := by
    by_contra he
    exact hi (by simp [grouped,alpha,baseShort,he])
  exact ((Nat.lt_floor_add_one ((n:ℝ)^(1/4:ℝ))).trans_le
      (by exact_mod_cast (show B₁ n+1 ≤ i from ht))).le

lemma grouped_size {f : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i ∈ Icc 1 n, ‖f i‖ ≤ C*tau 2 i) (j : ℕ) :
    B22Smooth.Piece (grouped f j) (limit n j) n (2^j) C := by
  refine ⟨by positivity,hc,limit_size _ _,limit_le _ _,?_⟩
  intro i hi
  rw [grouped]
  split
  · exact hf i (Icc_subset_Icc le_rfl (limit_le _ _) hi)
  · rw [norm_zero]
    exact mul_nonneg hc (tau_nonneg _ _)

lemma grouped_low (f : ℕ → ℂ) (j : ℕ) (i : ℕ) (hi : i ∈ Icc 1 (limit n j))
    (h : grouped f j i ≠ 0) : (2:ℝ)^j ≤ i := by
  have ht : Nat.log 2 i = j := by by_contra he; exact h (by simp [grouped,he])
  exact (bin_both (mem_Icc.mp hi).1 ht).1

def box (d : ℕ) {z : ℕ → ℂ} (hz : PhaseOK z) (x : Tile n) : Band n where
  a := grouped (alpha z x.2) x.1.val.1
  b := grouped (rho d x.2) x.1.val.2
  m := limit n x.1.val.1
  k := limit n x.1.val.2
  A := 2^x.1.val.1
  B := 2^x.1.val.2
  short := grouped_size zero_le_one (fun _ hi => alpha_size hz _ (mem_Icc.mp hi).1) _
  long := grouped_size (logs_pos n).le (fun _ hm => rho_size d _ (mem_Icc.mp hm).2) _
  low_a := grouped_low _ _
  low_b := grouped_low _ _
  upper := (mem_filter.mp x.1.property).2.2.2

lemma box_proper (d : ℕ) {z : ℕ → ℂ} (hz : PhaseOK z) (x : Tile n) :
    Proper (box d hz x) := by
  obtain ⟨ha,hb,_⟩ := (mem_filter.mp x.1.property).2
  exact ⟨⟨fun _ _ h => alpha_low h,ha⟩,hb⟩

lemma price_mode (hn : 1 ≤ n) :
    (∑ x : Mode n, ‖multiplier x‖) ≤ 16*logs n^2 := by
  have h₁ := cut_budget hn (show n ≤ 2*n+1 by omega)
  have h₂ := cut_budget hn (show n+1 ≤ 2*n+1 by omega)
  have hl := logs_pos n
  refine le_trans ?_ ((mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring)))
  simp only [Fintype.sum_prod_type,multiplier,norm_mul,←mul_sum,←sum_mul]
  exact le_rfl

theorem price_sum (hn : 1 ≤ n) :
    (∑ x : Tile n, ‖price x‖) ≤ 64*logs n^4 := by
  have hl := logs_pos n
  refine le_trans ?_ ((mul_le_mul (grid_bound n) (price_mode hn)
    (sum_nonneg fun _ _ => norm_nonneg _) (sq_nonneg _)).trans (le_of_eq (by ring)))
  simp only [Fintype.sum_prod_type,price,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  exact le_rfl

end B22Direct.Every
end
end EveryDirectBox

/- Derived from DirectRecover.lean -/
section EveryDirectRecover
/- Exact two-gate separation before applying the small and large arc bounds. -/
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite MeasureTheory
open scoped Classical

variable {n : ℕ} {z w : ℕ → ℂ}

lemma separate_one (d : ℕ) (z : ℕ → ℂ) (θ : ℝ) {i m : ℕ}
    (hi : i ∈ Icc 1 n) (hm : m ∈ Icc 1 n) :
    (∑ x : Mode n, multiplier x * (alpha z x i * rho d x m * E (↑(i*m:ℕ)*θ))) =
      plainAtom n d z i m θ := by
  let A := fun r : GateFreq n => cutCoeff n n r * cutChar r (n/i) * cutChar r (n-m)
  let B := fun r : GateFreq n => cutCoeff n (n+1) r * cutChar r (n-D n i) * longTwist r m
  let C := baseShort n z i * baseLong n d m * E (↑(i*m:ℕ)*θ)
  have ha : (∑ r, A r) = if i*m ≤ n then (1:ℂ) else 0 :=
    product_gate (mem_Icc.mp hi).1 (mem_Icc.mp hm).2 le_rfl
  have hb : (∑ r, B r) = (R n i m:ℂ) := twist_restore (mem_Icc.mp hm).2 _
  refine Eq.trans (b := (∑ r, A r) * (∑ s, B s) * C) ?_ ?_
  · rw [Fintype.sum_prod_type,sum_mul,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun s _ => by
      dsimp only [multiplier,alpha,rho,A,B,C]
      ring
  · rw [ha,hb,plainAtom]
    unfold C
    split <;> ring

lemma cell_physical (d : ℕ) (hz : PhaseOK z) (θ : ℝ) (u : Cell n) (x : Mode n) :
    physical (box d hz (u,x)) θ = ∑ i ∈ fibre n u.val.1, ∑ m ∈ fibre n u.val.2,
      alpha z x i * rho d x m * E (↑(i*m:ℕ)*θ) := by
  rw [physical,series,combine]
  change (∑ i ∈ Icc 1 (limit n u.val.1), ∑ m ∈ Icc 1 (limit n u.val.2),
    grouped (alpha z x) u.val.1 i * grouped (rho d x) u.val.2 m * E (↑(i*m:ℕ)*θ)) = _
  rw [fibre_limit,fibre_limit,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  by_cases h : Nat.log 2 i = u.val.1
  · rw [ite_eq_left h]
    refine sum_congr rfl fun m _ => ?_
    simp only [grouped,h,ite_true]
    split <;> simp
  · simp [grouped,h]

lemma restore_cell (d : ℕ) (hz : PhaseOK z) (θ : ℝ) (u : Cell n) :
    (∑ x : Mode n, multiplier x * physical (box d hz (u,x)) θ) =
      cellValue n d z θ u.val := by
  simp_rw [cell_physical]
  rw [swapPair,cellValue]
  exact sum_congr rfl fun _ hi => sum_congr rfl fun _ hm =>
    separate_one d z θ (mem_filter.mp hi).1 (mem_filter.mp hm).1

theorem restore_series (hn : 1 ≤ n) {d : ℕ}
    (hz : PhaseOK z) (θ : ℝ) :
    series n (retain n d z) θ =
      ∑ x : Tile n, price x * physical (box d hz x) θ := by
  rw [←grid_sum (d := d) hn,Fintype.sum_prod_type,←sum_coe_sort]
  exact sum_congr rfl fun u _ => (restore_cell d hz θ u).symm

theorem restore_form (hn : 1 ≤ n) {d : ℕ}
    (hz : PhaseOK z) (hw : PhaseOK w) (θ : ℝ) :
    forms n (retain n d z) (retain n d w) θ =
      ∑ x : Tile n, ∑ y : Tile n, price x * price y * form (box d hz x) (box d hw y) θ := by
  rw [forms,restore_series (d := d) hn hz,restore_series (d := d) hn hw,sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun y _ => by unfold form; ring

theorem restore_outside (hn : 1 ≤ n) {d : ℕ}
    (hz : PhaseOK z) (hw : PhaseOK w) (J U : ℕ) :
    bilinear (exteriorPart J U n) n (retain n d z) (retain n d w) =
      ∑ x : Tile n, ∑ y : Tile n, price x * price y * outsideBand J U (box d hz x) (box d hw y) := by
  have hs : exteriorPart J U n ⊆ Set.Ioc 0 1 := Set.sdiff_subset.trans Set.inter_subset_left
  let G := fun (x y : Tile n) θ => price x * price y * form (box d hz x) (box d hw y) θ
  have hi (x y : Tile n) : IntegrableOn (G x y) (exteriorPart J U n) volume :=
    in_unit_integrable (continuous_const.mul (form_period _ _).cont) hs
  rw [bilinear]
  simp_rw [restore_form (d := d) hn hz hw]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

end B22Direct.Every
end
end EveryDirectRecover

/- Derived from DirectPhase.lean -/
section EveryDirectPhase
/- Apply both block estimates and the two exact cuts. Exterior phases
   are independent. This statement alone makes no assertion about the center. -/
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite MeasureTheory Filter
open scoped Classical

variable {n B K J U : ℕ}

lemma price_pair {ι : Type} [Fintype ι] (w : ι → ℂ) {A : ℝ}
    (hw : (∑ i, ‖w i‖) ≤ A) {f : ι → ι → ℂ} {D : ℝ}
    (hd : 0 ≤ D) (hf : ∀ i j, ‖f i j‖ ≤ D) :
    ‖∑ i, ∑ j, w i * w j * f i j‖ ≤ A^2*D := by
  have hp : 0 ≤ ∑ i, ‖w i‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hw 2) hd))
  rw [sq,sum_mul,sum_mul]
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hf i j) (by positivity)

lemma retain_cost (C : ℝ) (n B : ℕ) :
    (64*logs n^4)^2 * (C*n/logs n^(B+22)) = (4096*C)*n/logs n^(B+14) := by
  have hl := logs_pos n
  rw [show B+22 = B+14+4*2 by omega,pow_add (logs n) (B+14) (4*2),pow_mul (logs n) 4 2]
  field_simp
  ring

/-- First take a uniform estimate for *all* nonempty boxes. Then choose
    d separately for each n, in such a way that no label is discarded. -/
theorem exterior_phase (K J B U : ℕ) (he : Level K J (B+20+20))
    (hk : B+20+32 ≤ K) (hu : timeExponent J B ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z w : ℕ → ℂ, PhaseOK z → PhaseOK w →
       ‖bilinear (exteriorPart J U (target p)) (target p)
         (signal (target p) z) (signal (target p) w)‖ ≤
          C * (target p:ℝ) / logs (target p)^(B+14) := by
  obtain ⟨C,hC,hg⟩ := outside_bound K J B U he hk hu
  refine ⟨4096*C,by positivity,?_⟩
  filter_upwards [target_tendsto.eventually hg,
    target_tendsto.eventually (logs_tendsto.eventually (eventually_gt_atTop 1))] with p h hbig
  intro hp z w hz hw
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := logs_pos (target p)
  obtain ⟨d,_,hkeep⟩ := B22Real.unchanged (target p) hbig
  rw [hkeep z,hkeep w,restore_outside (d := d) (target_pos p) hz hw]
  refine (price_pair price (price_sum (target_pos p))
    (by positivity : 0 ≤ C*(target p:ℝ)/logs (target p)^(B+22)) ?_).trans (retain_cost C _ _).le
  exact fun x y => h p rfl (box_proper d hz x) (box_proper d hw y)

end B22Direct.Every
end
end EveryDirectPhase

/- Derived from DirectPlan.lean -/
section EveryDirectPlan
/- This route uses the two original compact-kernel estimates and the
   recombined scale gate. It does not call phase_bound or saving_wide. -/
noncomputable section
namespace B22Direct.Every
open Finset B22V2 B22Finite MeasureTheory Filter
open scoped Classical

structure Plan (K J B U : ℕ) : Prop where
  level : Level K J (B+20+20)
  k : B+20+32 ≤ K
  time : timeExponent J B ≤ U

variable {B K J U m : ℕ}

lemma Plan.exterior (h : Plan K J B U) :
    ∃ C : ℝ, 0 < C ∧ primeBound (fun p _ => exteriorTotal J U (target p))
      (fun n => C/logs n^(B+13)) := by
  obtain ⟨C,hC,hg⟩ := exterior_phase K J B U h.level h.k h.time
  refine ⟨41*C,by positivity,?_⟩
  filter_upwards [hg] with p hi
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨β,hr,hb⟩ := beta_norm (p := p)
  have hs : exteriorPart J U (target p) ⊆ Set.Ioc 0 1 :=
    Set.sdiff_subset.trans Set.inter_subset_left
  rw [exteriorTotal,integral_phase hr hs]
  refine (norm_sum_le _ _).trans ?_
  have hl := logs_pos (target p)
  refine le_trans (b := 41*logs (target p)*(C*(target p:ℝ) / logs (target p)^(B+14))) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hi hp _ _ (left_ok p k) (right_ok p k)) (norm_nonneg _)
  · exact le_of_eq (by rw [pow_succ (logs _) (B+13)]; field_simp)

def fixedPart (J U : ℕ) (p : ℕ) [Fact p.Prime] :=
  (correction p - principal p) - (restrictedW p - wideTotal (target p)) -
    centerTotal J U (target p)


lemma formula (J U : ℕ) {p : ℕ} [Fact p.Prime] (hp : 8 ≤ p) :
    projectedValue p - supplement p = fixedPart J U p - exteriorTotal J U (target p) := by
  rw [projection_formula hp,completion hp,fixedPart,center_split J U]
  ring

end B22Direct.Every
end
end EveryDirectPlan
end UnitEveryBand

/- Source unit GammaTail.lean -/
section UnitGammaTail
noncomputable section
namespace B22V2
open B22Gamma
open scoped Classical

def cutoffFreq (N : ℕ) (S : ℝ) := 256 * logs N * S

end B22V2
end
end UnitGammaTail

/- Source unit BinGeometry.lean -/
section UnitBinGeometry
noncomputable section
namespace B22V2
open Finset Real Filter
open scoped Classical

lemma cap_real (N i : ℕ) : (binCap N i:ℝ) ≤ (N:ℝ)^(1/3:ℝ) :=
  (Nat.cast_le.mpr (binCap_le N i)).trans (B₂_le N)

end B22V2
end
end UnitBinGeometry

/- Source unit LongScale.lean -/
section UnitLongScale
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def centerSpan (N T : ℕ) := 2*Real.pi * logs N^T

lemma centerSpan_ge (N T : ℕ) : 1 ≤ centerSpan N T := by
  unfold centerSpan
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (one_le_pow₀ (logs_ge N))

end B22V2
end
end UnitLongScale

/- Source unit ArcReassembly.lean -/
section UnitArcReassembly
noncomputable section
namespace B22V2
open Finset Filter MeasureTheory
open scoped Classical

def jac (N : ℕ) := 2*Real.pi*N
lemma jac_pos {N : ℕ} (hn : 0 < N) : 0 < jac N := by unfold jac; positivity

end B22V2
end
end UnitArcReassembly

/- Source unit MovedScale.lean -/
section UnitMovedScale
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def movingRadius (n B : ℕ) := 2 * (H n:ℝ) * logs n^B / n
def movingSpan (n B : ℕ) := 2*Real.pi*(H n:ℝ) * (2*logs n^B)
def movingFreq (n B : ℕ) := cutoffFreq n (movingSpan n B)

lemma moving_scale {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    movingSpan n B / jac n = movingRadius n B := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [movingSpan,jac,movingRadius]
  field_simp

lemma low_range {n q B : ℕ} {k : GateFreq n} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hk : k ∈ lowTurns n B) : |turn k| + width n q ≤ movingRadius n B := by
  refine (add_le_add (turn_bound hn k) (width_basic hq n)).trans ?_
  rw [movingRadius,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he : (H n:ℝ) ≤ H n*logs n^B :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (logs_ge _))
  linarith [(mem_filter.mp hk).2]

structure MovedScale (n B : ℕ) : Prop extends ScaleGood n where
  room : logs n^(B+6) ≤ (n:ℝ)^(1/12:ℝ)
  near : (interiorGap n:ℝ) ≤ (n:ℝ)^(2/3:ℝ)/logs n^262

lemma eventual_moved (B : ℕ) : ∀ᶠ n : ℕ in atTop, MovedScale n B := by
  filter_upwards [eventual_scale,logs_lt_power (by norm_num : (0:ℝ)<1/12) (B+6),
    gap_small] with n h hr hg
  exact ⟨h,hr,hg⟩

namespace MovedScale
variable {n B : ℕ}

lemma span_ge (h : MovedScale n B) : 1 ≤ movingSpan n B := by
  have hh : (1:ℝ) ≤ H n := by
    exact_mod_cast (cap_pos 0 h.toScaleGood).trans ((binCap_le n 0).trans (H_lower n))
  have hl := one_le_pow₀ (logs_ge n) (n := B)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hh) (by linarith)

lemma span_le_freq (h : MovedScale n B) : movingSpan n B ≤ movingFreq n B :=
  le_mul_of_one_le_left (zero_le_one.trans h.span_ge) (by linarith [logs_ge n] : 1 ≤ 256*logs n)

lemma freq_bound (h : MovedScale n B) :
    movingFreq n B + 1 ≤ (n:ℝ)^(1/3:ℝ) * logs n^(B+6) := by
  have hl := logs_pos n
  have hn := h.toScaleGood.real0
  have hL : 514 * logs n^4 ≤ logs n^6 := by
    rw [show logs n^6 = logs n^2 * logs n^4 from pow_add _ 2 4]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.huge]) (by positivity)
  have he : 1 ≤ logs n*movingSpan n B := one_le_mul_of_one_le_of_one_le (logs_ge _) h.span_ge
  calc
    _ ≤ 257*logs n * movingSpan n B := by unfold movingFreq cutoffFreq; linarith
    _ ≤ 257*logs n * ((n:ℝ)^(1/3:ℝ)*logs n^3 * (2*logs n^B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.top (by positivity)) (by positivity)
    _ = (n:ℝ)^(1/3:ℝ) * (logs n^B * (514*logs n^4)) := by ring
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)

lemma freq_space (h : MovedScale n B) : movingFreq n B + 1 ≤ (n:ℝ)^(5/12:ℝ) := by
  have hn := h.toScaleGood.real0
  refine h.freq_bound.trans ((mul_le_mul_of_nonneg_left h.room (by positivity)).trans ?_)
  rw [← Real.rpow_add hn]
  norm_num

lemma gap_height (h : MovedScale n B) : (interiorGap n:ℝ) * H n ≤ n := by
  have hn := h.toScaleGood.real0
  have hl := logs_pos n
  have hh : (H n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) * logs n ^ 3 :=
    (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*Real.pi)).trans h.top
  refine (mul_le_mul h.near hh (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,← mul_assoc,← Real.rpow_add hn,show (2/3:ℝ)+1/3=1 by norm_num,
    Real.rpow_one,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (logs_ge _) (by decide)) hn.le

end MovedScale
end B22V2
end
end UnitMovedScale

/- Source unit MovedLarge.lean -/
section UnitMovedLarge
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

/- Use the s variable even for the central and outer subintervals. -/
def scaledWave (n q : ℕ) (F : ℝ → ℂ) (s : ℝ) := numeratorWave F q (s/jac n)

lemma scaled_cont {F : ℝ → ℂ} (h : Continuous F) (n q : ℕ) :
    Continuous (scaledWave n q F) :=
  (numerator_cont h q).comp (continuous_id'.div_const _)

lemma MovedScale.gap_le {n B : ℕ} (h : MovedScale n B) : interiorGap n ≤ n := by
  have hh := div_le_self (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ)) (one_le_pow₀ (logs_ge n) (n:=262))
  exact Nat.cast_le.mp ((h.near.trans hh).trans (Real.rpow_le_self_of_one_le
    h.toScaleGood.real1 (by norm_num)))

lemma low_charge {n B q j : ℕ} (h : MovedScale n B) (hq : q ∈ Icc 1 (B₂ n))
    (hj : Nat.log 2 q = j) {F : ℝ → ℂ} (hF : Continuous F) :
    (∑ k ∈ lowTurns n B, ‖swingCoeff (interiorGap n) k‖ * ‖movedArc F n q (turn k)‖) ≤
      42/(binCap n j:ℝ)*arcCharge F q (movingRadius n B) := by
  have hn := h.toScaleGood.nat1
  have hl := logs_pos n
  have hc : (0:ℝ) < binCap n j := by exact_mod_cast cap_pos j h.toScaleGood
  have hq' := (mem_Icc.mp hq).1
  have hp : (0:ℝ) < q := by exact_mod_cast hq'
  have hr : 0 ≤ movingRadius n B := by unfold movingRadius; positivity
  have hg : 1 ≤ interiorGap n := (B₁_pos hn).trans (le_max_left _ _)
  refine (weighted_charge hF hn hq _ hr (fun _ hk => low_range hn hq' hk)
    (by positivity : 0 ≤ 3*(interiorGap n:ℝ)/n) (fun k _ => swing_low hg h.gap_le k)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (arcCharge_nonneg _ _ hr)
  have he := (binCap_twice n j).trans (mul_le_mul_of_nonneg_left
    (bin_both hq' hj).1 (by norm_num : (0:ℝ) ≤ 2))
  have h₁ := h.toScaleGood.real0
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) hc]
  linarith [mul_le_mul h.gap_height he hc.le h₁.le]

end B22V2
end
end UnitMovedLarge

/- Source unit MovedTail.lean -/
section UnitMovedTail
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def clipped (C x : ℝ) := max (-C) (min C x)
lemma clipped_mem {C : ℝ} (hc : 0 ≤ C) (x : ℝ) : clipped C x ∈ Set.Icc (-C) C :=
  ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_left _ _)⟩
lemma clipped_le (C : ℝ) {x y : ℝ} (h : x ≤ y) : clipped C x ≤ clipped C y :=
  max_le_max le_rfl (min_le_min le_rfl h)

lemma clipped_end {F : ℝ → ℂ} (hF : Continuous F) {A x C : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (k : ℕ) (hk : |x| ≤ 2^k*A)
    (hf : ∀ T u v : ℝ, A ≤ T → T ≤ |x| → u ≤ v →
      (∀ s ∈ Set.Icc u v, T ≤ |s| ∧ |s| ≤ 2*T) → ‖∫ s in u..v, F s‖ ≤ C) :
    ‖∫ s in clipped A x..x, F s‖ ≤ k*C := by
  by_cases hx : A ≤ x
  · rw [clipped,min_eq_left hx,max_eq_right (neg_le_self hA.le)]
    rw [abs_of_pos (hA.trans_le hx)] at hk hf
    exact dyadic_segment hF hA hx hC k hk (fun u v hu hv hz h₂ =>
      hf u u v hu (hv.trans hz) hv (fun s hs => by
        rw [abs_of_pos (hA.trans_le (hu.trans hs.1))]
        exact ⟨hs.1,hs.2.trans h₂⟩))
  have hl := (not_le.mp hx).le
  rw [clipped,min_eq_right hl]
  by_cases hy : x ≤ -A
  · rw [max_eq_left hy,intervalIntegral.integral_symm,norm_neg]
    rw [abs_of_nonpos (by linarith : x ≤ 0)] at hk hf
    have h₁ : Continuous (fun s : ℝ => F (-s)) := hF.comp continuous_neg
    have h₂ := dyadic_segment h₁ hA (by linarith : A ≤ -x) hC k hk (fun u v hu hv hz h₂ => by
      rw [intervalIntegral.integral_comp_neg]
      apply hf u _ _ hu (hv.trans hz) (neg_le_neg hv)
      intro s hs
      rw [abs_of_nonpos (by linarith [hs.2])]
      constructor <;> linarith [hs.1,hs.2])
    rw [intervalIntegral.integral_comp_neg,neg_neg] at h₂
    exact h₂
  rw [max_eq_right (not_le.mp hy).le,intervalIntegral.integral_same,norm_zero]
  positivity

def lowerTurn {n : ℕ} (q : ℕ) (k : GateFreq n) := jac n * (turn k-width n q)
def upperTurn {n : ℕ} (q : ℕ) (k : GateFreq n) := jac n * (turn k+width n q)

lemma turn_order {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (k : GateFreq n) :
    lowerTurn q k ≤ upperTurn q k :=
  mul_le_mul_of_nonneg_left (by linarith [width_nonneg n q] : turn k-width n q ≤ turn k+width n q)
    (jac_pos hn).le

lemma turn_limits {n B q : ℕ} (h : MovedScale n B) (hq : 1 ≤ q)
    {k : GateFreq n} (hk : k ∈ lowTurns n B) :
    |lowerTurn q k| ≤ (n:ℝ)^(5/12:ℝ) ∧ |upperTurn q k| ≤ (n:ℝ)^(5/12:ℝ) := by
  have hn := h.toScaleGood.nat1
  have hp := jac_pos hn
  have ht := low_range hn hq hk
  rw [← moving_scale hn,le_div_iff₀ hp,mul_comm] at ht
  have he := ht.trans (h.span_le_freq.trans
    ((le_add_of_nonneg_right zero_le_one).trans h.freq_space))
  rw [lowerTurn,upperTurn,abs_mul,abs_mul,abs_of_pos hp]
  have hw := abs_of_nonneg (width_nonneg n q)
  exact ⟨(mul_le_mul_of_nonneg_left (by simpa only [hw] using abs_sub (turn k) (width n q)) hp.le).trans he,
    (mul_le_mul_of_nonneg_left (by simpa only [hw] using abs_add_le (turn k) (width n q)) hp.le).trans he⟩

end B22V2
end
end UnitMovedTail

/- Source unit MovedSplit.lean -/
section UnitMovedSplit
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def centralSlice {n : ℕ} (T q : ℕ) (k : GateFreq n) (F : ℝ → ℂ) :=
  ∫ s in clipped (centerSpan n T) (lowerTurn q k)..clipped (centerSpan n T) (upperTurn q k),
    scaledWave n q F s

def wholeSlice {n : ℕ} (q : ℕ) (k : GateFreq n) (F : ℝ → ℂ) :=
  ∫ s in lowerTurn q k..upperTurn q k, scaledWave n q F s

def outerSlice {n : ℕ} (T q : ℕ) (k : GateFreq n) (F : ℝ → ℂ) :=
  wholeSlice q k F - centralSlice T q k F

def turnSum {n : ℕ} (D : Finset (GateFreq n)) (F : ℝ → ℂ) :=
  ∑ k ∈ D, swingCoeff (interiorGap n) k * movedWide F n (turn k)

def sliceSum (n B : ℕ) (P : Finset ℕ)
    (I : ℕ → GateFreq n → (ℝ → ℂ) → ℂ) (F : ℝ → ℂ) :=
  ∑ k ∈ lowTurns n B, swingCoeff (interiorGap n) k * ∑ q ∈ P, I q k F

def smallSliceSum (n B J T : ℕ) (F : ℝ → ℂ) :=
  sliceSum n B (Icc 1 (centerQ n J)) (centralSlice T) F

def closeToCenter (n B J T : ℕ) (F : ℝ → ℂ) :=
  (jac n:ℂ)⁻¹ * smallSliceSum n B J T F

lemma whole_moved {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (k : GateFreq n) (F : ℝ → ℂ) :
    wholeSlice q k F = (jac n:ℂ) * movedArc F n q (turn k) := by
  have hj := (jac_pos hn).ne'
  have ht := intervalIntegral.integral_comp_div (a := lowerTurn q k) (b := upperTurn q k)
    (numeratorWave F q) hj
  rw [lowerTurn,upperTurn,mul_div_cancel_left₀ _ hj,mul_div_cancel_left₀ _ hj,Complex.real_smul] at ht
  exact ht

lemma whole_bound {n : ℕ} (hn : 1 ≤ n) (B : ℕ) (P : Finset ℕ) (F : ℝ → ℂ) :
    ‖sliceSum n B P wholeSlice F‖ ≤
      jac n * turnPrice F (interiorGap n) n (lowTurns n B) P := by
  rw [sliceSum,turnPrice,sum_comm (s := P),mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [whole_moved hn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (jac_pos hn),mul_left_comm]

lemma outer_eq {n : ℕ} {F : ℝ → ℂ} (hF : Continuous F) (T q : ℕ) (k : GateFreq n) :
    outerSlice T q k F =
      (∫ s in clipped (centerSpan n T) (upperTurn q k)..upperTurn q k, scaledWave n q F s) -
      (∫ s in clipped (centerSpan n T) (lowerTurn q k)..lowerTurn q k, scaledWave n q F s) := by
  have hi := (scaled_cont hF n q).intervalIntegrable (μ := MeasureTheory.volume)
  rw [outerSlice,centralSlice,wholeSlice]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi (lowerTurn q k) (clipped (centerSpan n T) (lowerTurn q k))) (hi _ (upperTurn q k))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi (clipped (centerSpan n T) (lowerTurn q k)) (clipped (centerSpan n T) (upperTurn q k)))
    (hi _ (upperTurn q k))]
  rw [intervalIntegral.integral_symm (a := lowerTurn q k)]
  abel

end B22V2
end
end UnitMovedSplit

/- Source unit MovedAway.lean -/
section UnitMovedAway
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

lemma sliceSum_bound {n B J : ℕ} (h : MovedScale n B)
    {I : ℕ → GateFreq n → (ℝ → ℂ) → ℂ} {F : ℝ → ℂ} {A : ℝ}
    (ha : 0 ≤ A) (hi : ∀ k ∈ lowTurns n B, ∀ q ∈ Icc 1 (centerQ n J), ‖I q k F‖ ≤ A) :
    ‖sliceSum n B (Icc 1 (centerQ n J)) I F‖ ≤ 4*logs n * (logs n^J*A) := by
  have hl := logs_pos n
  have hw := (sum_le_sum_of_subset_of_nonneg (show lowTurns n B ⊆ univ from subset_univ _)
    (fun k _ _ => norm_nonneg (swingCoeff (interiorGap n) k))).trans
    (swing_budget h.toScaleGood.nat1 h.gap_le)
  have hc : ((Icc 1 (centerQ n J)).card : ℝ) ≤ logs n^J := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using centerQ_le n J
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (sum_le_card_nsmul _ _ A (hi k hk)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc ha

end B22V2
end
end UnitMovedAway

/- Source unit MovedLinear.lean -/
section UnitMovedLinear
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def respects (I : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (w : ι → ℂ) (F : ι → ℝ → ℂ),
    (∀ i, Continuous (F i)) →
      I (fun θ => ∑ i ∈ s, w i * F i θ) = ∑ i ∈ s, w i * I (F i)

namespace respects
variable {I J : (ℝ → ℂ) → ℂ}

lemma add (hi : respects I) (hj : respects J) : respects (fun F => I F + J F) := by
  intro ι s w F hF
  simp only [hi s w F hF,hj s w F hF,mul_add,sum_add_distrib]

lemma sub (hi : respects I) (hj : respects J) : respects (fun F => I F - J F) := by
  intro ι s w F hF
  simp only [hi s w F hF,hj s w F hF,mul_sub,sum_sub_distrib]

lemma mul (hi : respects I) (c : ℂ) : respects (fun F => c * I F) := by
  intro ι s w F hF
  dsimp only
  rw [hi s w F hF,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma sum {ι : Type} (s : Finset ι) {A : ι → (ℝ → ℂ) → ℂ} (h : ∀ i, respects (A i)) :
    respects (fun F => ∑ i ∈ s, A i F) := by
  intro η t w F hF
  simp only [fun i => h i t w F hF,mul_sum]
  rw [sum_comm]

lemma scaled (n q : ℕ) (x y : ℝ) :
    respects (fun F => ∫ s in x..y, scaledWave n q F s) := by
  intro ι t w F hF
  have hh (s : ℝ) : scaledWave n q (fun θ => ∑ i ∈ t, w i * F i θ) s =
      ∑ i ∈ t, w i * scaledWave n q (F i) s := by
    simp only [scaledWave,numeratorWave,mul_sum]
    rw [sum_comm]
  simp_rw [hh]
  rw [intervalIntegral.integral_finsetSum (f := fun i s => w i * scaledWave n q (F i) s)
    (fun i _ => (continuous_const.mul (scaled_cont (hF i) n q)).intervalIntegrable _ _)]
  exact sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _

lemma slices {n : ℕ} (B : ℕ) (P : Finset ℕ) {A : ℕ → GateFreq n → (ℝ → ℂ) → ℂ}
    (h : ∀ q k, respects (A q k)) : respects (sliceSum n B P A) :=
  respects.sum (lowTurns n B) (A := fun k F =>
    swingCoeff (interiorGap n) k * ∑ q ∈ P, A q k F) fun k =>
    (respects.sum P (A := fun q => A q k) (fun q => h q k)).mul _

end respects

end B22V2
end
end UnitMovedLinear

end B22V3Proof
