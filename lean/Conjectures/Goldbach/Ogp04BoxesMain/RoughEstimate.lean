import Conjectures.Goldbach.Ogp04BoxesMain.LastStep

/- Offset -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

namespace Offset
variable (η : ℂ)
def crowded (T R : ℝ) (k : G) :=
  (plate R).filter (fun z => gap (grad k z + η) < 1/T^12)

lemma grad_max {T R : ℝ} (h : Room T R) {k : G} (hk : ‖g k‖ ≤ T^51)
    {z : G} (hz : z ∈ crowded η T R k) : ‖g (near (grad k z + η)-near η)‖ ≤ T^5 := by
  have ht := h.tp
  have hr := h.rp
  have hh := (plate_mem.mp (mem_filter.mp hz).1).1
  have hn : ‖grad k z‖ ≤ 4*T^4 := by
    rw [grad,norm_div,norm_div,turn_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    refine (div_le_self (by positivity) (by linarith [pi_gt_three] : 1 ≤ 2*π)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < ‖g z‖)]
    have h' : T^47 ≤ 4*‖g z‖ := by linarith only [h.wide,hh]
    exact hk.trans ((show T^51 = T^4*T^47 by ring).trans_le
      ((mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ T^4)).trans_eq (by ring)))
  have hg : ‖grad k z + η - g (near (grad k z + η))‖ ≤ 1 :=
    (mem_filter.mp hz).2.le.trans (div_le_self zero_le_one (one_le_pow₀ h.t1))
  obtain ⟨u,_,hu⟩ := detect η
  have hη : ‖η - g (near η)‖ ≤ 2 := hu.trans ((norm_sub_le _ _).trans_eq (by rw [nphase,norm_one]; norm_num))
  rw [map_sub, show g (near (grad k z + η)) - g (near η) =
    grad k z - (grad k z + η - g (near (grad k z + η))) + (η - g (near η)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hη).trans ?_)
  have hh' := mul_le_mul_of_nonneg_left h.tall (by positivity : 0 ≤ T^4)
  rw [pow_succ T 4]
  linarith only [hg,hn,hh',one_le_pow₀ h.t1 (n:=4)]

lemma grad_close {T R : ℝ} (h : Room T R) {k : G} (hk : R/T^2 ≤ ‖g k‖)
    {z w : G} (hz : z ∈ crowded η T R k) (hw : w ∈ crowded η T R k)
    (he : near (grad k z + η) = near (grad k w + η)) : ‖g z - g w‖ ≤ R/T^8 := by
  have ht := h.tp
  have hr := h.rp
  obtain ⟨az,bz⟩ := plate_mem.mp (mem_filter.mp hz).1
  obtain ⟨aw,bw⟩ := plate_mem.mp (mem_filter.mp hw).1
  have h1 : ‖grad k z - grad k w‖ ≤ 2/T^12 := by
    have h' : ‖grad k z + η-g (near (grad k z + η))‖ < 1/T^12 := (mem_filter.mp hz).2
    rw [he] at h'
    have h'' : ‖grad k w + η-g (near (grad k w + η))‖ < 1/T^12 := (mem_filter.mp hw).2
    rw [norm_sub_rev] at h''
    rw [← add_sub_add_right_eq_sub (grad k z) (grad k w) η]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g (near (grad k w + η))) _).trans ?_
    rw [show (2:ℝ)/T^12 = 1/T^12 + 1/T^12 by ring]
    exact add_le_add h'.le h''.le
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < R/T^2)).mp
  refine (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans ?_
  rw [grad_identity (norm_pos_iff.mp (by linarith : 0 < ‖g z‖)) (norm_pos_iff.mp (by linarith : 0 < ‖g w‖))]
  have hp : 2*π ≤ 8 := by linarith [pi_le_four]
  refine le_trans (b:=(2/T^12)*(2*R)*(2*R)*8) (by gcongr) ?_
  field_simp
  linarith only [h.lt_pow (n:=2) (by norm_num)]

lemma crowded_card {T R : ℝ} (h : Room T R) {k : G} (hk : R/T^2 ≤ ‖g k‖)
    (hk' : ‖g k‖ ≤ T^51) :
    ((crowded η T R k).card:ℝ) ≤ R^2/T^2 := by
  have ht := h.tp
  have hr := h.rp
  have hb : 1 ≤ R/T^8 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ h.t1 (by norm_num : 8 ≤ 47)).trans h.wide)
  refine (pack_bound (s:=crowded η T R k) (F:=fun z => near (grad k z + η)-near η)
    (one_le_pow₀ h.t1 (n:=5)) hb (fun _ hz => grad_max η h hk' hz)
    (fun _ hz _ hw he => grad_close η h hk hz hw (sub_left_injective he))).trans ?_
  field_simp
  linarith only [h.lt_pow (n:=4) (by norm_num)]


lemma count {T R : ℝ} (h : Room T R) {k : G}
    (ha : ∀ u : G, 1/T ≤ ‖η - g u‖) (hk' : ‖g k‖ ≤ T^51) :
    ((crowded η T R k).card:ℝ) ≤ R^2/T^2 := by
  have ht := h.tp
  have hr := h.rp
  by_cases hk : R/T^2 ≤ ‖g k‖
  · exact crowded_card η h hk hk'
  have h0 : crowded η T R k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz' := (plate_mem.mp (mem_filter.mp hz).1).1
    have hg : ‖grad k z‖ ≤ 4/T^2 := by
      rw [grad,norm_div,norm_div,turn_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
      refine (div_le_self (by positivity) (by linarith [pi_gt_three] : 1 ≤ 2*π)).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < ‖g z‖)]
      refine (lt_of_not_ge hk).le.trans ?_
      field_simp
      linarith
    have hlt : ‖grad k z + η - g (near (grad k z + η))‖ ≤ 1/T^2 :=
      (mem_filter.mp hz).2.le.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ h.t1 (by norm_num)))
    have hu := norm_sub_le (grad k z + η - g (near (grad k z + η))) (grad k z)
    rw [show grad k z + η - g (near (grad k z + η)) - grad k z =
      η - g (near (grad k z + η)) by ring] at hu
    have hb := (ha _).trans (hu.trans (add_le_add hlt hg))
    field_simp at hb
    linarith only [hb,h.tall]
  rw [h0,card_empty,Nat.cast_zero]
  positivity

def chunk (T : ℝ) (k z : G) := ∑ p ∈ tiles (msize T), gE (η*g (z+stepG p)) * phase2 (z+stepG p) k
lemma clear_sum {T R : ℝ} (h : Room T R) {k : G} (hk : ‖g k‖ ≤ T^51)
    {z : G} (hz : z ∈ plate R) (hg : 1/T^12 ≤ gap (grad k z + η)) :
    ‖chunk η T k z‖ ≤ 3*(msize T:ℝ)^2/T^2 := by
  have ht := h.tp
  have hr := h.rp
  have hz' : g z ≠ 0 := norm_pos_iff.mp (by linarith [(plate_mem.mp hz).1])
  let m := msize T
  let F (p : PairIdx) := (gE (η*g z)*phase2 z k) * phase ((grad k z + η) * g (stepG p)).re
  have h1 : ‖chunk η T k z - ∑ p ∈ tiles m, F p‖ ≤ (m:ℝ)^2/T^2 := by
    unfold chunk
    rw [← sum_sub_distrib]
    have he (p : PairIdx) (hp : p ∈ tiles m) :
        ‖gE (η*g (z+stepG p)) * phase2 (z+stepG p) k - F p‖ ≤ 1/T^2 := by
      have heq : F p = gE (η*g (z+stepG p)) * (phase2 z k * phase (grad k z*g (stepG p)).re) := by
        unfold F
        rw [map_add,mul_add,gE_add,add_mul,Complex.add_re,phase_add]
        change _ * (gE (grad k z*g (stepG p)) * gE _) = _ * ( _ * gE _)
        ring
      rw [heq,← mul_sub,norm_mul,norm_gE,one_mul]
      have hh := h.ratio hp hz
      exact (linear_error hz' (hh.trans h.ratio_small) k).trans ((mul_le_mul hk
        (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _) (by positivity)).trans h.lin_bound)
    refine (norm_sum_le_of_le (tiles m) he).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,tiles_card]
    ring
  have h2 : ‖∑ p ∈ tiles m, F p‖ ≤ 2*(m:ℝ)^2/T^2 := by
    unfold F
    rw [← mul_sum,norm_mul,norm_mul,norm_gE,ph_norm,one_mul,one_mul]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1/T^12)).mp
    refine ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (flat_bound m _)).trans ?_
    have hm : 0 < (m:ℝ) := h.ms_pos
    field_simp
    exact Room.ms_low
  have h3 := (norm_sub_le (chunk η T k z - ∑ p ∈ tiles m, F p) (-(∑ p ∈ tiles m, F p)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h3
  exact h3.trans ((add_le_add h1 h2).trans_eq (by unfold m; ring))

lemma far_sum {T R : ℝ} (h : Room T R) {k : G}
    (ha : ∀ u : G, 1/T ≤ ‖η - g u‖) (hk' : ‖g k‖ ≤ T^51) :
    ‖∑ z ∈ plate R, chunk η T k z‖ ≤ 200*bulk T R/T := by
  have ht := h.tp
  have hr := h.rp
  let m := msize T
  let P (z : G) := gap (grad k z + η) < 1/T^12
  let V := (plate R).filter (fun z => ¬P z)
  have he (z : G) (_ : z ∈ crowded η T R k) : ‖chunk η T k z‖ ≤ (m:ℝ)^2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,norm_gE,ph_norm,sum_const,nsmul_eq_mul,tiles_card,mul_one]
    exact le_rfl
  have h1 := norm_sum_le_of_le (crowded η T R k) he
  rw [sum_const,nsmul_eq_mul] at h1
  have h2 := norm_sum_le_of_le V fun z hz => clear_sum η h hk' (mem_filter.mp hz).1
    (le_of_not_gt (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul] at h2
  have h3 : (V.card:ℝ) ≤ 16*(2*R)^2 :=
    (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))).trans
      (card_ball (by linarith only [h.tallR]))
  rw [← sum_filter_add_sum_filter_not (plate R) P]
  refine (norm_add_le _ _).trans ((add_le_add (h1.trans
    (mul_le_mul_of_nonneg_right (count η h ha hk') (sq_nonneg _)))
    (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))).trans ?_)
  unfold bulk m
  have hm := h.ms_pos
  field_simp
  linarith only [h.tall]
end Offset

end B2.Polar
end

/- Congruence -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


lemma off_sum {T R : ℝ} (h : Room T R) {t : Finset G}
    (hh : ∀ k ∈ t, ∀ l ∈ t, ‖g (k-l)‖ ≤ T^51) (b : G → ℂ)
    (η : ℂ) (ha : ∀ u : G, 1/T ≤ ‖η - g u‖) :
    ‖∑ a ∈ mixSet T R, gE (η*g (loc a)) * (↑(‖synth b t (loc a)‖^2) : ℂ)‖ ≤
      200*bulk T R/T*(∑ k ∈ t, ‖b k‖)^2 := by
  have hpair (k l : G) (hk : k ∈ t) (hl : l ∈ t) :
      ‖∑ a ∈ mixSet T R, gE (η*g (loc a)) * phase2 (loc a) (k-l)‖ ≤ 200*bulk T R/T := by
    rw [mixSet,sum_product]
    exact Offset.far_sum η h ha (hh _ hk _ hl)
  have he : ∑ a ∈ mixSet T R, gE (η*g (loc a)) * (↑(‖synth b t (loc a)‖^2) : ℂ) =
      ∑ k ∈ t, ∑ l ∈ t, (b k * star (b l)) *
        ∑ a ∈ mixSet T R, gE (η*g (loc a)) * phase2 (loc a) (k-l) := by
    have hs (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp only [hs,synth,star_sum,star_mul,sum_mul,ph_diff]
    simp only [mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
  rw [he,sq (∑ k ∈ t, ‖b k‖),← mul_assoc,mul_sum (s:=t) _ (200*bulk T R/T),sum_mul (s:=t)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left (hpair _ _ hk hl)
    (by positivity : 0 ≤ ‖b k‖*‖b l‖)).trans_eq (by ring)

lemma dist_eta {T : ℝ} (ht : 0 < T) {d a : G} (hd : d ≠ 0) (ha : ¬d ∣ a)
    (hs : ‖g d‖ ≤ T) (u : G) :
    1/T ≤ ‖g a/g d - g u‖ := by
  have hp := one_le_g hd
  have hn := norm_ne_zero_iff.mp (by linarith : ‖g d‖ ≠ 0)
  rw [div_le_iff₀ ht]
  have h : a - d*u ≠ 0 := fun he => ha ⟨u,sub_eq_zero.mp he⟩
  refine (one_le_g h).trans ?_
  rw [map_sub,map_mul,show g a - g d*g u = (g a/g d - g u)*g d by field_simp,norm_mul]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

lemma mod_average {ι : Type} (I : Finset ι) (f : ι → G) (w : ι → ℝ)
    {d : G} (hd : d ≠ 0) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ a : G, ¬d ∣ a → ‖∑ i ∈ I, gE (g a/g d * g (f i)) * (w i:ℂ)‖ ≤ E) :
    |(∑ i ∈ I.filter (fun i => d ∣ f i), w i) - (∑ i ∈ I, w i)/(gnorm d:ℝ)| ≤ E := by
  let : Finite (GMod d) := finite_gMod hd
  let _ := Fintype.ofFinite (GMod d)
  let F (x : GMod d) := ∑ i ∈ I, gAddChar d (gModMk d (f i) * x) * (w i:ℂ)
  have hF (x : GMod d) (hx : x ∈ univ.erase (0:GMod d)) : ‖F x‖ ≤ E := by
    obtain ⟨a,rfl⟩ := gModMk_surjective d x
    have h' : ¬ d ∣ a := fun ha => (mem_erase.mp hx).1 (gModMk_eq_zero_iff.mpr ha)
    have hh := h a h'
    have hm (z : G) : gAddChar d (gModMk d z * gModMk d a) = gE (g a / g d * g z) := by
      rw [← map_mul,gAddChar_mk]
      congr 1
      change g (z*a)/g d = _
      rw [map_mul]
      ring
    simpa only [F,hm] using hh
  have hsum : ∑ x ∈ univ.erase (0:GMod d), F x =
      (gnorm d:ℂ) * ↑(∑ i ∈ I.filter (fun i => d ∣ f i), w i) - ↑(∑ i ∈ I, w i) := by
    have hz : F 0 = ↑(∑ i ∈ I, w i) := by simp [F]
    rw [← hz,eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _)]
    unfold F
    rw [Finset.sum_comm,Complex.ofReal_sum,sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,sum_gAddChar_mul hd,gModMk_eq_zero_iff]
    split <;> simp
  have hb := norm_sum_le_of_le _ hF
  rw [hsum,sum_const,nsmul_eq_mul] at hb
  have hc : ((univ.erase (0:GMod d)).card:ℝ) ≤ gnorm d := by
    rw [← card_gMod hd,← card_univ]
    exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have hn : 0 < (gnorm d:ℝ) := by exact_mod_cast (gnorm_pos_iff d).mpr hd
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hb
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_div_cancel₀ _ hn.ne']
  exact hb.trans (mul_le_mul_of_nonneg_right hc he)

end B2.Polar
end

/- Sifting -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

namespace Sift
/-- Helper: Finset product monotonicity over subsets when all factors are `≥ 1`. -/
private lemma finset_prod_le_of_subset_one_le {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := by
    have hge : ∀ x ∈ t \ s, 1 ≤ f x := fun x hx => hf x (Finset.mem_sdiff.1 hx).1
    generalize t \ s = u at hge ⊢
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u' ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := hge a (Finset.mem_insert_self a u')
      have hu1 := ih fun x hx => hge x (Finset.mem_insert_of_mem hx)
      nlinarith only [ha1, hu1]
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => by linarith only [hf x (hst hx)]
  nlinarith only [h1, hnn]

/-- Real-interval Mertens product upper bound (`Ω₂(1, L_M)`) for any subset of odd-norm primary primes. -/
private lemma gaussian_mertens_list_bound :
    ∃ L_M : ℝ, 1 ≤ L_M ∧ ∀ (P : Finset GaussianInt),
      (∀ p ∈ P, IsPrimaryPrime p ∧ 5 ≤ gnorm p) →
      ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        (((sortPrimaryPrimes P).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map
            (fun p => (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
  obtain ⟨L₀, hL₀, hmert⟩ := gMertens_prod_upper
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let L_M : ℝ := 40 * (L₀ + 10) / Real.log 2
  have hLM1 : 1 ≤ L_M := by
    dsimp only [L_M]
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    rw [one_le_div hlog2]; linarith only [hL₀, hlog2_le1]
  refine ⟨L_M, hLM1, fun P hP w₁ z₁ hw₁ hz₁ => ?_⟩
  set w : ℕ := ⌊w₁⌋₊
  set z : ℕ := ⌊z₁⌋₊ + 1
  have hw2 : 2 ≤ w := Nat.le_floor (by simpa using hw₁)
  have hwz : w ≤ z := by have := Nat.floor_mono hz₁; omega
  have hlogw₁ : 0 < Real.log w₁ := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hw₁)
  have hlogz₁ : 0 < Real.log z₁ := lt_of_lt_of_le hlogw₁ (Real.log_le_log (by linarith only [hw₁]) hz₁)
  have hlogw : 0 < Real.log (w : ℝ) := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hw2))
  -- Compare filtered list product to Finset product over (gPrimeAnnulus w z).filter (5 ≤ gnorm ·)
  set Lf := (sortPrimaryPrimes P).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))
  have hLf_nd : Lf.Nodup := (sortPrimaryPrimes_nodup P).filter _
  have hLf_prod : (Lf.map (fun p => (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹)).prod =
      ∏ p ∈ Lf.toFinset, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
    rw [← List.prod_toFinset _ hLf_nd]
  have hsub_ann : Lf.toFinset ⊆ (gPrimeAnnulus w z).filter (fun p => 5 ≤ gnorm p) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, sortPrimaryPrimes_mem, decide_eq_true_eq] at hp
    rcases hp with ⟨hpP, hlo, hhi⟩
    have hpp := hP p hpP
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp.1, ?_⟩, ?_⟩, hpp.2⟩
    · have : gnorm p ≤ ⌊z₁⌋₊ := Nat.le_floor hhi; omega
    · exact Nat.floor_le_of_le hlo
  have hprod_le_ann : ∏ p ∈ Lf.toFinset, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ ≤
      ∏ p ∈ (gPrimeAnnulus w z).filter (fun p => 5 ≤ gnorm p), (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
    refine finset_prod_le_of_subset_one_le hsub_ann _ fun p hp => ?_
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have hinv : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    have hinv_nn : 0 ≤ 1 / ((gnorm p : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [h5])
    exact (one_le_inv₀ (by linarith only [hinv])).2 (by linarith only [hinv_nn])
  have hm := hmert w z hw2 hwz
  -- Compare (log z / log w) * (1 + L₀ / log w) to (log z₁ / log w₁) * (1 + L_M / log w₁)
  have hlogw_ge : Real.log w₁ / 2 ≤ Real.log (w : ℝ) := by
    have hw_sq : w₁ ≤ (w : ℝ) ^ 2 := by
      have h1 : w₁ < (w : ℝ) + 1 := Nat.lt_floor_add_one w₁
      have h2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
      nlinarith only [h1, h2]
    have h := Real.log_le_log (by linarith only [hw₁]) hw_sq
    rw [Real.log_pow] at h; push_cast at h; linarith only [h]
  have hlogw_ratio : Real.log w₁ / Real.log (w : ℝ) ≤ 1 + 2 / Real.log w₁ := by
    have h1 : Real.log w₁ - Real.log (w : ℝ) ≤ 1 / (w : ℝ) := by
      rw [← Real.log_div (by linarith only [hw₁]) (by positivity)]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hw₁]) (by positivity : (0 : ℝ) < (w : ℝ)))
      have hlt : w₁ ≤ (w : ℝ) + 1 := (Nat.lt_floor_add_one w₁).le
      have hb : w₁ / (w : ℝ) - 1 ≤ 1 / (w : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one (by positivity : (w : ℝ) ≠ 0),
          div_le_div_iff_of_pos_right (by positivity)]
        linarith only [hlt]
      linarith only [ha, hb]
    have h2 : 1 / (w : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ w)) (by positivity)
    rw [div_le_iff₀ hlogw]
    have hmul : 1 ≤ (2 / Real.log w₁) * Real.log (w : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogw_ge (by positivity : 0 ≤ 2 / Real.log w₁)
      have heq : 2 / Real.log w₁ * (Real.log w₁ / 2) = 1 := by field_simp [hlogw₁.ne']
      linarith only [this, heq]
    linarith only [h1, h2, hmul]
  have hlogz_ratio : Real.log (z : ℝ) / Real.log z₁ ≤ 1 + 1 / Real.log w₁ := by
    have h1 : Real.log (z : ℝ) - Real.log z₁ ≤ 1 / z₁ := by
      rw [← Real.log_div (by positivity) (by linarith only [hw₁, hz₁])]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (z : ℝ)) (by linarith only [hw₁, hz₁] : (0 : ℝ) < z₁))
      have hz_le : (z : ℝ) ≤ z₁ + 1 := by
        have := Nat.floor_le (by linarith only [hw₁, hz₁] : 0 ≤ z₁)
        dsimp only [z]; push_cast; linarith only [this]
      have hb : (z : ℝ) / z₁ - 1 ≤ 1 / z₁ := by
        rw [sub_le_iff_le_add, div_add_one (by linarith only [hw₁, hz₁] : z₁ ≠ 0),
          div_le_div_iff_of_pos_right (by linarith only [hw₁, hz₁])]
        linarith only [hz_le]
      linarith only [ha, hb]
    have h2 : 1 / z₁ ≤ 1 := div_le_one_of_le₀ (by linarith only [hw₁, hz₁]) (by linarith only [hw₁, hz₁])
    rw [div_le_iff₀ hlogz₁]
    have h3 : 1 ≤ (1 / Real.log w₁) * Real.log z₁ := by
      rw [one_div, inv_mul_eq_div, one_le_div hlogw₁]; exact Real.log_le_log (by linarith only [hw₁]) hz₁
    linarith only [h1, h2, h3]
  have hL₀_le : L₀ / Real.log (w : ℝ) ≤ 2 * L₀ / Real.log w₁ := by
    calc L₀ / Real.log (w : ℝ) ≤ L₀ / (Real.log w₁ / 2) :=
          div_le_div_of_nonneg_left (by linarith only [hL₀]) (by positivity) hlogw_ge
      _ = 2 * L₀ / Real.log w₁ := by ring
  have hcomb : (1 + 1 / Real.log w₁) * (1 + 2 / Real.log w₁) * (1 + 2 * L₀ / Real.log w₁) ≤ 1 + L_M / Real.log w₁ := by
    have hinv_le : 1 / Real.log w₁ ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hw₁)
    set t : ℝ := 1 / Real.log w₁
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / Real.log 2 := hinv_le
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith only [Real.exp_one_lt_d9, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at hl
    have ht_le2 : t ≤ 2 := ht_le.trans (by rw [div_le_iff₀ hlog2]; linarith only [hlog2_ge])
    have hexp : (1 + t) * (1 + 2 * t) * (1 + 2 * L₀ * t) =
        1 + (3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2) * t := by ring
    have hcoef : 3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2 ≤ L_M := by
      dsimp only [L_M]
      have h40 : 40 * (L₀ + 10) ≤ 40 * (L₀ + 10) / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        have hle1 : Real.log (2 : ℝ) ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        nlinarith only [hle1, hL₀]
      have htsq : t ^ 2 ≤ 4 := by nlinarith only [ht_pos, ht_le2]
      have hlt_bound : 3 + 2 * L₀ + (2 + 6 * L₀) * t + 4 * L₀ * t ^ 2 ≤ 3 + 2 * L₀ + (2 + 6 * L₀) * 2 + 4 * L₀ * 4 := by
        nlinarith only [ht_le2, htsq, hL₀, ht_pos]
      linarith only [h40, hlt_bound, hL₀]
    have hrew1 : 1 + 2 * L₀ / Real.log w₁ = 1 + 2 * L₀ * t := by dsimp only [t]; ring
    have hrew2 : 1 + 2 / Real.log w₁ = 1 + 2 * t := by dsimp only [t]; ring
    have hrew3 : 1 + L_M / Real.log w₁ = 1 + L_M * t := by dsimp only [t]; ring
    rw [hrew1, hrew2, hrew3, hexp]
    nlinarith only [hcoef, ht_pos]
  rw [hLf_prod]
  refine (hprod_le_ann.trans hm).trans ?_
  have hfac_eq : Real.log (z : ℝ) / Real.log (w : ℝ) =
      (Real.log z₁ / Real.log w₁) * ((Real.log (z : ℝ) / Real.log z₁) * (Real.log w₁ / Real.log (w : ℝ))) := by
    field_simp [hlogw₁.ne', hlogz₁.ne', hlogw.ne']
  rw [hfac_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlogz₁.le hlogw₁.le)
  calc (Real.log (z : ℝ) / Real.log z₁) * (Real.log w₁ / Real.log (w : ℝ)) * (1 + L₀ / Real.log (w : ℝ))
      ≤ (1 + 1 / Real.log w₁) * (1 + 2 / Real.log w₁) * (1 + 2 * L₀ / Real.log w₁) :=
        mul_le_mul (mul_le_mul hlogz_ratio hlogw_ratio (by positivity) (by positivity))
          (by linarith only [hL₀_le]) (by positivity) (by positivity)
    _ ≤ 1 + L_M / Real.log w₁ := hcomb

lemma weight_mertens :
    ∃ L_M : ℝ, 1 ≤ L_M ∧ ∀ (P : Finset G),
      (∀ p ∈ P, IsPrimaryPrime p ∧ 5 ≤ gnorm p) →
      ∀ w z : ℝ, 2 ≤ w → w ≤ z →
        (((sortPrimaryPrimes P).filter (fun p => decide (w ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z))).map
            (fun p => (1 - 1 / (gnorm p : ℝ))⁻¹)).prod ≤
          (log z / log w) * (1 + L_M / log w) := by
  obtain ⟨M,hM,h⟩ := gaussian_mertens_list_bound
  refine ⟨M,hM,fun P hp w z hw hz => ?_⟩
  let s := (sortPrimaryPrimes P).filter (fun p => decide (w ≤ (gnorm p:ℝ) ∧ (gnorm p:ℝ) ≤ z))
  have hn : s.Nodup := (sortPrimaryPrimes_nodup P).filter _
  refine le_trans ?_ (h P hp w z hw hz)
  rw [← List.prod_toFinset _ hn,← List.prod_toFinset _ hn]
  have ha (p : G) (hps : p ∈ s.toFinset) :
      0 < 1 - 1 / ((gnorm p : ℝ)-1) ∧ 1 - 1 / ((gnorm p : ℝ)-1) ≤ 1 - 1 / (gnorm p : ℝ) := by
    have hpn := (hp p ((sortPrimaryPrimes_mem P).mp (List.mem_filter.mp
      (List.mem_toFinset.mp hps)).1)).2
    have h5 : (5:ℝ) ≤ gnorm p := by exact_mod_cast hpn
    exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)),
      sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _⟩
  exact prod_le_prod₀ (fun p hps => (inv_pos.mpr ((ha p hps).1.trans_le (ha p hps).2)).le)
    fun p hps => by simpa only [one_div] using one_div_le_one_div_of_le (ha p hps).1 (ha p hps).2

lemma g_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 5 ≤ z →
      sieveGPlus (fun d => 1/(gnorm d:ℝ)) z
        (sortPrimaryPrimes (gPrimeAnnulus 5 (⌊z⌋₊+1))) ≤ C/log z := by
  obtain ⟨M,hM,hm⟩ := weight_mertens
  obtain ⟨C,hC,h⟩ := linear_sieve_main_bounds M hM
  obtain ⟨K,hK,hme⟩ := gMertens_sum_inv_error
  have h5 : 0 < log 5 := log_pos (by norm_num)
  let B := |sieveF 1| + C*sieveHPlus 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (by linarith) (sieveHPlus_pos le_rfl))
  refine ⟨exp (K/log 5) * log 5 * B,by positivity,?_⟩
  intro z hz
  let P := gPrimeAnnulus 5 (⌊z⌋₊+1)
  let s := sortPrimaryPrimes P
  let ω (p : G) := 1/(gnorm p:ℝ)
  have hz0 : 0 < z := by linarith
  have hzl : 1 ≤ log z := (le_log_iff_exp_le hz0).mpr (by linarith [exp_one_lt_d9])
  have hzl' : 0 < log z := by linarith
  have hp (p : G) (hps : p ∈ P) : IsPrimaryPrime p ∧ 5 ≤ gnorm p :=
    ⟨(mem_gPrimaryPrimes.mp (mem_filter.mp hps).1).1,(mem_filter.mp hps).2⟩
  have hw (p : G) (hps : p ∈ P) : 0 ≤ ω p ∧ ω p < 1 := by
    have hg : (5:ℝ) ≤ gnorm p := by exact_mod_cast (hp _ hps).2
    exact ⟨by unfold ω; positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hs (p : G) (hps : p ∈ s) : p ∈ P := (sortPrimaryPrimes_mem _).mp hps
  have hu (p : G) (hps : p ∈ s) : (gnorm p:ℝ) ≤ z := by
    have h0 : gnorm p ≤ ⌊z⌋₊ := (mem_gPrimaryPrimes.mp (mem_filter.mp (hs _ hps)).1).2
    exact (Nat.le_floor_iff hz0.le).mp h0
  have hb := (h ω s (fun p hps => le_trans (by norm_num : 2 ≤ 5) (hp p (hs p hps)).2)
    (fun p hps => hw p (hs p hps)) (sortPrimaryPrimes_pairwise P)
    (hm P hp) z z (by linarith) le_rfl hu).1
  rw [div_self hzl'.ne'] at hb
  have hh : sieveGPlus ω z s ≤ sieveV ω s * (sieveF 1 +
      C * (log z)^(-(1/10:ℝ)) * sieveHPlus 1) := by
    unfold sieveAPlus sievePhi at hb
    linarith only [hb]
  have ht : sieveV ω s ≤ exp (K/log 5) * log 5 / log z := by
    rw [sieveV_sortPrimaryPrimes]
    have hprod : (∏ p ∈ P, (1 - ω p)) ≤ exp (-(∑ p ∈ P, ω p)) := by
      rw [← sum_neg_distrib,exp_sum]
      refine prod_le_prod₀ (fun p hps => sub_nonneg.mpr (hw p hps).2.le) ?_
      intro p _
      linarith only [add_one_le_exp (-ω p)]
    refine hprod.trans ?_
    have hv : 5 ≤ ⌊z⌋₊+1 := Nat.le_succ_of_le (Nat.le_floor (by simpa using hz))
    have hbound := (abs_le.mp (hme 5 (⌊z⌋₊+1) (by norm_num) hv)).1
    have hlog : log (log z / log 5) ≤ log (log (↑(⌊z⌋₊+1:ℕ):ℝ) / log 5) := by
      apply log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (log_le_log hz0 (by push_cast; exact (Nat.lt_floor_add_one z).le)) h5.le
    simp only [Nat.cast_ofNat] at hbound
    change exp (-(∑ p ∈ gPrimeAnnulus 5 (⌊z⌋₊+1), 1/(gnorm p:ℝ))) ≤ _
    refine le_trans (b:=exp (K/log 5 - log (log z / log 5)))
      (exp_le_exp.mpr (by linarith only [hbound,hlog])) ?_
    rw [exp_sub,exp_log (by positivity),div_div_eq_mul_div]
  have hv : 0 ≤ sieveV ω s := sieveV_nonneg ω s fun p hps => (hw p (hs p hps)).2.le
  have he : sieveF 1 + C * (log z)^(-(1/10:ℝ)) * sieveHPlus 1 ≤ B := by
    refine add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right ?_ (sieveHPlus_pos le_rfl).le)
    exact mul_le_of_le_one_right (by linarith) (rpow_le_one_of_one_le_of_nonpos hzl (by norm_num))
  refine hh.trans ((mul_le_mul_of_nonneg_left he hv).trans ?_)
  exact (mul_le_mul_of_nonneg_right ht hB.le).trans_eq (by ring)
end Sift

end B2.Polar
end

/- Rough -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def roughOn {ι : Type} (z : ℝ) (I : Finset ι) (f : ι → G) :=
  I.filter (fun i => hits (gPrimaryPrimes ⌊z⌋₊) (f i) = ∅)

lemma sifting :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (I : Finset ι) (f : ι → G) (w : ι → ℝ),
      (∀ i ∈ I, 0 ≤ w i) → ∀ z E : ℝ, 5 ≤ z → 0 ≤ E →
      (∀ d : G, d ≠ 0 → (gnorm d:ℝ) ≤ z →
        |(∑ i ∈ I.filter (fun i => d ∣ f i), w i) - (∑ i ∈ I, w i)/(gnorm d:ℝ)| ≤ E) →
      (∑ i ∈ roughOn z I f, w i) ≤ (∑ i ∈ I, w i)*(C/log z)+20*z*E := by
  obtain ⟨C,hC,hg⟩ := Sift.g_upper
  refine ⟨C,hC,?_⟩
  intro ι I f w hw z E hz he h
  let P := gPrimeAnnulus 5 (⌊z⌋₊+1)
  let L := sortPrimaryPrimes P
  let ω (p : G) := 1/(gnorm p:ℝ)
  let X := ∑ i ∈ I, w i
  let r (d : G) := (∑ i ∈ I.filter (fun i => d ∣ f i), w i) - X * ω d
  have hL (p : G) (hp : p ∈ L) : IsPrimaryPrime p :=
    (mem_gPrimaryPrimes.mp (mem_filter.mp ((sortPrimaryPrimes_mem P).mp hp)).1).1
  have hd : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ => by simp [gPrimeFactors_one]
  have hn := sortPrimaryPrimes_nodup P
  have hmul (d p : G) (_ : IsPrimary d) (_ : IsPrimaryPrime p) (_ : p ∉ gPrimeFactors d) :
      ω (primary (d*p)) = ω d*ω p := by
    simp [ω,gnorm_primary,gnorm_mul,mul_comm]
  have hs := (sieveUpperLower_sift_bounds I w hw f z 1 isPrimary_one L hL hn hd).1
  have hf : (fun d => ∑ i ∈ I.filter (fun i => d ∣ f i), w i) = fun d => X*ω d+r d := by
    funext d
    simp [r]
  rw [hf,(sieveUpperLower_linear X ω r z 1 L).1,
    (sieveUpperLower_eq_mul_G ω hmul z 1 isPrimary_one L hL hn hd).1,
    show ω 1 = 1 by simp [ω,gnorm_one],one_mul] at hs
  have hu : roughOn z I f ⊆ I.filter (fun i => (1:G) ∣ f i ∧ ∀ p ∈ L, ¬p ∣ f i) := by
    intro i hi
    obtain ⟨hi,hits'⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,one_dvd _,?_⟩
    intro p hp hdv
    have hm : p ∈ hits (gPrimaryPrimes ⌊z⌋₊) (f i) :=
      mem_filter.mpr ⟨(mem_filter.mp ((sortPrimaryPrimes_mem P).mp hp)).1,hdv⟩
    rw [hits'] at hm
    exact notMem_empty p hm
  refine (sum_le_sum_of_subset_of_nonneg hu (fun i hi _ => hw i (mem_filter.mp hi).1)).trans
    (hs.trans (add_le_add (mul_le_mul_of_nonneg_left (hg z hz) (sum_nonneg hw)) ?_))
  have hr := (abs_sieveUpperLower_le r z (by linarith) 1 isPrimary_one L hL hn hd).1
  rw [gnorm_one,Nat.cast_one,one_mul] at hr
  have hds : (subProds 1 L).filter (fun d => (gnorm d:ℝ)<z) ⊆ gPrimaryBall ⌊z⌋₊ := by
    intro d hd'
    obtain ⟨hm,hl⟩ := mem_filter.mp hd'
    exact mem_gPrimaryBall.mpr ⟨(mem_subProds_iff 1 isPrimary_one L hL d hm).1,Nat.le_floor hl.le⟩
  refine (le_abs_self _).trans (hr.trans ((sum_le_sum_of_subset_of_nonneg hds
    (fun _ _ _ => abs_nonneg _)).trans ?_))
  have hb (d : G) (hd : d ∈ gPrimaryBall ⌊z⌋₊) : |r d| ≤ E := by
    obtain ⟨ha,hb⟩ := mem_gPrimaryBall.mp hd
    have hh := h d (isPrimary_ne_zero ha) ((Nat.le_floor_iff (by linarith : 0 ≤ z)).mp hb)
    simpa only [r,X,ω,← mul_div_assoc,mul_one] using hh
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := card_gPrimaryBall_le_twenty (Nat.floor_pos.mpr (by linarith : 1 ≤ z))
  exact mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by linarith)) (by norm_num))) he

lemma rough_mix :
    ∃ K : ℝ, 0 < K ∧ ∀ {T R z : ℝ}, Room T R → 5 ≤ z → z^2 ≤ T →
      ∀ {t : Finset G}, (t.card:ℝ)*z^2 ≤ T →
      (∀ k ∈ t, ∀ l ∈ t, ‖g (k-l)‖ ≤ T^51) →
      ∀ b : G → ℂ, (∑ i ∈ roughOn z (mixSet T R) loc, ‖synth b t (loc i)‖^2) ≤
        K*bulk T R/log z * ∑ k ∈ t, ‖b k‖^2 := by
  obtain ⟨C,hC,hs⟩ := sifting
  refine ⟨10000200*C+4000,by positivity,?_⟩
  intro T R z h hz hz' t ht hh b
  have ht' := h.tp
  have hz0 : 0 < z := by linarith
  have hl : 0 < log z := log_pos (by linarith)
  have hb := bulk_pos h
  let A := ∑ k ∈ t, ‖b k‖^2
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  let M := (∑ k ∈ t, ‖b k‖)^2
  have hm : M ≤ t.card*A := by
    have hc := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun k => ‖b k‖)
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using hc
  have hc : (t.card:ℝ) ≤ T := (le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith : 1 ≤ z^2)).trans ht
  have hu : mixSum T R b t ≤ 10000200 * bulk T R * A := by
    refine (mix_upper h hc hh b).trans ?_
    have hm' := hm.trans (mul_le_mul_of_nonneg_right hc ha)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm'
      (by positivity : 0 ≤ 200*bulk T R/T))).trans_eq ?_
    rw [← mul_assoc (_ / T) T,div_mul_cancel₀ _ ht'.ne']
    unfold A
    ring
  let E := 200*bulk T R/T*M
  have he : 0 ≤ E := by unfold E M; positivity
  let W (i : Addr) := ‖synth b t (loc i)‖^2
  have hi := hs (mixSet T R) loc W (fun _ _ => sq_nonneg _) z E hz he
  have hD (d : G) (hd : d ≠ 0) (hgd : (gnorm d:ℝ) ≤ z) :
      |(∑ i ∈ (mixSet T R).filter (fun i => d ∣ loc i), W i) -
        (∑ i ∈ mixSet T R, W i)/(gnorm d:ℝ)| ≤ E := by
    have hd' : ‖g d‖ ≤ T := by
      rw [B2S.norm_g] at hgd
      nlinarith [one_le_g hd]
    exact mod_average _ _ _ hd he (fun a had =>
      off_sum h hh b _ (dist_eta ht' hd had hd'))
  have herr : 20*z*E ≤ 4000*bulk T R/log z*A := by
    have h0 : z*(log z)*M ≤ T*A := by
      have hh' : z*(log z)*(t.card:ℝ) ≤ T := by
        rw [mul_comm _ (t.card:ℝ)]
        exact (mul_le_mul_of_nonneg_left (show z*log z ≤ z^2 by
          rw [sq]; exact mul_le_mul_of_nonneg_left (log_le_self hz0.le) hz0.le) (Nat.cast_nonneg _)).trans ht
      refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ z*log z)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh' ha
    unfold E
    field_simp
    nlinarith only [h0]
  refine (hi hD).trans ((add_le_add (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ C/log z)) herr).trans_eq ?_)
  unfold A
  ring

end B2.Polar
end

/- Bessel -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


def roughZone (z Z : ℝ) := roughOn z (zone Z) id

lemma rough_dual :
    ∃ K : ℝ, 0 < K ∧ ∀ {T R z : ℝ}, Room T R → 5 ≤ z → z^2 ≤ T →
      ∀ {t : Finset G}, (t.card:ℝ)*z^2 ≤ T →
      (∀ k ∈ t, ∀ l ∈ t, ‖g (k-l)‖ ≤ T^51) →
      ∀ b : G → ℂ, (∑ w ∈ roughZone z (R^2), ‖synth b t w‖^2) ≤
        K*R^2/log z * ∑ k ∈ t, ‖b k‖^2 := by
  obtain ⟨K,hK,hm⟩ := rough_mix
  refine ⟨K,hK,?_⟩
  intro T R z h hz hz' t ht hh b
  let W (a : G) := if hits (gPrimaryPrimes ⌊z⌋₊) a = ∅ then ‖synth b t a‖^2 else 0
  have hi (p : PairIdx) (hp : p ∈ tiles (msize T)) :
      ∑ w ∈ zone (R^2), W w ≤ ∑ w ∈ plate R, W (w+stepG p) := by
    let f (w : G) := w+stepG p
    have hf : Function.Injective f := by intro w a he; exact add_right_cancel he
    have hs : zone (R^2) ⊆ (plate R).image f := by
      intro w hw
      exact mem_image.mpr ⟨w-stepG p,zone_plate h hp hw,sub_add_cancel _ _⟩
    have he := sum_le_sum_of_subset_of_nonneg hs
      (fun w _ _ => show 0 ≤ W w by unfold W; split <;> positivity)
    rw [sum_image hf.injOn] at he
    exact he
  have he := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,tiles_card] at he
  have hmix := hm h hz hz' ht hh b
  unfold roughOn mixSet at hmix
  rw [sum_filter,sum_product,sum_comm] at hmix
  rw [roughZone,roughOn,sum_filter]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h.ms_pos)).mp
  exact (he.trans hmix).trans_eq (by unfold bulk; ring)

lemma rough_zone :
    ∃ K : ℝ, 0 < K ∧ ∀ {X Z z : ℝ}, 1000000000 ≤ log X →
    X^(0.95:ℝ) ≤ Z → 5 ≤ z → z ≤ X^(0.003:ℝ) →
    ∀ {n : ℕ}, 0 < n → 32*(n:ℝ)^2 ≤ X →
    ∀ {t : Finset G}, t ⊆ rect n → (t.card:ℝ) ≤ X^(0.004:ℝ) →
    ((roughZone z Z).card:ℝ) ≤ K*Z/log z ∧
    ∀ a : G → ℂ, ∑ k ∈ t, ‖poly2 (roughZone z Z) a k‖^2 ≤
      K*Z/log z * ∑ w ∈ roughZone z Z, ‖a w‖^2 := by
  obtain ⟨K,hK,hm⟩ := rough_dual
  refine ⟨K,hK,?_⟩
  intro X Z z hx hz hz5 hz' n hn hn' t ht hc
  have h1 : 1 ≤ X := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hx0 : 0 < X := by linarith
  have hz0 : 0 < Z := (show 0 < X^(0.95:ℝ) by positivity).trans_le hz
  have h := room_scale hx hx0 hz
  have hp : 2 ≤ X^(0.01:ℝ) := by linarith only [h.tall]
  have ha : X^(0.004:ℝ)*z^2 ≤ X^(0.01:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hz' 2)
      (by positivity : 0 ≤ X^(0.004:ℝ))).trans_eq ?_
    rw [← rpow_mul_natCast hx0.le,← rpow_add hx0]
    norm_num
  have hb : z^2 ≤ X^(0.01:ℝ) :=
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.004))).trans ha
  constructor
  · have hs := hm h hz5 hb (t:={0}) (by simpa using hb)
      (by simp; positivity) (fun _ => 1)
    simpa [synth,ph_norm,sq_sqrt hz0.le] using hs
  have he (b : G → ℂ) : ∑ w ∈ roughZone z Z, ‖synth b t w‖^2 ≤
      K*Z/log z * ∑ k ∈ t, ‖b k‖^2 := by
    have hl := hm h hz5 hb ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ha)
      (fun _ hk _ hl => room_samples h1 hn' (ht hk) (ht hl) hp) b
    rwa [sq_sqrt hz0.le] at hl
  intro a
  have hlg : 0 < log z := log_pos (by linarith)
  exact duality _ t phase2 a (by positivity) he

end B2.Polar
end
