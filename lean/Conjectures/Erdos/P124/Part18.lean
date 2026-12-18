import Conjectures.Erdos.P124.Part17
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section ETLeafTrials
open Finset Filter

def etDepth (D : Finset ℕ) (R s n L : ℕ) :=
  ∀ i : ℕ, ∃ U : Finset ℕ, (U.card:ℝ) ≤ (etSignal s/Real.log 2)*L ∧
    ∀ t < L, t ∉ U → t+(n+R*n) ≤ L ∧ etSeparated D R n (i+L-t)

def etTrial.Ready (X : etTrial) (D : Finset ℕ) (w : epgWeight)
    (K q r ζ ε : ℝ) (G J s m R M L : ℕ) :=
  X.Admissible (etABC D) (etSize D) R (etSignal s) (ζ/2) ε ∧
  epGeoCost 1 (etSize D) + J * Real.log 2 + Real.log 2 ≤ etSignal s*X.n ∧
  X.n * Real.log 2 ≤ etSignal s*L ∧ etDepth D R s X.n L ∧
  (etSize D:ℝ) ≤ Real.exp (ζ/2*X.S.k) ∧
  ∃ d : ℕ, K^X.h ≤ (q/r)^d ∧ m ≤ d ∧ X.h + d ≤ M ∧ etListed D w G r ζ ε X.S.k d L

variable {D : Finset ℕ} {G J s m R : ℕ} {w : epgWeight} {q r K ζ ε : ℝ}

lemma et_linear_bound (x : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ n : ℕ in atTop, x ≤ y*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x/y)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm,← div_le_iff₀ hy]
  exact hN.le.trans (Nat.cast_le.mpr hn)

lemma et_leaf_trials (K : ℝ) (hf : etFineAll D) (hl : etBadLists D w)
    (hG : 3 ≤ G) (hq : 1 < q) (hs : 1 ≤ s) (J m : ℕ) :
    ∃ (R M : ℕ) (r ζ ε : ℝ) (U : Finset etTrial),
      0 < R ∧ 1 < r ∧ r < q ∧
      (∀ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc 0 (etBound (etABC D) (etSize D))) →
        ∃ X ∈ U, X.Fits R ε f) ∧
      ∀ᶠ L : ℕ in atTop, ∀ X ∈ U, X.Ready D w K q r ζ ε G J s m R M L := by
  have ht := etSignal_pos hs
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  obtain ⟨ζ,hζ,hζ'⟩ := hl G hG r hr
  obtain ⟨R,hR,hR'⟩ := hf (etSignal s/Real.log 2) (div_pos ht (Real.log_pos (by norm_num)))
  obtain ⟨ε,hε,hε'⟩ := et_trials (etABC D) (etSize D) hR ht (half_pos hζ)
  let P (h k : ℕ) := (etSize D:ℝ) ≤ Real.exp (ζ/2*k) ∧
    ∃ d : ℕ, d ≤ k ∧ K^h ≤ (q/r)^d ∧ m ≤ d ∧ ∀ᶠ L in atTop, etListed D w G r ζ ε k d L
  let Q (n : ℕ) := epGeoCost 1 (etSize D) + J * Real.log 2 + Real.log 2 ≤ etSignal s*n ∧
    ∀ᶠ L in atTop, etDepth D R s n L
  have hp : ∀ h : ℕ, 0 < h → ∀ k : ℕ, 0 < k → ∃ j : ℕ, 0 < j ∧ k ∣ j ∧ P h j := by
    intro h hh k hk
    have hu : 1 < q/r := (one_lt_div (by linarith)).mpr hr'
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (K^h) hu
    obtain ⟨B,hB⟩ := eventually_atTop.1 (et_linear_bound (Real.log (etSize D)) (half_pos hζ))
    obtain ⟨j,d,hd,hdj,hkj,hj⟩ := hζ' ε hε ((m+N+B+1)*k) (by positivity)
    have hw := (Nat.le_mul_of_pos_right _ hk).trans hd
    refine ⟨j,by omega,(dvd_mul_left _ _).trans hkj,?_,d,hdj,hN.le.trans
      (pow_le_pow_right₀ hu.le (by omega)),by omega,hj⟩
    exact (Real.log_le_iff_le_exp (by unfold etSize; positivity)).mp (hB _ (by omega))
  have hq' : ∀ᶠ n in atTop, Q n :=
    (et_linear_bound _ ht).and hR'
  obtain ⟨U,hU,hU'⟩ := hε' P Q hp hq'
  classical
  refine ⟨R,U.sup (fun X => X.h + X.S.k),r,ζ,ε,U,hR,hr,hr',hU',?_⟩
  rw [eventually_all_finset]
  intro X hx
  obtain ⟨hx',⟨he,d,hd,hk,hm,hl'⟩,hn,hf'⟩ := hU X hx
  have hb : X.h + X.S.k ≤ U.sup (fun X => X.h + X.S.k) := le_sup (f:=fun X => X.h + X.S.k) hx
  filter_upwards [et_linear_bound (X.n*Real.log 2) ht,hf',hl'] with L hL hL' hL''
  exact ⟨hx',hn,hL,hL',he,d,hk,hm,by omega,hL''⟩

end ETLeafTrials

section ETLeafClose
open Finset Filter
open scoped Pointwise

variable {D : Finset ℕ} {G J s m R i M L : ℕ} {w : epgWeight} {q r K ζ ε : ℝ}

lemma et_no_rich (hd : ∀ d ∈ D, 3 ≤ d) (hk : epjControl D w K)
    (hs : 1 ≤ s) (hR : 0 < R) (hr : 1 < r) (hr' : r < q) (hL : 0 < L)
    {U : Finset etTrial}
    (hu : ∀ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc 0 (etBound (etABC D) (etSize D))) →
      ∃ X ∈ U, X.Fits R ε f)
    (hu' : ∀ X ∈ U, X.Ready D w K q r ζ ε G J s m R M L) :
    ¬ epjRich D G J s (epjPoor D w G q m M) L i := by
  rintro ⟨t,S,H,hc⟩
  have hn : S.Nonempty := by
    by_contra! h
    rw [h,card_empty,zero_pow (by omega : s ≠ 0)] at hc
    exact (by positivity : 0 < (2:ℕ)^L).not_ge hc
  let : Nonempty ↥S := hn.to_subtype
  let : Nonempty (etABC D) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  let E := etArray D (i+L)
  let W := etLetters (S:=S) D (i+L)
  let C := etCode (S:=S) (i+L)
  obtain ⟨X,hx,hfit⟩ := hu (E.etRate (epUniform ↥S) W (etRecent C) (etSize D) L)
    (E.et_rate_bound _ W (epLaw.mass_uniform _) hL _ _)
  obtain ⟨hx',hn',hN,hf,he,d,hk',hm,hm',hl⟩ := hu' X hx
  have hi := H.et_code_inj (by omega)
  have hz := et_letters_padded H
  rw [Nat.add_sub_cancel_left] at hi hz
  rw [← Fintype.card_coe] at hc
  exact E.et_refute W C (by unfold etSize; omega) hR hs hL hc hi (et_array_bound hd _) hz
    hx' hfit hn' hN (H.et_short hd hk hr hr' hk' hm hm' he hl) (H.et_fine hd hs (hf i))

theorem et_avoid (hd : ∀ d ∈ D, 3 ≤ d) (hk : epjControl D w K)
    (hf : etFineAll D) (hl : etBadLists D w) : epjAvoid D w := by
  intro G hG q hq m J s a _ _ hs _
  obtain ⟨R,M,r,ζ,ε,U,hR,hr,hr',hu,hu'⟩ := et_leaf_trials K hf hl hG hq hs J m
  refine ⟨M,?_⟩
  filter_upwards [eventually_gt_atTop 0,hu'] with L hL hL'
  exact epjFew.finite (Eventually.of_forall fun _ => et_no_rich hd hk hs hR hr hr' hL hu hL') a

theorem ep_suffices_lists {M : epqBase} {W : epqWeight M}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1) (hm : M.valid)
    (ha : epqStrong M.B W.p) (hu : epBUpper M.B W.p) (hf : etFineAll M.D)
    (hl : etBadLists M.D W.w) (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
  obtain ⟨C,hC⟩ := W.growth
  obtain ⟨K,hK⟩ := epj_control W.regular W.floor hC (W.rate_gt ha)
  exact ep_suffices_trees hs hg hm ha hu (et_avoid M.min hK hf hl) hp k

end ETLeafClose

section ETFineCount
open Finset Filter
open scoped Classical

variable {N h L C T : ℕ}

lemma et_prog_bad (P : ℕ → Prop) (hg : ∀ t,
    ((range N).filter (fun j => ¬P (t+j*h))).card ≤ C)
    (L : ℕ) :
    N * ((range L).filter (fun t => N*h ≤ t ∧ ¬P t)).card ≤ L*C := by
  let V := (range L).filter (fun t => N*h ≤ t ∧ ¬P t)
  let F (t j : ℕ) := if ¬P (t+j*h) then 1 else 0
  have hh (t : ℕ) (_ : t ∈ range L) : ∑ j ∈ range N, F t j ≤ C := by
    simpa only [F,← sum_filter,sum_const,smul_eq_mul,mul_one] using hg t
  have hl (j : ℕ) (hj : j ∈ range N) : V.card ≤ ∑ t ∈ range L, F t j := by
    have hu := Nat.mul_le_mul_right h (mem_range.mp hj).le
    have hv (t : ℕ) (ht : t ∈ V) : j*h ≤ t := hu.trans (mem_filter.mp ht).2.1
    have he : V.image (fun t => t-j*h) ⊆ (range L).filter (fun t => ¬P (t+j*h)) := by
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      rw [mem_filter,Nat.sub_add_cancel (hv t ht)]
      exact ⟨mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp ht).1)),
        (mem_filter.mp ht).2.2⟩
    have he' := card_le_card he
    rw [card_image_of_injOn (by
      intro a ha b hb he
      have := hv a ha
      have := hv b hb
      dsimp at he
      omega)] at he'
    simpa only [F,← sum_filter,sum_const,smul_eq_mul,mul_one] using he'
  have h₁ := sum_le_sum hl
  have h₂ := sum_le_sum hh
  rw [sum_const,card_range,smul_eq_mul,sum_comm] at h₁
  rw [sum_const,card_range,smul_eq_mul] at h₂
  exact h₁.trans h₂

lemma et_prog_most (hN : 0 < N) {δ : ℝ} (hd : 0 < δ)
    (hc : (C:ℝ) ≤ δ/2*N) (h T : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ P : ℕ → Prop,
      (∀ t, ((range N).filter (fun j => ¬P (t+j*h))).card ≤ C) →
      ∃ U : Finset ℕ, (U.card:ℝ) ≤ δ*L ∧ ∀ t < L, t ∉ U → t+T ≤ L ∧ P t := by
  filter_upwards [et_linear_bound ↑(N*h+T) (half_pos hd)] with L hL
  intro P hg
  let V := (range L).filter (fun t => N*h ≤ t ∧ ¬P t)
  let U := V ∪ range (N*h) ∪ Ico (L-T) L
  have hv : (V.card:ℝ) ≤ δ/2*L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
    calc
      _ ≤ (L:ℝ)*C := by exact_mod_cast et_prog_bad P hg L
      _ ≤ (L:ℝ)*(δ/2*N) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hu : U.card ≤ V.card + (N*h+T) := by
    have h₁ := card_union_le (V ∪ range (N*h)) (Ico (L-T) L)
    have h₂ := card_union_le V (range (N*h))
    rw [Nat.card_Ico] at h₁
    rw [card_range] at h₂
    unfold U
    omega
  refine ⟨U,(Nat.cast_le.mpr hu).trans ?_,fun t ht hx => ?_⟩
  · rw [Nat.cast_add]
    linarith only [hv,hL]
  · simp only [U,V,mem_union,mem_filter,mem_range,mem_Ico,not_or] at hx
    by_cases hpt : P t
    · exact ⟨by omega,hpt⟩
    exact (hx.1.1 ⟨ht,by omega,hpt⟩).elim

end ETFineCount

section ETFineQuo
open Finset Filter

abbrev etDigits (D : Finset ℕ) := ↥(D.image epwRoot)
def etRad {D : Finset ℕ} (a : etDigits D) := a.val
noncomputable def etQuo (H b t A : ℕ) := A * b^(epIndex b t+1) / epwPower b H
noncomputable def etNode (H b r : ℕ) : ℝ :=
  (r:ℝ) * epwPower b H / (b*2^H:ℝ)

variable {D : Finset ℕ} {u t i n k j z H b A : ℕ} {E : Finset epLabel}

lemma et_rad_indep (hd : ∀ d ∈ D, 3 ≤ d) : epIndependentRadices (etRad (D:=D)) := by
  obtain ⟨hl,hr⟩ := epw_independent hd
  refine ⟨fun i => hr _ i.property, fun i j he =>
    hl.2 _ i.property _ j.property (fun h => he (Subtype.ext h))⟩

lemma et_index_pow (hb : 1 < b) (t : ℕ) :
    b^epIndex b t ≤ 2^t ∧ 2^t ≤ b^(epIndex b t+1) := by
  have hh : 1 ≤ (2:ℝ)^t / (b:ℝ)^epIndex b t := by
    rw [← epPhase_exp hb,Real.one_le_exp_iff]
    exact mul_nonneg (epPhase_nn hb t) (ep_log_pos hb).le
  have hl : (2:ℝ)^t / (b:ℝ)^epIndex b t ≤ b := by
    rw [← epPhase_exp hb]
    apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log (by positivity))
    exact mul_le_of_le_one_left (ep_log_pos hb).le (epPhase_lt b t).le
  rw [le_div_iff₀ (by positivity),one_mul] at hh
  rw [div_le_iff₀ (by positivity),← pow_succ'] at hl
  exact_mod_cast And.intro hh hl

lemma et_quo_eq (hb : 1 < b) (ht : t ≤ H) (ha : epwPower b (H-t) ∣ A) :
    etQuo H b t A * epwPower b H = A * b^(epIndex b t+1) := by
  apply Nat.div_mul_cancel
  have he : 2^H ≤ epwPower b (H-t) * b^(epIndex b t+1) :=
    (show 2^H = (2:ℕ)^(H-t) * 2^t by rw [← pow_add,Nat.sub_add_cancel ht]).le.trans
    (Nat.mul_le_mul (epw_power_lo hb _) (et_index_pow hb t).2)
  have he' : epwPower b H ∣ epwPower b (H-t) * b^(epIndex b t+1) := by
    unfold epwPower at he ⊢
    rw [← pow_add] at he ⊢
    exact Nat.pow_dvd_pow _ ((Nat.clog_le_iff_le_pow hb).mpr he)
  exact he'.trans (mul_dvd_mul_right ha _)

lemma et_node_eval (hb : 1 < b) (ht : t ≤ H) (ha : epwPower b (H-t) ∣ A) :
    Real.exp (epPhase b t * Real.log b) * etNode H b (etQuo H b t A) =
      (A:ℝ) / 2^(H-t) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (et_quo_eq hb ht ha)
  simp only [Nat.cast_mul,Nat.cast_pow,pow_succ] at he
  rw [etNode,he,epPhase_exp hb,show (2:ℝ)^H = 2^(H-t)*2^t by
    rw [← pow_add,Nat.sub_add_cancel ht]]
  field_simp

lemma et_node_lower (hb : 1 < b) (H : ℕ) {r s : ℕ} (hr : r ≠ s) :
    1 ≤ (b:ℝ)*|etNode H b r - etNode H b s| := by
  have ha : 1 ≤ |(r:ℝ) - s| := by
    have := (show (1:ℤ) ≤ |(r:ℤ)-s| by rw [le_abs]; omega)
    exact_mod_cast this
  have hc : (2:ℝ)^H ≤ epwPower b H := by exact_mod_cast epw_power_lo hb H
  rw [etNode,etNode,← sub_div,← sub_mul,abs_div,abs_of_pos (by positivity : 0 < (b:ℝ)*2^H),
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (epwPower b H:ℝ)),← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_left (hc.trans (le_mul_of_one_le_left (by positivity) ha))
    (by positivity)

lemma et_shell_info (hd : ∀ d ∈ D, 3 ≤ d) (he : E ⊆ epqShell D i j) :
    ∀ p ∈ E, p.1 ∈ D ∧ 2^i ≤ epValue p := by
  intro p hp
  obtain ⟨hl,hr⟩ := mem_sdiff.mp (he hp)
  have hv := epg_cut_all hd j p hl
  exact ⟨hv,not_lt.mp fun hh => hr ((ep_mem hd).mpr ⟨hv,Nat.zero_le _,hh⟩)⟩

lemma et_quo_upper (hd : ∀ d ∈ D, 3 ≤ d) (hb : 1 < b) (ht : t ≤ H)
    (he : E ⊆ epqShell D (H-t) (H-t+n)) :
    etQuo H b t (epwClass E b) ≤ 2*D.card*b*2^n := by
  have hw := (epw_class_le E b).trans ((ep_weight_mono (he.trans sdiff_subset)).trans
    (epg_cut_up hd (H-t+n)))
  have hp := Nat.mul_le_mul_right b (et_index_pow hb t).1
  apply le_of_mul_le_mul_right _ (show 0 < epwPower b H from
    lt_of_lt_of_le (by positivity) (epw_power_lo hb H))
  rw [et_quo_eq hb ht (epw_class_dvd hd (et_shell_info hd he) _),pow_succ]
  refine (Nat.mul_le_mul hw hp).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left _ (epw_power_lo hb H))
  rw [pow_add,show (2:ℕ)^H = 2^(H-t)*2^t by rw [← pow_add,Nat.sub_add_cancel ht]]
  exact le_of_eq (by ring)

end ETFineQuo

section ETFineBank
open Finset Filter
open scoped Classical

noncomputable def etMax (D : Finset ℕ) := (D.image epwRoot).sup id + 1
noncomputable def etLimit (D : Finset ℕ) := 2*D.card*etMax D + 1
noncomputable def etCases (D : Finset ℕ) (n : ℕ) :=
  ((etLimit D*2^n)^Fintype.card (etDigits D))^2

abbrev etPlan (D : Finset ℕ) (n : ℕ) := etDigits D → Fin (etLimit D*2^n)
noncomputable def etDifference {D : Finset ℕ} {n : ℕ} (H : ℕ) (p : etPlan D n × etPlan D n)
    (a : etDigits D) (_ : Fin 1) :=
  etNode H (etRad a) (p.1 a) - etNode H (etRad a) (p.2 a)
noncomputable def etBank (D : Finset ℕ) (n H : ℕ) : Finset (etDigits D → epV 1) :=
  univ.image (etDifference (D:=D) (n:=n) H)

variable {D : Finset ℕ} {t n H b : ℕ} {E F : Finset epLabel}

lemma et_bank_size (D : Finset ℕ) (n H : ℕ) : (etBank D n H).card ≤ etCases D n := by
  apply card_image_le.trans_eq
  simp only [card_univ,Fintype.card_prod,etPlan,Fintype.card_fun,Fintype.card_fin,etCases,sq]

lemma et_max (a : etDigits D) : etRad a ≤ etMax D :=
  (le_sup (f:=id) a.property).trans (Nat.le_succ _)

lemma et_plan (hd : ∀ d ∈ D, 3 ≤ d) (ht : t ≤ H)
    (he : E ⊆ epqShell D (H-t) (H-t+n)) :
    ∃ p : etPlan D n, ∀ a : etDigits D, (p a).val = etQuo H (etRad a) t (epwClass E (etRad a)) := by
  have hh (a : etDigits D) : etQuo H (etRad a) t (epwClass E (etRad a)) < etLimit D*2^n := by
    refine (et_quo_upper hd ((et_rad_indep hd).1 a) ht he).trans_lt ?_
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (et_max a))
  exact ⟨fun a => ⟨_,hh a⟩,fun a => rfl⟩

lemma et_evaluate (hd : ∀ d ∈ D, 3 ≤ d) (ht : t ≤ H)
    (he : E ⊆ epqShell D (H-t) (H-t+n)) (p : etPlan D n)
    (hp : ∀ a : etDigits D, (p a).val = etQuo H (etRad a) t (epwClass E (etRad a))) :
    ∑ a : etDigits D, Real.exp (epPhase (etRad a) t * Real.log (etRad a)) *
      etNode H (etRad a) (p a) = (epWeight E:ℝ) / 2^(H-t) := by
  have hv := et_shell_info hd he
  have h₁ : ∑ a : etDigits D, epwClass E (etRad a) = epWeight E := by
    rw [← epw_classes (D:=D) (E:=E) (fun p h => (hv p h).1)]
    exact sum_attach _ _
  rw [← h₁,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [hp]
  exact et_node_eval ((et_rad_indep hd).1 a) ht (epw_class_dvd hd hv _)

lemma et_test (hd : ∀ d ∈ D, 3 ≤ d) (ht : t ≤ H)
    (he : E ⊆ epqShell D (H-t) (H-t+n)) (hf : F ⊆ epqShell D (H-t) (H-t+n)) :
    ∃ x ∈ etBank D n H,
      ‖epMix etRad x t‖ = |(epWeight E:ℝ) - epWeight F| / 2^(H-t) ∧
      ∀ a : etDigits D, epwClass E (etRad a) ≠ epwClass F (etRad a) →
        1 ≤ (etRad a:ℝ) * ‖x a‖ := by
  obtain ⟨p,hp⟩ := et_plan hd ht he
  obtain ⟨q,hq⟩ := et_plan hd ht hf
  let x := etDifference H (p,q)
  refine ⟨x,mem_image_of_mem _ (mem_univ _),?_,?_⟩
  · have hh (v : epV 1) : ‖v‖ = ‖v 0‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
        by rw [Subsingleton.elim a (0 : Fin 1)]) (norm_le_pi_norm v _)
    rw [hh]
    simp only [epMix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,x,etDifference,mul_sub,sum_sub_distrib,
      et_evaluate hd ht he p hp,et_evaluate hd ht hf q hq]
    rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(H-t))]
  intro a ha
  have hb := (et_rad_indep hd).1 a
  have hv : (p a).val ≠ (q a).val := by
    intro hh
    rw [hp,hq] at hh
    have hu := congrArg (· * epwPower (etRad a) H) hh
    rw [et_quo_eq hb ht (epw_class_dvd hd (et_shell_info hd he) _),
      et_quo_eq hb ht (epw_class_dvd hd (et_shell_info hd hf) _)] at hu
    exact ha (Nat.eq_of_mul_eq_mul_right (by positivity) hu)
  exact (et_node_lower hb H hv).trans (mul_le_mul_of_nonneg_left
    (by simpa only [x,etDifference,Real.norm_eq_abs] using norm_le_pi_norm (x a) 0) (by positivity))

end ETFineBank

section ETFineScale
open Finset Filter

lemma et_pow_grow (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < 2^n := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans_le (pow_le_pow_right₀ (by norm_num) hn)

lemma et_rescale (D : Finset ℕ) {δ : ℝ} (hd : 0 < δ) (M : ℝ) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, 0 < N ∧
      (↑(etCases D n * epWaveCost (etDigits D)):ℝ) ≤ δ/2*N ∧
      (etMax D:ℝ)^2 * (epExCost M*N)^Fintype.card (etDigits D) < 2^(R*n) := by
  let m := Fintype.card (etDigits D)
  let A := (etLimit D:ℝ)
  let C := (epWaveCost (etDigits D):ℝ)
  let B := (etMax D:ℝ)
  refine ⟨(m*2+1)*m+1,by omega,?_⟩
  filter_upwards [et_pow_grow ((A^m)^2 * C / (δ/2)),et_pow_grow (B^2 * (epExCost M)^m)]
    with n hn hn'
  let N := 2^((m*2+1)*n)
  refine ⟨N,by unfold N; positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)] at hn
    simp only [etCases,N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change ((A * 2^n)^m)^2 * C ≤ δ/2 * 2^((m*2+1)*n)
    rw [show (m*2+1)*n = n*m*2 + n by ring,pow_add,pow_mul,pow_mul,mul_pow,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hn.le (show 0 ≤ (((2:ℝ)^n)^m)^2 by positivity)]
  · change B^2 * (epExCost M*N)^m < 2^(((m*2+1)*m+1)*n)
    rw [show ((m*2+1)*m+1)*n = (m*2+1)*n*m+n by ring,pow_add,pow_mul,mul_pow]
    have he : (N:ℝ) = 2^((m*2+1)*n) := by simp [N]
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_right hn' (by positivity : 0 < ((2:ℝ)^((m*2+1)*n))^m)]

end ETFineScale

section ETFineClose
open Finset Filter
open scoped Classical Pointwise

variable {D : Finset ℕ} {n N R H t : ℕ} {M : ℝ}

lemma et_sep_of_apart (hd : ∀ d ∈ D, 3 ≤ d) (ht : t ≤ H) (hM : 0 < M)
    (hs : (etMax D:ℝ)^2 * (epExCost M*N)^Fintype.card (etDigits D) < 2^(R*n))
    (ha : epApart etRad (etBank D n H) ((2:ℝ)^(R*n))⁻¹ M N t) :
    etSeparated D R n (H-t+n) := by
  intro E he F hf hw b hb
  rw [Nat.add_sub_cancel] at he hf
  obtain ⟨x,hx,hx',hx''⟩ := et_test hd ht he hf
  have hh : ‖epMix etRad x t‖ ≤ ((2:ℝ)^(R*n))⁻¹ := by
    rw [hx',← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [pow_add,pow_add] at hw
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    exact (by linarith only [hw])
  let a : etDigits D := ⟨b,hb⟩
  by_contra hn
  have h₁ := (hx'' a hn).trans (mul_le_mul_of_nonneg_left (ha x hx hh a) (by positivity))
  have h₂ : (etRad a:ℝ)^2 * (epExCost M*N)^Fintype.card (etDigits D) < 2^(R*n) := by
    have hu := zero_lt_one.trans_le (epExCost_ge hM)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (et_max a)) _) (by positivity)) hs
  rw [← div_lt_one (by positivity : 0 < (2:ℝ)^(R*n))] at h₂
  exact h₂.not_ge (h₁.trans_eq (by ring))

theorem et_fine_all (hd : ∀ d ∈ D, 3 ≤ d) : etFineAll D := by
  intro δ hδ
  have hi := et_rad_indep hd
  obtain ⟨M,hM,hM'⟩ := epPhases_wave hi
  obtain ⟨R,hR,hR'⟩ := et_rescale D hδ M
  refine ⟨R,hR,?_⟩
  filter_upwards [hR'] with n hn
  obtain ⟨N,hN,hc,hs⟩ := hn
  obtain ⟨h,z,hz⟩ := hM' N hN
  have hM₀ := zero_lt_one.trans hM
  filter_upwards [et_prog_most hN hδ hc h (n+R*n)] with L hL
  intro i
  let H := i+L-n
  let V := etBank D n H
  let δ' := ((2:ℝ)^(R*n))⁻¹
  obtain ⟨U,hu,hu'⟩ := hL (epApart etRad V δ' M N)
    (fun s => (epApart_bad hi.1 hM₀ (show 0 ≤ δ' by unfold δ'; positivity) hN hz s V).trans
      (Nat.mul_le_mul_right _ (et_bank_size D n H)))
  refine ⟨U,hu,fun t ht ht' => ?_⟩
  obtain ⟨htn,ha⟩ := hu' t ht ht'
  have hb : t ≤ H := by unfold H; omega
  rw [show i+L-t = H-t+n by unfold H; omega]
  exact ⟨htn,et_sep_of_apart hd hb hM₀ hs ha⟩

theorem ep_suffices_bad_lists {M : epqBase} {W : epqWeight M}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1) (hm : M.valid)
    (hi : M.independent) (ha : epqStrong M.B W.p) (hl : etBadLists M.D W.w) (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
  have hu := epB_upper (epq_admissible (W.model hm hi hg) ha)
  exact ep_suffices_lists hs hg hm ha hu (et_fine_all M.min) hl hp k

end ETFineClose

section EBPeakBox
open Finset Filter

def ebBox (a m : ℕ) := Ico a (a+2^m)

def ebSamples (V : Finset ℕ) (i : ℕ) := Set.InjOn (fun x => x / 2^i) (V : Set ℕ)

def ebReserve (A : Finset ℕ) (t : ℕ) := (A.filter (fun i => t ≤ i)).card

def ebHeavy (V A : Finset ℕ) (B : ℝ) (j k t : ℕ) :=
  ∃ a : ℕ, 2 * (2:ℝ)^(k-t) <
    ((V ∩ ebBox a (j-t)).card : ℝ) * B^(ebReserve A t)

structure ebPeak (V : Finset ℕ) (B : ℝ) (a m h : ℕ) : Prop where
  pos : V.Nonempty
  sub : V ⊆ ebBox a m
  cap : ∀ s ≤ h, ∀ b : ℕ, ((V ∩ ebBox b (m-s)).card:ℝ) * 2^s ≤ V.card * B^s

variable {V A : Finset ℕ} {a b m h t s k j i : ℕ} {B : ℝ}

lemma eb_card (a m : ℕ) : (ebBox a m).card = 2^m := by
  simp [ebBox]

lemma eb_mem {x : ℕ} : x ∈ ebBox a m ↔ a ≤ x ∧ x < a+2^m := mem_Ico

lemma eb_div_stop (hv : ebSamples V i) (a : ℕ) : (V ∩ ebBox a i).card ≤ 2 := by
  let f (x : ℕ) := x / 2^i
  let U := V ∩ ebBox a i
  have hh : U.image f ⊆ Icc (f a) (f a + 1) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr⟩ := eb_mem.mp (mem_inter.mp hy).2
    exact mem_Icc.mpr ⟨Nat.div_le_div_right hl,(Nat.div_le_div_right hr.le).trans_eq
      (Nat.add_div_right _ (by positivity))⟩
  have hi : Set.InjOn f (U : Set ℕ) := hv.mono (show (U : Set ℕ) ⊆ V from
    fun _ hx => (mem_inter.mp hx).1)
  have he := card_le_card hh
  rw [card_image_of_injOn hi,Nat.card_Icc] at he
  change U.card ≤ 2
  omega

lemma eb_split (V : Finset ℕ) (a m : ℕ) :
    (V ∩ ebBox a (m+1)).card ≤ (V ∩ ebBox a m).card + (V ∩ ebBox (a+2^m) m).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hl,hr⟩ := mem_inter.mp hx
  simp only [mem_union,mem_inter,eb_mem,hl,true_and]
  rw [eb_mem,pow_succ] at hr
  omega

lemma eb_reserve (A : Finset ℕ) (t s : ℕ) :
    ebReserve A t ≤ ebReserve A (t+s) + s := by
  have hh : A.filter (fun i => t ≤ i) ⊆ A.filter (fun i => t+s ≤ i) ∪ Ico t (t+s) := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_filter.mp hi
    simp only [mem_filter,mem_union,mem_Ico,hl,true_and]
    omega
  have := (card_le_card hh).trans (card_union_le _ _)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at this
  exact this

lemma eb_reserve_step (ht : t ∉ A) : ebReserve A t = ebReserve A (t+1) := by
  unfold ebReserve
  congr 1
  apply filter_congr
  intro i hi
  have : t ≠ i := fun h => ht (h.symm ▸ hi)
  omega

lemma eb_heavy_stop (hv : ebSamples V (j-k)) (ha : A ⊆ range k) (B : ℝ) :
    ¬ ebHeavy V A B j k k := by
  have he : ebReserve A k = 0 := by
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ h => (mem_range.mp (ha h)).not_ge)
  rintro ⟨a,h⟩
  rw [he,pow_zero,mul_one,Nat.sub_self,pow_zero,mul_one] at h
  exact (not_lt_of_ge (by exact_mod_cast eb_div_stop hv a)) h

lemma eb_heavy_next (hb : 1 ≤ B) (hk : k ≤ j) (ht : t < k) (ha : t ∉ A)
    (hh : ebHeavy V A B j k t) : ebHeavy V A B j k (t+1) := by
  obtain ⟨a,hh⟩ := hh
  by_contra hn
  unfold ebHeavy at hn
  push Not at hn
  have hm := Nat.cast_le (α:=ℝ) |>.mpr (eb_split V a (j-(t+1)))
  rw [show j-(t+1)+1 = j-t by omega,Nat.cast_add] at hm
  have hp := mul_le_mul_of_nonneg_right hm (pow_nonneg (by linarith : 0 ≤ B)
    (ebReserve A (t+1)))
  rw [eb_reserve_step ha,show k-t = k-(t+1)+1 by omega,pow_succ] at hh
  linarith only [hh,hp,hn a,hn (a+2^(j-(t+1)))]

end EBPeakBox

section EBPeakPick
open Finset Filter
open scoped Classical

variable {V A : Finset ℕ} {a b m h t s k j i : ℕ} {B : ℝ}

lemma eb_heavy_cap (hb : 1 ≤ B) (ht : t ≤ k)
    (hu : 2 * (2:ℝ)^(k-t) < ((V ∩ ebBox a (j-t)).card : ℝ) * B^(ebReserve A t))
    (hf : ∀ v, t < v → v ≤ k → ¬ ebHeavy V A B j k v) :
    ebPeak (V ∩ ebBox a (j-t)) B a (j-t) (k-t) := by
  let U := V ∩ ebBox a (j-t)
  have he : U.Nonempty := by
    by_contra! h
    change _ < (U.card:ℝ)*_ at hu
    rw [h,card_empty,Nat.cast_zero,zero_mul] at hu
    exact hu.not_ge (by positivity)
  refine ⟨he,inter_subset_right,fun s hs b => ?_⟩
  have hb' := zero_lt_one.trans_le hb
  by_cases hz : s = 0
  · rw [hz,pow_zero,pow_zero,mul_one,mul_one]
    exact Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hh := hf (t+s) (by omega) (by omega)
  unfold ebHeavy at hh
  push Not at hh
  have h₁ := hh b
  let F := U ∩ ebBox b (j-t-s)
  have h₂ : (F.card:ℝ) ≤ (V ∩ ebBox b (j-(t+s))).card := by
    rw [← Nat.sub_sub]
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter inter_subset_left (Subset.refl _)))
  have h₃ : (F.card:ℝ)*2^s*B^(ebReserve A (t+s)) < U.card*B^(ebReserve A t) := by
    have := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb'.le (ebReserve A (t+s)))).trans h₁)
      (by positivity : 0 ≤ (2:ℝ)^s)
    rw [mul_assoc (2:ℝ) _ _,← pow_add,show k-(t+s)+s=k-t by omega] at this
    exact (by rw [mul_right_comm]; exact lt_of_le_of_lt this hu)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (eb_reserve A t s))
    (Nat.cast_nonneg (α:=ℝ) U.card)
  rw [pow_add,mul_comm (B^ebReserve A (t+s)),← mul_assoc] at h₄
  exact le_of_mul_le_mul_right (h₃.le.trans h₄) (by positivity)

lemma eb_peak (hb : 1 ≤ B) (hk : k ≤ j) (hv : ebSamples V (j-k))
    (ha : A ⊆ range k) (hh : ebHeavy V A B j k 0) :
    ∃ t ∈ A, ∃ a : ℕ, ebPeak (V ∩ ebBox a (j-t)) B a (j-t) (k-t) := by
  let S := (range (k+1)).filter (ebHeavy V A B j k)
  have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩⟩
  let t := S.max' hn
  obtain ⟨ht,ht'⟩ := mem_filter.mp (S.max'_mem hn)
  have hu : t < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp ht))
    (fun h => eb_heavy_stop hv ha B (Eq.mp (congrArg (ebHeavy V A B j k) h) ht'))
  have hf (v : ℕ) (hl : t < v) (hr : v ≤ k) : ¬ ebHeavy V A B j k v :=
    fun h => hl.not_ge (le_max' _ _ (show v ∈ S from
      mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  have hc : t ∈ A := by
    by_contra h
    exact hf _ (Nat.lt_succ_self t) hu (eb_heavy_next hb hk hu h ht')
  obtain ⟨a,ha⟩ := ht'
  exact ⟨t,hc,a,eb_heavy_cap hb hu.le ha hf⟩

lemma eb_root_bound (V A : Finset ℕ) (hb : 1 ≤ B) {L j k : ℕ}
    (hv : ∀ x ∈ V, x < L*2^j) (hh : ¬ebHeavy V A B j k 0) :
    (V.card:ℝ)*B^A.card ≤ L*(2*(2:ℝ)^k) := by
  have hc : ∀ x ∈ V, x / 2^j ∈ range L := fun x hx =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (hv x hx))
  have he : ∀ x ∈ V, x ∈ ebBox ((x / 2^j)*2^j) j := by
    intro x _
    refine eb_mem.mpr ⟨Nat.div_mul_le_self x _,?_⟩
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hr : ebReserve A 0 = A.card := by simp [ebReserve]
  unfold ebHeavy at hh
  push Not at hh
  simp only [Nat.sub_zero,hr] at hh
  have hv' : V ⊆ (range L).biUnion (fun x => V ∩ ebBox (x*2^j) j) :=
    fun x hx => mem_biUnion.mpr ⟨_,hc x hx,mem_inter.mpr ⟨hx,he x hx⟩⟩
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hv').trans card_biUnion_le)
  rw [Nat.cast_sum] at hh'
  refine (mul_le_mul_of_nonneg_right hh' (pow_nonneg (by linarith : 0 ≤ B) A.card)).trans ?_
  rw [sum_mul]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range L) (fun x _ => hh (x*2^j))

end EBPeakPick

section EBPeakCell
open Finset Filter

def ebKey (a r x : ℕ) := (x-a) / 2^r
def ebSpot (a r x : ℕ) := a + ebKey a r x * 2^r
def ebPartition (V : Finset ℕ) (a r x : ℕ) :=
  V.filter (fun y => ebKey a r y = ebKey a r x)

variable {V A : Finset ℕ} {a b m h t s k j i x y r : ℕ} {B : ℝ}

lemma eb_spot (hx : a ≤ x) : x ∈ ebBox (ebSpot a r x) r := by
  rw [eb_mem,ebSpot,ebKey]
  have hl := Nat.div_mul_le_self (x-a) (2^r)
  have hr := Nat.mod_lt (x-a) (show 0 < 2^r by positivity)
  have hh := Nat.mod_add_div' (x-a) (2^r)
  omega

lemma eb_part (hv : V ⊆ ebBox a m) (x r : ℕ) :
    ebPartition V a r x = V ∩ ebBox (ebSpot a r x) r := by
  ext y
  rw [ebPartition,mem_filter,mem_inter]
  refine and_congr_right fun hy => ?_
  have h₀ := (eb_mem.mp (hv hy)).1
  constructor
  · intro he
    have hh := eb_spot (r:=r) h₀
    rw [ebSpot,he] at hh
    exact hh
  intro hh
  rw [eb_mem,ebSpot] at hh
  have hp : 0 < 2^r := by positivity
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [ebKey,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    omega
  · change ebKey a r x ≤ (y-a)/2^r
    rw [Nat.le_div_iff_mul_le hp]
    omega

lemma eb_part_size (hr : r ≤ m) (hx : x ∈ ebBox a m) :
    (ebPartition (ebBox a m) a r x).card = 2^r := by
  have he : 2^m = 2^(m-r)*2^r := by rw [← pow_add,Nat.sub_add_cancel hr]
  have hh : ebKey a r x < 2^(m-r) := by
    rw [ebKey,Nat.div_lt_iff_lt_mul (by positivity),← he]
    rw [eb_mem] at hx
    omega
  have hs : ebBox (ebSpot a r x) r ⊆ ebBox a m := by
    intro y hy
    rw [eb_mem,ebSpot] at hy
    have hu := Nat.mul_le_mul_right (2^r) hh
    rw [Nat.succ_mul,← he] at hu
    exact eb_mem.mpr ⟨by omega,by omega⟩
  rw [eb_part (Subset.refl (ebBox a m)),inter_eq_right.mpr hs,eb_card]

lemma eb_part_close (hx : x ∈ ebBox a m) (hy : y ∈ ebPartition (ebBox a m) a r x) :
    Nat.dist x y ≤ 2^r := by
  rw [eb_part (Subset.refl (ebBox a m))] at hy
  have hx' := eb_mem.mp (eb_spot (r:=r) (eb_mem.mp hx).1)
  have hy' := eb_mem.mp (mem_inter.mp hy).2
  unfold Nat.dist
  omega

lemma eb_part_sum (V U : Finset ℕ) (a r : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ V, ∑ y ∈ ebPartition U a r x, f y =
    ∑ y ∈ U, ((ebPartition V a r y).card:ℝ) * f y := by
  simp only [ebPartition,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [eq_comm (a:=ebKey a r y),← sum_filter,sum_const,nsmul_eq_mul]

end EBPeakCell

section EBPeakAvg
open Finset Filter

noncomputable def ebMean (V : Finset ℕ) (f : ℕ → ℝ) :=
  (∑ x ∈ V, f x) / V.card

def ebOsc (f : ℕ → ℝ) (r : ℕ) (δ : ℝ) :=
  ∀ x y, Nat.dist x y ≤ 2^r → f x ≤ f y + δ

variable {V : Finset ℕ} {a m h s r : ℕ} {B δ α β : ℝ} {f g : ℕ → ℝ}

lemma ebMean_le (h : ∀ x ∈ V, f x ≤ g x) : ebMean V f ≤ ebMean V g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma ebMean_const (hv : V.Nonempty) (x : ℝ) : ebMean V (fun _ => x) = x := by
  have hh : (V.card:ℝ) ≠ 0 := (by exact_mod_cast hv.card_pos : 0 < (V.card:ℝ)).ne'
  rw [ebMean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hh]

lemma ebMean_sub (V : Finset ℕ) (f g : ℕ → ℝ) :
    ebMean V (fun x => f x - g x) = ebMean V f - ebMean V g := by
  rw [ebMean,ebMean,ebMean,sum_sub_distrib,sub_div]

lemma ebMean_box (a m : ℕ) (f : ℕ → ℝ) : ebMean (ebBox a m) f =
    (∑ x ∈ ebBox a m, f x) / 2^m := by rw [ebMean,eb_card,Nat.cast_pow,Nat.cast_ofNat]

lemma ebPeak.partial_avg (H : ebPeak V B a m h) (hs : s ≤ h) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ V, ∑ y ∈ ebPartition (ebBox a m) a (m-s) x, f y)*2^s ≤
      V.card * B^s * ∑ y ∈ ebBox a m, f y := by
  rw [eb_part_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro y _
  rw [eb_part H.sub,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (H.cap s hs _) (hf y)

lemma ebPeak.average (H : ebPeak V B a m h) (hs : s ≤ h) (hm : s ≤ m)
    (hf : ∀ x, 0 ≤ f x) (ho : ebOsc f (m-s) δ) :
    ebMean V f ≤ B^s * ebMean (ebBox a m) f + δ := by
  have hu (x : ℕ) (hx : x ∈ V) :
      (2:ℝ)^(m-s)*(f x - δ) ≤ ∑ y ∈ ebPartition (ebBox a m) a (m-s) x, f y := by
    have hc := H.sub hx
    simpa only [sum_const,eb_part_size (Nat.sub_le m s) hc,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat] using sum_le_sum (s:=ebPartition (ebBox a m) a (m-s) x)
        (fun y hy => (sub_le_iff_le_add.mpr (ho x y (eb_part_close hc hy))))
  have he := (mul_le_mul_of_nonneg_right (sum_le_sum hu)
    (by positivity : 0 ≤ (2:ℝ)^s)).trans (H.partial_avg hs hf)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_right_comm,← pow_add,
    Nat.sub_add_cancel hm] at he
  have hv : (0:ℝ) < V.card := by exact_mod_cast H.pos.card_pos
  rw [ebMean_box,ebMean,div_le_iff₀ hv]
  field_simp
  linarith only [he]

lemma ebPeak.lower (H : ebPeak V B a m h) (hb : 1 ≤ B) (hs : s ≤ h) (hm : s ≤ m)
    (hf : ∀ x, f x ≤ α) (hn : ∀ x, 0 ≤ f x) (ho : ebOsc f (m-s) δ) :
    ebMean (ebBox a m) f - (B^s-1)*α - δ ≤ ebMean V f := by
  have he := H.average hs hm (δ:=δ) (f:=fun x => α - f x) (fun x => sub_nonneg.mpr (hf x))
    (fun x y h => by linarith only [ho y x (Nat.dist_comm x y ▸ h)])
  have hu : (ebBox a m).Nonempty := card_pos.mp (by rw [eb_card]; positivity)
  have hc : 0 ≤ ebMean (ebBox a m) f :=
    div_nonneg (sum_nonneg fun x _ => hn x) (by positivity)
  rw [ebMean_sub _ (fun _ => α) f,ebMean_sub _ (fun _ => α) f,ebMean_const H.pos,
    ebMean_const hu] at he
  linarith only [he,le_mul_of_one_le_left hc (one_le_pow₀ (n:=s) hb)]

end EBPeakAvg

section EBPeakCopy
open Finset Filter

variable {V D : Finset ℕ} {a m h s C u j : ℕ} {B : ℝ}

lemma ebPeak.center (H : ebPeak V B a m h) (hb : B^2 < 2) (hm : 2 ≤ m) (hh : 2 ≤ h) :
    ∃ x ∈ V, a + 2^(m-2) ≤ x ∧ x+2^(m-2) ≤ a+2^m := by
  let r := 2^(m-2)
  have he : 2^m = 4*r := by
    unfold r
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.add_sub_of_le hm]
  by_contra! hn
  have hh' : V ⊆ (V ∩ ebBox a (m-2)) ∪ (V ∩ ebBox (a+3*r) (m-2)) := by
    intro x hx
    have hu := eb_mem.mp (H.sub hx)
    have hc := hn x hx
    simp only [mem_union,mem_inter,hx,true_and,eb_mem]
    unfold r at *
    omega
  have h₁ := H.cap 2 hh a
  have h₂ := H.cap 2 hh (a+3*r)
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh').trans (card_union_le _ _))
  rw [Nat.cast_add] at h₃
  have hp : (0:ℝ) < V.card := by exact_mod_cast H.pos.card_pos
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_left hb hp]

lemma ebPeak.copy (H : ebPeak V B a (u+C) h) (hb : B^2 < 2) (hh : 2 ≤ h)
    (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hC : 2 ≤ C) (hc : 2*D.card ≤ 2^(C-2)) (hj : u ≤ j)
    (hv : ∀ x ∈ V, x ≤ epWeight (epgCut D j)) :
    ∃ F ⊆ epqShell D u j, ebBox (epWeight F) u ⊆ ebBox a (u+C) := by
  obtain ⟨x,hx,hl,hr⟩ := H.center hb (by omega) hh
  have he : epkCentral (epgCut D j) 0 (x:ℤ) := by
    have := hv x hx
    unfold epkCentral
    omega
  obtain ⟨F,hF,hF'⟩ := epk_landing hd hj (fun x hx => by
    simpa using epk_zero_surplus hd hs x (le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hx)) he
  have hu := (epg_cut_up hd u).trans (Nat.mul_le_mul_right _ hc)
  rw [← pow_add,show C-2+u=u+C-2 by omega] at hu
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show u ≤ u+C-2 by omega)
  refine ⟨F,hF,fun y hy => ?_⟩
  rw [eb_mem] at hy ⊢
  unfold epkCentral at hF'
  omega

lemma eb_sum_shift {f : ℕ → ℝ} {a b u m : ℕ} (h : ebBox b u ⊆ ebBox a m)
    (h₀ : f 0 = 0) (hf : ∀ x, 2^u ≤ x → f x = 0) :
    ∑ y ∈ ebBox a m, f (y-b) = ∑ x ∈ range (2^u), f x := by
  rw [← sum_subset h (f:=fun y => f (y-b)) (fun y _ hy => by
    rw [eb_mem] at hy
    rcases lt_or_ge y b with hl|hl
    · rwa [Nat.sub_eq_zero_of_le hl.le]
    · exact hf _ (by omega))]
  symm
  exact sum_bij' (fun x _ => b+x) (fun y _ => y-b)
    (fun x hx => eb_mem.mpr (by rw [mem_range] at hx; omega))
    (fun y hy => mem_range.mpr (by rw [eb_mem] at hy; omega))
    (fun x _ => Nat.add_sub_cancel_left _ _)
    (fun y hy => Nat.add_sub_of_le (eb_mem.mp hy).1)
    (fun x _ => by rw [Nat.add_sub_cancel_left])

lemma ebOsc.shift {f : ℕ → ℝ} {r : ℕ} {δ : ℝ} (h : ebOsc f r δ) (b : ℕ) :
    ebOsc (fun x => f (x-b)) r δ :=
  fun x y hx => h _ _ (by unfold Nat.dist at *; omega)

end EBPeakCopy

section EBPeakData
open Finset Filter

abbrev ebLaw := ℕ → ℕ → ℕ → ℝ

def ebDelta (g : ebLaw) (u l x : ℕ) := |g u l x - g u (l+1) x|

structure ebRegular (D : Finset ℕ) (w : epgWeight) (G : ℕ) (g : ebLaw)
    (A r : ℝ) (l u : ℕ) : Prop where
  nn : ∀ x, 0 ≤ g u l x
  zero : g u l 0 = 0
  stop : ∀ x, 2^u ≤ x → g u l x = 0
  upper : ∀ x, g u l x ≤ A*2^l
  mass : ∑ x ∈ range (2^u), g u l x = 2^u
  success : ∀ x, g u l x ≤ A*2^l * epqSuccess D w G (u-l) u (x:ℤ)
  osc : ebOsc (g u l) (u-3*l) (A*r^l)
  change : ∑ x ∈ range (2^u), ebDelta g u l x ≤ 2^u * (A*r^l)

def ebRare (P : ℕ → Prop) (δ : ℝ) :=
  ∀ᶠ X : ℕ in atTop, ∀ i : ℕ, ((eaSet (Ico i (i+X)) P).card:ℝ) ≤ δ*X

def ebSmooth (D : Finset ℕ) (w : epgWeight) :=
  ∀ G : ℕ, 3 ≤ G → ∃ (g : ebLaw) (A r : ℝ), 1 ≤ A ∧ 0 < r ∧ r < 1 ∧
    ∀ᶠ l : ℕ in atTop, ebRare (fun u => ¬ebRegular D w G g A r l u) (A*r^l)

variable {D : Finset ℕ} {a b C G l u : ℕ} {w : epgWeight} {g : ebLaw} {A r : ℝ}

lemma ebRegular.mean (h : ebRegular D w G g A r l u) (hb : ebBox b u ⊆ ebBox a (u+C)) :
    ebMean (ebBox a (u+C)) (fun x => g u l (x-b)) = ((2:ℝ)^C)⁻¹ := by
  rw [ebMean_box,eb_sum_shift hb h.zero h.stop,h.mass,pow_add]
  field_simp

lemma ebRegular.delta (h : ebRegular D w G g A r l u)
    (h' : ebRegular D w G g A r (l+1) u) (hb : ebBox b u ⊆ ebBox a (u+C)) :
    ebMean (ebBox a (u+C)) (fun x => ebDelta g u l (x-b)) ≤ A*r^l := by
  have he : ebDelta g u l 0 = 0 := by simp [ebDelta,h.zero,h'.zero]
  have hs (x : ℕ) (hx : 2^u ≤ x) : ebDelta g u l x = 0 := by
    simp [ebDelta,h.stop x hx,h'.stop x hx]
  have hn := (sum_nonneg (s:=range (2^u)) (fun x _ => abs_nonneg (g u l x - g u (l+1) x))).trans h.change
  rw [ebMean_box,eb_sum_shift hb he hs,pow_add,div_le_iff₀ (by positivity)]
  exact h.change.trans ((le_mul_of_one_le_right hn (one_le_pow₀ (n:=C)
    (by norm_num : (1:ℝ) ≤ 2))).trans_eq (by ring))

lemma ebRegular.delta_osc (h : ebRegular D w G g A r l u)
    (h' : ebRegular D w G g A r (l+1) u) (ha : 1 ≤ A) (hr : 0 < r) (hr' : r < 1) :
    ebOsc (ebDelta g u l) (u-3*(l+1)) (2*A*r^l) := by
  intro x y he
  have hy : Nat.dist y x ≤ 2^(u-3*(l+1)) := by rwa [Nat.dist_comm]
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u-3*(l+1) ≤ u-3*l)
  have h₁ := h.osc x y (he.trans hh)
  have h₂ := h.osc y x (hy.trans hh)
  have h₃ := h'.osc x y he
  have h₄ := h'.osc y x hy
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ l))
    (show 0 ≤ A by linarith)
  change A * r^(l+1) ≤ A*r^l at hp
  unfold ebDelta
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hp,le_abs_self (g u l y - g u (l+1) y),
    neg_le_abs (g u l y - g u (l+1) y)]

end EBPeakData

section EBPeakScale
open Finset Filter Topology

structure ebScale (A r B ρ Y : ℝ) (C J : ℕ) : Prop where
  cost : 1 ≤ A
  pos : 0 < r
  lt : r < 1
  base : 1 < B
  cap : B^2 < 2
  damp : B^3*r ≤ ρ
  rate : 0 < ρ
  bound : 0 < Y
  gap : 2^(C+3)*A+2*A ≤ Y*(1-ρ)
  init : (B^(C+3*J)-1)*(A*2^J) + A*r^J + Y*ρ^J ≤ ((2:ℝ)^C)⁻¹/2

variable {A r B ρ Y : ℝ} {C J : ℕ}

lemma eb_scale (ha : 1 ≤ A) (hr : 0 < r) (hr' : r < 1) (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∃ B ρ Y : ℝ, ebScale A r B ρ Y C J := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hr'
  have ha' := zero_lt_one.trans_le ha
  have hp := hr.trans hρ
  let Y := ((2:ℝ)^(C+3)*A+2*A)/(1-ρ)
  have hy : 0 < Y := div_pos (by positivity) (sub_pos.mpr hρ')
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hρ'
  have ht : Tendsto (fun J : ℕ => A*r^J+Y*ρ^J) atTop (𝓝 0) := by
    simpa using (h₁.const_mul A).add (h₂.const_mul Y)
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ((2:ℝ)^C)⁻¹/2 by positivity))] with J hJ
  let f (z : ℝ) := (z^(C+3*J)-1)*(A*2^J) + A*r^J + Y*ρ^J
  have h₃ : ∀ᶠ z : ℝ in 𝓝 1, z^2 < 2 :=
    (show Continuous (fun z : ℝ => z^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have h₄ : ∀ᶠ z : ℝ in 𝓝 1, z^3*r < ρ :=
    (show Continuous (fun z : ℝ => z^3*r) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hρ))
  have h₅ : ∀ᶠ z : ℝ in 𝓝 1, f z < ((2:ℝ)^C)⁻¹/2 :=
    (show Continuous f by unfold f; fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [f] using hJ))
  have hh : ∀ᶠ z : ℝ in 𝓝[>] 1, 1 < z := self_mem_nhdsWithin
  obtain ⟨B,hB,hB',hb,hb'⟩ := (hh.and ((h₃.and (h₄.and h₅)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨B,ρ,Y,ha,hr,hr',hB,hB',hb.le,hp,hy,
    (div_mul_cancel₀ _ (sub_pos.mpr hρ').ne').symm.le,hb'.le⟩

lemma ebScale.drift (hs : ebScale A r B ρ Y C J) (l : ℕ) :
    B^(C+3*(l+1))*(A*r^l) + 2*A*r^l + Y*ρ^(l+1) ≤ Y*ρ^l := by
  have hb := zero_lt_one.trans hs.base
  have hb' : B ≤ 2 := (le_self_pow₀ hs.base.le (by decide : (2:ℕ) ≠ 0)).trans hs.cap.le
  have hr := hs.pos
  have ha := zero_lt_one.trans_le hs.cost
  have hp := hs.rate
  have h₁ := pow_le_pow_left₀ (by positivity) hs.damp l
  have h₂ := pow_le_pow_left₀ hr.le
    ((le_mul_of_one_le_left hr.le (one_le_pow₀ (n:=3) hs.base.le)).trans hs.damp) l
  have hu : B^(C+3*(l+1))*(A*r^l) ≤ (2:ℝ)^(C+3)*A*ρ^l := by
    rw [show C+3*(l+1)=C+3+3*l by omega,pow_add,pow_mul]
    exact (le_of_eq (show B^(C+3)*(B^3)^l*(A*r^l) = B^(C+3)*A*(B^3*r)^l by rw [mul_pow]; ring)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hb' _) ha.le)
        h₁ (by positivity) (by positivity))
  rw [pow_succ ρ]
  linarith only [hu,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*A),
    mul_le_mul_of_nonneg_right hs.gap (by positivity : 0 ≤ ρ^l)]

end EBPeakScale

section EBPeakPos
open Finset Filter

variable {V D : Finset ℕ} {a b C G l u J h : ℕ} {w : epgWeight} {g : ebLaw} {A r B ρ Y : ℝ}

lemma ebPeak.average_change (H : ebPeak V B a (u+C) h) (hs : ebScale A r B ρ Y C J)
    (hb : ebBox b u ⊆ ebBox a (u+C))
    (hl : C + 3*(l+1) ≤ h) (hu : 3*(l+1) ≤ u)
    (hg : ebRegular D w G g A r l u) (hg' : ebRegular D w G g A r (l+1) u) :
    ebMean V (fun x => g u l (x-b)) - ebMean V (fun x => g u (l+1) (x-b)) + Y*ρ^(l+1)
      ≤ Y*ρ^l := by
  have he := (hg.delta_osc hg' hs.cost hs.pos hs.lt).shift b
  rw [show u-3*(l+1)=u+C-(C+3*(l+1)) by omega] at he
  have h₁ := H.average hl (by omega) (fun _ => abs_nonneg _) he
  have h₂ := (hg.delta hg' hb)
  have hp := zero_lt_one.trans hs.base
  rw [← ebMean_sub]
  have h₃ : ebMean V (fun x => g u l (x-b) - g u (l+1) (x-b)) ≤
      ebMean V (fun x => ebDelta g u l (x-b)) := ebMean_le (fun _ _ => le_abs_self _)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ B^(C+3*(l+1)))
  unfold ebDelta at h₃ h₄
  linarith only [h₁,h₃,h₄,hs.drift l]

lemma ebPeak.positive (H : ebPeak V B a (u+C) h) (hs : ebScale A r B ρ Y C J)
    (hb : ebBox b u ⊆ ebBox a (u+C))
    (hj : J ≤ l) (hl : C + 3*l ≤ h) (hu : 3*l ≤ u)
    (hg : ∀ i, J ≤ i → i ≤ l → ebRegular D w G g A r i u) :
    ((2:ℝ)^C)⁻¹/2 + Y*ρ^l ≤ ebMean V (fun x => g u l (x-b)) := by
  induction l, hj using Nat.le_induction with
  | base =>
    have hv := hg J le_rfl le_rfl
    have he := hv.osc.shift b
    rw [show u-3*J=u+C-(C+3*J) by omega] at he
    have hh := H.lower hs.base.le hl (by omega) (fun x => hv.upper (x-b)) (fun x => hv.nn _) he
    rw [hv.mean hb] at hh
    linarith only [hh,hs.init]
  | succ l hj ih =>
    have hd := H.average_change hs hb hl hu (hg l hj (by omega)) (hg (l+1) (by omega) le_rfl)
    linarith only [hd,ih (by omega) (by omega) (fun i hi hi' => hg i hi (by omega))]

lemma ebPeak.exists_high (H : ebPeak V B a (u+C) h) (hs : ebScale A r B ρ Y C J)
    (hb : ebBox b u ⊆ ebBox a (u+C))
    (hj : J ≤ l) (hl : C + 3*l ≤ h) (hu : 3*l ≤ u)
    (hg : ∀ i, J ≤ i → i ≤ l → ebRegular D w G g A r i u) :
    ∃ x ∈ V, ((2:ℝ)^C)⁻¹/2 < g u l (x-b) := by
  by_contra! hh
  have he := ebMean_le (V:=V) (g:=fun _ => ((2:ℝ)^C)⁻¹/2)
    (f:=fun x => g u l (x-b)) hh
  rw [ebMean_const H.pos] at he
  exact (not_lt_of_ge ((H.positive hs hb hj hl hu hg).trans he))
    (lt_add_of_pos_right _ (mul_pos hs.bound (pow_pos hs.rate _)))

end EBPeakPos

section EBPeakFail
open Finset Filter

def ebShort (A q K : ℝ) (C J d t : ℕ) :=
  t+C+J ≤ d ∧ A*K^(t+C) ≤ ((2:ℝ)^C)⁻¹/2*q^d

def ebPoor (D : Finset ℕ) (w : epgWeight) (G : ℕ) (q : ℝ) (d j x : ℕ) :=
  x ≤ epWeight (epgCut D j) ∧ (2*q)^d * epqSuccess D w G (j-d) j (x:ℤ) < 1

variable {V D : Finset ℕ} {a b C G l u J h d j t : ℕ} {w : epgWeight} {g : ebLaw}
    {A r B ρ Y q K : ℝ}

lemma eb_short (ha : 1 ≤ A) (hq : 1 < q) (hk : 1 ≤ K) (C J : ℕ) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ᶠ d : ℕ in atTop, ∀ t < d/W, ebShort A q K C J d t := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt K hq
  let α := ((2:ℝ)^C)⁻¹/2
  have hp : 0 < α := by unfold α; positivity
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (A/α) hq
  rw [div_lt_iff₀ hp,mul_comm] at hM
  refine ⟨2*(N+1),by omega,?_⟩
  filter_upwards [eventually_ge_atTop (2*(C+J+M+N*C))] with d hd t ht
  have ht' := (Nat.mul_le_mul_right _ ht.le).trans (Nat.div_mul_le_self d (2*(N+1)))
  have he : M+N*(t+C) ≤ d := by nlinarith only [ht',hd,Nat.zero_le t,Nat.zero_le J]
  refine ⟨by nlinarith [Nat.zero_le (t*N)],?_⟩
  have hp' := zero_lt_one.trans_le hk
  apply (mul_le_mul hM.le (pow_le_pow_left₀ hp'.le hN.le _) (by positivity)
    (ha.trans' zero_le_one |>.trans hM.le)).trans
  rw [← pow_mul,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le he) hp.le

lemma eb_fail (hk : epjControl D w K) (ha : 1 ≤ A) (hq : 1 < q)
    (hd : ebShort A q K C J d t) (hu : u+t+C = j) (hl : l+t+C = d)
    (hg : ebRegular D w G g A r l u) {F : Finset epLabel} (hf : F ⊆ epqShell D u j)
    {x : ℕ} (hx : ebPoor D w G q d j x) :
    g u l (x-epWeight F) ≤ ((2:ℝ)^C)⁻¹/2 := by
  by_cases he : epWeight F ≤ x
  · have hh := hg.success (x-epWeight F)
    rw [Int.ofNat_sub he,show u-l=j-d by omega] at hh
    have hu' := hk.force (H:=G) (Nat.sub_le u l) (by omega : u ≤ j) (x:ℤ) F hf
    rw [show j-u=t+C by omega,show u-l=j-d by omega] at hu'
    have h₁ := zero_lt_one.trans_le ha
    have h₂ : 0 < q := by linarith
    have h₃ : A*2^l*K^(t+C) ≤ ((2:ℝ)^C)⁻¹/2 * (2*q)^d := by
      rw [mul_right_comm,mul_pow, mul_comm ((2:ℝ)^d),← mul_assoc]
      exact mul_le_mul hd.2 (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        (by positivity)
    refine (hh.trans (mul_le_mul_of_nonneg_left hu' (by positivity))).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₃ (hk.nn _ _ _ _)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hx.2.le
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),hg.zero]
  positivity

lemma eb_refute (H : ebPeak V B a (j-t) (3*d-t)) (hs : ebScale A r B ρ Y C J)
    (hk : epjControl D w K) (hd : ∀ b ∈ D, 3 ≤ b) (hσ : 1 ≤ ∑ b ∈ D, (b - 1 : ℚ)⁻¹)
    (hC : 2 ≤ C) (hc : 2*D.card ≤ 2^(C-2)) (hj : 3*d ≤ j)
    (hq : 1 < q) (ht : ebShort A q K C J d t)
    (hg : ∀ i, J ≤ i → i ≤ d → ebRegular D w G g A r i (j-t-C))
    (hv : ∀ x ∈ V, ebPoor D w G q d j x) : False := by
  have ht' := ht.1
  let u := j-t-C
  let l := d-t-C
  have hu : u+t+C = j := by unfold u; omega
  have hl : l+t+C = d := by unfold l; omega
  rw [show j-t = u+C by omega] at H
  obtain ⟨F,hF,hF'⟩ := H.copy hs.cap (by omega) hd hσ hC hc (by omega : u ≤ j)
    (fun x hx => (hv x hx).1)
  obtain ⟨x,hx,hx'⟩ := H.exists_high hs hF' (by omega : J ≤ l) (by omega) (by omega)
    (fun i hi hi' => hg i hi (by omega))
  exact hx'.not_ge (eb_fail hk hs.cost hq ht hu hl (hg l (by omega) (by omega)) hF (hv x hx))

end EBPeakFail

section EBPeakList
open Finset Filter
open scoped Classical

variable {V D A : Finset ℕ} {a b C G l u J h d j t i : ℕ} {w : epgWeight} {g : ebLaw}
    {B ρ Y q K ζ : ℝ}

lemma eb_representatives (P : ℕ → Prop) (i : ℕ) {N : ℕ} (h : ∀ x, P x → x ≤ N) :
    ∃ V : Finset ℕ, ebSamples V i ∧ (∀ x ∈ V, P x) ∧
      ∀ x, P x → x / 2^i ∈ V.image (fun y => y / 2^i) := by
  let f (x : ℕ) := x / 2^i
  let U := (eaSet (range (N+1)) P).image f
  have he (v : ℕ) (hv : v ∈ U) : ∃ x, P x ∧ f x = v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,(ea_mem.mp hx).2,rfl⟩
  choose! g hg hg' using he
  refine ⟨U.image g,?_,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
    exact congrArg g ((hg' x hX).symm.trans (he.trans (hg' y hY)))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hg _ hy
  intro x hx
  have hu : f x ∈ U := mem_image_of_mem _ (ea_mem.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (h x hx)),hx⟩)
  exact mem_image.mpr ⟨_,mem_image_of_mem _ hu,hg' _ hu⟩

lemma eb_list_at {R r : ℝ} (hs : ebScale R r B ρ Y C J)
    (hk : epjControl D w K) (hd : ∀ b ∈ D, 3 ≤ b) (hσ : 1 ≤ ∑ b ∈ D, (b - 1 : ℚ)⁻¹)
    (hC : 2 ≤ C) (hc : 2*D.card ≤ 2^(C-2)) (hj : 3*d ≤ j)
    (hq : 1 < q) (ht : ∀ t ∈ A, ebShort R q K C J d t)
    (hg : ∀ t ∈ A, ∀ i, J ≤ i → i ≤ d → ebRegular D w G g R r i (j-t-C))
    (hsize : (etSize D:ℝ)*(2*(2:ℝ)^(3*d)) ≤
      Real.exp ((3*d:ℕ)*Real.log 2 - ζ*(3*d:ℕ)) * B^A.card) :
    etListsAt D w G q ζ (3*d) d j := by
  obtain ⟨V,hV,hV',hV''⟩ := eb_representatives (ebPoor D w G q d j) (j-3*d)
    (N:=epWeight (epgCut D j)) (fun _ hx => hx.1)
  have hA : A ⊆ range (3*d) := by
    intro t ht'
    exact mem_range.mpr (by have := (ht t ht').1; omega)
  have hf : ¬ebHeavy V A B j (3*d) 0 := by
    intro hh
    obtain ⟨t,hta,a,h⟩ := eb_peak hs.base.le hj hV hA hh
    exact eb_refute h hs hk hd hσ hC hc hj hq (ht t hta) (hg t hta)
      (fun x hx => hV' _ (mem_inter.mp hx).1)
  have hv (x : ℕ) (hx : x ∈ V) : x < etSize D*2^j :=
    ((hV' x hx).1.trans (epg_cut_up hd j)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
  have hpos := zero_lt_one.trans hs.base
  refine ⟨V.image (fun y => y/2^(j-3*d)),(Nat.cast_le.mpr card_image_le).trans ?_,?_⟩
  · exact le_of_mul_le_mul_right ((eb_root_bound V A hs.base.le hv hf).trans hsize) (by positivity)
  intro x hx h'
  unfold epkCentral at hx
  have he : (x.toNat:ℤ) = x := by omega
  exact hV'' _ ⟨by omega,by rwa [he]⟩

lemma eb_saving (hb : 1 < B) (D : Finset ℕ) {W : ℕ} (hw : 1 ≤ W) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, d ≤ W*n →
      (etSize D:ℝ)*(2*(2:ℝ)^(3*d)) ≤
        Real.exp ((3*d:ℕ)*Real.log 2 - ζ*(3*d:ℕ)) * B^n := by
  have hp := Real.log_pos hb
  let ζ := Real.log B / (6*W)
  have hz : 0 < ζ := by unfold ζ; positivity
  refine ⟨ζ,hz,?_⟩
  filter_upwards [et_linear_bound (Real.log ((etSize D:ℝ)*2)) (by positivity : 0 < 3*ζ)]
    with d hd n hn
  have he : (3*d:ℕ)*ζ*2 ≤ (n:ℝ)*Real.log B := by
    have hh : (d:ℝ) ≤ W*n := by exact_mod_cast hn
    unfold ζ
    push_cast
    field_simp
    linarith only [hh]
  have ha : Real.log ((etSize D:ℝ)*2) + (3*d:ℕ)*Real.log 2 ≤
      (3*d:ℕ)*Real.log 2 - ζ*(3*d:ℕ) + n*Real.log B := by
    push_cast at he ⊢
    linarith
  have hu := Real.exp_le_exp.mpr ha
  have hb' := zero_lt_one.trans hb
  rw [Real.exp_add,Real.exp_log (by unfold etSize; positivity),← Real.log_pow,
    Real.exp_log (by positivity),Real.exp_add,← Real.log_pow,Real.exp_log (by positivity),
    mul_assoc,Real.log_pow] at hu
  exact hu

end EBPeakList

section EBPeakRare
open Finset Filter
open scoped Classical

variable {p q : ℕ → Prop} {A δ ε r : ℝ} {T J C : ℕ}

lemma ebRare.mono (h : ebRare p δ) (hp : ∀ i, q i → p i) (hd : δ ≤ ε) : ebRare q ε := by
  filter_upwards [h] with X hX i
  have hh : eaSet (Ico i (i+X)) q ⊆ eaSet (Ico i (i+X)) p :=
    fun _ hi => ea_mem.mpr ⟨(ea_mem.mp hi).1,hp _ (ea_mem.mp hi).2⟩
  exact ((Nat.cast_le.mpr (card_le_card hh)).trans (hX i)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))

lemma ebRare.union (h : ebRare p δ) (h' : ebRare q ε) :
    ebRare (fun i => p i ∨ q i) (δ+ε) := by
  filter_upwards [h,h'] with X hX hX' i
  let S := Ico i (i+X)
  have he : eaSet S (fun i => p i ∨ q i) ⊆ eaSet S p ∪ eaSet S q := by
    intro x hx
    simp only [ea_mem,mem_union] at *
    tauto
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  rw [add_mul]
  exact hh.trans (add_le_add (hX i) (hX' i))

lemma ebRare.finite (h : ∀ᶠ i in atTop, ¬p i) (hd : 0 < δ) : ebRare p δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [et_linear_bound N hd] with X hX i
  have he : eaSet (Ico i (i+X)) p ⊆ range N :=
    fun _ hx => mem_range.mpr (lt_of_not_ge fun hn => hN _ hn (ea_mem.mp hx).2)
  exact (Nat.cast_le.mpr ((card_le_card he).trans_eq (card_range _))).trans hX

lemma ebRare.finset {ι : Type*} (U : Finset ι) (P : ι → ℕ → Prop) (E : ι → ℝ)
    (h : ∀ u ∈ U, ebRare (P u) (E u)) :
    ebRare (fun x => ∃ u ∈ U, P u x) (∑ u ∈ U, E u) := by
  induction U using Finset.induction_on with
  | empty =>
    filter_upwards with X i
    simp [eaSet]
  | @insert a U ha ih =>
    rw [sum_insert ha]
    exact ((h a (mem_insert_self _ _)).union (ih (fun u hu => h _ (mem_insert_of_mem hu)))).mono
      (fun x hx => by simpa using hx) le_rfl

lemma ebRare.growth {P : ℕ → ℕ → Prop} (ha : 0 < A) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ l ≥ J, ebRare (P l) (A*r^l)) (d : ℕ) :
    ebRare (fun x => ∃ l ∈ Ico J d, P l x) (A*r^J/(1-r)) := by
  apply (ebRare.finset (Ico J d) P (fun l => A*r^l)
    (fun l hl => h _ (mem_Ico.mp hl).1)).mono (fun _ hx => hx)
  rw [← mul_sum, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rcases le_total J d with hj|hj
  · rw [geom_sum_Ico hr'.ne hj]
    rw [show (r^d-r^J)/(r-1) = (r^J-r^d)/(1-r) by rw [← neg_sub r 1,← neg_sub (r^d),
      neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  rw [Ico_eq_empty_of_le hj,sum_empty]
  exact div_nonneg (by positivity) (by linarith)

lemma eb_geom_limit (A : ℝ) (hr : 0 < r) (hr' : r < 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, A*r^J/(1-r) ≤ δ := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul A).div_const (1-r)
  simp only [mul_zero,zero_div] at ht
  exact ht.eventually (ge_mem_nhds hd)

end EBPeakRare

section EBPeakVisits
open Finset Filter
open scoped Classical

noncomputable def ebBack (p : ℕ → Prop) (C T j : ℕ) :=
  eaSet (range T) (fun t => p (j-t-C))

variable {p q : ℕ → Prop} {A δ ε r : ℝ} {T J C : ℕ}

lemma eb_back_mem {t j : ℕ} : t ∈ ebBack p C T j ↔ t < T ∧ p (j-t-C) := by
  rw [ebBack,ea_mem,mem_range]

lemma ebRare.back (hp : ebRare p δ) (C : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ j ≥ T+C, ((ebBack p C T j).card:ℝ) ≤ δ*T := by
  filter_upwards [hp] with T ht j hj
  let x := j+1-T-C
  apply le_trans _ (ht x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun t => j-t-C)
  · intro t h
    obtain ⟨hl,hr⟩ := eb_back_mem.mp h
    exact ea_mem.mpr ⟨mem_Ico.mpr (by unfold x; dsimp; omega),hr⟩
  · intro t h u h' he
    have := (eb_back_mem.mp h).1
    have := (eb_back_mem.mp h').1
    dsimp at he
    omega

lemma ebRare.visit (hp : ebRare p δ) (C : ℕ) (ht : 0 < T) :
    ebRare (fun j => T+C ≤ j ∧ T ≤ 4*(ebBack p C T j).card) (4*δ) := by
  filter_upwards [hp] with X hX i
  let V := eaSet (Ico i (i+X)) (fun j => T+C ≤ j ∧ T ≤ 4*(ebBack p C T j).card)
  let F (t j : ℕ) : ℝ := if p (j-t-C) then 1 else 0
  have hh (t : ℕ) (ht : t ∈ range T) : ∑ j ∈ V, F t j ≤ δ*X := by
    let x := i-t-C
    let W := V.filter (fun j => p (j-t-C))
    have hu : W.card ≤ (eaSet (Ico x (x+X)) p).card := by
      apply card_le_card_of_injOn (fun j => j-t-C)
      · intro j hj
        obtain ⟨hl,hr⟩ := mem_filter.mp hj
        obtain ⟨h₁,h₂⟩ := ea_mem.mp hl
        rw [mem_Ico] at h₁
        exact ea_mem.mpr ⟨mem_Ico.mpr (by unfold x; dsimp; omega),hr⟩
      · intro j hj k hk he
        have := (ea_mem.mp (mem_filter.mp hj).1).2.1
        have := (ea_mem.mp (mem_filter.mp hk).1).2.1
        rw [mem_range] at ht
        dsimp at he
        omega
    simpa only [F,W,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using
      (Nat.cast_le.mpr hu).trans (hX x)
  have he (j : ℕ) (hj : j ∈ V) : (T:ℝ) ≤ 4*∑ t ∈ range T, F t j := by
    simp only [F,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (ea_mem.mp hj).2.2
  have h₁ := sum_le_sum he
  have h₂ := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at h₁
  rw [sum_const,card_range,nsmul_eq_mul] at h₂
  change (V.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ))
  linarith only [h₁,h₂]

end EBPeakVisits

section EBPeakUsual
open Finset Filter
open scoped Classical

def ebPlenty (P : ℕ → ℕ → Prop) (C J W d j : ℕ) :=
  ∃ A ⊆ range (d/W), d ≤ (4*W)*A.card ∧
    ∀ t ∈ A, ∀ i, J ≤ i → i ≤ d → P i (j-t-C)

variable {P : ℕ → ℕ → Prop} {A δ ε r : ℝ} {d j T J J' C W : ℕ}

lemma eb_plenty (hw : 1 ≤ W) (hd : W ≤ d)
    (h₁ : 4*(ebBack (fun u => ∃ i ∈ Ico J J', ¬P i u) C (d/W) j).card ≤ d/W)
    (h₂ : 4*(ebBack (fun u => ∃ i ∈ Ico J' (d+1), ¬P i u) C (d/W) j).card ≤ d/W) :
    ebPlenty P C J W d j := by
  let V := ebBack (fun u => ∃ i ∈ Ico J J', ¬P i u) C (d/W) j
  let U := ebBack (fun u => ∃ i ∈ Ico J' (d+1), ¬P i u) C (d/W) j
  let S := range (d/W) \ (V ∪ U)
  have he : d/W ≤ S.card + (V.card + U.card) := by
    exact (card_range _).symm.le.trans (le_trans
      (show (range (d/W)).card ≤ S.card + (V ∪ U).card by
        unfold S
        rw [card_sdiff]
        have := card_le_card (show (V ∪ U) ∩ range (d/W) ⊆ V ∪ U from inter_subset_left)
        omega) (Nat.add_le_add_left (card_union_le _ _) _))
  have hs : d/W ≤ 2*S.card := by unfold V U at he; omega
  have hp := Nat.mod_lt d (by omega : 0 < W)
  have hu := Nat.mod_add_div d W
  have hh : 1 ≤ d/W := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hd)
  refine ⟨S,sdiff_subset,?_,fun t ht i hi hi' => ?_⟩
  · nlinarith only [hu,hp,Nat.mul_le_mul_left W hs,Nat.mul_le_mul_left W hh]
  obtain ⟨ht,ht'⟩ := mem_sdiff.mp ht
  by_contra hn
  apply ht'
  rcases lt_or_ge i J' with hl|hl
  · exact mem_union_left _ (eb_back_mem.mpr ⟨mem_range.mp ht,i,mem_Ico.mpr ⟨hi,hl⟩,hn⟩)
  · exact mem_union_right _ (eb_back_mem.mpr ⟨mem_range.mp ht,i,mem_Ico.mpr ⟨hl,by omega⟩,hn⟩)

lemma eb_usual (ha : 1 ≤ A) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ l ≥ J, ebRare (fun x => ¬P l x) (A*r^l))
    (hj : A*r^J/(1-r) ≤ 1/4) (hw : 1 ≤ W) (C : ℕ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ebRare (fun j => ¬(3*d ≤ j ∧ ebPlenty P C J W d j)) ε := by
  have hp := zero_lt_one.trans_le ha
  obtain ⟨J',hJ',he'⟩ := ((eventually_ge_atTop J).and
    (eb_geom_limit A hr hr' (by positivity : 0 < ε/8))).exists
  let p (u : ℕ) := ∃ i ∈ Ico J J', ¬P i u
  have hh : ebRare p (1/4) := (ebRare.growth (P:=fun i u => ¬P i u) hp hr hr' h J').mono
    (fun _ hx => hx) hj
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hh.back C)
  filter_upwards [eventually_ge_atTop ((T+1)*W)] with d hd
  have hW : W ≤ d := by nlinarith
  have ht := (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr hd
  have h₁ := hT (d/W) (by omega)
  let q (u : ℕ) := ∃ i ∈ Ico J' (d+1), ¬P i u
  have h₂ : ebRare q (ε/8) := (ebRare.growth (P:=fun i u => ¬P i u) (J:=J') hp hr hr'
    (fun l hl => h _ (by omega)) (d+1)).mono (fun _ hx => hx) he'
  have hf : ebRare (fun j => j < 3*d+(d/W+C)) (ε/2) :=
    ebRare.finite (by simpa using eventually_ge_atTop (3*d+(d/W+C))) (by positivity)
  refine (hf.union (h₂.visit C (by omega : 0 < d/W))).mono (fun j hbad => ?_) (by linarith)
  rcases lt_or_ge j (3*d+(d/W+C)) with hj|hj
  · exact Or.inl hj
  right
  refine ⟨by omega,?_⟩
  by_contra! hsmall
  have h₁' : 4*(ebBack p C (d/W) j).card ≤ d/W := by
    exact_mod_cast (show 4*((ebBack p C (d/W) j).card:ℝ) ≤ (↑(d/W):ℝ) by
      linarith only [h₁ j (by omega)])
  exact hbad ⟨by omega,eb_plenty hw hW h₁' hsmall.le⟩

end EBPeakUsual

section EBPeakClose
open Finset Filter
open scoped Classical Pointwise
variable {D : Finset ℕ} {w : epgWeight} {q K ζ ε : ℝ} {d k G : ℕ}

lemma eb_listed (he : 0 < ε)
    (h : ebRare (fun j => ¬ etListsAt D w G q ζ k d j) (ε/2)) :
    ∀ᶠ L : ℕ in atTop, etListed D w G q ζ ε k d L := by
  filter_upwards [h,et_linear_bound k (half_pos he)] with L hL hL' i
  let p := fun j => ¬ etListsAt D w G q ζ k d j
  let B := eaSet (range L) (fun a => p (i+L-a))
  have hb : B.card ≤ (eaSet (Ico (i+1) (i+1+L)) p).card := by
    apply card_le_card_of_injOn (fun a => i+L-a)
    · intro a ha
      obtain ⟨hl,hr⟩ := ea_mem.mp ha
      rw [mem_range] at hl
      exact ea_mem.mpr ⟨mem_Ico.mpr (by dsimp; omega),hr⟩
    · intro a ha b hb he
      have := mem_range.mp (ea_mem.mp ha).1
      have := mem_range.mp (ea_mem.mp hb).1
      dsimp at he
      omega
  have hh : (Ico (L-k) L).card ≤ k := by rw [Nat.card_Ico]; omega
  refine ⟨B ∪ Ico (L-k) L,?_,fun a ha hB => ?_⟩
  · have hs := Nat.cast_le (α:=ℝ) |>.mpr ((card_union_le B (Ico (L-k) L)).trans
      (Nat.add_le_add hb hh))
    rw [Nat.cast_add] at hs
    exact hs.trans ((add_le_add (hL (i+1)) hL').trans_eq (by ring))
  · simp only [B,mem_union,not_or,ea_mem,mem_range,ha,true_and,p,not_not,mem_Ico,and_true] at hB
    exact ⟨by omega,hB.1⟩

theorem eb_bad_lists (hd : ∀ b ∈ D, 3 ≤ b) (hσ : 1 ≤ ∑ b ∈ D, (b - 1 : ℚ)⁻¹)
    (hk : epjControl D w K) (hs : ebSmooth D w) : etBadLists D w := by
  intro G hG q hq
  obtain ⟨g,A,r,ha,hr,hr',he⟩ := hs G hG
  obtain ⟨J₀,h₀⟩ := eventually_atTop.1 he
  let C := 2*D.card+2
  obtain ⟨J,hJ,hj,B,ρ,Y,hb⟩ := ((eventually_ge_atTop J₀).and
    ((eb_geom_limit A hr hr' (by norm_num : (0:ℝ) < 1/4)).and
      (eb_scale ha hr hr' C))).exists
  obtain ⟨W,hw,hw'⟩ := eb_short ha hq hk.one C J
  obtain ⟨ζ,hζ,hζ'⟩ := eb_saving hb.base D (by omega : 1 ≤ 4*W)
  refine ⟨ζ,hζ,fun ε hε b hb' => ?_⟩
  have hu := eb_usual (P:=ebRegular D w G g A r) ha hr hr'
    (fun l hl => h₀ l (hJ.trans hl)) hj hw C (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw'.and (hζ'.and hu))
  let d := (N+1)*b
  have hdb : b ≤ d := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hdn : N ≤ d := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hb')
  obtain ⟨hw'',hζ'',hu'⟩ := hN d hdn
  refine ⟨3*d,d,hdb,by omega,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,eb_listed hε ?_⟩
  refine hu'.mono (fun j hbad hj => hbad ?_) le_rfl
  obtain ⟨hj,F,hF,hF',hp⟩ := hj
  exact eb_list_at hb hk hd hσ (by unfold C; omega)
    (by unfold C; rw [Nat.add_sub_cancel]; exact Nat.lt_two_pow_self.le) hj hq
    (fun t ht => hw'' t (mem_range.mp (hF ht))) hp (hζ'' _ hF')

theorem ep_suffices_smooth {M : epqBase} {W : epqWeight M}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1) (hm : M.valid)
    (hi : M.independent) (ha : epqStrong M.B W.p) (hl : ebSmooth M.D W.w)
    (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
  obtain ⟨C,hC⟩ := W.growth
  obtain ⟨K,hK⟩ := epj_control W.regular W.floor hC (W.rate_gt ha)
  exact ep_suffices_bad_lists hs hg hm hi ha (eb_bad_lists M.min hs hK hl) hp k

end EBPeakClose

section EPFSparseAPI
open Finset
open scoped Classical

def epfTime (b n : ℕ) := Nat.log 2 (b^n)
noncomputable def epfRound (x : ℝ) : ℤ := ⌊x+(1:ℝ)/2⌋
noncomputable def epfDigit (b n : ℕ) (x : ℝ) : ℤ :=
  epfRound ((b:ℝ)^(n+1)*x) - (b:ℤ)*epfRound ((b:ℝ)^n*x)

def epfFires (B : Finset ℕ) (x : ℝ) (t : ℕ) : Prop :=
  ∃ b ∈ B, ∃ n : ℕ, epfTime b n = t ∧ epfDigit b n x ≠ 0

noncomputable def epfSupport (B : Finset ℕ) (u v : ℕ) (x : ℝ) :=
  (Ico u v).filter (epfFires B x)

noncomputable def epfTrace (B : Finset ℕ) (u v : ℕ) (x : ℝ) : ℕ × ℕ → ℤ :=
  fun t => if t ∈ epfPlaces B u v then epfDigit t.1 t.2 x else 0

noncomputable def epfNext (B : Finset ℕ) (u v : ℕ) (x : ℝ) : ℕ :=
  (insert v (epfSupport B u v x)).min' (insert_nonempty _ _)

noncomputable def epfLL (n : ℕ) := 1 + Real.log (Real.log ((n:ℝ)+4))

def epfClockCover (B : Finset ℕ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
  ∀ u v k : ℕ, u ≤ v → C * epfLL (v-u) ≤ (k:ℝ) →
    ∃ V : Finset (Finset ℕ), V.card ≤ Real.exp (ε*k) ∧
      (∀ U ∈ V, U ⊆ Ico u v ∧ U.card ≤ C*(k:ℝ)) ∧
      ∀ x : ℝ, |x| * 2^u ≤ A → (epfSupport B u v x).card ≤ k →
        ∃ U ∈ V, epfSupport B u v x ⊆ U

def epfMenu (B : Finset ℕ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 1 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
  ∀ u v k : ℕ, u ≤ v → ∀ S : Finset ℝ,
  (∀ x ∈ S, |x| * 2^u ≤ A ∧ (epfSupport B u v x).card ≤ k) →
    ∃ tag : ℝ → ℕ, (S.image tag).card ≤ Real.exp (ε*k+C*epfLL (v-u)) ∧
      ∀ j ∈ Icc u v, ∀ T : Finset ℝ, T ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, tag x = tag y ∧ epfTrace B u j x = epfTrace B u j y) →
      (T.image (epfNext B j v)).card ≤ C

def epfPairGap (a b : ℕ) : Prop :=
  ∃ E : ℕ, ∀ i j : ℕ, 0 < i+j →
    b^j ≤ (2+i+j)^E * Nat.dist (a^i) (b^j)

def epfHeightGap (a b : ℕ) : Prop :=
  ∃ E : ℕ, 1 ≤ E ∧
    ∀ i j w p q : ℕ, E*(w+1) ≤ i+j →
    0 < p → p ≤ 2^w → 0 < q → q ≤ 2^w →
    q*b^j ≤ 2^(E*(w+1)*(Nat.log 2 (2+i+j)+1)^3) * Nat.dist (p*a^i) (q*b^j)

end EPFSparseAPI

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def epfQIdx (b t : ℕ) := Nat.clog b (2^t)

def epfQ (b t : ℕ) := b ^ epfQIdx b t

noncomputable def epfRem (b t : ℕ) (x : ℝ) :=
  (epfQ b t:ℝ)*x - epfRound ((epfQ b t:ℝ)*x)

lemma epfQIdx_le_iff (hb : 2 ≤ b) : epfQIdx b t ≤ n ↔ 2^t ≤ b^n :=
  Nat.clog_le_iff_le_pow hb

lemma epfQIdx_mono (b : ℕ) : Monotone (epfQIdx b) :=
  fun _ _ h => Nat.clog_mono_right b (Nat.pow_le_pow_right (by decide) h)

lemma epfQIdx_le (hb : 2 ≤ b) (t : ℕ) : epfQIdx b t ≤ t :=
  (epfQIdx_le_iff hb).mpr (Nat.pow_le_pow_left hb _)

lemma epfQ_ge (hb : 2 ≤ b) (t : ℕ) : 2^t ≤ epfQ b t :=
  (epfQIdx_le_iff hb).mp le_rfl

lemma epfQ_lt (hb : 2 ≤ b) (t : ℕ) : epfQ b t < b*2^t := by
  rw [epfQ]
  rcases Nat.eq_zero_or_pos (epfQIdx b t) with hz|hp
  · rw [hz,pow_zero]
    exact lt_of_lt_of_le hb (by simpa using Nat.mul_le_mul_left b (Nat.two_pow_pos t))
  have hh : b^(epfQIdx b t-1) < 2^t :=
    (Nat.lt_clog_iff_pow_lt hb).mp (show epfQIdx b t-1 < epfQIdx b t by omega)
  rw [show b^epfQIdx b t = b*b^(epfQIdx b t-1) by rw [←pow_succ',Nat.sub_add_cancel hp]]
  exact Nat.mul_lt_mul_of_pos_left hh (by omega)

lemma epfQ_pos (hb : 2 ≤ b) (t : ℕ) : 0 < epfQ b t :=
  (Nat.two_pow_pos t).trans_le (epfQ_ge hb t)

lemma epfQ_ge_real (hb : 2 ≤ b) (t : ℕ) : (2:ℝ)^t ≤ epfQ b t :=
  by exact_mod_cast epfQ_ge hb t

lemma epfQ_lt_real (hb : 2 ≤ b) (t : ℕ) : (epfQ b t:ℝ) < b*2^t :=
  by exact_mod_cast epfQ_lt hb t

lemma epfQ_ratio (b : ℕ) (hu : u ≤ v) :
    epfQ b v = epfQ b u * b^(epfQIdx b v - epfQIdx b u) := by
  rw [epfQ,epfQ,← pow_add,Nat.add_sub_of_le (epfQIdx_mono b hu)]

lemma epfQ_ratio_real (b : ℕ) (hu : u ≤ v) :
    (epfQ b v:ℝ) = (epfQ b u:ℝ) * (b:ℝ)^(epfQIdx b v - epfQIdx b u) :=
  by exact_mod_cast epfQ_ratio b hu

lemma epfQIdx_succ (hb : 2 ≤ b) (t : ℕ) :
    epfQIdx b (t+1) = epfQIdx b t ∨ epfQIdx b (t+1) = epfQIdx b t + 1 := by
  have hh : epfQIdx b (t+1) ≤ epfQIdx b t + 1 := by
    rw [epfQIdx_le_iff hb,pow_succ,pow_succ]
    exact Nat.mul_le_mul (epfQ_ge hb t) hb
  have hh' : epfQIdx b t ≤ epfQIdx b (t+1) := epfQIdx_mono b (Nat.le_succ t)
  omega

lemma epfQ_succ (hb : 2 ≤ b) (t : ℕ) :
    epfQ b (t+1) = epfQ b t ∨ epfQ b (t+1) = b*epfQ b t := by
  rcases epfQIdx_succ hb t with h|h
  · exact Or.inl (congrArg (fun n => b^n) h)
  exact Or.inr (by rw [epfQ,epfQ,h,pow_succ'])

lemma epfQIdx_le_time (hb : 2 ≤ b) :
    epfQIdx b t ≤ n ↔ t ≤ epfTime b n := by
  rw [epfQIdx_le_iff hb,epfTime,Nat.le_log_iff_pow_le (by decide) (by positivity)]

lemma epfTime_lt_QIdx (hb : 2 ≤ b) :
    n < epfQIdx b t ↔ epfTime b n < t :=
  lt_iff_lt_of_le_iff_le (epfQIdx_le_time hb)

lemma epfTime_ge (hb : 2 ≤ b) (n : ℕ) : n ≤ epfTime b n :=
  (epfQIdx_le_time hb).mp (epfQIdx_le hb n)

lemma epfTime_strict (hb : 2 ≤ b) : StrictMono (epfTime b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply (epfQIdx_le_time hb).mp
  rw [epfQIdx_le_iff hb,pow_succ,pow_succ]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) hb

lemma epfQIdx_time (hb : 2 ≤ b) (n : ℕ) : epfQIdx b (epfTime b n) = n := by
  apply Nat.le_antisymm ((epfQIdx_le_time hb).mpr le_rfl)
  exact (epfTime_strict hb).le_iff_le.mp ((epfQIdx_le_time hb).mp le_rfl)

lemma epfQ_time (hb : 2 ≤ b) (n : ℕ) : epfQ b (epfTime b n) = b^n := by
  rw [epfQ,epfQIdx_time hb]

lemma epfQ_real (b t : ℕ) : (epfQ b t:ℝ) = (b:ℝ)^epfQIdx b t := Nat.cast_pow _ _

lemma epfPlace_iff (hb : 2 ≤ b) :
    (b,n) ∈ epfPlaces B u v ↔ b ∈ B ∧ u ≤ epfTime b n ∧ epfTime b n < v := by
  simp only [epfPlaces,mem_filter,mem_product,mem_range,epfTime,
    Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity : b^n ≠ 0),
    Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity : b^n ≠ 0)]
  have hh : b^n < 2^v → n < v := by
    intro h
    exact (epfTime_ge hb n).trans_lt ((Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr h)
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.lt_succ_of_le (hh h.2.2).le⟩,h.2⟩⟩

end

section EPFChainAPI
open Finset
open scoped Classical

structure epfMeans (A : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < A j
  growth : ∀ q : ℝ, 1 < q → ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, A j ≤ C * q^j
  step : ∀ j, A (j+1) ≤ 2^65 * A j

noncomputable def epfMax (A : ℕ → ℝ) (n : ℕ) :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (by omega)) A

def epfRelation (B : Finset ℕ) (T : ℕ → ℝ) (a l u : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∀ S : Finset (B → ℤ),
  (∀ z ∈ S, (∀ b, (z b).natAbs ≤ c * 2^(u-l)) ∧
    (∑ b : B, (epfQ b l:ℤ)*z b).natAbs ≤ c * 2^a) →
    (S.card:ℝ) * 2^(l-a) ≤ T c * 2^(2*(u-l))

def epfIgnition (B : Finset ℕ) (a s v K : ℕ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1/2 → |x| * 2^a ≤ 1 → 1 < |x| * 2^s →
    K ≤ (epfSupport B a v x).card

noncomputable def epfGain (A : ℕ → ℝ) (full : Bool) (a j : ℕ) :=
  A j - if full then 0 else A a

def epfChain (B : Finset ℕ) (i : ℕ) (A : ℕ → ℝ) (L : ℕ → ℕ → ℕ → Prop) (R C : ℝ) : Prop :=
  ∀ (a j s K m : ℕ) (v : ℕ → ℕ) (full : Bool),
    a ≤ j → j+6 ≤ s → K ≤ s-j → s ≤ v 0 → i ≤ v 0 →
    (full = true → a = 0) → (∀ n < m, v n < v (n+1)) →
    (∀ n < m, L a (v n) (v (n+1))) →
    C * epfLL (v m - a) ≤ K → epfIgnition B a s (v 0) K →
    0 < epfGain A full a j →
      (K:ℝ) ≤ C * (R^m * ((v m - a : ℕ):ℝ) +
        ∑ n ∈ range m, R^n * Real.log (epfMax A (v (n+1)) / epfGain A full a j))

def epfTripChain (B : Finset ℕ) (i : ℕ) (A : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ R < (if d = 6 then 3/5 else 2/3) ∧
    ∀ T : ℕ → ℝ, ∃ C : ℝ, 1 ≤ C ∧ epfChain B i A (epfRelation B T) R C

def epfFreeChain (B : Finset ℕ) (i : ℕ) (A : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (a j s K v : ℕ) (full : Bool),
    a ≤ j → j+6 ≤ s → K ≤ s-j → s ≤ v → i ≤ v →
    (full = true → a = 0) → C * epfLL (v - a) ≤ K → epfIgnition B a s v K →
    0 < epfGain A full a j →
      (K:ℝ) ≤ C * Real.log (epfMax A v / epfGain A full a j)

end EPFChainAPI

section EPFConv
open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def epLaw.mix (p q : epLaw G) : epLaw G :=
  ⟨fun z => ∑ x, p.w x * q.w (z-x),
    fun _ => sum_nonneg fun x _ => mul_nonneg (p.nn x) (q.nn _)⟩

noncomputable def epfPure (x : G) : epLaw G :=
  ⟨fun z => if z = x then 1 else 0, fun z => by split <;> norm_num⟩

noncomputable def epLaw.series (p : epLaw G) : ℕ → epLaw G
  | 0 => epfPure 0
  | r+1 => p.mix (p.series r)

noncomputable def epfGrid (h : ℕ) (d : G) : epLaw G :=
  ⟨fun z => (∑ i ∈ range h, if i • d = z then (1:ℝ) else 0) / h,
    fun z => div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (by positivity)⟩

lemma epf_law_ext {p q : epLaw G} (h : ∀ f, p.E f = q.E f) : p = q := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  have he : p = q := by
    funext z
    simpa [epLaw.E] using h (fun x => if x = z then 1 else 0)
  cases he
  rfl

lemma epLaw.mix_E (p q : epLaw G) (f : G → ℝ) :
    (p.mix q).E f = p.E fun x => q.E fun y => f (x+y) := by
  simp only [E, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  simp

lemma epLaw.mix_pos (p q : epLaw G) (z : G) :
    0 < (p.mix q).w z ↔ ∃ x y, 0 < p.w x ∧ 0 < q.w y ∧ z = x+y := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨hx₁,hx₂⟩ := mul_ne_zero_iff.mp hx
    exact ⟨x,z-x,lt_of_le_of_ne (p.nn x) (Ne.symm hx₁),
      lt_of_le_of_ne (q.nn _) (Ne.symm hx₂), by abel⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    have hh := single_le_sum (f:=fun a => p.w a * q.w (x+y-a))
      (fun a _ => mul_nonneg (p.nn a) (q.nn _)) (mem_univ x)
    simpa [mix] using (mul_pos hx (show 0 < q.w (x+y-x) by simpa using hy)).trans_le hh

lemma epLaw.mix_comm (p q : epLaw G) : p.mix q = q.mix p := by
  apply epf_law_ext
  intro f
  rw [mix_E, mix_E]
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [add_comm]
    ring

lemma epLaw.mix_assoc (p q r : epLaw G) :
    (p.mix q).mix r = p.mix (q.mix r) := by
  apply epf_law_ext
  intro f
  simp only [mix_E,add_assoc]

lemma epLaw.mix_mass (p q : epLaw G) : (p.mix q).mass = p.mass * q.mass := by
  simpa [epLaw.E_const] using p.mix_E q (fun _ => 1)

lemma epfPure_E (x : G) (f : G → ℝ) : (epfPure x).E f = f x := by
  simp [epLaw.E,epfPure]

lemma epfPure_mass (x : G) : (epfPure x).mass = 1 := by
  simp [epLaw.mass,epfPure]

lemma epfPure_mix (p : epLaw G) : (epfPure 0).mix p = p := by
  apply epf_law_ext
  intro f
  simp [epLaw.mix_E,epfPure_E]

lemma epLaw.series_mass (p : epLaw G) (r : ℕ) : (p.series r).mass = p.mass^r := by
  induction r with
  | zero => simp [series,epfPure_mass]
  | succ r ih => simp only [series,mix_mass,ih,pow_succ']

lemma epLaw.series_mix (p q : epLaw G) (r : ℕ) :
    (p.mix q).series r = (p.series r).mix (q.series r) := by
  induction r with
  | zero => simp [series,epfPure_mix]
  | succ r ih =>
    rw [series, ih, series, series, mix_assoc, ← mix_assoc q,
      mix_comm q (p.series r), mix_assoc, mix_assoc]

lemma epfGrid_E (h : ℕ) (d : G) (f : G → ℝ) :
    (epfGrid h d).E f = (∑ i ∈ range h, f (i • d)) / h := by
  simp only [epfGrid,epLaw.E, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp

lemma epfGrid_mass {h : ℕ} (hh : 0 < h) (d : G) : (epfGrid h d).mass = 1 := by
  have hp : (h : ℝ) ≠ 0 := by positivity
  simpa [hp,epLaw.E_const] using epfGrid_E h d (fun _ => 1)

lemma epfGrid_pos {h : ℕ} (d : G) (z : G) :
    0 < (epfGrid h d).w z → ∃ j < h, j • d = z := by
  intro hz
  by_contra! hbad
  have he : (epfGrid h d).w z = 0 := by
    have hh : ∀ i ∈ range h, (if i • d = z then (1:ℝ) else 0) = 0 :=
      fun i hi => if_neg (hbad i (mem_range.mp hi))
    simp only [epfGrid,sum_eq_zero hh,zero_div]
  exact hz.ne' he

lemma epfGrid_scale (h r : ℕ) (d : G) :
    epfGrid (r*h) d = (epfGrid r (h • d)).mix (epfGrid h d) := by
  apply epf_law_ext
  intro f
  have he : ∑ i ∈ range (r*h), f (i • d) =
      ∑ i ∈ range r, ∑ j ∈ range h, f (i • (h • d) + j • d) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
      simp only [add_smul, mul_smul]
  simp only [epLaw.mix_E,epfGrid_E,he,Nat.cast_mul,← sum_div]
  rw [div_div, mul_comm (r:ℝ)]

lemma epfGrid_series_pos {h r : ℕ} (d : G) (z : G)
    (hz : 0 < ((epfGrid h d).series r).w z) :
    ∃ j ≤ r*h, j • d = z := by
  induction r generalizing z with
  | zero =>
    simp [epLaw.series,epfPure] at hz
    split at hz
    · exact ⟨0,by simp,by simp [*]⟩
    · exact (lt_irrefl _ hz).elim
  | succ r ih =>
    rw [epLaw.series,epLaw.mix_pos] at hz
    obtain ⟨x,y,hx,hy,rfl⟩ := hz
    obtain ⟨i,hi,rfl⟩ := epfGrid_pos d x hx
    obtain ⟨j,hj,rfl⟩ := ih y hy
    exact ⟨i+j,by rw [Nat.succ_mul];omega,add_smul i j d⟩

end EPFConv

section EPFLength
open AddChar ZMod ComplexConjugate

variable {M : ℕ} [NeZero M]

noncomputable def epfLen (x : ZMod M) : ℝ := x.valMinAbs.natAbs

lemma epf_len_nonneg (x : ZMod M) : 0 ≤ epfLen x := Nat.cast_nonneg _

lemma epf_len_eq (x : ZMod M) : epfLen x = |(x.valMinAbs : ℝ)| := by
  rw [epfLen, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

lemma epf_len_zero : epfLen (0 : ZMod M) = 0 := by
  simp [epfLen,valMinAbs_zero]

lemma epf_len_neg (x : ZMod M) : epfLen (-x) = epfLen x := by
  simp [epfLen,natAbs_valMinAbs_neg]

lemma epf_len_sub_comm (x y : ZMod M) : epfLen (x-y) = epfLen (y-x) := by
  rw [← neg_sub x y,epf_len_neg]

lemma epf_len_half (x : ZMod M) : epfLen x * 2 ≤ M := by
  unfold epfLen
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (natAbs_valMinAbs_le x)

lemma epf_len_add (x y : ZMod M) : epfLen (x+y) ≤ epfLen x + epfLen y := by
  unfold epfLen
  exact_mod_cast (natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

lemma epf_len_sub (x y : ZMod M) : epfLen (x-y) ≤ epfLen x + epfLen y := by
  simpa [sub_eq_add_neg,epf_len_neg] using epf_len_add x (-y)

lemma epf_len_tri (x y z : ZMod M) : epfLen (x-z) ≤ epfLen (x-y) + epfLen (y-z) := by
  simpa using epf_len_add (x-y) (y-z)

lemma epf_len_cast (n : ℕ) : epfLen (n : ZMod M) ≤ n := by
  unfold epfLen
  rw [valMinAbs_natAbs_eq_min,val_natCast]
  exact_mod_cast (min_le_left _ _).trans (Nat.mod_le n M)

lemma epf_len_zcast (n : ℤ) : epfLen (n : ZMod M) ≤ |(n:ℝ)| := by
  rcases n.natAbs_eq with h|h
  · rw [h, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact epf_len_cast _
  · rw [h, Int.cast_neg,Int.cast_neg,epf_len_neg,abs_neg,
      Int.cast_natCast,Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact epf_len_cast _

lemma epf_len_mul (x y : ZMod M) : epfLen (x*y) ≤ epfLen x * epfLen y := by
  have hh := epf_len_zcast (M:=M) (x.valMinAbs*y.valMinAbs)
  rwa [Int.cast_mul, coe_valMinAbs, coe_valMinAbs, Int.cast_mul, abs_mul,
    ← epf_len_eq,← epf_len_eq] at hh

lemma epf_char_norm (x : ZMod M) : ‖stdAddChar x‖ = 1 := Circle.norm_coe _

lemma epf_char_conj (x : ZMod M) : conj (stdAddChar x) = stdAddChar (-x) := by
  rw [map_neg_eq_inv, stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

lemma epf_char_chord_eq (x : ZMod M) :
    ‖stdAddChar x - 1‖ = 2 * |Real.sin (Real.pi * (x.valMinAbs : ℝ) / M)| := by
  have h : stdAddChar x = Complex.exp (Complex.I *
      ((2 * (Real.pi * (x.valMinAbs : ℝ) / M) : ℝ) : ℂ)) := by
    conv_lhs => rw [← coe_valMinAbs x, stdAddChar_coe]
    push_cast
    congr 1
    ring
  rw [h,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma epf_char_chord (x : ZMod M) :
    4 * epfLen x / M ≤ ‖stdAddChar x - 1‖ ∧
      ‖stdAddChar x - 1‖ ≤ 8 * epfLen x / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have he : |Real.pi * (x.valMinAbs : ℝ) / M| = Real.pi * epfLen x / M := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,epf_len_eq,abs_of_pos hm]
  rw [epf_char_chord_eq]
  constructor
  · have hh : |Real.pi * (x.valMinAbs : ℝ) / M| ≤ Real.pi / 2 := by
      rw [he,div_le_div_iff₀ hm (by norm_num : (0:ℝ) < 2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (epf_len_half x) Real.pi_pos.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hh) zero_le_two)
    rw [he]
    exact le_of_eq (by field_simp [Real.pi_ne_zero] <;> ring)
  · refine le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two) ?_
    rw [he, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (epf_len_nonneg x)) hm.le

end EPFLength

section EPFHat
open AddChar ZMod ComplexConjugate Finset
open scoped Classical

variable {M : ℕ} [NeZero M]

noncomputable def epfHat (f : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  ∑ x, f x * stdAddChar (x*k)

noncomputable def epfCoeff (f : ZMod M → ℂ) (k : ZMod M) : ℂ := epfHat f (-k) / M

noncomputable def epLaw.fourier (p : epLaw (ZMod M)) : ZMod M → ℂ :=
  epfHat fun x => p.w x

lemma epf_hat_hat (f : ZMod M → ℂ) (t : ZMod M) :
    epfHat (epfHat f) (-t) = M * f t := by
  simp only [epfHat,sum_mul,mul_assoc,← map_add_eq_mul]
  rw [sum_comm]
  have hg (x k : ZMod M) : x*k + k*(-t) = k*(x-t) := by ring
  simp only [hg,← mul_sum,epf_char_orthog,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,mul_comm (M:ℂ)]

lemma epf_coeff_hat (f : ZMod M → ℂ) : epfCoeff (epfHat f) = f := by
  funext t
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [epfCoeff, epf_hat_hat, mul_div_cancel_left₀ _ hm]

lemma epf_hat_coeff (f : ZMod M → ℂ) : epfHat (epfCoeff f) = f := by
  funext x
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [epfHat,epfCoeff,div_mul_eq_mul_div,← sum_div]
  have hs : ∑ t, (∑ y, f y * stdAddChar (y*(-t))) * stdAddChar (t*x) =
      epfHat (epfHat f) (-x) := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
    intro t
    simp [epfHat]
  rw [hs, epf_hat_hat, mul_div_cancel_left₀ _ hm]

lemma epf_hat_injective : Function.Injective (epfHat (M:=M)) := by
  exact Function.LeftInverse.injective epf_coeff_hat

lemma epf_hat_zero (f : ZMod M → ℂ) : epfHat f 0 = ∑ x, f x := by
  simp [epfHat]

lemma epf_hat_add (f g : ZMod M → ℂ) :
    epfHat (fun x => f x + g x) = fun t => epfHat f t + epfHat g t := by
  ext t
  simp [epfHat,add_mul,sum_add_distrib]

lemma epf_hat_sub (f g : ZMod M → ℂ) :
    epfHat (fun x => f x - g x) = fun t => epfHat f t - epfHat g t := by
  funext t
  simp [epfHat,sub_mul,sum_sub_distrib]

lemma epf_hat_const_mul (z : ℂ) (f : ZMod M → ℂ) :
    epfHat (fun x => z * f x) = fun t => z * epfHat f t := by
  funext t
  simp [epfHat,mul_assoc,mul_sum]

lemma epf_hat_shift (f : ZMod M → ℂ) (a t : ZMod M) :
    epfHat (fun x => f (x-a)) t = epfHat f t * stdAddChar (a*t) := by
  rw [epfHat,epfHat,sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  simp [add_mul,map_add_eq_mul,mul_assoc]

lemma epf_hat_le (f : ZMod M → ℂ) (t : ZMod M) :
    ‖epfHat f t‖ ≤ ∑ x, ‖f x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp [epf_char_norm]

lemma epf_hat_mix (f g : ZMod M → ℂ) (t : ZMod M) :
    epfHat (fun z => ∑ x, f x * g (z-x)) t = epfHat f t * epfHat g t := by
  simp only [epfHat,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,add_mul,map_add_eq_mul]
  ring

lemma epf_coeff_mul (f g : ZMod M → ℂ) (t : ZMod M) :
    epfCoeff (fun x => f x * g x) t = ∑ k, epfCoeff f k * epfCoeff g (t-k) := by
  have hh : (fun x => f x * g x) =
      epfHat (fun z => ∑ k, epfCoeff f k * epfCoeff g (z-k)) := by
    funext x
    rw [epf_hat_mix, epf_hat_coeff, epf_hat_coeff]
  rw [hh,epf_coeff_hat]

lemma epf_parseval (f : ZMod M → ℂ) :
    ∑ k, ‖epfHat f k‖ ^ 2 = (M : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have he (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc (k x y : ZMod M) : f x * stdAddChar (x*k) *
      (conj (f y) * stdAddChar (-(y*k))) =
      stdAddChar (k*(x-y)) * (f x * conj (f y)) := by
    rw [show k*(x-y)=x*k+-(y*k) from by ring,map_add_eq_mul]
    ring
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [he, epfHat,map_sum,map_mul,epf_char_conj,sum_mul,mul_sum,hc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← sum_mul,epf_char_orthog,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma epLaw.fourier_zero (p : epLaw (ZMod M)) : p.fourier 0 = p.mass := by
  rw [fourier,epf_hat_zero,mass,Complex.ofReal_sum]

lemma epLaw.fourier_le (p : epLaw (ZMod M)) (t : ZMod M) :
    ‖p.fourier t‖ ≤ p.mass := by
  exact (epf_hat_le _ _).trans (by simp [mass,Real.norm_of_nonneg (p.nn _)])

lemma epLaw.fourier_mix (p q : epLaw (ZMod M)) (t : ZMod M) :
    (p.mix q).fourier t = p.fourier t * q.fourier t := by
  simp only [fourier,mix,Complex.ofReal_sum,Complex.ofReal_mul]
  exact epf_hat_mix (fun x => p.w x) (fun x => q.w x) t

lemma epLaw.fourier_series (p : epLaw (ZMod M)) (s : ℕ) (t : ZMod M) :
    (p.series s).fourier t = p.fourier t ^ s := by
  induction s with
  | zero => simp [series,fourier,epfHat,epfPure,apply_ite Complex.ofReal]
  | succ s ih => rw [series,fourier_mix,ih,pow_succ']

lemma epfGrid_fourier (h : ℕ) (d t : ZMod M) :
    (epfGrid h d).fourier t = (∑ i ∈ range h, stdAddChar (d*t)^i) / h := by
  simp only [epLaw.fourier,epfHat,epfGrid,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul,← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,smul_mul_assoc,map_nsmul_eq_pow]

end EPFHat

section EPFWeights
open Finset ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {a b : ℝ}

noncomputable def epfWt (a : ℝ) (x : ZMod M) : ℝ := 1 + a * epfLen x

lemma epf_wt_zero (a : ℝ) : epfWt a (0 : ZMod M) = 1 := by simp [epfWt,epf_len_zero]

lemma epf_wt_neg (a : ℝ) (x : ZMod M) : epfWt a (-x) = epfWt a x := by simp [epfWt,epf_len_neg]

lemma epf_wt_sub_comm (a : ℝ) (x y : ZMod M) : epfWt a (x-y) = epfWt a (y-x) := by
  rw [← neg_sub x y,epf_wt_neg]

lemma epf_wt_one (ha : 0 ≤ a) (x : ZMod M) : 1 ≤ epfWt a x :=
  le_add_of_nonneg_right (mul_nonneg ha (epf_len_nonneg _))

lemma epf_wt_pos (ha : 0 ≤ a) (x : ZMod M) : 0 < epfWt a x :=
  one_pos.trans_le (epf_wt_one ha x)

lemma epf_wt_mono (h : a ≤ b) (x : ZMod M) : epfWt a x ≤ epfWt b x := by
  unfold epfWt
  gcongr
  exact epf_len_nonneg _

lemma epf_wt_add (ha : 0 ≤ a) (x y : ZMod M) : epfWt a (x+y) ≤ epfWt a x * epfWt a y := by
  unfold epfWt
  nlinarith [mul_le_mul_of_nonneg_left (epf_len_add x y) ha,
    mul_nonneg (mul_nonneg ha (epf_len_nonneg x)) (mul_nonneg ha (epf_len_nonneg y))]

lemma epf_wt_sub (ha : 0 ≤ a) (x y : ZMod M) : epfWt a (x-y) ≤ epfWt a x * epfWt a y := by
  simpa [sub_eq_add_neg,epf_wt_neg] using epf_wt_add ha x (-y)

lemma epf_wt_tri (ha : 0 ≤ a) (x y z : ZMod M) :
    epfWt a (x-z) ≤ epfWt a (x-y) * epfWt a (y-z) := by
  simpa using epf_wt_add ha (x-y) (y-z)

lemma epf_wt_bound {x : ZMod M} (ha : 0 ≤ a) (h : epfLen x ≤ b) :
    epfWt a x ≤ 1 + a*b := by
  unfold epfWt
  gcongr

lemma epf_sum_len_le (M : ℕ) [NeZero M] (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∑ x : ZMod M, f (epfLen x) ≤ 2 * ∑ i ∈ range M, f i := by
  have hh : ∑ x : ZMod M, f x.val ≤ ∑ i ∈ range M, f i := by
    rw [← sum_image (f:=fun i : ℕ => f i) (s:=univ) (g:=fun x : ZMod M => x.val)
      (ZMod.val_injective M).injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (ZMod.val_lt x)
    · exact fun i _ _ => hf _ (Nat.cast_nonneg _)
  have he : ∑ x : ZMod M, f (-x).val = ∑ x : ZMod M, f x.val :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  refine le_trans (b := ∑ x : ZMod M, (f x.val + f (-x).val)) ?_ ?_
  · apply sum_le_sum
    intro x _
    by_cases h : x = 0
    · simpa [h,epf_len_zero] using hf 0 le_rfl
    have hn : NeZero x := ⟨h⟩
    rw [epfLen,valMinAbs_natAbs_eq_min,val_neg_of_ne_zero]
    rcases le_total x.val (M-x.val) with e|e
    · rw [min_eq_left e]
      exact le_add_of_nonneg_right (hf _ (Nat.cast_nonneg _))
    · rw [min_eq_right e]
      exact le_add_of_nonneg_left (hf _ (Nat.cast_nonneg _))
  · rw [sum_add_distrib,he,two_mul]
    exact add_le_add hh hh

lemma epf_sum_decay_nat (ha : 0 < a) (N : ℕ) :
    ∑ i ∈ range N, 1 / (1 + a*i)^2 ≤ 1 + 1/a := by
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,add_zero,one_pow,div_one,add_comm _ (1:ℝ)]
    have hh : ∑ i ∈ range N, (1:ℝ) / (1+a*↑(i+1 : ℕ))^2 ≤
        ∑ i ∈ range N, ((1/a)/(1+a*i) - (1/a)/(1+a*↑(i+1:ℕ))) := by
      apply sum_le_sum
      intro i _
      have h₁ : 0 < 1+a*i := by positivity
      have h₂ : 0 < 1+a*↑(i+1:ℕ) := by positivity
      have e : (1/a)/(1+a*i) - (1/a)/(1+a*↑(i+1:ℕ)) =
          1 / ((1+a*i)*(1+a*↑(i+1:ℕ))) := by
        field_simp
        push_cast
        ring
      rw [e,sq]
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      omega
    rw [sum_range_sub' (fun i : ℕ => (1/a)/(1+a*i))] at hh
    simp only [Nat.cast_zero,mul_zero,add_zero,div_one] at hh
    simpa [add_comm, add_left_comm, add_assoc] using
      (add_le_add_left) (hh.trans (sub_le_self _ (by positivity))) (1:ℝ)

lemma epf_sum_decay_sq (M : ℕ) [NeZero M] (ha : 0 < a) (ha' : a ≤ 1) :
    ∑ x : ZMod M, 1 / epfWt a x ^ 2 ≤ 4 / a := by
  refine (epf_sum_len_le M (fun x => 1/(1+a*x)^2) (fun _ _ => by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (epf_sum_decay_nat ha M) zero_le_two).trans ?_
  field_simp
  linarith

lemma epf_sum_decay (M : ℕ) [NeZero M] (ha : 0 < a) (ha' : a ≤ 1)
    {r : ℕ} (hr : 2 ≤ r) :
    ∑ x : ZMod M, 1 / epfWt a x ^ r ≤ 4 / a := by
  refine le_trans ?_ (epf_sum_decay_sq M ha ha')
  apply sum_le_sum
  intro i _
  exact one_div_le_one_div_of_le (pow_pos (epf_wt_pos ha.le _) _)
    (pow_le_pow_right₀ (epf_wt_one ha.le _) hr)

lemma epf_card_len (M : ℕ) [NeZero M] (ha : 1 ≤ a) :
    ((univ.filter fun x : ZMod M => epfLen x ≤ a).card : ℝ) ≤ 16*a := by
  have hp := one_pos.trans_le ha
  have h := epf_sum_decay_sq M (one_div_pos.mpr hp) ((one_div_le_one_div_of_le one_pos ha).trans
    (by norm_num))
  rw [div_div_eq_mul_div,div_one] at h
  refine le_trans (b:=∑ x : ZMod M, 4 * (1 / epfWt (1/a) x ^ 2)) ?_ ?_
  · rw [← sum_boole]
    apply sum_le_sum
    intro x _
    split
    · next hx =>
        have e : epfWt (1/a) x ≤ 2 := by
          refine (epf_wt_bound (by positivity) hx).trans ?_
          rw [one_div, inv_mul_cancel₀ hp.ne']
          norm_num
        rw [← mul_div_assoc, mul_one]
        exact (one_le_div (pow_pos (epf_wt_pos (by positivity) _) _)).mpr
          ((pow_le_pow_left₀ (epf_wt_pos (by positivity) _).le e 2).trans (by norm_num))
    · positivity
  · rw [← mul_sum]
    linarith

end EPFWeights
