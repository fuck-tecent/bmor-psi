import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.ArcForms
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Boundary
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Typical

/- Recover the moving coordinate by a uniform subdivision in u.
   The fixed weights in each subinterval may be chosen after the arc bound. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ShiftedPrimeWindow

variable {H W X K k : ℕ} {ε z Cβ A C : ℝ} {J J' J₀ : Finset ℕ} {b : ℕ → ℝ}

def roughPairs (H W : ℕ) (z : ℝ) :=
  ((Ioo (W^2) H).filter fun m => m = 1 ∨ z < (m.minFac : ℝ)) ×ˢ (Ioo (W^2) H)

def response (H W : ℕ) (z ε : ℝ) (J : Finset ℕ) (b : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ (roughPairs H W z).filter (fun p =>
    (p.1 * p.2 < H ∧ patBlock ε H J (H - p.1 * p.2)) ∧ H - p.1 * p.2 = u),
    (ArithmeticFunction.moebius p.1 : ℝ) * b p.2

lemma response_pat (H W : ℕ) (z ε : ℝ) (J : Finset ℕ) (b : ℕ → ℝ) (u : ℕ)
    (hn : ¬ patBlock ε H J u) : response H W z ε J b u = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨_,⟨_,hpat⟩,he⟩ := mem_filter.mp hp
  exact False.elim (hn (he ▸ hpat))

lemma abs_response (hH : 4 ≤ H) (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ Cβ)
    (W : ℕ) (z ε : ℝ) (J : Finset ℕ) (u : ℕ) (hu : u < H) :
    |response H W z ε J b u| ≤ (Real.log (H : ℝ)) ^ Cβ * (tauK 2 (H-u) : ℝ) := by
  let S := (roughPairs H W z).filter (fun p =>
    (p.1 * p.2 < H ∧ patBlock ε H J (H - p.1 * p.2)) ∧ H - p.1 * p.2 = u)
  have he (p : ℕ × ℕ) (hp : p ∈ S) : p.1 * p.2 = H-u := by
    obtain ⟨_,⟨h1,_⟩,h2⟩ := mem_filter.mp hp
    omega
  have hcard : S.card ≤ (H-u).divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(he p hp).symm⟩, by omega⟩
    · intro p hp q hq hpq
      have hp0 : 0 < p.1 := Nat.pos_of_mul_pos_right ((he p hp).symm ▸ (by omega : 0 < H-u))
      refine Prod.ext hpq (Nat.eq_of_mul_eq_mul_left hp0 ?_)
      rw [he p hp,hpq,he q hq]
  have hL : 0 < Real.log (H : ℝ) := zero_lt_one.trans (one_lt_log_of_four_le hH)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (Real.log (H : ℝ)) ^ Cβ := by
      refine sum_le_sum fun p _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (abs_moebius_real_le_one _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm,tauK_two]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)

lemma response_sum (hX : X ≤ H) (W : ℕ) (z ε : ℝ) (J : Finset ℕ) (b f : ℕ → ℝ) :
    ∑ u ∈ Ioo (H-X) H, response H W z ε J b u * f u =
      ∑ m ∈ (Ioo (W^2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Ioo (W^2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f (H - m * r) := by
  let S := (roughPairs H W z).filter fun p => p.1 * p.2 < H ∧ patBlock ε H J (H - p.1 * p.2)
  let F := fun p : ℕ × ℕ => (ArithmeticFunction.moebius p.1 : ℝ) * b p.2 * f (H - p.1 * p.2)
  have hset : S.filter (fun p => H - p.1 * p.2 ∈ Ioo (H-X) H) =
      (roughPairs H W z).filter fun p => p.1 * p.2 < X ∧ patBlock ε H J (H - p.1 * p.2) := by
    rw [filter_filter]
    refine filter_congr fun p hp => ?_
    obtain ⟨hm,hr⟩ := mem_product.mp hp
    have hm0 := (mem_Ioo.mp (mem_filter.mp hm).1).1
    have hr0 := (mem_Ioo.mp hr).1
    have hp0 : 0 < p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
    rw [mem_Ioo]
    constructor
    · rintro ⟨⟨hh,hp⟩,hl,hu⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hx,hp⟩
      exact ⟨⟨lt_of_lt_of_le hx hX,hp⟩,by omega,by omega⟩
  calc
    _ = ∑ u ∈ Ioo (H-X) H, ∑ p ∈ S.filter (fun p => H - p.1 * p.2 = u), F p := by
      refine sum_congr rfl fun u _ => ?_
      rw [response, sum_mul, filter_filter]
      refine sum_congr rfl fun p hp => ?_
      unfold F
      rw [(mem_filter.mp hp).2.2]
    _ = ∑ p ∈ S.filter (fun p => H - p.1 * p.2 ∈ Ioo (H-X) H), F p :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [hset, sum_filter, roughPairs, sum_product]
      exact sum_congr rfl fun _ _ => (sum_filter _ _).symm

def restrictTo (H X : ℕ) (R : ℕ → ℝ) (u : ℕ) : ℝ := if H-X < u then R u else 0

lemma restrict_sum (R g : ℕ → ℝ) (H X : ℕ) :
    ∑ u ∈ Ioo (H-X) H, R u * g u = ∑ u ∈ Ioc 0 (H-1), restrictTo H X R u * g u := by
  simp only [restrictTo, ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_Ioo, mem_filter, mem_Ioc]
  omega

lemma interval_response {R g : ℕ → ℝ} {T : ℝ}
    (hall : ∀ Y ≤ H, |∑ u ∈ Ioo (H-Y) H, R u * g u| ≤ T)
    {U V : ℕ} (hUV : U ≤ V) (hV : V < H) (X : ℕ) :
    |∑ u ∈ Ioc U V, restrictTo H X R u * g u| ≤ 2 * T := by
  have hsub : Ioo (max V (H-X)) H ⊆ Ioo (max U (H-X)) H :=
    Ioo_subset_Ioo (max_le_max hUV le_rfl) le_rfl
  have he : (Ioc U V).filter (fun u => H-X < u) =
      Ioo (max U (H-X)) H \ Ioo (max V (H-X)) H := by
    ext u
    simp only [mem_filter, mem_sdiff, mem_Ioo, mem_Ioc]
    omega
  have hb (a : ℕ) (ha : a ≤ H) : |∑ u ∈ Ioo a H, R u * g u| ≤ T := by
    simpa only [Nat.sub_sub_self ha] using hall (H-a) (Nat.sub_le _ _)
  simp only [restrictTo, ite_mul, zero_mul]
  rw [← sum_filter, he, eq_sub_of_add_eq (sum_sdiff hsub (f := fun u => R u * g u))]
  exact (abs_sub _ _).trans ((add_le_add (hb _ (by omega)) (hb _ (by omega))).trans_eq (two_mul _).symm)

lemma abs_restrictTo {R : ℕ → ℝ} (hR : ∀ u < H,
    |R u| ≤ (Real.log (H : ℝ)) ^ Cβ * (tauK 2 (H-u) : ℝ))
    (X : ℕ) (u : ℕ) (hu : u < H) :
    |restrictTo H X R u| ≤ (Real.log (H : ℝ)) ^ Cβ * (tauK 2 (H-u) : ℝ) := by
  unfold restrictTo
  split
  · exact hR _ hu
  · rw [abs_zero]; exact (abs_nonneg _).trans (hR _ hu)


set_option maxHeartbeats 900000 in
lemma sliced_response (hH : 4 ≤ H) (X : ℕ) (A Cβ : ℝ)
    (R : ℕ → ℝ) (hR : ∀ u < H, |R u| ≤
      (Real.log (H : ℝ)) ^ Cβ * (tauK 2 (H-u) : ℝ))
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ (tauK k d : ℝ))
    (x Δ T : ℝ) (hx : 0 < x)
    (hall : ∀ U : ℕ, ∀ Y ≤ H,
      |∑ u ∈ Ioo (H-Y) H, R u * frozen ε H K J' J₀ (gated x Δ U c) u| ≤ T)
    (N : ℕ) (hN : 1 ≤ N)
    (hwidth : ((H/N + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ lossPower k A Cβ)
    (hmin : (H : ℝ) ≤ x * ((H/N + 1 : ℕ) : ℝ)) :
    |∑ u ∈ Ioo (H-X) H, R u * frozen ε H K J' J₀ (gated x Δ u c) u| ≤
      (N : ℝ) * (2 * T) +
        2 * (4 * (2 : ℝ) ^ (momentPower k + k) * (H : ℝ) / (Real.log (H : ℝ)) ^ A) := by
  let L := Real.log (H : ℝ)
  let w := H / N + 1
  let U := fun i : ℕ => min (H-1) (0 + i*w)
  let f := fun v => frozen ε H K J' J₀ (gated x Δ v c)
  let e := fun u => L ^ Cβ * (tauK 2 (H-u) : ℝ) * (edge k w x u + edge k w (x*Δ) u)
  let S := restrictTo H X R
  have hL : 0 < L := zero_lt_one.trans (one_lt_log_of_four_le hH)
  have hpartition (g : ℕ → ℝ) :
      ∑ u ∈ Ioc 0 (H-1), g u = ∑ i ∈ range N, ∑ u ∈ Ioc (U i) (U (i+1)), g u :=
    u_slice_partition_Ioc hH (Nat.zero_le _) hN g
  have hper (i : ℕ) :
      |∑ u ∈ Ioc (U i) (U (i+1)), S u * f u u| ≤
        2 * T + ∑ u ∈ Ioc (U i) (U (i+1)), e u := by
    have hU : U i ≤ U (i+1) := min_le_min le_rfl (by gcongr; omega)
    have hV : U (i+1) < H := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have hstep : U (i+1) ≤ U i + w := by
      simp only [U,zero_add,Nat.succ_mul]
      by_cases h : H-1 ≤ i*w
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (Nat.le_add_right _ _)
      · rw [min_eq_right (le_of_not_ge h)]
        exact min_le_right _ _
    have hb : |∑ u ∈ Ioc (U i) (U (i+1)), S u * f (U i) u| ≤ 2*T :=
      interval_response (hall (U i)) hU hV X
    have herr : |(∑ u ∈ Ioc (U i) (U (i+1)), S u * f u u) -
        ∑ u ∈ Ioc (U i) (U (i+1)), S u * f (U i) u| ≤
        ∑ u ∈ Ioc (U i) (U (i+1)), e u := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
      have ⟨hlo,hhi⟩ := mem_Ioc.mp hu
      have huH := hhi.trans_lt hV
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (abs_restrictTo hR X u huH)
        (frozen_change hc ε H K J' J₀ huH.le hlo.le (hhi.trans hstep) hmin hx)
        (abs_nonneg _) (by positivity)
    have ht (a b : ℝ) : |a| ≤ |a-b| + |b| := by
      simpa only [sub_add_cancel] using abs_add_le (a-b) b
    exact (ht _ _).trans ((add_le_add herr hb).trans_eq (add_comm _ _))
  have herrsum : ∑ u ∈ Ioc 0 (H-1), e u ≤
      2 * (4 * (2 : ℝ) ^ (momentPower k + k) * (H : ℝ) / L ^ A) := by
    have hset : Ioc 0 (H-1) = Ioo 0 H := by ext u; rw [mem_Ioc,mem_Ioo]; omega
    rw [hset]
    simp only [e, mul_add, mul_assoc, sum_add_distrib, ← mul_sum]
    exact (add_le_add (weighted_edge k H w hH x A Cβ hwidth)
      (weighted_edge k H w hH (x*Δ) A Cβ hwidth)).trans_eq (by unfold L; ring)
  rw [restrict_sum R (fun u => frozen ε H K J' J₀ (gated x Δ u c) u) H X, hpartition]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hper i).trans ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← hpartition e]
  exact add_le_add le_rfl herrsum

lemma eventually_log_power (P δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in Filter.atTop, 2 * (Real.log (H : ℝ)) ^ P ≤ (H : ℝ) ^ δ := by
  have ht := (isLittleO_log_rpow_rpow_atTop P hd).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, Filter.eventually_ge_atTop 4] with H hb hH
  have hL := zero_lt_one.trans (one_lt_log_of_four_le hH)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), Real.norm_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg H) _)] at hb
  linarith

lemma subdivision (hH : 4 ≤ H) {P : ℝ} (hp : 0 ≤ P) (δ : ℝ)
    (h1 : 2 * (Real.log (H : ℝ)) ^ P ≤ (H : ℝ) ^ δ)
    (h2 : 2 * (Real.log (H : ℝ)) ^ P ≤ (H : ℝ)) :
    let L := Real.log (H : ℝ)
    let N := ⌈L ^ P⌉₊
    1 ≤ N ∧ (N : ℝ) ≤ 2 * L ^ P ∧
      ((H/N + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) / L ^ P ∧
      ∀ x : ℝ, (H : ℝ) ^ δ ≤ x → (H : ℝ) ≤ x * ((H/N + 1 : ℕ) : ℝ) := by
  intro L N
  have hL : 1 < L := one_lt_log_of_four_le hH
  have hLP : 1 ≤ L ^ P := Real.one_le_rpow hL.le hp
  have hLP0 : 0 < L ^ P := by linarith
  have hNlo : L ^ P ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ 2 * L ^ P := by
    have : (N : ℝ) < L ^ P + 1 := Nat.ceil_lt_add_one hLP0.le
    linarith
  have hN : 1 ≤ N := by exact_mod_cast hLP.trans hNlo
  refine ⟨hN,hNhi,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    have hdiv := (Nat.cast_div_le (α := ℝ) (m := H) (n := N)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLP0 hNlo)
    have hh : 1 ≤ (H : ℝ) / L ^ P := (one_le_div hLP0).mpr (by linarith)
    rw [mul_div_assoc]
    linarith
  · intro x hx
    have hlt : H < N * (H/N + 1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self _)
    exact (Nat.cast_le.mpr hlt.le).trans
      (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (hNhi.trans (h1.trans hx)) (by positivity))


lemma owners_card {k K : ℕ} {J' : Finset ℕ} (h : J'.card = k * K) :
    ((owners k K J').card : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (k*K) := by
  have hs : J'.powersetCard K ⊆ J'.powerset := fun _ ht =>
    mem_powerset.mpr (mem_powersetCard.mp ht).1
  have hc := card_le_card hs
  rw [card_powerset, h] at hc
  rw [owners, card_product, card_univ, Fintype.card_fin]
  exact_mod_cast Nat.mul_le_mul_left k hc

lemma slice_cost {P L : ℝ} {N : ℕ} (hL : 0 < L) (hC : 0 < C) (hN : (N : ℝ) ≤ 2 * L ^ P)
    (k H : ℕ) (A : ℝ) :
    (N : ℝ) * (2 * (C * (H : ℝ) / L ^ (A + P))) +
        2 * (4 * (2 : ℝ) ^ (momentPower k + k) * (H : ℝ) / L ^ A) ≤
      (4 * C + 8 * (2 : ℝ) ^ (momentPower k + k)) * (H : ℝ) / L ^ A := by
  refine (add_le_add (mul_le_mul_of_nonneg_right hN (by positivity)) le_rfl).trans_eq ?_
  rw [Real.rpow_add hL]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
lemma second_bound_succ (k : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Cβ A : ℝ) (hCβ : 0 < Cβ) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H → ∀ (Y : Fin (k+1) → ℝ) (Δ : ℝ),
        (∀ i, (H : ℝ) ^ δ ≤ Y i) →
        SecondBound K H ε Cβ A C (coeff (windows H Y Δ)) := by
  let P := lossPower k A Cβ
  have hp : 0 < P := by unfold P lossPower; positivity
  obtain ⟨K,hK,C,hC,H₁,hH₁,hforms⟩ := frozen_forms k ε hε0 hε1 Cβ (A+P) hCβ (by positivity)
  let D := 4 * C + 8 * (2 : ℝ) ^ (momentPower k + k)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨H₂,hH₂⟩ := Filter.eventually_atTop.mp
    ((eventually_log_power P δ hδ).and (eventually_log_power P 1 zero_lt_one))
  refine ⟨(k+1)*K,Nat.mul_pos (Nat.succ_pos k) hK,((k+1 : ℕ) : ℝ) * (2 : ℝ)^((k+1)*K) * D,
    by positivity,max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro H hHH heven Y Δ hY X hX L B z W J hJ b hb
  have h₁ := (le_max_left _ _).trans hHH
  have hH := hH₁.trans h₁
  have hL : 0 < L := zero_lt_one.trans (one_lt_log_of_four_le hH)
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨hδH,h1H⟩ := hH₂ H ((le_max_right _ _).trans hHH)
  rw [Real.rpow_one] at h1H
  let N := ⌈L ^ P⌉₊
  obtain ⟨hN,hNhi,hwidth,hmin⟩ := subdivision hH hp.le δ hδH h1H
  obtain ⟨J',hsub,hcard,hfr⟩ := hforms H h₁ heven J hJ b hb
  let R := response H W z ε J b
  let G := windows H Y Δ
  let Sel := owners (k+1) K J'
  let G' := allocated G ε H K J'
  have hR : ∀ u < H, |R u| ≤ L^Cβ * (tauK 2 (H-u) : ℝ) := abs_response hH hb W z ε J
  have hsum :
      ∑ u ∈ Ioo (H-X) H, R u * coeff G u =
        ∑ p ∈ Sel, ∑ u ∈ Ioo (H-X) H, R u * coeff (G' p) u := by
    rw [sum_comm (s := Sel)]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum]
    by_cases hpat : patBlock ε H J u
    · exact congrArg (R u * ·) (split_coeff (Nat.succ_pos k) G hpat hsub hcard)
    · have hz : R u = 0 := response_pat _ _ _ _ _ _ _ hpat
      rw [hz,zero_mul,zero_mul]
  have hbd : ∀ p ∈ Sel, |∑ u ∈ Ioo (H-X) H, R u * coeff (G' p) u| ≤ D * (H : ℝ) / L ^ A := by
    intro p hp'
    have hpK : p.2 ∈ J'.powersetCard K := (mem_product.mp hp').2
    let c := coeff (others (G' p) p.1)
    have hgp : Positive (G' p) := allocated_pos (windows_pos _ _ _) _ _ _ _ _
    have hc : ∀ d, |c d| ≤ (tauK k d : ℝ) := abs_coeff_le (others_pos hgp p.1)
    have heq (u : ℕ) (hu : u ∈ Ioo (H-X) H) :
        R u * coeff (G' p) u = R u * frozen ε H K J' p.2 (gated (Y p.1) Δ u c) u :=
      congrArg (R u * ·) (coeff_allocated Y Δ p ε K J' (mem_Ioo.mp hu).2.le)
    rw [sum_congr rfl heq]
    have hx : 0 < Y p.1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hHpos _) (hY _)
    refine (sliced_response hH X A Cβ R hR hc (Y p.1) Δ (C * (H : ℝ) / L ^ (A+P))
      hx ?_ N hN hwidth (hmin _ (hY _))).trans (slice_cost hL hC hNhi k H A)
    intro U X' hX'
    unfold R
    rw [response_sum hX']
    exact hfr p.2 hpK _ (abs_gated hc (Y p.1) Δ U) X' hX'
  rw [← response_sum hX, hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbd).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (owners_card hcard) (by positivity :
    0 ≤ D * (H : ℝ) / L ^ A)).trans_eq ?_
  ring

lemma second_bound (k : ℕ) (hk : 1 ≤ k) (δ ε : ℝ) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Cβ A : ℝ) (hCβ : 0 < Cβ) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H → ∀ (Y : Fin k → ℝ) (Δ : ℝ),
        (∀ i, (H : ℝ) ^ δ ≤ Y i) →
        SecondBound K H ε Cβ A C (coeff (windows H Y Δ)) := by
  cases k with
  | zero => omega
  | succ k => exact second_bound_succ k δ ε hδ hε0 hε1 Cβ A hCβ hA

end ShiftedPrimeWindow
