import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.PureGram

namespace GoldbachCor19

open Finset ChowlaRMC ChowlaRUON Classical
open GoldbachAppendixC GoldbachAppendixC.Pure

noncomputable section

local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

lemma geom_marks_sum (f : ℕ → ℝ) (h0 : 0 ≤ f 0) :
    ∀ n : ℕ, (∀ j < n, 7 * f j ≤ f (j + 1)) →
      (∑ j ∈ range n, 2 * f j) ≤ f n / 3 := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [range_zero, sum_empty]
    linarith
  | succ m ih =>
    intro hsep
    rw [sum_range_succ]
    have hprev := ih (fun j hj => hsep j (Nat.lt_succ_of_lt hj))
    have hstep := hsep m (Nat.lt_succ_self m)
    linarith

lemma one_add_pow_le_two_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : ℕ, (1 + u) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * u := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hsq : u * u ≤ u := mul_le_of_le_one_right hu0 hu1
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + u)
    nlinarith

theorem missing_top_k (P : KcThm26.CM.MomentParams) {k : ℕ} (hk : 1 ≤ k) (hJ : P.Jp = range k)
    (h0 : 0 ≤ P.logScale 0) (hsep : ∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1))
    {a n : ℕ} (ha : a ∈ P.active) (hn : n ∣ a) (hp : ¬ markAt P (k - 1) a ∣ n) :
    (n : ℝ) ≤ 2 * (P.Y : ℝ) ^ (1 / 3 : ℝ) := by
  let t := fun j => markAt P j a
  let top := k - 1
  have htop_lt : top < k := by omega
  have htop_succ : top + 1 = k := by omega
  obtain ⟨hay, ha'⟩ := mem_filter.mp ha
  have h4 := (mem_Icc.mp hay).2
  have spec := KcThm26.CM.factors_spec ha'
  have ht (j : ℕ) (hj : j < k) : KcThm26.CM.inIntP P.lam P.H j (t j) :=
    spec.1 j (hJ ▸ mem_range.mpr hj)
  have hh : a = (∏ j ∈ range top, t j) * t top := by
    have hz : a = ∏ j ∈ P.Jp, t j := spec.2
    rw [hJ, ← htop_succ, prod_range_succ] at hz
    exact hz
  have hpr := (ht top htop_lt).1
  have hspos : 0 < ∏ j ∈ range top, t j :=
    prod_pos fun j hj => (ht j (lt_trans (mem_range.mp hj) htop_lt)).1.pos
  have hcop : Nat.Coprime n (t top) := (hpr.coprime_iff_not_dvd.mpr hp).symm
  have hd : n ∣ ∏ j ∈ range top, t j := hcop.dvd_of_dvd_mul_right (hh ▸ hn)
  have htop_a : t top ≤ a := by
    rw [hh]
    exact Nat.le_mul_of_pos_left _ hspos
  have hsm := geom_marks_sum P.logScale h0 top hsep
  have hex : (∏ j ∈ range top, (t j : ℝ)) ≤ Real.exp (P.logScale top / 3) := by
    calc _ ≤ ∏ j ∈ range top, Real.exp (2 * P.logScale j) :=
           prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
             (fun j hj => (ht j (lt_trans (mem_range.mp hj) htop_lt)).2.2.2)
         _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hsm
  have htop_le : Real.exp (P.logScale top) ≤ 4 * (P.Y : ℝ) :=
    (ht top htop_lt).2.2.1.le.trans (by exact_mod_cast htop_a.trans h4)
  calc (n : ℝ) ≤ ((∏ j ∈ range top, t j : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hspos hd
       _ = ∏ j ∈ range top, (t j : ℝ) := by push_cast; rfl
       _ ≤ Real.exp (P.logScale top / 3) := hex
       _ = (Real.exp (P.logScale top)) ^ (1 / 3 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
       _ ≤ (4 * (P.Y : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le htop_le (by norm_num)
       _ ≤ _ := by
         rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         calc (4 : ℝ) ^ (1 / 3 : ℝ) ≤ (8 : ℝ) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = (2 : ℝ) ^ ((3 : ℝ) * (1 / 3)) := by rw [Real.rpow_mul (by norm_num)]; norm_num
              _ = _ := by norm_num

theorem top_not_dvd_k (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H) {idx : ℕ} (hi : idx ∈ P.Jp)
    {a b : ℕ} (ha : a ∈ P.active) (hb : b ∈ P.active) (hne : markAt P idx a ≠ markAt P idx b) :
    ¬ markAt P idx a ∣ b := by
  let p := markAt P idx a
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hp := (KcThm26.CM.factors_spec ha').1 idx hi
  intro h
  have hbn : b ≠ 0 := by
    have hz := (KcThm26.CM.factors_spec hb').2
    rw [hz]
    exact ne_of_gt (prod_pos (fun i hj => ((KcThm26.CM.factors_spec hb').1 i hj).1.pos))
  have hpf : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, h, hbn⟩
  rw [KcThm26.CM.factors_image hH hb'] at hpf
  obtain ⟨j, hj, he⟩ := mem_image.mp hpf
  by_cases hij : idx = j
  · subst j; exact hne he.symm
  · have hjp := (KcThm26.CM.factors_spec hb').1 j hj
    change KcThm26.CM.inIntP P.lam P.H idx p at hp
    rw [he] at hjp
    exact KcThm26.CM.ADPARAMS_inInt_disjoint (lam := P.lam) hH hij hp.2.2 hjp.2.2

theorem unchanged_top_k (P : KcThm26.CM.MomentParams) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (r : SplitRow P)
    (S : Finset (Fork (splitLive P (liveStorage P m (GoldbachAppendixC.sharpSource P))) r))
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hs : 0 < P.s) (hY : 1 ≤ P.Y)
    (hscale : 192 * (P.Y : ℝ) ^ (39 / 100 : ℝ) < P.Y) (b' g : ℕ) (hJ : P.Jp = range k)
    (h0 : 0 ≤ P.logScale 0) (hsep : ∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)) :
    let d := r.2.val
    let e := d / g
    let b := r.1.1.val.2 / d
    1 < e → markAt P (k - 1) b ≠ markAt P (k - 1) b' →
    (∀ f ∈ S, d.gcd f.1.2.val = g ∧ b' = f.1.1.1.val.2 / f.1.2.val ∧
      markAt P (k - 1) (f.2.val.1.val.2 / d) = markAt P (k - 1) (f.2.val.1.val.2 / f.1.2.val)) →
    (S.card : ℝ) ≤ 4000136 * (P.Y : ℝ) ^ (199 / 200 : ℝ) + 8 * P.Y / e := by
  intro d e b he hdiff hstable
  obtain hS | ⟨f, hf⟩ := S.eq_empty_or_nonempty
  · rw [hS, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hg, hb', htop⟩ := hstable f hf
  have htop_mem : k - 1 ∈ P.Jp := hJ ▸ mem_range.mpr (by omega)
  let c := f.2.val.1.val.2
  let d' := f.1.2.val
  let a := c / d
  let a' := c / d'
  let ep := d' / g
  let s := c / d.lcm d'
  obtain ⟨h1, h2⟩ := (mem_filter.mp f.2.property).2
  have hd1 : r.1.1.val.2.gcd c = d := h1.2
  have hd2 : f.1.1.1.val.2.gcd c = d' := h2.2
  have ha1 := h1.1.1.2.2.1.1
  have ha2 := h1.1.1.2.2.1.2.1
  have ha3 := h2.1.1.2.2.1.1
  have ha4 := h2.1.1.2.2.1.2.1
  rw [hd1] at ha1 ha2
  rw [hd2, ← hb'] at ha3
  rw [hd2] at ha4
  change b ∈ P.active at ha1
  change a ∈ P.active at ha2
  change b' ∈ P.active at ha3
  change a' ∈ P.active at ha4
  obtain ⟨_, _, _, _, hc, ha, ha', _, _, _, _, _⟩ := fork_arithmetic P m _ r f hH hD
  rw [hg] at hc ha ha'
  change a = ep * s at ha
  change a' = e * s at ha'
  change c = g * e * ep * s at hc
  have hsq := (KcThm26.CM.prodcard_members hH
    (mem_filter.mp (P.state_props f.2.val.1.property).2.2.2.1).2).1
  change Squarefree c at hsq
  have hecop : e.Coprime a := by
    have heq : c = (g * e) * a := by rw [hc, ha]; ring
    rw [heq] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1.of_dvd_left (dvd_mul_left _ _)
  have hndiv : ¬ markAt P (k - 1) a' ∣ e := by
    intro h
    have hd := KcThm26.CM.factor_dvd (mem_filter.mp ha2).2 htop_mem
    have hpr := ((KcThm26.CM.factors_spec (mem_filter.mp ha2).2).1 (k - 1) htop_mem).1
    change markAt P (k - 1) a ∣ a at hd
    change markAt P (k - 1) a = markAt P (k - 1) a' at htop
    rw [← htop] at h
    exact hpr.not_dvd_one (by have hg := Nat.dvd_gcd h hd; rwa [hecop.gcd_eq_one] at hg)
  have hsize := missing_top_k P hk hJ h0 hsep ha4 (show e ∣ a' from ha' ▸ dvd_mul_right _ _) hndiv
  have hdiffsize := missing_top_k P hk hJ h0 hsep ha1 (Nat.gcd_dvd_left b b')
    (fun h => top_not_dvd_k P hH htop_mem ha1 ha3 hdiff (h.trans (Nat.gcd_dvd_right _ _)))
  exact unchanged_top_forks P m r S hH hD hs hY hscale b' g he hsize hdiffsize
    (fun f hf => ⟨(hstable f hf).1, (hstable f hf).2.1⟩)

theorem largest_mark_size_k (P : KcThm26.CM.MomentParams) {k : ℕ} (hk : 1 ≤ k) (hJ : P.Jp = range k)
    (h0 : 0 ≤ P.logScale 0) (hsep : ∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1))
    {a : ℕ} (ha : a ∈ P.active) : (P.Y : ℝ) ^ (3 / 4 : ℝ) ≤ markAt P (k - 1) a := by
  let top := k - 1
  have htop_lt : top < k := by omega
  have htop_succ : top + 1 = k := by omega
  let f j := markAt P j a
  let p := f top
  obtain ⟨hay, ha'⟩ := mem_filter.mp ha
  have spec := KcThm26.CM.factors_spec ha'
  have ht j (hj : j < k) : KcThm26.CM.inIntP P.lam P.H j (f j) := spec.1 j (hJ ▸ mem_range.mpr hj)
  have hprod : a = (∏ j ∈ range top, f j) * p := by
    have hh : a = ∏ j ∈ P.Jp, f j := spec.2
    rw [hJ, ← htop_succ, prod_range_succ] at hh
    exact hh
  have hsm : (∏ j ∈ range top, (f j : ℝ)) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := by
    calc _ ≤ ∏ j ∈ range top, Real.exp (2 * P.logScale j) :=
            prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
              (fun j hj => (ht j (lt_trans (mem_range.mp hj) htop_lt)).2.2.2)
         _ ≤ Real.exp (P.logScale top / 3) := by
            rw [← Real.exp_sum]
            exact Real.exp_le_exp.mpr (geom_marks_sum P.logScale h0 top hsep)
         _ = (Real.exp (P.logScale top)) ^ (1 / 3 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le (ht top htop_lt).2.2.1.le (by norm_num)
  have hY : (P.Y : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := by
    calc _ ≤ (a : ℝ) := by exact_mod_cast (mem_Icc.mp hay).1
         _ = (∏ j ∈ range top, (f j : ℝ)) * p := by exact_mod_cast hprod
         _ ≤ (p : ℝ) ^ (1 / 3 : ℝ) * p := mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
         _ = _ := by
            rw [← Real.rpow_add_one (by exact_mod_cast (ht top htop_lt).1.ne_zero : (p : ℝ) ≠ 0)]
            norm_num
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg P.Y) hY (by norm_num : 0 ≤ (3 / 4 : ℝ))
  rwa [← Real.rpow_mul (Nat.cast_nonneg p), show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one] at hh

theorem changed_top_k {k : ℕ} (hk : 1 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∃ Y0 : ℝ, ∀ (P : KcThm26.CM.MomentParams)
    (m : ℕ) (r : SplitRow P) (S : Finset (Changed.LiveFork P m (GoldbachAppendixC.sharpSource P) r))
    (g b' : ℕ), 4 ≤ P.H → 1 ≤ P.D → 0 < P.s → Y0 ≤ (P.Y : ℝ) → P.Jp = range k →
    0 ≤ P.logScale 0 → (∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)) →
    (∀ f ∈ S, r.2.val.gcd f.1.2.val = g ∧ b' = f.1.1.1.val.2 / f.1.2.val) →
    (∃ f ∈ S, markAt P (k - 1) (f.2.val.1.val.2 / r.2.val) ≠ markAt P (k - 1) (f.2.val.1.val.2 / f.1.2.val)) →
    (S.card : ℝ) ≤ K * (P.Y : ℝ) ^ (199 / 200 : ℝ) := by
  obtain ⟨K, hK, Y0, hfork⟩ := Changed.fork_count
  refine ⟨K, hK, Y0, ?_⟩
  intro P m r S g b' hH hD hs hY hJ h0 hsep hfam hchange
  obtain ⟨f, hf, hdiff⟩ := hchange
  obtain ⟨hg, hb⟩ := hfam f hf
  let d := r.2.val
  let e := d / g
  let c := f.2.val.1.val.2
  let a := c / d
  let a' := c / f.1.2.val
  let s := c / d.lcm f.1.2.val
  have htop_mem : k - 1 ∈ P.Jp := hJ ▸ mem_range.mpr (by omega)
  obtain ⟨h1, h2⟩ := (mem_filter.mp f.2.property).2
  have hd : r.1.1.val.2.gcd c = d := h1.2
  have hd' : f.1.1.1.val.2.gcd c = f.1.2.val := h2.2
  have ha := h1.1.1.2.2.1.2.1
  have ha' := h2.1.1.2.2.1.2.1
  have hb' := h2.1.1.2.2.1.1
  rw [hd] at ha
  rw [hd'] at ha' hb'
  rw [← hb] at hb'
  change a ∈ P.active at ha
  change a' ∈ P.active at ha'
  let pe := markAt P (k - 1) a'
  let p' := markAt P (k - 1) b'
  let _ : Fact pe.Prime := ⟨((KcThm26.CM.factors_spec (mem_filter.mp ha').2).1 (k - 1) htop_mem).1⟩
  let _ : Fact p'.Prime := ⟨((KcThm26.CM.factors_spec (mem_filter.mp hb').2).1 (k - 1) htop_mem).1⟩
  have hpa : pe ∣ a' := KcThm26.CM.factor_dvd (mem_filter.mp ha').2 htop_mem
  have hpb : p' ∣ b' := KcThm26.CM.factor_dvd (mem_filter.mp hb').2 htop_mem
  have hnot : ¬ pe ∣ a := top_not_dvd_k P hH htop_mem ha' ha hdiff.symm
  obtain ⟨_, _, _, _, _, hsa, hsa', _⟩ := fork_arithmetic P m _ r f hH hD
  rw [hg] at hsa hsa'
  change a = (f.1.2.val / g) * s at hsa
  change a' = e * s at hsa'
  have hpe : pe ∣ e := ((Fact.out : pe.Prime).dvd_mul.mp (hsa' ▸ hpa)).resolve_right
    (fun hz => hnot (hsa ▸ hz.trans (dvd_mul_left ..)))
  exact hfork P m r S g b' pe p' hH hD hs hY hpe hpb
    (largest_mark_size_k P hk hJ h0 hsep ha') (largest_mark_size_k P hk hJ h0 hsep hb') hfam

theorem different_shared_forks_k {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∃ Y0 : ℝ, ∀ (P : KcThm26.CM.MomentParams)
      (m : ℕ) (r : SplitRow P) (S : Finset (Changed.LiveFork P m (GoldbachAppendixC.sharpSource P) r))
      (e b' : ℕ), 4 ≤ P.H → 1 ≤ P.D → 0 < P.s → Y0 ≤ (P.Y : ℝ) → P.Jp = range k →
      0 ≤ P.logScale 0 → (∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)) → 1 < e →
      markAt P (k - 1) (r.1.1.val.2 / r.2.val) ≠ markAt P (k - 1) b' →
      (∀ f ∈ S, r.2.val / (r.2.val.gcd f.1.2.val) = e ∧ b' = f.1.1.1.val.2 / f.1.2.val) →
      (S.card : ℝ) ≤ K * ((P.Y : ℝ) ^ (199 / 200 : ℝ) + P.Y / e) := by
  obtain ⟨K, hK, Y0, hchg⟩ := changed_top_k hk
  obtain ⟨A, hA⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0 < (61 / 100 : ℝ))) 193
  let C := max K 4000136
  have hC : 0 < C := hK.trans_le (le_max_left ..)
  refine ⟨C, hC, max Y0 (max A 1), ?_⟩
  intro P m r S e b' hH hD hs hY0 hJ h0 hsep he htop hfamily
  let d := r.2.val
  let g := d / e
  let Y : ℝ := P.Y
  have h1 : 1 ≤ Y := (le_max_right ..).trans ((le_max_right ..).trans hY0)
  have hYp := zero_lt_one.trans_le h1
  by_cases hS : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hS]; positivity
  obtain ⟨f0, h0S⟩ := hS
  have hG f (hf : f ∈ S) : d.gcd f.1.2.val = g := by
    have hdiv := Nat.mul_div_cancel' (Nat.gcd_dvd_left d f.1.2.val)
    rw [(hfamily f hf).1] at hdiv
    change _ = d / e
    simpa only [Nat.mul_div_cancel _ (by omega : 0 < e)] using congrArg (fun n : ℕ => n / e) hdiv
  have hge : d / g = e := hG f0 h0S ▸ (hfamily f0 h0S).1
  have hfg f (hf : f ∈ S) := And.intro (hG f hf) (hfamily f hf).2
  by_cases hz : ∃ f ∈ S, markAt P (k - 1) (f.2.val.1.val.2 / d) ≠ markAt P (k - 1) (f.2.val.1.val.2 / f.1.2.val)
  · have h := hchg P m r S g b' hH hD hs ((le_max_left ..).trans hY0) hJ h0 hsep hfg hz
    exact h.trans (mul_le_mul (le_max_left ..) (le_add_of_nonneg_right (by positivity))
      (by positivity) hC.le)
  · push Not at hz
    have hscale : 192 * Y ^ (39 / 100 : ℝ) < Y := by
      have hh := hA Y ((le_max_left ..).trans ((le_max_right ..).trans hY0))
      calc _ < Y ^ (61 / 100 : ℝ) * Y ^ (39 / 100 : ℝ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
           _ = _ := by rw [← Real.rpow_add hYp]; norm_num
    have h := unchanged_top_k P hk m r S hH hD hs (by dsimp [Y] at h1; exact_mod_cast h1) hscale b' g hJ h0 hsep
      (hge ▸ he) htop (fun f hf => ⟨hG f hf, (hfamily f hf).2, hz f hf⟩)
    change (S.card : ℝ) ≤ 4000136 * Y ^ (199 / 200 : ℝ) + 8 * Y / (d / g : ℕ) at h
    rw [hge] at h
    have h8 : 8 ≤ C := (by norm_num : (8 : ℝ) ≤ 4000136).trans (le_max_right ..)
    calc (S.card : ℝ) ≤ 4000136 * Y ^ (199 / 200 : ℝ) + 8 * (Y / e) := by simpa [mul_div_assoc] using h
         _ ≤ C * Y ^ (199 / 200 : ℝ) + C * (Y / e) := by
            exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
              (mul_le_mul_of_nonneg_right h8 (by positivity))
         _ = _ := by ring

private def productsK {k : ℕ} (T : Fin k → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset T).image (fun f => ∏ i, f i)

private lemma productsK_card {k : ℕ} (T : Fin k → Finset ℕ) (N : ℕ) (h : ∀ i, (T i).card ≤ N) :
    (productsK T).card ≤ N ^ k := by
  calc _ ≤ (Fintype.piFinset T).card := card_image_le
       _ = ∏ i, (T i).card := Fintype.card_piFinset _
       _ ≤ ∏ _i : Fin k, N := prod_le_prod fun i _ => h i
       _ = _ := by simp

private def departingProductsK (k : ℕ) (P : KcThm26.CM.MomentParams) (m : ℕ) (r : SplitRow P) : Finset ℕ :=
  let M := P.stored (storeMemory P r.1 r.2.val)
  if M.card ≤ m then productsK (k := k) (fun _ => M) else ∅

private theorem departingProductsK_card (k : ℕ) (P : KcThm26.CM.MomentParams) (m : ℕ) (r : SplitRow P) :
    (departingProductsK k P m r).card ≤ m ^ k := by
  dsimp only [departingProductsK]
  split_ifs with h
  · exact productsK_card _ m (fun _ => h)
  · simp

private theorem mem_departingProductsK (k : ℕ) (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Changed.LiveFork P m keep r) (hH : 4 ≤ P.H) (hJ : P.Jp = range k) :
    f.1.1.1.val.2 / f.1.2.val ∈ departingProductsK k P m r := by
  obtain ⟨hr, hf⟩ := (mem_filter.mp f.2.property).2
  let M := P.stored (storeMemory P r.1 r.2.val)
  have hmem := terminal_memory P m keep r hr
  have hms : M.card ≤ m := by
    rw [show M = P.stored f.2.val.2 by rw [hmem], P.stored_card]
    by_contra hh
    have hraw := hr.1.1.2.2.2.2.2
    simp [raw, KcThm26.CM.MomentParams.kernelMatrix, hh] at hraw
  change _ ∈ if M.card ≤ m then productsK (k := k) (fun _ => M) else ∅
  rw [ite_eq_left hms]
  let b := f.1.1.1.val.2 / f.1.2.val
  have ha := hf.1.1.2.2.1.1
  rw [show f.1.1.1.val.2.gcd f.2.val.1.val.2 = f.1.2.val from hf.2] at ha
  have ha' := (mem_filter.mp ha).2
  let t (i : Fin k) := markAt P i.val b
  refine mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro i
    have hi : i.val ∈ P.Jp := hJ ▸ mem_range.mpr i.isLt
    have hpin := ((KcThm26.CM.factors_spec ha').1 i.val hi).1
    have hd := KcThm26.CM.factor_dvd ha' hi
    have hl := departing_line P m keep _ _ hf (t i) hpin hd hH
    change t i ∈ P.stored (storeMemory P r.1 r.2.val)
    rw [← hmem, P.stored_iff, hl]
    simp
  · have hh : b = ∏ i ∈ P.Jp, markAt P i b := (KcThm26.CM.factors_spec ha').2
    change (∏ i : Fin k, markAt P i.val b) = b
    rw [Fin.prod_univ_eq_prod_range (fun i => markAt P i b)]
    simpa only [hJ] using hh.symm

private def quotientProductsK (k : ℕ) (P : KcThm26.CM.MomentParams) (r : SplitRow P) : Finset ℕ :=
  (productsK (k := k) (fun i => insert 1 (KcThm26.CM.members P.lam P.H r.2.val i.val))).erase 1

private theorem memberCountK (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4 ≤ P.H)
    (i : ℕ) (hi : i ∈ P.Jp) : (KcThm26.CM.members P.lam P.H r.2.val i).card ≤ P.Jn := by
  let c := r.1.1.val.2
  let d := r.2.val
  obtain ⟨b, hb, hd⟩ := mem_image.mp r.2.property
  obtain ⟨hbd, hbA, _⟩ := mem_filter.mp hb
  have hbc := (Nat.mem_divisors.mp hbd).1
  have hc := KcThm26.CM.prodcard_members hH (mem_filter.mp (P.state_props r.1.1.property).2.2.2.1).2
  have hprod : d * b = c := by change _ = d at hd; rw [← hd]; exact Nat.div_mul_cancel hbc
  have hcop := (Nat.squarefree_mul_iff.mp (show Squarefree (d * b) from hprod.symm ▸ hc.1)).1
  let p := markAt P i b
  have hact := (mem_filter.mp hbA).2
  have hpr := (KcThm26.CM.factors_spec hact).1 i hi
  have hpb : p ∣ b := KcThm26.CM.factor_dvd hact hi
  have hpc : p ∈ KcThm26.CM.members P.lam P.H c i := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hpr.1, hpb.trans hbc, (P.state_props r.1.1.property).2.1⟩, hpr⟩
  have hsub : KcThm26.CM.members P.lam P.H d i ⊆ (KcThm26.CM.members P.lam P.H c i).erase p := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨Nat.primeFactors_mono (show d ∣ c from ⟨b, hprod.symm⟩)
      (P.state_props r.1.1.property).2.1 hl1, hl2⟩⟩
    rintro rfl
    exact hpr.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hl1) hpb)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hpc, (mem_powersetCard.mp (hc.2.1 i hi)).2] at hcard
  simpa using hcard

private theorem quotientProductsK_card (k : ℕ) (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4 ≤ P.H)
    (hJ : P.Jp = range k) : (quotientProductsK k P r).card ≤ (P.Jn + 1) ^ k :=
  card_erase_le.trans (productsK_card _ _ fun i => (card_insert_le ..).trans
    (Nat.add_le_add_right (memberCountK P r hH i.val (hJ ▸ mem_range.mpr i.isLt)) 1))

private theorem subset_marks_k (k : ℕ) (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4 ≤ P.H)
    (hJ : P.Jp = range k) {a e : ℕ} (ha : a ∈ P.active) (hea : e ∣ a) (hed : e ∣ r.2.val)
    (hd : r.2.val ≠ 0) (hsq : Squarefree e) (he : 1 < e) : e ∈ quotientProductsK k P r := by
  let t i := markAt P i a
  let I := (range k).filter fun i => t i ∣ e
  have hact := (mem_filter.mp ha).2
  have spec := KcThm26.CM.factors_spec hact
  have hmem (i : ℕ) (hi : i < k) : KcThm26.CM.inIntP P.lam P.H i (t i) := spec.1 _ (hJ ▸ mem_range.mpr hi)
  have hposA : 0 < a := by
    rw [spec.2]
    exact prod_pos fun i hi => (spec.1 i hi).1.pos
  have himage : I.image t = e.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      obtain ⟨hi, hie⟩ := mem_filter.mp hi
      exact Nat.mem_primeFactors.mpr ⟨(hmem i (mem_range.mp hi)).1, hie, by omega⟩
    · intro hp
      have hpa := Nat.primeFactors_mono hea hposA.ne' hp
      rw [KcThm26.CM.factors_image hH hact] at hpa
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hpa
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hJ ▸ hi, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  have hinj : Set.InjOn t (I : Set ℕ) := by
    intro i hi j hj heq
    by_contra hne
    have h1 := hmem _ (mem_range.mp (mem_filter.mp hi).1)
    have h2 := hmem _ (mem_range.mp (mem_filter.mp hj).1)
    rw [heq] at h1
    exact KcThm26.CM.ADPARAMS_inInt_disjoint (lam := P.lam) hH hne h1.2.2 h2.2.2
  let ch (i : ℕ) := if t i ∣ e then t i else 1
  have prod_eq : (∏ i : Fin k, ch i.val) = e := by
    rw [Fin.prod_univ_eq_prod_range ch]
    change (∏ i ∈ range k, if t i ∣ e then t i else 1) = e
    rw [← prod_filter]
    change (∏ i ∈ I, t i) = _
    calc (∏ i ∈ I, t i) = ∏ p ∈ I.image t, p := (prod_image (f := fun p : ℕ => p) hinj).symm
         _ = e := by rw [himage, Nat.prod_primeFactors_of_squarefree hsq]
  apply mem_erase.mpr
  refine ⟨by omega, mem_image.mpr ⟨fun i => ch i.val, Fintype.mem_piFinset.mpr ?_, prod_eq⟩⟩
  intro i
  by_cases hp : t i.val ∣ e
  · simp only [ch, ite_eq_left hp]
    exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hmem _ i.isLt).1, hp.trans hed, hd⟩, hmem _ i.isLt⟩)
  · simp [ch, hp]

private theorem mem_quotientProductsK (k : ℕ) (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Changed.LiveFork P m keep r) (hH : 4 ≤ P.H) (hD : 1 ≤ P.D)
    (hJ : P.Jp = range k) (hneq : f.1.2.val ≠ r.2.val) :
    1 < r.2.val / (r.2.val.gcd f.1.2.val) ∧ r.2.val / (r.2.val.gcd f.1.2.val) ∈ quotientProductsK k P r := by
  let d := r.2.val
  let d' := f.1.2.val
  let c := f.2.val.1.val.2
  let g := d.gcd d'
  let e := d / g
  obtain ⟨h1, h2⟩ := (mem_filter.mp f.2.property).2
  have hd1 : P.D ≤ d := by change P.D ≤ r.2.val; exact h1.2 ▸ h1.1.1.2.2.1.2.2.1
  have hd2 : d' < 2 * P.D := by change f.1.2.val < _; exact h2.2 ▸ h2.1.1.2.2.1.2.2.2.1
  have hd2' : P.D ≤ d' := by change _ ≤ f.1.2.val; exact h2.2 ▸ h2.1.1.2.2.1.2.2.1
  have hdp : 0 < d := hD.trans hd1
  have hdp' : 0 < d' := hD.trans hd2'
  have hq : g * e = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
  have hdvd : e ∣ d := ⟨g, by rw [← hq, mul_comm]⟩
  have hge : 1 < e := by
    have hep := Nat.pos_of_mul_pos_left (hq.symm ▸ hdp)
    by_contra! h
    have he : e = 1 := by omega
    rw [he, mul_one] at hq
    have hgdd : g ∣ d' := Nat.gcd_dvd_right d d'
    rw [hq] at hgdd
    obtain ⟨q, hqq⟩ := hgdd
    have hq1 : 0 < q := Nat.pos_of_mul_pos_left (hqq ▸ hdp')
    have hq2 : q < 2 := by apply Nat.lt_of_mul_lt_mul_left (a := d); rw [← hqq]; omega
    have : q = 1 := by omega
    exact hneq (by change d' = d; rwa [this, mul_one] at hqq)
  obtain ⟨_, _, _, _, _, _, ha', _⟩ := fork_arithmetic P m keep r f hH hD
  have ha := h2.1.1.2.2.1.2.1
  rw [show f.1.1.1.val.2.gcd c = d' from h2.2] at ha
  have hsq := (KcThm26.CM.prodcard_members hH (mem_filter.mp (P.state_props f.2.val.1.property).2.2.2.1).2).1
  have hcd : d ∣ c := by change r.2.val ∣ c; exact h1.2 ▸ Nat.gcd_dvd_right _ _
  have hea : e ∣ c / d' := by rw [ha']; exact dvd_mul_right ..
  exact ⟨hge, subset_marks_k k P r hH hJ ha hea hdvd hdp.ne' (hsq.squarefree_of_dvd (hdvd.trans hcd)) hge⟩

private theorem quotientProductsK_reciprocal (k : ℕ) (P : KcThm26.CM.MomentParams) (r : SplitRow P)
    (hH : 4 ≤ P.H) (hJ : P.Jp = range k) (hscale : (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1) :
    (∑ e ∈ quotientProductsK k P r, (1 : ℝ) / e) ≤ 128 * ((2 : ℝ) ^ k * P.Jn) * Real.exp (-P.firstScale) := by
  let M (i : Fin k) := KcThm26.CM.members P.lam P.H r.2.val i.val
  let T i := insert 1 (M i)
  let u := (P.Jn : ℝ) * Real.exp (-P.firstScale)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hweight (i : Fin k) : ∑ p ∈ T i, (1 : ℝ) / p ≤ 1 + u := by
    have hi : i.val ∈ P.Jp := hJ ▸ mem_range.mpr i.isLt
    have h1 : 1 ∉ M i := fun h => Nat.not_prime_one ((mem_filter.mp h).2.1)
    rw [sum_insert h1]; norm_num
    calc (∑ p ∈ M i, (p : ℝ)⁻¹) ≤ ∑ _p ∈ M i, Real.exp (-P.firstScale) := by
           apply sum_le_sum
           intro p hp
           have hmark := (mem_filter.mp hp).2
           have hlow := (Real.exp_le_exp.mpr (P.firstScale_le hi)).trans hmark.2.2.1.le
           rw [Real.exp_neg]
           exact inv_anti₀ (Real.exp_pos _) hlow
         _ = ((M i).card : ℝ) * Real.exp (-P.firstScale) := by simp
         _ ≤ u := mul_le_mul_of_nonneg_right (by exact_mod_cast memberCountK P r hH i.val hi) (Real.exp_pos _).le
  have hprod : (∑ e ∈ productsK T, (1 : ℝ) / e) ≤ (1 + u) ^ k := by
    have hh := sum_image_le_of_nonneg (s := Fintype.piFinset T) (g := fun f => ∏ i, f i)
      (f := fun n : ℕ => (1 : ℝ) / n) (by intro _ _; positivity)
    have heq : (∑ f ∈ Fintype.piFinset T, (1 : ℝ) / (∏ i, f i : ℕ)) = ∏ i, ∑ p ∈ T i, (1 : ℝ) / p := by
      rw [prod_univ_sum]; simp [one_div]
    calc (∑ e ∈ productsK T, (1 : ℝ) / e) ≤ _ := hh
         _ = _ := heq
         _ ≤ ∏ _i : Fin k, (1 + u) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun i _ => hweight i)
         _ = _ := by simp
  have h1 : 1 ∈ productsK T := mem_image.mpr ⟨fun _ => 1, Fintype.mem_piFinset.mpr (fun _ => mem_insert_self ..), by simp⟩
  have hsum := sum_erase_add (productsK T) (fun e => (1 : ℝ) / e) h1
  simp only [Nat.cast_one, div_one] at hsum
  have hh := hprod.trans (one_add_pow_le_two_pow hu hscale k)
  have h2u : ((2 : ℝ) ^ k - 1) * u ≤ 128 * (2 : ℝ) ^ k * u := by
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  change (∑ e ∈ (productsK T).erase 1, (1 : ℝ) / e) ≤ _
  linarith [show 128 * ((2 : ℝ) ^ k * (P.Jn : ℝ)) * Real.exp (-P.firstScale) = 128 * (2 : ℝ) ^ k * u by dsimp [u]; ring]

set_option maxHeartbeats 1600000 in
theorem k_gram_rows {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∃ Y0 : ℝ, ∀ (P : KcThm26.CM.MomentParams)
      (m : ℕ), 4 ≤ P.H → 4 * P.Y ≤ P.H → 1 ≤ P.D → 0 < P.s → 1 ≤ P.Y → Y0 ≤ (P.Y : ℝ) →
      P.Jp = range k → 0 ≤ P.logScale 0 → (∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)) →
      16 ≤ Real.exp (P.logScale (k - 1)) →
      (m : ℝ) ^ k * ((P.Y : ℝ) ^ (-(1 / 5) : ℝ) + ((P.Jn : ℝ) + 1) ^ k * (P.Y : ℝ) ^ (-(1 / 200) : ℝ) +
        ((2 : ℝ) ^ k * (P.Jn : ℝ)) * Real.exp (-P.firstScale)) ≤ 1 →
      ∀ r, (forkCount (splitLive P (liveStorage P m (GoldbachAppendixC.sharpSource P))) r : ℝ) ≤ A * P.Y := by
  obtain ⟨K, hK, Y0, hC4⟩ := different_shared_forks_k hk
  refine ⟨1024 + 2 ^ 40 + 128 * K, by positivity, Y0, ?_⟩
  intro P m hH hYH hD hs hY hY0 hJ h0 hsep hmark hscale r
  let keep := GoldbachAppendixC.sharpSource P
  let F := Changed.LiveFork P m keep r
  let b := r.1.1.val.2 / r.2.val
  let bp (f : F) := f.1.1.1.val.2 / f.1.2.val
  let d := r.2.val
  let dp (f : F) := f.1.2.val
  let e (f : F) := d / (d.gcd (dp f))
  let top := markAt P (k - 1)
  let diff := (univ : Finset F).filter (fun f => top (bp f) ≠ top b)
  have hy : 0 < (P.Y : ℝ) := by exact_mod_cast hY
  have hdep (f : F) : bp f ∈ departingProductsK k P m r := mem_departingProductsK k P m keep r f hH hJ
  by_cases hm : m = 0
  · have hB := departingProductsK_card k P m r
    rw [hm, zero_pow (by omega : k ≠ 0), Nat.le_zero, card_eq_zero] at hB
    have hf : IsEmpty F := ⟨fun f => by have h := hdep f; rw [hm, hB] at h; exact notMem_empty _ h⟩
    rw [← card_forks]
    change (Fintype.card F : ℝ) ≤ _
    let _ := hf
    rw [Fintype.card_eq_zero, Nat.cast_zero]; positivity
  have h1 : 1 ≤ (m : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ m from Nat.one_le_iff_ne_zero.mpr hm))
  have hsmall2 : ((2 : ℝ) ^ k * (P.Jn : ℝ)) * Real.exp (-P.firstScale) ≤ 1 := by
    apply le_trans _ hscale
    have h1n : 0 ≤ (P.Y : ℝ) ^ (-(1 / 5) : ℝ) := by positivity
    have h2n : 0 ≤ ((P.Jn : ℝ) + 1) ^ k * (P.Y : ℝ) ^ (-(1 / 200) : ℝ) := by positivity
    have h3n : 0 ≤ ((2 : ℝ) ^ k * (P.Jn : ℝ)) * Real.exp (-P.firstScale) := by positivity
    exact (le_add_of_nonneg_left (add_nonneg h1n h2n)).trans
      (le_mul_of_one_le_left (add_nonneg (add_nonneg h1n h2n) h3n) h1)
  have hsmall : (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1 := by
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ (P.Jn : ℝ) * Real.exp (-P.firstScale) := by positivity
    nlinarith
  have hn : P.Jp.Nonempty := hJ ▸ ⟨k - 1, mem_range.mpr (by omega)⟩
  have hlast : k - 1 = P.Jp.max' hn := by
    apply le_antisymm (le_max' _ _ (hJ ▸ mem_range.mpr (by omega)))
    apply max'_le
    intro j hj
    have hj' := mem_range.mp (hJ ▸ hj)
    omega
  apply fork_count_by_classes P (liveStorage P m keep) r top (departingProductsK k P m r)
    (quotientProductsK k P r) (M := (m : ℝ) ^ k) (N := ((P.Jn : ℝ) + 1) ^ k)
    (J := (2 : ℝ) ^ k * (P.Jn : ℝ)) (lam := P.firstScale) (K := K) hy hK.le (by positivity)
    (by positivity) (by positivity)
  · exact fun f _ => hdep f
  · have hx := same_prime_forks P m keep r hH hYH hY hD hs hn (k - 1) hlast hmark
    exact_mod_cast hx.trans (Nat.mul_le_mul_right P.Y (by decide : 64 ≤ 1024))
  · intro b0 _
    let S := (diff.filter fun f => bp f = b0).filter fun f => dp f = d
    change (S.card : ℝ) ≤ _
    obtain hempty | ⟨f, hf⟩ := S.eq_empty_or_nonempty
    · rw [hempty]; simp only [card_empty, Nat.cast_zero]; positivity
    have fam (x : F) (hx : x ∈ S) : dp x = d ∧ bp x = b0 :=
      ⟨(mem_filter.mp hx).2, (mem_filter.mp (mem_filter.mp hx).1).2⟩
    have ht := (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).2
    change top (bp f) ≠ top b at ht
    rw [(fam f hf).2] at ht
    exact shared_divisor_forks P m r S b0 (fun eq => ht (congrArg top eq)) fam hH hD hs hY
  · exact fun f _ hneq => (mem_quotientProductsK k P m keep r f hH hD hJ hneq).2
  · intro b0 _ e0 _
    let S := ((diff.filter fun f => bp f = b0).filter fun f => dp f ≠ d).filter fun f => e f = e0
    change (S.card : ℝ) ≤ _
    obtain hempty | ⟨f, hf⟩ := S.eq_empty_or_nonempty
    · rw [hempty]; simp only [card_empty, Nat.cast_zero]; positivity
    have fam (x : F) (hx : x ∈ S) : e x = e0 ∧ b0 = bp x :=
      ⟨(mem_filter.mp hx).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.symm⟩
    have he := (mem_quotientProductsK k P m keep r f hH hD hJ (mem_filter.mp (mem_filter.mp hf).1).2).1
    change 1 < e f at he
    rw [(fam f hf).1] at he
    have ht := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).1).2
    change top (bp f) ≠ top b at ht
    rw [← (fam f hf).2] at ht
    exact hC4 P m r S e0 b0 hH hD hs hY0 hJ h0 hsep he ht.symm fam
  · exact_mod_cast departingProductsK_card k P m r
  · exact_mod_cast quotientProductsK_card k P r hH hJ
  · exact quotientProductsK_reciprocal k P r hH hJ hsmall
  · exact hscale

theorem k_budget {k : ℕ} {Binn L Y lam J m : ℝ}
    (hBinn : 400 * (k : ℝ) + 400 ≤ Binn) (hL : 4 ≤ L)
    (hg : 3 * (2 : ℝ) ^ k ≤ L)
    (hY : L ^ Binn ≤ 4 * Y) (hlam : Binn * Real.log L ≤ lam)
    (hm0 : 0 ≤ m) (hm : m ≤ L) (hJ0 : 0 ≤ J) (hJ : J ≤ L) :
    m ^ k * (Y ^ (-(1 / 5) : ℝ) + (J + 1) ^ k * Y ^ (-(1 / 200) : ℝ) +
      ((2 : ℝ) ^ k * J) * Real.exp (-lam)) ≤ 1 := by
  have hL1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hY' : L ^ (Binn - 1) ≤ Y := by
    have h := calc 4 * L ^ (Binn - 1) ≤ L * L ^ (Binn - 1) := by gcongr
                   _ = L ^ Binn := by
                     conv_lhs => lhs; rw [← Real.rpow_one L]
                     rw [← Real.rpow_add hp]; ring_nf
    linarith only [h, hY]
  have h1 (v : ℝ) (hv : v ≤ 0) : Y ^ v ≤ L ^ ((Binn - 1) * v) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hY' hv
  have hmem : Real.exp (-lam) ≤ L ^ (-Binn) := by
    rw [Real.rpow_def_of_pos hp]
    exact Real.exp_le_exp.mpr (by linarith only [hlam])
  have hJ' : J + 1 ≤ 2 * L := by linarith
  have hmw : m ^ k ≤ L ^ (k : ℝ) := by simpa using pow_le_pow_left₀ hm0 hm k
  have hJW : (J + 1) ^ k ≤ (2 : ℝ) ^ k * L ^ (k : ℝ) := by
    calc (J + 1) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by linarith) hJ' k
         _ = (2 : ℝ) ^ k * L ^ (k : ℝ) := by rw [mul_pow, Real.rpow_natCast]
  have hYpos : 0 < Y := (Real.rpow_pos_of_pos hp (Binn - 1)).trans_le hY'
  have ha : m ^ k * Y ^ (-(1 / 5) : ℝ) ≤ (2 : ℝ) ^ k * L ^ (-(1 : ℝ)) := by
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc m ^ k * Y ^ (-(1 / 5) : ℝ)
        ≤ L ^ (k : ℝ) * L ^ ((Binn - 1) * (-(1 / 5) : ℝ)) :=
          mul_le_mul hmw (h1 _ (by norm_num)) (by positivity) (by positivity)
      _ ≤ L ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hp]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ (2 : ℝ) ^ k * L ^ (-(1 : ℝ)) := le_mul_of_one_le_left (by positivity) h2ge
  have hb : m ^ k * (J + 1) ^ k * Y ^ (-(1 / 200) : ℝ) ≤ (2 : ℝ) ^ k * L ^ (-(1 : ℝ)) := by
    calc m ^ k * (J + 1) ^ k * Y ^ (-(1 / 200) : ℝ)
        ≤ (L ^ (k : ℝ) * ((2 : ℝ) ^ k * L ^ (k : ℝ))) * L ^ ((Binn - 1) * (-(1 / 200) : ℝ)) :=
          mul_le_mul (mul_le_mul hmw hJW (by positivity) (by positivity))
            (h1 _ (by norm_num)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ k * (L ^ (k : ℝ) * L ^ (k : ℝ) * L ^ ((Binn - 1) * (-(1 / 200) : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ k * L ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
  have hc : m ^ k * ((2 : ℝ) ^ k * J) * Real.exp (-lam) ≤ (2 : ℝ) ^ k * L ^ (-(1 : ℝ)) := by
    calc m ^ k * ((2 : ℝ) ^ k * J) * Real.exp (-lam)
        ≤ L ^ (k : ℝ) * ((2 : ℝ) ^ k * L) * L ^ (-Binn) :=
          mul_le_mul (mul_le_mul hmw (mul_le_mul_of_nonneg_left hJ (by positivity)) (by positivity) (by positivity))
            hmem (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ k * (L ^ (k : ℝ) * L ^ (1 : ℝ) * L ^ (-Binn)) := by rw [Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ k * L ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
  have hz : 3 * ((2 : ℝ) ^ k * L ^ (-(1 : ℝ))) ≤ 1 := by
    rw [Real.rpow_neg_one, show 3 * ((2 : ℝ) ^ k * L⁻¹) = (3 * (2 : ℝ) ^ k) / L by ring]
    exact (div_le_one hp).mpr hg
  linarith only [ha, hb, hc, hz]

set_option maxHeartbeats 1600000 in
theorem pure_k (P : KcThm26.CM.MomentParams) (m k : ℕ) (ι : ℝ) (hι : 0 < ι) (keep : P.Space → Prop)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hk : P.k = k) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψeven : ∀ t, P.ψ (-t) = P.ψ t)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ KcThm26.CM.Vj P.lam P.H j)
    {L K : ℝ} (hL : 1 ≤ L) (hJlow : L ^ ι ≤ (P.Jn : ℝ) + 1) (hK : 0 ≤ K)
    (hcount : ∀ r, (forkCount (splitLive P (liveStorage P m keep)) r : ℝ) ≤ K * P.Y)
    (z : P.Space → P.Space → ℂ) (hz : ∀ i j, ‖z i j‖ ≤ 1) :
    let B := 90 ^ k * Real.sqrt K * L ^ (-((k : ℝ) * ι / 2))
    weightedBound P.weight (store P m keep z) B ∧ weightedBound P.weight (retrieve P m keep z) B := by
  have hVlow := KcThm26.CM.VV_lower (hJ.trans hk) hv
  let V := KcThm26.CM.VV P.lam P.H P.Jp
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hVi : 1 / V ≤ 30 ^ k := by
    apply (div_le_iff₀ hV).mpr
    dsimp [V]
    have heq : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [show (0 : ℝ) ≤ (30 : ℝ) ^ k by positivity]
  have hy : 0 < (P.Y : ℝ) := by exact_mod_cast hY
  have hS : 0 < (P.slotNumber : ℝ) := by unfold KcThm26.CM.MomentParams.slotNumber; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hslow : L ^ ((k : ℝ) * ι / 2) ≤ Real.sqrt (P.slotNumber : ℝ) := by
    rw [KcThm26.CM.MomentParams.slotNumber, hk, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc L ^ ((k : ℝ) * ι / 2) = (L ^ ι) ^ ((k : ℝ) * (1 / 2)) := by
           rw [← Real.rpow_mul hLpos.le]; congr 1; ring
         _ ≤ _ := Real.rpow_le_rpow (by positivity) hJlow (by positivity)
  have h := pure_from_forks P m keep hH hJ hD hY hη hψ hψeven hV (mul_nonneg hK hy.le) hcount z hz
  dsimp only at h ⊢
  have hb : (P.scalarFactor * 3 ^ P.k / Real.sqrt (P.Y : ℝ)) *
      (Real.sqrt (K * (P.Y : ℝ)) * Real.sqrt (P.slotNumber : ℝ)) ≤
      90 ^ k * Real.sqrt K * L ^ (-((k : ℝ) * ι / 2)) := by
    rw [Real.sqrt_mul hK, KcThm26.CM.MomentParams.scalarFactor, hk]
    change (1 / ((P.slotNumber : ℝ) * V) * 3 ^ k / _) * _ ≤ _
    have hs := Real.sq_sqrt hS.le
    have hr := Real.sqrt_pos.mpr hS
    have hyr := Real.sqrt_pos.mpr hy
    have he : (1 / ((P.slotNumber : ℝ) * V) * 3 ^ k / Real.sqrt (P.Y : ℝ)) *
        ((Real.sqrt K * Real.sqrt (P.Y : ℝ)) * Real.sqrt (P.slotNumber : ℝ)) =
        (3 ^ k * Real.sqrt K) * (1 / V) / Real.sqrt (P.slotNumber : ℝ) := by
      field_simp; rw [hs]; ring
    rw [he, Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
    refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hLpos _) hslow
    calc (3 ^ k * Real.sqrt K) * (1 / V) ≤ (3 ^ k * Real.sqrt K) * 30 ^ k :=
           mul_le_mul_of_nonneg_left hVi (by positivity)
         _ = (3 * 30) ^ k * Real.sqrt K := by rw [mul_pow]; ring
         _ = 90 ^ k * Real.sqrt K := by norm_num
  exact ⟨P.weighted_bound_mono _ h.1 hb, P.weighted_bound_mono _ h.2 hb⟩

set_option maxHeartbeats 1600000 in
theorem k_pure_contraction {k : ℕ} (hk : 1 ≤ k) {ι Binn : ℝ} (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hBinn : 400 * (k : ℝ) + 400 ≤ Binn) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
      ∀ (P : KcThm26.CM.MomentParams) (m : ℕ), 4 ≤ P.H → 4 * P.Y ≤ P.H →
      1 ≤ P.D → 0 < P.s → P.k = k → P.Jp = range k →
      (∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)) →
      L ^ Binn ≤ 4 * (P.Y : ℝ) → Binn * Real.log L ≤ P.firstScale → (m : ℝ) ≤ L →
      (P.Jn : ℝ) ≤ L ^ ι → L ^ ι ≤ (P.Jn : ℝ) + 1 →
      (∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) → (∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) →
      (∀ t, P.ψ (-t) = P.ψ t) → (∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ KcThm26.CM.Vj P.lam P.H j) →
      ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖ ≤ 1) →
        weightedBound P.weight (store P m (GoldbachAppendixC.sharpSource P) z) (C * L ^ (-((k : ℝ) * ι / 2))) ∧
        weightedBound P.weight (retrieve P m (GoldbachAppendixC.sharpSource P) z) (C * L ^ (-((k : ℝ) * ι / 2))) := by
  obtain ⟨A, hA, Y0, hrow⟩ := k_gram_rows hk
  refine ⟨90 ^ k * Real.sqrt A, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), Filter.eventually_ge_atTop Y0,
    Filter.eventually_ge_atTop (3 * (2 : ℝ) ^ k)] with L hL hY0 hg
  intro P m hH hYH hD hs hpk hJ hsep hY hlam hm hJu hJd hη hψ heven hv z hz
  have hL1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hy : L ≤ (P.Y : ℝ) := by
    have hx : 4 * L ≤ L ^ Binn := calc
      4 * L ≤ L ^ (2 : ℕ) := by nlinarith
      _ = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
      _ ≤ L ^ Binn := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith only [hY, hx]
  have hJL : (P.Jn : ℝ) ≤ L := hJu.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 hι1)
  have hscale := k_budget hBinn (by linarith : 4 ≤ L) hg hY hlam
    (Nat.cast_nonneg m) hm (Nat.cast_nonneg P.Jn) hJL
  have htop_le : P.firstScale ≤ P.logScale (k - 1) := P.firstScale_le (hJ ▸ mem_range.mpr (by omega))
  have hm0 : P.firstScale ≤ P.logScale 0 := P.firstScale_le (hJ ▸ mem_range.mpr (by omega))
  have hlog := Real.log_nonneg hL1
  have hmark : 16 ≤ Real.exp (P.logScale (k - 1)) := hL.trans ((Real.exp_log hp).symm.le.trans
    (Real.exp_le_exp.mpr (by nlinarith)))
  have hy1 : 1 ≤ P.Y := by exact_mod_cast (hL1.trans hy)
  have hrows := hrow P m hH hYH hD hs hy1 (hY0.trans hy) hJ
    (by linarith [mul_nonneg (show 0 ≤ Binn by linarith) hlog]) hsep hmark hscale
  exact pure_k P m k ι hι0 (GoldbachAppendixC.sharpSource P) hH (by rw [hpk, hJ, card_range]) hpk hD hy1
    hη hψ heven hv hL1 hJd hA.le hrows z hz

end

end GoldbachCor19
