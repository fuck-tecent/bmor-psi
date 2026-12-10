import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllAdapter
import Conjectures.Goldbach.KcTargetThm12Existence.SharedFactors

-- From StoreLabelArithmetic.
section

open scoped BigOperators
open Finset ChowlaRUON ChowlaRMC Classical

namespace KcThm26.CM.MomentParams

noncomputable section

/-- The labels of two rows incident on a common column in a store block. -/
structure StorePairLabels where
  d : ℕ
  d' : ℕ
  a : ℕ
  a' : ℕ
  b : ℕ
  b' : ℕ
  col : ℕ

namespace StorePairLabels

def g (L : StorePairLabels) := L.d.gcd L.d'
def e (L : StorePairLabels) := L.d / L.g
def e' (L : StorePairLabels) := L.d' / L.g
def s (L : StorePairLabels) := L.a.gcd L.a'

end StorePairLabels

variable (P : MomentParams)

def storePairLabels (r r' : P.StoreRow) (v : P.states) : StorePairLabels :=
  ⟨r.2.val, r'.2.val, incoming r.1.1.val v.val, incoming r'.1.1.val v.val,
    departing r.1.1.val v.val, departing r'.1.1.val v.val, v.val.2⟩

/-- The bands of a label factor. For a different-shared-part pair applied to `e`,
these are exactly the intervals where the incoming factors differ. -/
def storeChangedIndices (e : ℕ) : Finset ℕ :=
  P.Jp.filter fun i => ∃ p : ℕ, inIntP P.lam P.H i p ∧ p ∣ e

/-- Select a mark in a specified band dividing a fixed label factor. -/
def storeSelectedMark (e i : ℕ) : ℕ :=
  if h : ∃ p : ℕ, inIntP P.lam P.H i p ∧ p ∣ e then h.choose else 1

theorem storeSelectedMark_spec {e i : ℕ} (h : i ∈ P.storeChangedIndices e) :
    inIntP P.lam P.H i (P.storeSelectedMark e i) ∧ P.storeSelectedMark e i ∣ e := by
  have hm := (mem_filter.mp h).2
  simpa only [storeSelectedMark, dite_eq_left hm] using hm.choose_spec

namespace StorePairLabels

def leftFactor (L : StorePairLabels) := factors P.lam P.H P.Jp L.a
def rightFactor (L : StorePairLabels) := factors P.lam P.H P.Jp L.a'
def rightDepartureFactor (L : StorePairLabels) := factors P.lam P.H P.Jp L.b'

/-- Label equations and coprimalities (C.15), and the size restrictions (C.16). -/
structure Split (L : StorePairLabels) : Prop where
  d_eq : L.d = L.g * L.e
  d'_eq : L.d' = L.g * L.e'
  a_eq : L.a = L.e' * L.s
  a'_eq : L.a' = L.e * L.s
  col_eq : L.col = L.g * L.e * L.e' * L.s
  col_squarefree : Squarefree L.col
  g_pos : 0 < L.g
  e_one_lt : 1 < L.e
  e'_pos : 0 < L.e'
  s_pos : 0 < L.s
  e_lower : L.e < 2 * L.e'
  e_upper : L.e' < 2 * L.e
  s_upper : (L.s : ℝ) ≤ 4 * P.Y / (L.e : ℝ)
  coprime_ge : L.g.Coprime L.e
  coprime_ge' : L.g.Coprime L.e'
  coprime_gs : L.g.Coprime L.s
  coprime_ee' : L.e.Coprime L.e'
  coprime_es : L.e.Coprime L.s
  coprime_e's : L.e'.Coprime L.s
  coprime_departures : L.col.Coprime (L.b * L.b')
  a_active : L.a ∈ P.active
  a'_active : L.a' ∈ P.active
  b_active : L.b ∈ P.active
  b'_active : L.b' ∈ P.active
  changed_eq : P.storeChangedIndices L.e =
    P.Jp.filter (fun i => L.leftFactor P i ≠ L.rightFactor P i)
  e_prod : L.e = ∏ i ∈ P.storeChangedIndices L.e, L.rightFactor P i
  e'_prod : L.e' = ∏ i ∈ P.storeChangedIndices L.e, L.leftFactor P i
  s_prod : L.s = ∏ i ∈ P.Jp \ P.storeChangedIndices L.e, L.leftFactor P i

end StorePairLabels

/-- A prime divisor of either departed product cannot divide the common column.
Its line is the one recorded in the terminal memory. -/
theorem storeBlock_departure_prime {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (hH : 4 ≤ P.H) (h : P.storeBlock m n r v ≠ 0) (p : ℕ) (hp : p.Prime)
    (hpd : p ∣ departing r.1.1.val v.val) :
    ¬p ∣ v.val.2 ∧ P.atPrime n p = some (line p r.1.1.val.1) := by
  have hlive := (P.storeBlock_nonzero h).2
  have har := P.allowed_arithmetic hH v.property r.1.1.property (P.allowed_symm hlive.1)
  have hrev : incoming v.val r.1.1.val = departing r.1.1.val v.val := by
    simp [incoming, departing, divisor, Nat.gcd_comm]
  rw [hrev] at har
  have hpn : p ∈ P.primes := mem_biUnion.mpr ⟨r.1.1.val, r.1.1.property,
    Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)),
      (P.state_props r.1.1.property).2.1⟩⟩
  refine ⟨fun hpc => hp.not_dvd_one (har.2.2.1 ▸ Nat.dvd_gcd hpd hpc), ?_⟩
  rw [atPrime, dite_eq_left hpn]
  exact P.storeAllLive_departing_line hH hlive ⟨p, hpn⟩ hpd

/-- The label arithmetic of two distinct shared parts in a nonzero store block. -/
theorem storePairLabels_split {m : ℕ} {n : P.Memory} {r r' : P.StoreRow} {v : P.states}
    (hH : 4 ≤ P.H) (hdne : r.2.val ≠ r'.2.val)
    (hr : P.storeBlock m n r v ≠ 0) (hr' : P.storeBlock m n r' v ≠ 0) :
    StorePairLabels.Split P (P.storePairLabels r r' v) := by
  classical
  let L := P.storePairLabels r r' v
  let u := r.1.1.val
  let u' := r'.1.1.val
  let c := v.val
  obtain ⟨hd, hLive⟩ := P.storeBlock_nonzero hr
  obtain ⟨hd', hLive'⟩ := P.storeBlock_nonzero hr'
  change L.d = divisor u c at hd
  change L.d' = divisor u' c at hd'
  have ha := P.allowed_arithmetic hH r.1.1.property v.property hLive.1
  have ha' := P.allowed_arithmetic hH r'.1.1.property v.property hLive'.1
  have hrev := P.allowed_arithmetic hH v.property r.1.1.property (P.allowed_symm hLive.1)
  have hrev' := P.allowed_arithmetic hH v.property r'.1.1.property (P.allowed_symm hLive'.1)
  have hrev_eq (w : Vertex) : incoming c w = departing w c := by
    simp [incoming, departing, divisor, Nat.gcd_comm]
  rw [hrev_eq] at hrev hrev'
  have hcolsf : Squarefree L.col := (prodcard_members hH
    (mem_filter.mp (P.state_props v.property).2.2.2.1).2).1
  have hc : L.d * L.a = L.col := by
    rw [hd, mul_comm]
    exact ha.2.2.2.1.symm
  have hc' : L.d' * L.a' = L.col := by
    rw [hd', mul_comm]
    exact ha'.2.2.2.1.symm
  obtain ⟨hdg, hd'g, hae, ha'e, hce, hge, hge', hgs, hee', hes, he's⟩ :=
    KCSevenMinor.shared_divisor_split hcolsf hc hc'
  change L.d = L.g * L.e at hdg
  change L.d' = L.g * L.e' at hd'g
  change L.a = L.e' * L.s at hae
  change L.a' = L.e * L.s at ha'e
  change L.col = L.g * L.e * L.e' * L.s at hce
  have hdpos : 0 < L.d := Nat.pos_of_ne_zero fun h =>
    hcolsf.ne_zero (by simpa only [h, zero_mul] using hc.symm)
  have hd'pos : 0 < L.d' := Nat.pos_of_ne_zero fun h =>
    hcolsf.ne_zero (by simpa only [h, zero_mul] using hc'.symm)
  have hgpos : 0 < L.g := Nat.gcd_pos_of_pos_left _ hdpos
  have hespos : 0 < L.e := Nat.pos_of_ne_zero fun h => hdpos.ne'
    (by simpa only [h, mul_zero] using hdg)
  have he'spos : 0 < L.e' := Nat.pos_of_ne_zero fun h => hd'pos.ne'
    (by simpa only [h, mul_zero] using hd'g)
  have hspos : 0 < L.s := by
    apply Nat.pos_of_ne_zero
    intro hs
    exact hcolsf.ne_zero (by simp only [hce, hs, mul_zero])
  have hD (z : ℕ) (hz : z = divisor u c) : P.D ≤ z ∧ z < 2 * P.D := hz.symm ▸
    ⟨hLive.1.2.2.1, hLive.1.2.2.2.1⟩
  have hD' (z : ℕ) (hz : z = divisor u' c) : P.D ≤ z ∧ z < 2 * P.D := hz.symm ▸
    ⟨hLive'.1.2.2.1, hLive'.1.2.2.2.1⟩
  have heLower : L.e < 2 * L.e' := by
    apply Nat.lt_of_mul_lt_mul_left (a := L.g)
    rw [mul_left_comm, ← hdg, ← hd'g]
    have h₁ := (hD L.d hd).2
    have h₂ := (hD' L.d' hd').1
    omega
  have heUpper : L.e' < 2 * L.e := by
    apply Nat.lt_of_mul_lt_mul_left (a := L.g)
    rw [mul_left_comm, ← hd'g, ← hdg]
    have h₁ := (hD' L.d' hd').2
    have h₂ := (hD L.d hd).1
    omega
  have heOne : 1 < L.e := by
    by_contra! h
    have he1 : L.e = 1 := by omega
    have he'1 : L.e' = 1 := by omega
    apply hdne
    change L.d = L.d'
    rw [hdg, hd'g, he1, he'1]
  have haM : L.a ∈ P.active := hLive.1.2.1
  have haM' : L.a' ∈ P.active := hLive'.1.2.1
  have hbM : L.b ∈ P.active := hLive.1.1
  have hbM' : L.b' ∈ P.active := hLive'.1.1
  have hsu : (L.s : ℝ) ≤ 4 * P.Y / (L.e : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hespos : (0 : ℝ) < (L.e : ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast (ha'e ▸ (mem_Icc.mp (mem_filter.mp haM').1).2)
  have hcp : L.col.Coprime (L.b * L.b') :=
    Nat.coprime_mul_iff_right.mpr ⟨hrev.2.2.1.symm, hrev'.2.2.1.symm⟩
  let changed := P.Jp.filter fun i => L.leftFactor P i ≠ L.rightFactor P i
  have hL (i : ℕ) (hi : i ∈ P.Jp) : inIntP P.lam P.H i (L.leftFactor P i) :=
    (factors_spec ha.1).1 i hi
  have hR (i : ℕ) (hi : i ∈ P.Jp) : inIntP P.lam P.H i (L.rightFactor P i) :=
    (factors_spec ha'.1).1 i hi
  have hcross (i : ℕ) (hi : i ∈ P.Jp) (j : ℕ) (hj : j ∈ P.Jp)
      (h : L.leftFactor P i = L.rightFactor P j) : i = j := by
    by_contra hne
    exact ADPARAMS_inInt_disjoint hH hne ((h ▸ hL i hi).2.2) (hR j hj).2.2
  have hfacL : L.a = ∏ i ∈ P.Jp, L.leftFactor P i := (factors_spec ha.1).2
  have hfacR : L.a' = ∏ i ∈ P.Jp, L.rightFactor P i := (factors_spec ha'.1).2
  have hparts := KCSevenMinor.interval_product_quotients P.Jp (L.leftFactor P) (L.rightFactor P)
    (fun i hi => (hL i hi).1) (fun i hi => (hR i hi).1) hcross
  rw [← hfacL, ← hfacR] at hparts
  obtain ⟨hsprod, he'prod, heprod⟩ := hparts
  have heP : L.e = ∏ i ∈ changed, L.rightFactor P i := by
    change L.a' / L.s = _ at heprod
    rwa [ha'e, Nat.mul_div_cancel _ hspos] at heprod
  have he'P : L.e' = ∏ i ∈ changed, L.leftFactor P i := by
    change L.a / L.s = _ at he'prod
    rwa [hae, Nat.mul_div_cancel _ hspos] at he'prod
  have hI : P.storeChangedIndices L.e = changed := by
    ext i
    simp only [storeChangedIndices, changed, mem_filter]
    refine and_congr_right fun hi => ⟨?_, ?_⟩
    · rintro ⟨p, hp, hpd⟩
      rw [heP, hp.1.prime.dvd_finsetProd_iff] at hpd
      obtain ⟨j, hj, hpj⟩ := hpd
      have hjJ := (mem_filter.mp hj).1
      have hpe := (Nat.prime_dvd_prime_iff_eq hp.1 (hR j hjJ).1).mp hpj
      have hij : i = j := by
        by_contra hne
        exact ADPARAMS_inInt_disjoint hH hne (hpe ▸ hp.2.2) (hR j hjJ).2.2
      exact hij ▸ (mem_filter.mp hj).2
    · intro hne
      refine ⟨L.rightFactor P i, hR i hi, ?_⟩
      rw [heP]
      exact dvd_prod_of_mem _ (mem_filter.mpr ⟨hi, hne⟩)
  have hsc : P.Jp \ P.storeChangedIndices L.e =
      P.Jp.filter (fun i => L.leftFactor P i = L.rightFactor P i) := by
    rw [hI]
    ext i
    by_cases hi : i ∈ P.Jp <;> simp [changed, hi]
  exact ⟨hdg, hd'g, hae, ha'e, hce, hcolsf, hgpos, heOne, he'spos, hspos, heLower, heUpper, hsu,
    hge, hge', hgs, hee', hes, he's, hcp, haM, haM', hbM, hbM', hI,
    hI.symm ▸ heP, hI.symm ▸ he'P, hsc.symm ▸ hsprod⟩



end

end KcThm26.CM.MomentParams

end

-- From StoreMarkScales.
section

open scoped BigOperators
open Finset ChowlaRUON ChowlaRMC Classical

namespace KcThm26.CM.MomentParams

noncomputable section

variable (P : MomentParams)

private theorem scale_sum_le_last (t : ℕ) (h₁ : 0 ≤ P.lam 1)
    (hstep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2)) :
    6 * (∑ i ∈ range t, P.lam (i + 1)) ≤ P.lam (t + 1) := by
  induction t with
  | zero => simpa using h₁
  | succ t ih =>
    rw [sum_range_succ]
    have ht := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have htop := hstep t (Nat.lt_succ_self _)
    linarith only [ht, htop]

private theorem scale_nonneg (t : ℕ) (h₁ : 0 ≤ P.lam 1)
    (hstep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2)) (i : ℕ) (hi : i ≤ t) :
    0 ≤ P.lam (i + 1) := by
  induction i with
  | zero => exact h₁
  | succ i ih =>
    have hprev := ih (by omega)
    have hnext := hstep i (by omega)
    linarith only [hprev, hnext]

/-- The model's sanitization can only affect empty mark intervals. -/
theorem store_scale_of_mark {i p : ℕ} (hp : inIntP P.lam P.H i p) :
    sc P.lam i = P.lam (i + 1) := by
  unfold sc
  split
  · rfl
  · next hbad =>
    have hp' := hp.2.2
    simp only [sc, ite_eq_right hbad, Real.exp_zero, mul_zero] at hp'
    exact False.elim ((not_lt_of_ge hp'.2) hp'.1)

/-- Ratio seven gives the lower-band product bound used in (C.1). -/
theorem lower_store_mark_product (t : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : S ⊆ range t) (h₁ : 0 ≤ P.lam 1)
    (hstep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2))
    (hf : ∀ i ∈ S, inIntP P.lam P.H i (f i)) :
    ((∏ i ∈ S, f i : ℕ) : ℝ) ≤ Real.exp (P.lam (t + 1) / 3) := by
  have hsum : (∑ i ∈ S, P.lam (i + 1)) ≤ ∑ i ∈ range t, P.lam (i + 1) :=
    sum_le_sum_of_subset_of_nonneg hS
      (fun i hi _ => P.scale_nonneg t h₁ hstep i (Nat.le_of_lt (mem_range.mp hi)))
  have htotal := P.scale_sum_le_last t h₁ hstep
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ S, Real.exp (2 * P.lam (i + 1)) := by
      apply prod_le_prod₀ (fun i _ => Nat.cast_nonneg (f i))
      intro i hi
      simpa only [P.store_scale_of_mark (hf i hi)] using (hf i hi).2.2.2
    _ = Real.exp (2 * (∑ i ∈ S, P.lam (i + 1))) := by rw [mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hsum, htotal])

/-- The unique mark of an active product in the top band exceeds `Y^(3/4)`.
The second conclusion is the strict scale bound of (C.1). -/
theorem active_top_mark_scale (t : ℕ) (a : ℕ) (hY : 1 ≤ P.Y)
    (ht : t ∈ P.Jp) (htop : P.Jp.erase t ⊆ range t)
    (h₁ : 0 ≤ P.lam 1) (hstep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2))
    (ha : a ∈ P.active) :
    let p := factors P.lam P.H P.Jp a t
    inIntP P.lam P.H t p ∧ p ∣ a ∧ (p : ℝ) ≤ 4 * P.Y ∧
      (P.Y : ℝ) ^ (3 / 4 : ℝ) < (p : ℝ) ∧
      Real.exp (P.lam (t + 1) / 3) < (4 * (P.Y : ℝ)) ^ (1 / 3 : ℝ) := by
  let f := factors P.lam P.H P.Jp a
  let p := f t
  have ha' : IsActiveProd P.lam P.H P.Jp a := (mem_filter.mp ha).2
  have hfm (i : ℕ) (hi : i ∈ P.Jp) : inIntP P.lam P.H i (f i) := (factors_spec ha').1 i hi
  have hp := hfm t ht
  have hpd : p ∣ a := factor_dvd ha' ht
  have haI := mem_Icc.mp (mem_filter.mp ha).1
  have hap : 0 < a := lt_of_lt_of_le (zero_lt_one.trans_le hY) haI.1
  have hpUp : (p : ℝ) ≤ 4 * P.Y := by exact_mod_cast (Nat.le_of_dvd hap hpd).trans haI.2
  have htail := P.lower_store_mark_product t (P.Jp.erase t) f htop h₁ hstep
    (fun i hi => hfm i (mem_of_mem_erase hi))
  have htopExp : Real.exp (P.lam (t + 1)) < (p : ℝ) := by
    simpa only [P.store_scale_of_mark hp] using hp.2.2.1
  have hdiv : Real.exp (P.lam (t + 1) / 3) = Real.exp (P.lam (t + 1)) ^ (1 / 3 : ℝ) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have htailStrict : ((∏ i ∈ P.Jp.erase t, f i : ℕ) : ℝ) < (p : ℝ) ^ (1 / 3 : ℝ) :=
    htail.trans_lt (hdiv ▸ Real.rpow_lt_rpow (by positivity) htopExp (by norm_num))
  have haProd : (a : ℝ) = (p : ℝ) * ((∏ i ∈ P.Jp.erase t, f i : ℕ) : ℝ) := by
    exact_mod_cast ((factors_spec ha').2.trans (mul_prod_erase P.Jp f ht).symm)
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
  have hYlt : (P.Y : ℝ) < (p : ℝ) ^ (4 / 3 : ℝ) := by
    calc
      (P.Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haI.1
      _ = _ := haProd
      _ < (p : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) := mul_lt_mul_of_pos_left htailStrict hpPos
      _ = _ := by
        rw [show (p : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) =
          (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hpPos]
        congr 1
        norm_num
  have hbound : (P.Y : ℝ) ^ (3 / 4 : ℝ) < (p : ℝ) := by
    have h := Real.rpow_lt_rpow (Nat.cast_nonneg P.Y) hYlt (by norm_num : (0 : ℝ) < 3 / 4)
    simpa only [← Real.rpow_mul hpPos.le, show (4 / 3 * (3 / 4) : ℝ) = 1 by norm_num,
      Real.rpow_one] using h
  refine ⟨hp, hpd, hpUp, hbound, ?_⟩
  rw [hdiv]
  exact Real.rpow_lt_rpow (by positivity) (htopExp.trans_le hpUp) (by norm_num)

namespace StorePairLabels

/-- The selected mark of a changed band is the incoming prime of the second
row. In particular the top prime depends on `e`, even across different columns. -/
theorem selected_mark_eq_right {L : StorePairLabels} (h : Split P L)
    (hH : 4 ≤ P.H) {i : ℕ} (hi : i ∈ P.storeChangedIndices L.e) :
    P.storeSelectedMark L.e i = L.rightFactor P i := by
  let p := P.storeSelectedMark L.e i
  obtain ⟨hp, hpe⟩ := P.storeSelectedMark_spec hi
  change inIntP P.lam P.H i p at hp
  change p ∣ L.e at hpe
  have hf (j : ℕ) (hj : j ∈ P.storeChangedIndices L.e) :
      inIntP P.lam P.H j (L.rightFactor P j) :=
    (factors_spec (mem_filter.mp h.a'_active).2).1 j (mem_filter.mp hj).1
  rw [h.e_prod, hp.1.prime.dvd_finsetProd_iff] at hpe
  obtain ⟨j, hj, hpj⟩ := hpe
  have heq := (Nat.prime_dvd_prime_iff_eq hp.1 (hf j hj).1).mp hpj
  have hij : i = j := by
    by_contra hne
    exact ADPARAMS_inInt_disjoint hH hne (heq ▸ hp.2.2) (hf j hj).2.2
  simpa only [← hij] using heq

/-- The two relative cofactors are lower-band products when the top band
is unchanged. -/
theorem lower_products_of_top_unchanged {L : StorePairLabels} (h : Split P L)
    (t : ℕ) (ht : t ∈ P.Jp) (htop : P.Jp.erase t ⊆ range t)
    (hY : 1 ≤ P.Y) (h₁ : 0 ≤ P.lam 1)
    (hstep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2))
    (hnot : t ∉ P.storeChangedIndices L.e) :
    (L.e : ℝ) < (4 * (P.Y : ℝ)) ^ (1 / 3 : ℝ) ∧
      (L.e' : ℝ) < (4 * (P.Y : ℝ)) ^ (1 / 3 : ℝ) := by
  have hI : P.storeChangedIndices L.e ⊆ range t := fun i hi => htop
    (mem_erase.mpr ⟨fun hz => hnot (hz ▸ hi), (mem_filter.mp hi).1⟩)
  have htop' := (P.active_top_mark_scale t L.a hY ht htop h₁ hstep h.a_active).2.2.2.2
  constructor
  · rw [h.e_prod]
    exact (P.lower_store_mark_product t _ (L.rightFactor P) hI h₁ hstep
      (fun i hi => (factors_spec (mem_filter.mp h.a'_active).2).1 i (mem_filter.mp hi).1)).trans_lt htop'
  · rw [h.e'_prod]
    exact (P.lower_store_mark_product t _ (L.leftFactor P) hI h₁ hstep
      (fun i hi => (factors_spec (mem_filter.mp h.a_active).2).1 i (mem_filter.mp hi).1)).trans_lt htop'


theorem Split.e_dvd_left {L : StorePairLabels} (h : Split P L) : L.e ∣ L.d := by
  rw [h.d_eq]
  exact dvd_mul_left _ _

/-- The arithmetic of (C.29) and the ensuing squarefree modulus
`Q = e * p'`. The choices of both primes depend only on `e,b'`. -/
structure ChangedTop (L : StorePairLabels) (t : ℕ) : Prop where
  pe_mark : inIntP P.lam P.H t (P.storeSelectedMark L.e t)
  p'_mark : inIntP P.lam P.H t (L.rightDepartureFactor P t)
  pe_divides_e : P.storeSelectedMark L.e t ∣ L.e
  p'_divides_b' : L.rightDepartureFactor P t ∣ L.b'
  pe_not_divides_b' : ¬ P.storeSelectedMark L.e t ∣ L.b'
  p'_not_divides_col : ¬ L.rightDepartureFactor P t ∣ L.col
  p'_not_divides_e : ¬ L.rightDepartureFactor P t ∣ L.e
  pe_large : (P.Y : ℝ) ^ (3 / 4 : ℝ) < (P.storeSelectedMark L.e t : ℝ)
  p'_large : (P.Y : ℝ) ^ (3 / 4 : ℝ) < (L.rightDepartureFactor P t : ℝ)
  e_large : (P.Y : ℝ) ^ (3 / 4 : ℝ) < (L.e : ℝ)
  e_upper : (L.e : ℝ) ≤ 4 * P.Y
  p'_upper : (L.rightDepartureFactor P t : ℝ) ≤ 4 * P.Y
  s_upper : (L.s : ℝ) < 4 * (P.Y : ℝ) ^ (1 / 4 : ℝ)
  modulus_squarefree : Squarefree (L.e * L.rightDepartureFactor P t)
  modulus_lower : (P.Y : ℝ) ^ (3 / 2 : ℝ) < ((L.e * L.rightDepartureFactor P t : ℕ) : ℝ)
  modulus_upper : ((L.e * L.rightDepartureFactor P t : ℕ) : ℝ) ≤ 16 * (P.Y : ℝ) ^ (2 : ℝ)

/-- Derive (C.29) for a real store-block pair when its highest mark band differs. -/
theorem changed_top {L : StorePairLabels} (h : Split P L)
    (hH : 4 ≤ P.H) (t : ℕ) (htop : P.Jp.erase t ⊆ range t) (hY : 1 ≤ P.Y)
    (h₁ : 0 ≤ P.lam 1) (hstep : ∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2))
    (ht : t ∈ P.storeChangedIndices L.e) : ChangedTop P L t := by
  have htJ := (mem_filter.mp ht).1
  let pe := P.storeSelectedMark L.e t
  let p' := L.rightDepartureFactor P t
  obtain ⟨hpe, hpe_d⟩ := P.storeSelectedMark_spec ht
  obtain ⟨hp', hp'd, hp'Up, hp'Lg, _⟩ :=
    P.active_top_mark_scale t L.b' hY htJ htop h₁ hstep h.b'_active
  obtain ⟨_, _, _, heLg', _⟩ :=
    P.active_top_mark_scale t L.a' hY htJ htop h₁ hstep h.a'_active
  have hpeLg : (P.Y : ℝ) ^ (3 / 4 : ℝ) < (pe : ℝ) := by
    rw [show pe = L.rightFactor P t from selected_mark_eq_right P h hH ht]
    exact heLg'
  have hePos : 0 < L.e := zero_lt_one.trans h.e_one_lt
  have heLg : (P.Y : ℝ) ^ (3 / 4 : ℝ) < (L.e : ℝ) :=
    hpeLg.trans_le (by exact_mod_cast Nat.le_of_dvd hePos hpe_d)
  have heCol : L.e ∣ L.col := by
    refine ⟨L.g * L.e' * L.s, ?_⟩
    rw [h.col_eq]
    ac_rfl
  have hcop := (Nat.coprime_mul_iff_right.mp h.coprime_departures).2
  have hpe_nd : ¬ pe ∣ L.b' := (hpe.1.coprime_iff_not_dvd).mp
    (Nat.Coprime.of_dvd_left (hpe_d.trans heCol) hcop)
  have hp'_nd : ¬ p' ∣ L.col := (hp'.1.coprime_iff_not_dvd).mp
    (Nat.Coprime.of_dvd_left hp'd hcop.symm)
  have hp'_nde : ¬ p' ∣ L.e := fun hp'e => hp'_nd (hp'e.trans heCol)
  have heUp : (L.e : ℝ) ≤ 4 * P.Y := by
    have hLe : L.e ≤ L.a' := by
      rw [h.a'_eq]
      exact Nat.le_mul_of_pos_right _ h.s_pos
    exact_mod_cast hLe.trans (mem_Icc.mp (mem_filter.mp h.a'_active).1).2
  have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast zero_lt_one.trans_le hY
  have hsUp : (L.s : ℝ) < 4 * (P.Y : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ 4 * P.Y / (L.e : ℝ) := h.s_upper
      _ < 4 * P.Y / (P.Y : ℝ) ^ (3 / 4 : ℝ) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) heLg
      _ = _ := by
        rw [show 4 * P.Y / (P.Y : ℝ) ^ (3 / 4 : ℝ) =
          4 * ((P.Y : ℝ) ^ (1 : ℝ) / (P.Y : ℝ) ^ (3 / 4 : ℝ)) by
          rw [Real.rpow_one, mul_div_assoc], ← Real.rpow_sub hYpos]
        congr 1
        norm_num
  have hQsq : Squarefree (L.e * p') := Nat.squarefree_mul_iff.mpr
    ⟨(hp'.1.coprime_iff_not_dvd.mpr hp'_nde).symm,
      h.col_squarefree.squarefree_of_dvd heCol, hp'.1.squarefree⟩
  have hQlo : (P.Y : ℝ) ^ (3 / 2 : ℝ) < ((L.e * p' : ℕ) : ℝ) := by
    rw [Nat.cast_mul, show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num, Real.rpow_add hYpos]
    exact mul_lt_mul heLg hp'Lg.le (by positivity) (Nat.cast_nonneg _)
  have hQup : ((L.e * p' : ℕ) : ℝ) ≤ 16 * (P.Y : ℝ) ^ (2 : ℝ) := by
    rw [Nat.cast_mul]
    calc
      (L.e : ℝ) * (p' : ℝ) ≤ (4 * (P.Y : ℝ)) * (4 * (P.Y : ℝ)) :=
        mul_le_mul heUp hp'Up (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  exact ⟨hpe, hp', hpe_d, hp'd, hpe_nd, hp'_nd, hp'_nde, hpeLg, hp'Lg, heLg,
    heUp, hp'Up, hsUp, hQsq, hQlo, hQup⟩

end StorePairLabels


end

end KcThm26.CM.MomentParams

end
