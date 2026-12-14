import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers

import Conjectures.Goldbach.ChowlaReflectedTypeICancellation



/-!
# The unit-factor part of the sparse quotient density sum

The sparse quotient density estimate also works with the restriction
`m / d = 1`, because the cancellation is in the outer marked weight.
CRT uniqueness makes the density kernel independent of the root. After
expanding the row cardinality and regrouping the outer sum, the marked
Vaughan weight is a sum over three factors. The last factor is estimated
by the progression bound in `ChowlaReflectedTypeIProof.ap_moebius_coprime_bound`.
The discarded pairs with a large common divisor are bounded by counting
multiples of the divisors of the fixed source.
-/

open Finset
namespace AquilaUnitFactor

private theorem sum_factor (Q : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ v ∈ q.divisors, f v (q/v)) =
      ∑ v ∈ Icc 1 Q, ∑ e ∈ Icc 1 (Q/v), f v e := by
  rw [sum_sigma' (Icc 1 Q) Nat.divisors, sum_sigma' (Icc 1 Q) (fun v => Icc 1 (Q/v))]
  let i : (Sigma fun _ : ℕ => ℕ) → (Sigma fun _ : ℕ => ℕ) := fun p => ⟨p.2, p.1/p.2⟩
  let j : (Sigma fun _ : ℕ => ℕ) → (Sigma fun _ : ℕ => ℕ) := fun p => ⟨p.1*p.2, p.1⟩
  refine sum_nbij' (s := (Icc 1 Q).sigma Nat.divisors)
    (t := (Icc 1 Q).sigma (fun v => Icc 1 (Q/v)))
    (f := fun p => f p.2 (p.1/p.2)) (g := fun p => f p.1 p.2) i j ?_ ?_ ?_ ?_ ?_
  · intro ⟨q,v⟩ h
    obtain ⟨hqv,hv⟩ := mem_sigma.mp h
    obtain ⟨hq,hQ⟩ := mem_Icc.mp hqv
    have hd := Nat.dvd_of_mem_divisors hv
    have hvp := Nat.pos_of_mem_divisors hv
    have hvq := Nat.le_of_dvd hq hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hvp,hvq.trans hQ⟩,
      mem_Icc.mpr ⟨Nat.div_pos hvq hvp, Nat.div_le_div_right hQ⟩⟩
  · intro ⟨v,e⟩ h
    obtain ⟨hv,he⟩ := mem_sigma.mp h
    obtain ⟨hvp,_⟩ := mem_Icc.mp hv
    obtain ⟨hep,heQ⟩ := mem_Icc.mp he
    have hpos : 0 < v*e := Nat.mul_pos hvp hep
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, ?_⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hpos.ne'⟩⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hvp).mp heQ
  · intro ⟨q,v⟩ h
    rcases mem_sigma.mp h with ⟨_,hv⟩
    change (⟨v*(q/v),v⟩ : (Sigma fun _ : ℕ => ℕ)) = ⟨q,v⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)]
  · intro ⟨v,e⟩ h
    have hv := (mem_Icc.mp (mem_sigma.mp h).1).1
    change (⟨v,v*e/v⟩ : (Sigma fun _ : ℕ => ℕ)) = ⟨v,e⟩
    rw [Nat.mul_div_cancel_left _ hv]
  · intros
    rfl

private theorem sum_three_factors (Q : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ v ∈ q.divisors, ∑ d ∈ (q/v).divisors, f v d ((q/v)/d)) =
      ∑ v ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/v), ∑ e ∈ Icc 1 (Q/(v*d)), f v d e := by
  rw [sum_factor Q (fun v b => ∑ d ∈ b.divisors, f v d (b/d))]
  apply sum_congr rfl
  intro v _
  rw [sum_factor (Q/v) (f v)]
  simp_rw [Nat.div_div_eq_div_mul]

private theorem filter_interval (B : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x y z : ℕ, x ≤ y → y ≤ z → P x → P z → P y) :
    ∃ L H : ℕ, 1 ≤ L ∧ H ≤ B ∧ (Icc 1 B).filter P = Icc L H := by
  let S := (Icc 1 B).filter P
  by_cases hs : S.Nonempty
  · refine ⟨S.min' hs, S.max' hs, ?_, ?_, ?_⟩
    · exact (mem_Icc.mp (mem_filter.mp (min'_mem _ _)).1).1
    · exact (mem_Icc.mp (mem_filter.mp (max'_mem _ _)).1).2
    · ext y
      constructor
      · intro hy
        exact mem_Icc.mpr ⟨min'_le _ _ hy, le_max' _ _ hy⟩
      · intro hy
        obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
        obtain ⟨hL,hPL⟩ := mem_filter.mp (min'_mem S hs)
        obtain ⟨hH,hPH⟩ := mem_filter.mp (max'_mem S hs)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hL).1.trans hy1,
          hy2.trans (mem_Icc.mp hH).2⟩, h _ _ _ hy1 hy2 hPL hPH⟩
  · exact ⟨1,0,le_rfl,Nat.zero_le _,by
      rw [show (Icc 1 B).filter P = ∅ from not_nonempty_iff_eq_empty.mp hs]
      simp⟩

private theorem prefix_interval (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (L H : ℕ) (hL : 1 ≤ L) (hle : L ≤ H) :
    (∑ n ∈ (Icc L H).filter P, f n) =
      (∑ n ∈ (Icc 1 H).filter P, f n) - ∑ n ∈ (Icc 1 (L-1)).filter P, f n := by
  have hset : (Icc 1 H).filter P = (Icc L H).filter P ∪ (Icc 1 (L-1)).filter P := by
    ext n
    simp only [mem_filter, mem_Icc, mem_union]
    by_cases hp : P n <;> simp [hp] <;> omega
  rw [hset, sum_union, add_sub_cancel_right]
  rw [disjoint_left]
  intro n hn hm
  have h1 := (mem_Icc.mp (mem_filter.mp hn).1).1
  have h2 := (mem_Icc.mp (mem_filter.mp hm).1).2
  omega

private theorem split_residues (g L H : ℕ) (hg : 0 < g) (P : ℕ → Prop) [DecidablePred P]
    (res : ℕ → Prop) [DecidablePred res] (f : ℕ → ℝ) :
    (∑ e ∈ (Icc L H).filter (fun e => P e ∧ res (e % g)), f e) =
      ∑ b ∈ (range g).filter res,
        ∑ e ∈ (Icc L H).filter (fun e => P e ∧ e % g = b), f e := by
  let S := (Icc L H).filter (fun e => P e ∧ res (e % g))
  rw [← sum_fiberwise_of_maps_to (g := fun e => e % g) (s := S)
    (t := (range g).filter res) (fun e he => mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hg), (mem_filter.mp he).2.2⟩) f]
  apply sum_congr rfl
  intro b hb
  apply sum_congr _ (fun _ _ => rfl)
  ext e
  have hb' := (mem_filter.mp hb).2
  simp only [S, mem_filter]
  constructor
  · rintro ⟨⟨he,hp,_⟩,hmod⟩
    exact ⟨he,hp,hmod⟩
  · rintro ⟨he,hp,hmod⟩
    exact ⟨⟨he,hp,by rwa [hmod]⟩,hmod⟩


private noncomputable def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n

private lemma abs_mu (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem mobius_on_interval (C : ℝ) (hC : 1 ≤ C)
    (hAP : ∀ (g E a B : ℕ), 1 ≤ g → 1 ≤ E →
      |∑ e ∈ (Icc 1 B).filter (fun e => e % g = a % g ∧ e.Coprime E), mu e| ≤
        C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000))
    (g E B : ℕ) (hg : 0 < g) (hE : 0 < E) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x y z : ℕ, x ≤ y → y ≤ z → P x → P z → P y)
    (res : ℕ → Prop) [DecidablePred res] :
    |∑ e ∈ (Icc 1 B).filter (fun e => (P e ∧ e.Coprime E) ∧ res (e % g)), mu e| ≤
      (g:ℝ) * (2*C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000)) := by
  classical
  obtain ⟨L,H,hL,hH,he⟩ := filter_interval B P hP
  have he' : (Icc 1 B).filter (fun e => (P e ∧ e.Coprime E) ∧ res (e % g)) =
      (Icc L H).filter (fun e => e.Coprime E ∧ res (e % g)) := by
    rw [← he]
    ext j
    simp only [mem_filter, and_assoc]
  rw [he', split_residues g L H hg]
  let D := C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hprefix (b : ℕ) (hb : b < g) (F : ℕ) (hF : F ≤ B) :
      |∑ e ∈ (Icc 1 F).filter (fun e => e.Coprime E ∧ e % g = b), mu e| ≤ D := by
    have h := hAP g E b F hg hE
    have heq : (Icc 1 F).filter (fun e => e % g = b % g ∧ e.Coprime E) =
        (Icc 1 F).filter (fun e => e.Coprime E ∧ e % g=b) := by
      ext e
      simp only [mem_filter, Nat.mod_eq_of_lt hb]
      tauto
    rw [heq] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact add_le_add_left (show (F:ℝ) ≤ B by exact_mod_cast hF) 1
  have hinner (b : ℕ) (hb : b ∈ (range g).filter res) :
      |∑ e ∈ (Icc L H).filter (fun e => e.Coprime E ∧ e % g = b), mu e| ≤ 2*D := by
    by_cases hl : L ≤ H
    · rw [prefix_interval mu _ L H hL hl]
      have hb' := mem_range.mp (mem_filter.mp hb).1
      have hlow : L-1 ≤ B := by omega
      exact (abs_sub _ _).trans ((add_le_add (hprefix b hb' H hH)
        (hprefix b hb' (L-1) hlow)).trans_eq (by ring))
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hl), filter_empty, sum_empty, abs_zero]
      positivity
  calc
    _ ≤ ∑ b ∈ (range g).filter res, |∑ e ∈ (Icc L H).filter (fun e => e.Coprime E ∧ e % g = b), mu e| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ (range g).filter res, 2*D := sum_le_sum hinner
    _ = (((range g).filter res).card:ℝ)*(2*D) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (g:ℝ)*(2*D) := by
      have h := card_filter_le (range g) res
      rw [card_range] at h
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = _ := by dsimp [D]; ring


private lemma reciprocal_sum (Q N : ℕ) (hQ : Q ≤ N) (_hN : 1 ≤ N) :
    (∑ v ∈ Icc 1 Q, (v:ℝ)⁻¹) ≤ 1 + Real.log (N:ℝ) := by
  have hm : (∑ v ∈ Icc 1 Q, (v:ℝ)⁻¹) ≤ ∑ v ∈ Icc 1 N, (v:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _ => by positivity)
  refine hm.trans ?_
  rw [← show (harmonic N:ℝ) = ∑ v ∈ Icc 1 N, (v:ℝ)⁻¹ by simp [harmonic_eq_sum_Icc]]
  exact harmonic_le_one_add_log N

private noncomputable def marked (N h U V W M r q : ℕ) : ℝ := by
  classical
  exact ∑ v ∈ q.divisors, ∑ d ∈ (q/v).divisors,
    if (V ≤ v ∧ v ≤ W ∧ v.Coprime N ∧ M < (q/v)*r) ∧
      (U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
        (N:ℝ)^(47/100 : ℝ) < ((v*d:ℕ):ℝ))
    then mu d * mu ((q/v)/d) else 0

private lemma abs_marked (N h U V W M r q : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hτ : ∀ n, n ≤ q → (n.divisors.card:ℝ) ≤ B) :
    |marked N h U V W M r q| ≤ B^2 := by
  classical
  unfold marked
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v ∈ q.divisors, B := by
      apply sum_le_sum
      intro v _
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _d ∈ (q/v).divisors, (1:ℝ) := by
          apply sum_le_sum
          intro d _
          split_ifs
          · rw [abs_mul]
            have h₁ := abs_mu d
            have h₂ := abs_mu ((q/v)/d)
            exact (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          · simp
        _ = ((q/v).divisors.card:ℝ) := by simp
        _ ≤ B := hτ _ (Nat.div_le_self _ _)
    _ = (q.divisors.card:ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ B^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hτ q le_rfl) hB

private theorem marked_expansion (N h U V W M r Q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ q ∈ (Icc 1 Q).filter P, marked N h U V W M r q) =
      ∑ v ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/v),
        if (V ≤ v ∧ v ≤ W ∧ v.Coprime N) ∧
           (U < d ∧ d.Coprime h ∧ (N:ℝ)^(47/100:ℝ) < ((v*d:ℕ):ℝ))
        then mu d * ∑ e ∈ (Icc 1 (Q/(v*d))).filter
          (fun e => U < e ∧ M < d*e*r ∧ e.Coprime h ∧ P (v*d*e)), mu e
        else 0 := by
  classical
  rw [sum_filter]
  let f : ℕ → ℕ → ℕ → ℝ := fun v d e =>
    if P (v*d*e) ∧ ((V ≤ v ∧ v ≤ W ∧ v.Coprime N ∧ M < d*e*r) ∧
      (U < d ∧ U < e ∧ d.Coprime h ∧ e.Coprime h ∧
        (N:ℝ)^(47/100:ℝ) < ((v*d:ℕ):ℝ))) then mu d * mu e else 0
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ v ∈ q.divisors, ∑ d ∈ (q/v).divisors, f v d ((q/v)/d) := by
      apply sum_congr rfl
      intro q _
      unfold marked
      split_ifs with hP
      · apply sum_congr rfl
        intro v hv
        apply sum_congr rfl
        intro d hd
        have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have hvq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)
        unfold f
        simp only [mul_assoc, heq, hvq, hP, true_and]
      · symm
        apply sum_eq_zero
        intro v hv
        apply sum_eq_zero
        intro d hd
        have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have hvq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)
        simp [f, mul_assoc, heq, hvq, hP]
    _ = ∑ v ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/v), ∑ e ∈ Icc 1 (Q/(v*d)), f v d e :=
      sum_three_factors Q f
    _ = _ := by
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro d _
      split_ifs with hvd
      · rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro e _
        rw [mul_ite, mul_zero]
        congr 1
        simp only [f]
        have heq : (P (v*d*e) ∧ ((V ≤ v ∧ v ≤ W ∧ v.Coprime N ∧ M < d*e*r) ∧
            (U < d ∧ U < e ∧ d.Coprime h ∧ e.Coprime h ∧
              (N:ℝ)^(47/100:ℝ) < ((v*d:ℕ):ℝ)))) ↔
            (U < e ∧ M < d*e*r ∧ e.Coprime h ∧ P (v*d*e)) := by tauto
        simpa only [heq]
      · apply sum_eq_zero
        intro e _
        unfold f
        split_ifs
        · tauto
        · rfl

private theorem marked_from_cofactors (N h U V W M r Q : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (D : ℝ) (hD : 0 ≤ D) (hQ : Q ≤ N) (hN : 1 ≤ N)
    (hb : ∀ v ∈ Icc 1 Q, ∀ d ∈ Icc 1 (Q/v),
      (V ≤ v ∧ v ≤ W ∧ v.Coprime N) →
      (U < d ∧ d.Coprime h ∧ (N:ℝ)^(47/100:ℝ) < ((v*d:ℕ):ℝ)) →
      |∑ e ∈ (Icc 1 (Q/(v*d))).filter
        (fun e => U < e ∧ M < d*e*r ∧ e.Coprime h ∧ P (v*d*e)), mu e| ≤ D*(Q/(v*d):ℕ)) :
    |∑ q ∈ (Icc 1 Q).filter P, marked N h U V W M r q| ≤
      D*(Q:ℝ)*(1+Real.log (N:ℝ))^2 := by
  classical
  rw [marked_expansion]
  have hlog : 0 ≤ 1+Real.log (N:ℝ) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
    linarith
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v ∈ Icc 1 Q, D*(Q:ℝ)*(v:ℝ)⁻¹*(1+Real.log (N:ℝ)) := by
      apply sum_le_sum
      intro v hv
      have hvR : 0 < (v:ℝ) := by exact_mod_cast (mem_Icc.mp hv).1
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ d ∈ Icc 1 (Q/v), D*(Q:ℝ)*(v:ℝ)⁻¹*(d:ℝ)⁻¹ := by
          apply sum_le_sum
          intro d hd
          have hdR : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
          split_ifs with h
          · rw [abs_mul]
            have hc : ((Q/(v*d):ℕ):ℝ) ≤ (Q:ℝ)/(v*d:ℕ) := by
              apply (le_div_iff₀ (show 0 < ((v*d:ℕ):ℝ) by push_cast; positivity)).mpr
              exact_mod_cast Nat.div_mul_le_self Q (v*d)
            calc
              _ ≤ 1*(D*(Q/(v*d):ℕ)) := mul_le_mul (abs_mu d) (hb v hv d hd h.1 h.2)
                (abs_nonneg _) zero_le_one
              _ ≤ D*((Q:ℝ)/((v*d:ℕ):ℝ)) := by rw [one_mul]; gcongr
              _ = _ := by push_cast; rw [div_eq_mul_inv, mul_inv_rev]; ring
          · rw [abs_zero]; positivity
        _ = D*(Q:ℝ)*(v:ℝ)⁻¹*(∑ d ∈ Icc 1 (Q/v), (d:ℝ)⁻¹) := by rw [mul_sum]
        _ ≤ _ := by gcongr; exact reciprocal_sum _ N ((Nat.div_le_self _ _).trans hQ) hN
    _ = D*(Q:ℝ)*(1+Real.log (N:ℝ))*(∑ v ∈ Icc 1 Q, (v:ℝ)⁻¹) := by
      rw [mul_sum]; apply sum_congr rfl; intro v _; ring
    _ ≤ D*(Q:ℝ)*(1+Real.log (N:ℝ))*(1+Real.log (N:ℝ)) := by
      gcongr; exact reciprocal_sum _ N hQ hN
    _ = _ := by ring


private theorem cofactor_budget {N g E B : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hN : 1 ≤ N) (hg : 0 < g) (hE : 0 < E)
    (hgN : (g:ℝ) ≤ (N:ℝ)^(1/20000:ℝ))
    (hEN : (E:ℝ) ≤ (N:ℝ)^(21/10:ℝ))
    (hB : (N:ℝ)^(1/100:ℝ) ≤ B) :
    (g:ℝ) * (2*C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000)) ≤
      8*C*(N:ℝ)^(-(1/5000:ℝ))*(B:ℝ) := by
  let n := (N:ℝ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hb : 1 ≤ (B:ℝ) := (Real.one_le_rpow hn (by norm_num)).trans hB
  have hb0 : 0 < (B:ℝ) := lt_of_lt_of_le zero_lt_one hb
  have hGE : 2*(g:ℝ)*(E:ℝ) ≤ 2*n^(2.101:ℝ) := calc
    _ ≤ 2*n^(1/20000:ℝ)*n^(21/10:ℝ) := by gcongr
    _ = 2*n^(1/20000+21/10:ℝ) := by rw [mul_assoc, ← Real.rpow_add hn0]
    _ ≤ _ := by gcongr <;> norm_num
  have hAP : (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) ≤ 2*n^(0.002101:ℝ) := calc
    _ ≤ (2*n^(2.101:ℝ))^(1/1000:ℝ) := Real.rpow_le_rpow (by positivity) hGE (by norm_num)
    _ = (2:ℝ)^(1/1000:ℝ)*n^(0.002101:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
      norm_num
    _ ≤ _ := by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show (1/1000:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hBE : ((B:ℝ)+1)^((3:ℝ)/4+1/1000) ≤ 2*(B:ℝ)^(0.76:ℝ) := calc
    _ ≤ (2*(B:ℝ))^(0.76:ℝ) := by
      apply (Real.rpow_le_rpow (by positivity) (show (B:ℝ)+1 ≤ 2*B by linarith)
        (show 0 ≤ (3:ℝ)/4+1/1000 by norm_num)).trans
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (2:ℝ)^(0.76:ℝ)*(B:ℝ)^(0.76:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show (0.76:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hlow : n^(0.002351:ℝ) ≤ (B:ℝ)^(0.24:ℝ) := calc
    _ ≤ n^(0.0024:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = (n^(1/100:ℝ))^(0.24:ℝ) := by rw [← Real.rpow_mul hn0.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hB (by norm_num)
  have hx : n^(0.002151:ℝ)*(B:ℝ)^(0.76:ℝ) ≤ n^(-(1/5000:ℝ))*(B:ℝ) := calc
    _ = n^(-(1/5000:ℝ)) * (n^(0.002351:ℝ)*(B:ℝ)^(0.76:ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add hn0]; norm_num
    _ ≤ n^(-(1/5000:ℝ)) * ((B:ℝ)^(0.24:ℝ)*(B:ℝ)^(0.76:ℝ)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hb0]; norm_num
  calc
    _ ≤ n^(1/20000:ℝ) * (2*C * (2*n^(0.002101:ℝ)) * (2*(B:ℝ)^(0.76:ℝ))) := by
      gcongr
    _ = 8*C*(n^(0.002151:ℝ)*(B:ℝ)^(0.76:ℝ)) := by
      rw [show n^(0.002151:ℝ) = n^(1/20000:ℝ)*n^(0.002101:ℝ) by
        rw [← Real.rpow_add hn0]; norm_num]
      ring
    _ ≤ _ := by rw [mul_assoc (8*C)]; gcongr

private theorem cofactor_sum (C : ℝ) (hC : 1 ≤ C)
    (hAP : ∀ (g E a B : ℕ), 1 ≤ g → 1 ≤ E →
      |∑ e ∈ (Icc 1 B).filter (fun e => e % g = a % g ∧ e.Coprime E), mu e| ≤
        C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000))
    (N U v d M r g t E h B : ℕ) (hN : 1 ≤ N) (hg : 0 < g) (hE : 0 < E)
    (hh : 0 < h) (hU : U = ⌊(N:ℝ)^(1/100:ℝ)⌋₊)
    (hgN : (g:ℝ) ≤ (N:ℝ)^(1/20000:ℝ))
    (hEN : ((E*h:ℕ):ℝ) ≤ (N:ℝ)^(21/10:ℝ))
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x y z : ℕ, x ≤ y → y ≤ z → P x → P z → P y) :
    |∑ e ∈ (Icc 1 B).filter (fun e => U < e ∧ M < d*e*r ∧ e.Coprime h ∧
      (P (v*d*e) ∧ (v*d*e).Coprime E ∧ (v*d*e) % g = t % g)), mu e| ≤
      (8*C*(N:ℝ)^(-(1/5000:ℝ)))*(B:ℝ) := by
  classical
  let Q := fun e : ℕ => U < e ∧ M < d*e*r ∧ P (v*d*e)
  let res := fun b : ℕ => (v*d*b) % g = t % g
  by_cases hBU : B ≤ U
  · have hempty : (Icc 1 B).filter (fun e => U < e ∧ M < d*e*r ∧ e.Coprime h ∧
        (P (v*d*e) ∧ (v*d*e).Coprime E ∧ (v*d*e) % g = t % g)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he he'
      have := (mem_Icc.mp he).2
      omega
    rw [hempty, sum_empty, abs_zero]
    positivity
  by_cases hc : (v*d).Coprime E
  · have hrewrite : (Icc 1 B).filter (fun e => U < e ∧ M < d*e*r ∧ e.Coprime h ∧
        (P (v*d*e) ∧ (v*d*e).Coprime E ∧ (v*d*e) % g = t % g)) =
        (Icc 1 B).filter (fun e => (Q e ∧ e.Coprime (E*h)) ∧ res (e % g)) := by
      ext e
      have hm : (v*d*(e % g)) % g = (v*d*e) % g := by
        rw [Nat.mul_mod (v*d) (e % g), Nat.mod_mod, ← Nat.mul_mod]
      have hc' := Nat.coprime_mul_iff_left.mp hc
      simp only [Q,res,mem_filter,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hc'.1,hc'.2,true_and,hm]
      tauto
    rw [hrewrite]
    have hp : ∀ x y z : ℕ, x ≤ y → y ≤ z → Q x → Q z → Q y := by
      intro x y z hxy hyz hx hz
      exact ⟨hx.1.trans_le hxy, hx.2.1.trans_le (by gcongr),
        hP _ _ _ (Nat.mul_le_mul_left _ hxy) (Nat.mul_le_mul_left _ hyz) hx.2.2 hz.2.2⟩
    have hNB : (N:ℝ)^(1/100:ℝ) ≤ B := by
      apply le_of_lt
      exact (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg N) _)).mp (hU ▸ lt_of_not_ge hBU)
    exact (mobius_on_interval C hC hAP g (E*h) B hg (Nat.mul_pos hE hh) Q hp res).trans
      (cofactor_budget (by linarith) hN hg (Nat.mul_pos hE hh) hgN hEN hNB)
  · have hempty : (Icc 1 B).filter (fun e => U < e ∧ M < d*e*r ∧ e.Coprime h ∧
        (P (v*d*e) ∧ (v*d*e).Coprime E ∧ (v*d*e) % g = t % g)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e _ he
      exact hc (Nat.coprime_mul_iff_left.mp he.2.2.2.2.1).1
    rw [hempty, sum_empty, abs_zero]
    positivity


private theorem card_multiples (Q d : ℕ) (hd : 0 < d) :
    (((Icc 1 Q).filter (fun q => d ∣ q)).card:ℝ) ≤ (Q:ℝ)/(d:ℝ) := by
  have hcard : ((Icc 1 Q).filter (fun q => d ∣ q)).card ≤ Q/d := by
    calc
      _ ≤ (Icc 1 (Q/d)).card := by
        refine card_le_card_of_injOn (fun q => q/d) ?_ ?_
        · intro q hq
          obtain ⟨hq', hqd⟩ := mem_filter.mp hq
          obtain ⟨h1,h2⟩ := mem_Icc.mp hq'
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hqd) hd, Nat.div_le_div_right h2⟩
        · intro x hx y hy heq
          have hxd := (mem_filter.mp hx).2
          have hyd := (mem_filter.mp hy).2
          have h := congrArg (fun n => n*d) heq
          simpa only [Nat.div_mul_cancel hxd, Nat.div_mul_cancel hyd] using h
      _ = _ := by simp [Nat.card_Icc]
  apply (le_div_iff₀ (show 0 < (d:ℝ) by exact_mod_cast hd)).mpr
  exact_mod_cast (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self Q d)

private theorem card_large_gcd (Q t U : ℕ) (ht : 0 < t) :
    (((Icc 1 Q).filter (fun q => U < q.gcd t)).card:ℝ) ≤
      (t.divisors.card:ℝ)*((Q:ℝ)/((U:ℝ)+1)) := by
  classical
  let S := t.divisors.filter (fun d => U < d)
  let D := fun d => (Icc 1 Q).filter (fun q => d ∣ q)
  have hs : (Icc 1 Q).filter (fun q => U < q.gcd t) ⊆ S.biUnion D := by
    intro q hq
    obtain ⟨hqI, hqg⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨q.gcd t,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q t,ht.ne'⟩, hqg⟩,
      mem_filter.mpr ⟨hqI, Nat.gcd_dvd_left q t⟩⟩
  calc
    _ ≤ ((S.biUnion D).card:ℝ) := by exact_mod_cast card_le_card hs
    _ ≤ ∑ d ∈ S, ((D d).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _d ∈ S, (Q:ℝ)/((U:ℝ)+1) := by
      apply sum_le_sum
      intro d hd
      have hd' := (mem_filter.mp hd).2
      refine (card_multiples Q d (by omega)).trans ?_
      have hdu : (U:ℝ)+1 ≤ (d:ℝ) := by exact_mod_cast (show U+1 ≤ d by omega)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdu
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le t.divisors (fun d => U < d)) (by positivity)

private theorem marked_with_gcd (N h U V W M r Q t : ℕ) (ht : 0 < t)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hτ : ∀ n ≤ Q, (n.divisors.card:ℝ) ≤ B) (hτt : (t.divisors.card:ℝ) ≤ B)
    (P : ℕ → Prop) [DecidablePred P]
    (hmain : |∑ q ∈ (Icc 1 Q).filter P, marked N h U V W M r q| ≤ D*(Q:ℝ)) :
    |∑ q ∈ (Icc 1 Q).filter (fun q => P q ∧ q.gcd t ≤ U), marked N h U V W M r q| ≤
      (Q:ℝ)*(D+B^3/((U:ℝ)+1)) := by
  classical
  let M' := marked N h U V W M r
  let S := (Icc 1 Q).filter P
  let T := S.filter (fun q => U < q.gcd t)
  have hset : (Icc 1 Q).filter (fun q => P q ∧ q.gcd t ≤ U) = S \ T := by
    ext q
    simp only [S,T,mem_sdiff,mem_filter]
    rw [and_assoc]
    by_cases hq : q ∈ Icc 1 Q <;> by_cases hp : P q <;> simp [hq,hp,not_lt]
  have hsplit : (∑ q ∈ S \ T, M' q) = (∑ q ∈ S, M' q) - (∑ q ∈ T, M' q) := by
    have hTS : T ⊆ S := filter_subset _ _
    linarith only [sum_sdiff hTS (f := M')]
  have hTb : |∑ q ∈ T, M' q| ≤ B^3*((Q:ℝ)/((U:ℝ)+1)) := by
    have hsub : T ⊆ (Icc 1 Q).filter (fun q => U < q.gcd t) := by
      intro q hq
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
    calc
      _ ≤ ∑ q ∈ T, |M' q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ T, B^2 := by
        apply sum_le_sum
        intro q hq
        have hqQ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
        exact abs_marked N h U V W M r q B hB (fun n hn => hτ n (hn.trans hqQ))
      _ = (T.card:ℝ)*B^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (B*((Q:ℝ)/((U:ℝ)+1)))*B^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (show (T.card:ℝ) ≤ (((Icc 1 Q).filter (fun q => U < q.gcd t)).card:ℝ)
          by exact_mod_cast card_le_card hsub).trans ((card_large_gcd Q t U ht).trans ?_)
        gcongr
      _ = _ := by ring
  rw [hset, hsplit]
  exact (abs_sub _ _).trans ((add_le_add hmain hTb).trans_eq (by ring))

end AquilaUnitFactor

namespace AquilaUnitFactor

private noncomputable def A (N h U q v : ℕ) : ℝ := by
  classical
  exact
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)

private noncomputable def S (N a q J : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))

private noncomputable def w (x : ℕ × ℕ) : ℝ := by
  classical
  exact
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2

private noncomputable def F (N a q t D k l R : ℕ) (I : Finset ℕ) : ℝ := by
  classical
  exact
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k),
          ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)

private noncomputable def periods (N k l R : ℕ) : Finset ℕ := by
  classical
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
  let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
    (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
  exact ((k.lcm l)/g).divisors.filter (fun m =>
    R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k)

private noncomputable def K₀ (N D k l R : ℕ) : ℝ := by
  classical
  let g := k.gcd l
  exact (D.totient : ℝ)/(D:ℝ) * ((g:ℝ)/((k:ℝ)*(l:ℝ))) *
    ∑ m ∈ periods N k l R, ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1),
      (ArithmeticFunction.moebius (m/d) : ℝ)

private theorem kernel_algebra (J E D g den k l : ℝ)
    (hratio : den*g^2 = k*l) (hg : g ≠ 0) (hD : D ≠ 0) (hdn : den ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0)
    (T : Finset ℕ) (Ds : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hDs : ∀ m ∈ T, ∀ d ∈ Ds m, 0 < d) :
    (∑ m ∈ T, ∑ d ∈ Ds m, (d:ℝ) * c m d * (J*E/(D*g*d))) / den =
      J * (E/D*(g/(k*l))*(∑ m ∈ T, ∑ d ∈ Ds m, c m d)) := by
  have hsplit :
      (∑ m ∈ T, ∑ d ∈ Ds m, (d:ℝ) * c m d * (J*E/(D*g*d))) =
        (J*E/(D*g)) * ∑ m ∈ T, ∑ d ∈ Ds m, c m d := by
    simp only [mul_sum]
    refine sum_congr rfl fun m hm => sum_congr rfl fun d hd => ?_
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast (hDs m hm d hd).ne'
    field_simp
  have hinv : 1 / den = g^2/(k*l) := by field_simp; nlinarith only [hratio]
  rw [hsplit, div_eq_mul_one_div, hinv]
  generalize (∑ m ∈ T, ∑ d ∈ Ds m, c m d) = u
  field_simp

private theorem kernel_eq (N a q t D k l R : ℕ) (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D)
    (hcopk : k.Coprime (a*q)) (hcopl : l.Coprime (a*t))
    (hgqt : k.gcd l ∣ max q t - min q t) :
    F N a q t D k l R I = (I.card : ℝ)*K₀ N D k l R := by
  classical
  let g := k.gcd l
  let s := k.lcm l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hgs : g ∣ s := (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have hsg : 0 < s/g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  obtain ⟨b,hb,hu⟩ := AlpogeAquilaCutoffGap.crt_system_unique_and_exists N a q t k l hk hl hcopk hcopl hgqt
  have hsing : (range s).filter (fun b => (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l) = {b} := by
    ext x
    simp only [mem_singleton]
    exact ⟨hu x, fun he => he ▸ hb⟩
  have hratio : ((s/g:ℕ):ℝ)*(g:ℝ)^2 = (k:ℝ)*(l:ℝ) := by
    exact_mod_cast (show s/g*g^2 = k*l by
      rw [pow_two, ← mul_assoc, Nat.div_mul_cancel hgs, mul_comm s, Nat.gcd_mul_lcm])
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hDR : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsgR : ((s/g:ℕ):ℝ) ≠ 0 := by exact_mod_cast hsg.ne'
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hlR : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold F
  dsimp only
  rw [hsing, sum_singleton]
  exact kernel_algebra _ _ _ _ _ _ _ hratio hgR hDR hsgR hkR hlR
    (periods N k l R) (fun m => m.divisors.filter (fun d => R < g*d ∧ m/d = 1))
    (fun m d => (ArithmeticFunction.moebius (m/d):ℝ))
    (fun _ _ _ hd => Nat.pos_of_mem_divisors (mem_filter.mp hd).1)

private theorem kernel_bound (N D k l R : ℕ) (B G : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hB : 0 ≤ B)
    (hG : (k.gcd l:ℝ) ≤ G) (hτ : ∀ n ≤ k*l, (n.divisors.card:ℝ) ≤ B) :
    |K₀ N D k l R| ≤ B^2*G/((k:ℝ)*(l:ℝ)) := by
  classical
  let g := k.gcd l
  let s := k.lcm l
  let T := periods N k l R
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hs' : s ≤ k*l := Nat.le_of_dvd (Nat.mul_pos hk hl) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hsub : T ⊆ (s/g).divisors := filter_subset _ _
  have hcard : (T.card:ℝ) ≤ B :=
    (show (T.card:ℝ) ≤ ((s/g).divisors.card:ℝ) by exact_mod_cast card_le_card hsub).trans
      (hτ _ ((Nat.div_le_self _ _).trans hs'))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hn : s/g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hs ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_left _ _))) hg).ne'
  let W := fun m => ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1), (ArithmeticFunction.moebius (m/d):ℝ)
  have hW : |∑ m ∈ T, W m| ≤ B^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ T, B := by
        apply sum_le_sum
        intro m hm
        have hms : m ≤ s/g := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors (hsub hm))
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1), (1:ℝ) := by
            apply sum_le_sum
            intro d _
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m/d)
          _ ≤ (m.divisors.card:ℝ) := by simp; exact_mod_cast card_filter_le _ _
          _ ≤ B := hτ _ (hms.trans ((Nat.div_le_self _ _).trans hs'))
      _ = (T.card:ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ B^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hcard hB
  have hG0 : 0 ≤ G := (Nat.cast_nonneg _).trans hG
  have hphi : (D.totient:ℝ)/(D:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast Nat.totient_le D)
  change |(D.totient:ℝ)/(D:ℝ)*((g:ℝ)/((k:ℝ)*(l:ℝ)))*(∑ m ∈ T, W m)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.totient:ℝ)/(D:ℝ)*((g:ℝ)/((k:ℝ)*(l:ℝ))))]
  calc
    _ ≤ (1*((G:ℝ)/((k:ℝ)*(l:ℝ))))*B^2 := by
      apply mul_le_mul _ hW (abs_nonneg _) (by positivity : 0 ≤ (1:ℝ)*(G/((k:ℝ)*(l:ℝ))))
      exact mul_le_mul hphi (div_le_div_of_nonneg_right hG (by positivity)) (by positivity) zero_le_one
    _ = _ := by ring

end AquilaUnitFactor

open private ChowlaReflectedTypeIProof.ap_moebius_coprime_bound
  from Conjectures.Goldbach.ChowlaReflectedTypeICancellation

namespace AquilaUnitFactor

private def geom (N a r q : ℕ) : Prop :=
  (N:ℝ)^(49/100:ℝ) < (q:ℝ) ∧ a*r*q < N

private def side (N a r k q : ℕ) : Prop := geom N a r q ∧ q.Coprime (N*k)

private abbrev spaced (H t q : ℕ) : Prop := q+H < t ∨ t+H < q

private noncomputable def sectionSum (N a h U V W M r Q k t H g : ℕ) : ℝ := by
  classical
  exact ∑ q ∈ (Icc 1 Q).filter (fun q =>
    (side N a r k q ∧ q % g = t % g ∧ spaced H t q) ∧ q.gcd t ≤ U),
      marked N h U V W M r q

private theorem section_bound (C : ℝ) (hC : 1 ≤ C)
    (hAP : ∀ (g E a B : ℕ), 1 ≤ g → 1 ≤ E →
      |∑ e ∈ (Icc 1 B).filter (fun e => e % g = a % g ∧ e.Coprime E), mu e| ≤
        C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000))
    (N a h U V W M r Q k t H g : ℕ) (hN : 1 ≤ N) (hk : 0 < k)
    (hg : 0 < g) (hh : 0 < h) (ht : 0 < t)
    (hU : U = ⌊(N:ℝ)^(1/100:ℝ)⌋₊)
    (hgN : (g:ℝ) ≤ (N:ℝ)^(1/20000:ℝ))
    (hEN : ((N*k*h:ℕ):ℝ) ≤ (N:ℝ)^(21/10:ℝ))
    (hQ : Q ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (hτ : ∀ n ≤ Q, (n.divisors.card:ℝ) ≤ B) (hτt : (t.divisors.card:ℝ) ≤ B) :
    |sectionSum N a h U V W M r Q k t H g| ≤
      (Q:ℝ)*(16*C*(N:ℝ)^(-(1/5000:ℝ))*(1+Real.log (N:ℝ))^2 + B^3/((U:ℝ)+1)) := by
  classical
  let D := 8*C*(N:ℝ)^(-(1/5000:ℝ))
  let P := fun q => side N a r k q ∧ q % g = t % g ∧ spaced H t q
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let P₁ := fun q => geom N a r q ∧ q+H < t
  let P₂ := fun q => geom N a r q ∧ t+H < q
  let restrict := fun (P₀ : ℕ → Prop) q => P₀ q ∧ q.Coprime (N*k) ∧ q % g = t % g
  let A := fun P₀ : ℕ → Prop => (Icc 1 Q).filter (restrict P₀)
  let A₁ := A P₁
  let A₂ := A P₂
  have hgeom (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
      (hx : geom N a r x) (hz : geom N a r z) : geom N a r y := by
    exact ⟨hx.1.trans_le (by exact_mod_cast hxy), (Nat.mul_le_mul_left _ hyz).trans_lt hz.2⟩
  have hc₁ : ∀ x y z, x ≤ y → y ≤ z → P₁ x → P₁ z → P₁ y := by
    intro x y z hxy hyz hx hz
    exact ⟨hgeom x y z hxy hyz hx.1 hz.1, by have := hz.2; omega⟩
  have hc₂ : ∀ x y z, x ≤ y → y ≤ z → P₂ x → P₂ z → P₂ y := by
    intro x y z hxy hyz hx hz
    exact ⟨hgeom x y z hxy hyz hx.1 hz.1, by have := hx.2; omega⟩
  have hside (P₀ : ℕ → Prop) (hP₀ : ∀ x y z, x ≤ y → y ≤ z → P₀ x → P₀ z → P₀ y) :
      |∑ q ∈ A P₀, marked N h U V W M r q| ≤
        D*(Q:ℝ)*(1+Real.log (N:ℝ))^2 := by
    apply marked_from_cofactors N h U V W M r Q _ D hD hQ hN
    intro v _ d _ _ _
    exact cofactor_sum C hC hAP N U v d M r g t (N*k) h (Q/(v*d)) hN hg
      (Nat.mul_pos hN hk) hh hU hgN hEN P₀ hP₀
  have hsplit : (Icc 1 Q).filter P = A₁ ∪ A₂ := by
    ext q
    change _ ↔ q ∈ A₁ ∪ A₂
    simp only [A₁,A₂,A,mem_union,mem_filter]
    dsimp only [P,restrict,P₁,P₂,side,spaced]
    tauto
  have hdis : Disjoint A₁ A₂ := by
    rw [disjoint_left]
    intro q h₁ h₂
    simp only [A₁,A₂,A,mem_filter,restrict,P₁,P₂] at h₁ h₂
    have hp₁ := h₁.2.1.2
    have hp₂ := h₂.2.1.2
    omega
  have hsum : |∑ q ∈ (Icc 1 Q).filter P, marked N h U V W M r q| ≤
      (2*D*(1+Real.log (N:ℝ))^2)*(Q:ℝ) := by
    rw [hsplit, sum_union hdis]
    calc
      _ ≤ |∑ q ∈ A₁, marked N h U V W M r q| + |∑ q ∈ A₂, marked N h U V W M r q| := abs_add_le _ _
      _ ≤ D*(Q:ℝ)*(1+Real.log (N:ℝ))^2 + D*(Q:ℝ)*(1+Real.log (N:ℝ))^2 :=
        by exact add_le_add (hside P₁ hc₁) (hside P₂ hc₂)
      _ = _ := by ring
  unfold sectionSum
  convert marked_with_gcd N h U V W M r Q t ht B (2*D*(1+Real.log (N:ℝ))^2) hB
    (by positivity) hτ hτt P hsum using 1
  dsimp [D]
  ring

private def productNat (x : ℕ × ℕ) : ℕ := x.1*x.2

private noncomputable def corePairs (N a J K : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc (J+1) N) ×ˢ (Icc (J+1) N)).filter
    (fun x => productNat x ≤ N ∧ K < productNat x ∧ (productNat x).Coprime (a*N))

private noncomputable def relatedPairs (N a J K R G G₀ k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (corePairs N a J K).filter (fun y => R ≤ G * k.lcm (productNat y) ∧
    k.gcd (productNat y) ≤ G₀)

private lemma core_pos {N a J K : ℕ} {x : ℕ × ℕ} (hx : x ∈ corePairs N a J K) :
    0 < productNat x := by
  have h := (mem_filter.mp hx).2.2.1
  omega

private lemma abs_weight_sum (N a J K : ℕ) {B : ℝ} (hN : 1 ≤ N)
    (hB : 1+Real.log (N:ℝ) ≤ B) :
    (∑ x ∈ corePairs N a J K, |w x|/(productNat x:ℝ)) ≤ B^3 := by
  classical
  have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hB0 : 0 ≤ B := by linarith
  have hsub : corePairs N a J K ⊆ (Icc 1 N) ×ˢ (Icc 1 N) := by
    intro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    exact mem_product.mpr ⟨Icc_subset_Icc_left (by omega : 1 ≤ J+1) hx,
      Icc_subset_Icc_left (by omega : 1 ≤ J+1) hy⟩
  have hwt (x : ℕ × ℕ) (hx : x ∈ (Icc 1 N) ×ˢ (Icc 1 N)) : |w x| ≤ B := by
    have hy := mem_Icc.mp (mem_product.mp hx).2
    unfold w
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      _ ≤ 1 * ArithmeticFunction.vonMangoldt x.2 :=
        mul_le_mul_of_nonneg_right (abs_mu x.1) ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := one_mul _
      _ ≤ Real.log (N:ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hy.1) (by exact_mod_cast hy.2))
      _ ≤ B := by linarith
  calc
    _ ≤ ∑ x ∈ (Icc 1 N) ×ˢ (Icc 1 N), |w x|/(productNat x:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro x _ _
      positivity
    _ ≤ ∑ x ∈ (Icc 1 N) ×ˢ (Icc 1 N), B*((x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹) := by
      apply sum_le_sum
      intro x hx
      exact (div_le_div_of_nonneg_right (hwt x hx) (by positivity)).trans_eq (by
        unfold productNat
        push_cast
        rw [div_eq_mul_inv, mul_inv_rev, mul_comm ((x.2:ℝ)⁻¹)])
    _ = B*(∑ x ∈ Icc 1 N, (x:ℝ)⁻¹)^2 := by
      rw [← mul_sum, Finset.sum_product, pow_two, sum_mul_sum]
    _ ≤ _ := by
      rw [show B^3 = B*B^2 by ring]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ((reciprocal_sum N N le_rfl hN).trans hB) 2) hB0

end AquilaUnitFactor

namespace AquilaUnitFactor

private def markedAt (N V W M r q v : ℕ) : Prop :=
  V ≤ v ∧ v ≤ W ∧ v.Coprime N ∧ M < (q/v)*r

open scoped Classical

private lemma marked_eq (N h U V W M r q : ℕ) :
    marked N h U V W M r q =
      ∑ v ∈ q.divisors, if markedAt N V W M r q v then A N h U q v else 0 := by
  classical
  unfold marked
  apply sum_congr rfl
  intro v _
  split_ifs with hv
  · dsimp [markedAt] at hv
    simp only [A, sum_filter, mu]
    refine sum_congr rfl fun d _ => ?_
    congr 1
    exact propext (and_iff_right hv)
  · dsimp [markedAt] at hv
    apply sum_eq_zero
    intro d _
    exact if_neg (fun hc => hv hc.1)

private lemma modEq_gap (q t g : ℕ) :
    g ∣ max q t - min q t ↔ q % g = t % g := by
  rcases le_total q t with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact (Nat.modEq_iff_dvd' h).symm
  · rw [max_eq_left h, min_eq_right h, eq_comm]
    exact (Nat.modEq_iff_dvd' h).symm

private noncomputable def raw (N a h U V W M J K R G G₀ H : ℕ) : ℝ := by
  classical
  let Q : Finset ℕ := (Icc 1 ((N-1)/(a*R))).filter (fun q =>
    q.Coprime N ∧ (N:ℝ)^(49/100:ℝ) < (q:ℝ))
  let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
  exact ∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ spaced H t q),
    ∑ v ∈ VQ q, ∑ z ∈ VQ t,
      let I := (Ico R (2*R)).filter (fun r =>
        M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
      ∑ x ∈ (S N a q J).filter (fun x => K < productNat x),
        ∑ y ∈ (S N a t J).filter (fun y =>
          K < productNat y ∧ R ≤ G*(productNat x).lcm (productNat y) ∧
          (productNat x).gcd (productNat y) ≤ G₀ ∧
          (productNat x).gcd (productNat y) ∣ max q t-min q t),
          A N h U q v * A N h U t z * w x * w y *
            F N a q t (h*N) (productNat x) (productNat y) R I

private noncomputable def expanded (N a h U V W M J K R G G₀ H : ℕ) : ℝ := by
  classical
  let Q := (N-1)/(a*R)
  exact ∑ x ∈ corePairs N a J K, ∑ y ∈ relatedPairs N a J K R G G₀ (productNat x),
    ∑ r ∈ Ico R (2*R),
      w x*w y*K₀ N (h*N) (productNat x) (productNat y) R *
        (∑ t ∈ (Icc 1 Q).filter (side N a r (productNat y)),
          marked N h U V W M r t *
            sectionSum N a h U V W M r Q (productNat x) t H ((productNat x).gcd (productNat y)))

private lemma core_rewrite (N a J K q : ℕ) :
    (S N a q J).filter (fun x => K < productNat x) =
      (corePairs N a J K).filter (fun x => q.Coprime (productNat x)) := by
  classical
  ext x
  simp only [S, corePairs, mem_filter, productNat, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨hp,hN,⟨ha,hq⟩,hN'⟩,hK⟩
    exact ⟨⟨hp,hN,hK,ha,hN'⟩,Nat.coprime_mul_iff_right.mp hq.symm⟩
  · rintro ⟨⟨hp,hN,hK,ha,hN'⟩,hq⟩
    exact ⟨⟨hp,hN,⟨ha,(Nat.coprime_mul_iff_right.mpr hq).symm⟩,hN'⟩,hK⟩

private lemma related_rewrite (N a J K R G G₀ q t k : ℕ) :
    (S N a t J).filter (fun y => K < productNat y ∧
      R ≤ G*k.lcm (productNat y) ∧ k.gcd (productNat y) ≤ G₀ ∧
      k.gcd (productNat y) ∣ max q t-min q t) =
    (relatedPairs N a J K R G G₀ k).filter (fun y =>
      t.Coprime (productNat y) ∧ q % (k.gcd (productNat y)) = t % (k.gcd (productNat y))) := by
  classical
  rw [show (S N a t J).filter (fun y => K < productNat y ∧
      R ≤ G*k.lcm (productNat y) ∧ k.gcd (productNat y) ≤ G₀ ∧
      k.gcd (productNat y) ∣ max q t-min q t) =
        ((S N a t J).filter (fun y => K < productNat y)).filter (fun y =>
          R ≤ G*k.lcm (productNat y) ∧ k.gcd (productNat y) ≤ G₀ ∧
          k.gcd (productNat y) ∣ max q t-min q t) by
      ext y; simp only [mem_filter]; tauto, core_rewrite]
  ext y
  simp only [relatedPairs, mem_filter, modEq_gap]
  tauto

private lemma term_kernel (N a J K R G G₀ q t h : ℕ) (I : Finset ℕ) (x y : ℕ × ℕ)
    (hx : x ∈ corePairs N a J K)
    (hy : y ∈ relatedPairs N a J K R G G₀ (productNat x))
    (hD : 0 < h*N)
    (hqx : q.Coprime (productNat x)) (hty : t.Coprime (productNat y))
    (hg : q % (productNat x).gcd (productNat y) = t % (productNat x).gcd (productNat y)) :
    F N a q t (h*N) (productNat x) (productNat y) R I =
      (I.card:ℝ) * K₀ N (h*N) (productNat x) (productNat y) R := by
  have hy' := (mem_filter.mp hy).1
  have ha := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hx).2.2.2).1
  have ha' := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hy').2.2.2).1
  exact kernel_eq N a q t (h*N) _ _ R I (core_pos hx) (core_pos hy') hD
    (Nat.coprime_mul_iff_right.mpr ⟨ha,hqx.symm⟩)
    (Nat.coprime_mul_iff_right.mpr ⟨ha',hty.symm⟩) ((modEq_gap _ _ _).mpr hg)

private noncomputable def interaction
    (N a h U V W M H R r q t v z : ℕ) (x y : ℕ × ℕ) : ℝ := by
  classical
  let k := productNat x
  let l := productNat y
  let g := k.gcd l
  exact if ((side N a r k q ∧ q % g=t % g ∧ spaced H t q) ∧ q.gcd t≤U) ∧
        side N a r l t ∧ markedAt N V W M r q v ∧ markedAt N V W M r t z
    then A N h U q v*A N h U t z*w x*w y*K₀ N (h*N) k l R
    else 0

private lemma interaction_guard (N a U V W M H r q t v z k l : ℕ) :
    (((side N a r k q ∧ q % (k.gcd l)=t % (k.gcd l) ∧ spaced H t q) ∧ q.gcd t≤U) ∧
        side N a r l t ∧ markedAt N V W M r q v ∧ markedAt N V W M r t z) ↔
      (q.Coprime N ∧ (N:ℝ)^(49/100:ℝ) < (q:ℝ)) ∧
      ((t.Coprime N ∧ (N:ℝ)^(49/100:ℝ) < (t:ℝ)) ∧ q.gcd t≤U ∧ spaced H t q) ∧
      (V ≤ v ∧ v ≤ W ∧ v.Coprime N) ∧ (V ≤ z ∧ z ≤ W ∧ z.Coprime N) ∧
      q.Coprime k ∧ (t.Coprime l ∧ q % (k.gcd l)=t % (k.gcd l)) ∧
      (M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N) := by
  simp only [side, geom, markedAt, Nat.coprime_mul_iff_right]
  tauto

private lemma ite_sum_zero {α : Type*} (p : Prop) [Decidable p] (s : Finset α) (f : α → ℝ) :
    (if p then ∑ j ∈ s, f j else 0) = ∑ j ∈ s, if p then f j else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem raw_interaction (N a h U V W M J K R G G₀ H : ℕ) (hD : 0 < h*N) :
    raw N a h U V W M J K R G G₀ H =
      ∑ q ∈ Icc 1 ((N-1)/(a*R)), ∑ t ∈ Icc 1 ((N-1)/(a*R)),
        ∑ v ∈ q.divisors, ∑ z ∈ t.divisors, ∑ x ∈ corePairs N a J K,
          ∑ y ∈ relatedPairs N a J K R G G₀ (productNat x), ∑ r ∈ Ico R (2*R),
            interaction N a h U V W M H R r q t v z x y := by
  classical
  unfold raw
  simp only [core_rewrite, related_rewrite, filter_filter]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro q _
  try simp_rw [ite_sum_zero]
  apply sum_congr rfl
  intro t _
  try simp_rw [ite_sum_zero]
  apply sum_congr rfl
  intro v _
  try simp_rw [ite_sum_zero]
  apply sum_congr rfl
  intro z _
  try simp_rw [ite_sum_zero]
  apply sum_congr rfl
  intro x hx
  try simp_rw [ite_sum_zero]
  apply sum_congr rfl
  intro y hy
  -- All the filter conditions except the row interval are now pointwise.
  split_ifs with hq ht hv hz hqx hty
  all_goals try
    symm
    apply sum_eq_zero
    intro r _
    simp only [interaction, interaction_guard]
    apply ite_eq_right
    tauto
  rw [term_kernel N a J K R G G₀ q t h _ x y hx hy hD hqx hty.1 hty.2]
  have hcard :
      (((Ico R (2*R)).filter (fun r =>
        M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)).card:ℝ) =
      ∑ r ∈ Ico R (2*R), if M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N
        then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [interaction, interaction_guard]
  simp only [hq, ht, hv, hz, hqx, hty, true_and]
  split_ifs
  all_goals first | rfl | simp [one_mul, zero_mul, mul_zero] <;> done | (exfalso; tauto)


private theorem interaction_expanded
    (N a h U V W M R H r Q : ℕ) (x y : ℕ × ℕ) :
    (∑ t ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q, ∑ v ∈ q.divisors, ∑ z ∈ t.divisors,
      interaction N a h U V W M H R r q t v z x y) =
    w x*w y*K₀ N (h*N) (productNat x) (productNat y) R *
      (∑ t ∈ (Icc 1 Q).filter (side N a r (productNat y)),
        marked N h U V W M r t *
          sectionSum N a h U V W M r Q (productNat x) t H ((productNat x).gcd (productNat y))) := by
  classical
  simp only [sectionSum, sum_filter, marked_eq]
  simp only [mul_sum, sum_mul, mul_ite, ite_sum_zero, mul_zero, zero_mul]
  refine sum_congr rfl fun t _ => sum_congr rfl fun q _ => ?_
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  unfold interaction
  dsimp only
  simp only [ite_and, mul_ite, ite_mul, zero_mul, mul_zero]
  split_ifs <;> ring

private theorem raw_expanded (N a h U V W M J K R G G₀ H : ℕ) (hD : 0 < h*N) :
    raw N a h U V W M J K R G G₀ H = expanded N a h U V W M J K R G G₀ H := by
  rw [raw_interaction N a h U V W M J K R G G₀ H hD]
  simp_rw [sum_comm (t := corePairs N a J K)]
  apply sum_congr rfl
  intro x _
  simp_rw [sum_comm (t := relatedPairs N a J K R G G₀ (productNat x))]
  apply sum_congr rfl
  intro y _
  simp_rw [sum_comm (t := Ico R (2*R))]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  exact interaction_expanded N a h U V W M R H r _ x y

end AquilaUnitFactor

namespace AquilaUnitFactor

private theorem expanded_bound (C : ℝ) (hC : 1 ≤ C)
    (hAP : ∀ (g E a B : ℕ), 1 ≤ g → 1 ≤ E →
      |∑ e ∈ (Icc 1 B).filter (fun e => e % g = a % g ∧ e.Coprime E), mu e| ≤
        C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000))
    (N a h U V W M J K R G G₀ H : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hR : 1 ≤ R) (hhN : (h:ℝ) ≤ (N:ℝ)^(1/10:ℝ))
    (hU : U = ⌊(N:ℝ)^(1/100:ℝ)⌋₊)
    (hG : (G₀:ℝ) ≤ (N:ℝ)^(1/20000:ℝ))
    (B : ℝ) (hB : 1+Real.log (N:ℝ) ≤ B)
    (hτ : ∀ j ≤ N^2, (j.divisors.card:ℝ) ≤ B) :
    |expanded N a h U V W M J K R G G₀ H| ≤
      ((N:ℝ)^2/(R:ℝ))*B^10*(N:ℝ)^(1/20000:ℝ)*
        (16*C*(N:ℝ)^(-(1/5000:ℝ))*B^2 + B^3*(N:ℝ)^(-(1/100:ℝ))) := by
  classical
  let X := corePairs N a J K
  let Y := fun x : ℕ × ℕ => relatedPairs N a J K R G G₀ (productNat x)
  let Q := (N-1)/(a*R)
  let lN := 1+Real.log (N:ℝ)
  let D := 16*C*(N:ℝ)^(-(1/5000:ℝ))*B^2 + B^3*(N:ℝ)^(-(1/100:ℝ))
  let G' := (N:ℝ)^(1/20000:ℝ)
  let f := fun x => |w x|/(productNat x:ℝ)
  have fpos (x : ℕ × ℕ) : 0 ≤ f x := by dsimp [f]; positivity
  have hlog : 0 ≤ lN := by
    have := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
    dsimp [lN]
    linarith
  have hB0 := hlog.trans hB
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG0 : 0 ≤ G' := by dsimp [G']; positivity
  have hQ : Q ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hN2 : N ≤ N^2 := le_self_pow₀ hN (by decide)
  have hRreal : 0 < (R:ℝ) := by exact_mod_cast hR
  have hUreal : (N:ℝ)^(1/100:ℝ) ≤ (U:ℝ)+1 := by
    rw [hU]
    exact (Nat.lt_floor_add_one _).le
  let T := fun (y : ℕ × ℕ) (r : ℕ) => (Icc 1 Q).filter (side N a r (productNat y))
  let K' := fun (x y : ℕ × ℕ) => K₀ N (h*N) (productNat x) (productNat y) R
  let sumT := fun (x y : ℕ × ℕ) (r : ℕ) =>
    ∑ t ∈ T y r, marked N h U V W M r t *
      sectionSum N a h U V W M r Q (productNat x) t H ((productNat x).gcd (productNat y))
  have hY (x : ℕ × ℕ) : Y x ⊆ X := filter_subset _ _
  have hcT (y : ℕ × ℕ) (r : ℕ) : (T y r).card ≤ Q := by
    dsimp [T]
    exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hkg (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) :
      0 < productNat x ∧ 0 < productNat y ∧ productNat x ≤ N ∧ productNat y ≤ N ∧
      (((productNat x).gcd (productNat y):ℕ):ℝ) ≤ G' := by
    exact ⟨core_pos hx, core_pos (hY x hy), (mem_filter.mp hx).2.1,
      (mem_filter.mp (hY x hy)).2.1, (by exact_mod_cast (mem_filter.mp hy).2.2 : _ ≤ (G₀:ℝ)) |>.trans hG⟩
  have hSec (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) (r t : ℕ) (ht : t ∈ T y r) :
    |sectionSum N a h U V W M r Q (productNat x) t H ((productNat x).gcd (productNat y))| ≤
      (Q:ℝ)*D := by
    obtain ⟨hk,hl,hkN,_,hgN⟩ := hkg x hx y hy
    have ht' := mem_Icc.mp (mem_filter.mp ht).1
    have hEN : ((N*productNat x*h:ℕ):ℝ) ≤ (N:ℝ)^(21/10:ℝ) := calc
      _ ≤ (N:ℝ)*(N:ℝ)*(N:ℝ)^(1/10:ℝ) := by
        push_cast
        gcongr
      _ = _ := by
        rw [show (N:ℝ)*(N:ℝ) = (N:ℝ)^(2:ℝ) by norm_num [Real.rpow_natCast, pow_two],
          ← Real.rpow_add (show 0 < (N:ℝ) by exact_mod_cast hN)]
        norm_num
    apply (section_bound C hC hAP N a h U V W M r Q (productNat x) t H
      ((productNat x).gcd (productNat y)) hN hk (Nat.gcd_pos_of_pos_left _ hk) hh ht'.1 hU
      hgN hEN hQ B hB0 (fun j hj => hτ j (hj.trans (hQ.trans hN2)))
      (hτ t (ht'.2.trans (hQ.trans hN2)))).trans
    have hInv : 1/((U:ℝ)+1) ≤ (N:ℝ)^(-(1/100:ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg N), ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hN) _) hUreal
    have hL : (1+Real.log (N:ℝ))^2 ≤ B^2 := pow_le_pow_left₀ hlog hB 2
    have hdiv : B^3/((U:ℝ)+1) ≤ B^3*(N:ℝ)^(-(1/100:ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    dsimp only [D]
    gcongr
  have hST (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) (r : ℕ) :
      |sumT x y r| ≤ (Q:ℝ)^2*B^2*D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ t ∈ T y r, B^2*((Q:ℝ)*D) := by
        apply sum_le_sum
        intro t ht
        rw [abs_mul]
        have htQ := (mem_Icc.mp (mem_filter.mp ht).1).2
        exact mul_le_mul (abs_marked N h U V W M r t B hB0
          (fun j hj => hτ j (hj.trans (htQ.trans (hQ.trans hN2))))) (hSec x hx y hy r t ht)
          (abs_nonneg _) (by positivity)
      _ = ((T y r).card:ℝ)*(B^2*((Q:ℝ)*D)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Q:ℝ)*(B^2*((Q:ℝ)*D)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcT y r) (by positivity)
      _ = _ := by ring
  have hterm (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) (r : ℕ) :
      |w x * w y * K' x y * sumT x y r| ≤ f x*f y*((Q:ℝ)^2*B^4*G'*D) := by
    obtain ⟨hk,hl,hkN,hlN,hgN⟩ := hkg x hx y hy
    have hkl : productNat x*productNat y ≤ N^2 := by rw [pow_two]; gcongr
    have hb := kernel_bound N (h*N) (productNat x) (productNat y) R B G' hk hl
      (Nat.mul_pos hh hN) hB0 hgN (fun n hn => hτ n (hn.trans hkl))
    rw [abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ |w x| * |w y| * (B^2*G'/((productNat x:ℝ)*(productNat y:ℝ)))*((Q:ℝ)^2*B^2*D) := by
        apply mul_le_mul _ (hST x hx y hy r) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp [f]; ring
  have hQR : (Q:ℝ)*R ≤ N := by
    have h := Nat.div_mul_le_self (N-1) (a*R)
    have h' : Q*R ≤ Q*(a*R) := Nat.mul_le_mul_left Q (by simpa using Nat.mul_le_mul_right R ha)
    exact_mod_cast h'.trans (h.trans (Nat.sub_le _ _))
  have hscale : (R:ℝ)*(Q:ℝ)^2 ≤ (N:ℝ)^2/(R:ℝ) := by
    apply (le_div_iff₀ hRreal).mpr
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ (Q:ℝ)*R by positivity) hQR 2]
  let Z := (R:ℝ)*((Q:ℝ)^2*B^4*G'*D)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hz (x y : ℕ × ℕ) (hx : x ∈ X) (hy : y ∈ Y x) :
      |∑ r ∈ Ico R (2*R), w x*w y*K' x y*sumT x y r| ≤ Z*f x*f y := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hterm x hx y hy r).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*R-R=R by omega]
    dsimp [Z]
    ring
  change |∑ x ∈ X, ∑ y ∈ Y x, ∑ r ∈ Ico R (2*R), w x*w y*K' x y*sumT x y r| ≤ _
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, Z*f x*f y := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro x hx
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => hz x y hx hy)
    _ ≤ ∑ x ∈ X, ∑ y ∈ X, Z*f x*f y := by
      exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (hY x) fun y _ _ =>
        mul_nonneg (mul_nonneg hZ (fpos x)) (fpos y)
    _ = Z*(∑ x ∈ X, f x)^2 := by rw [pow_two, sum_mul_sum, mul_sum]; simp only [mul_sum,mul_assoc]
    _ ≤ Z*(B^3)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun x _ => fpos x) (abs_weight_sum N a J K hN hB) 2) hZ
    _ = ((R:ℝ)*(Q:ℝ)^2)*(B^10*G'*D) := by dsimp [Z]; ring
    _ ≤ _ := by
      dsimp only [D,G']
      rw [← mul_assoc, ← mul_assoc]
      gcongr

end AquilaUnitFactor

namespace AquilaUnitFactor

open Filter

private theorem eventual_bounds :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ N ∧
      1+Real.log (N:ℝ) ≤ (N:ℝ)^(1/1000000:ℝ) ∧
      (∀ j ≤ N^2, (j.divisors.card:ℝ) ≤ (N:ℝ)^(1/1000000:ℝ)) ∧
      Real.log (N:ℝ)^15 ≤ (N:ℝ)^(1/10:ℝ) ∧
      Real.log (N:ℝ)^52 ≤ (N:ℝ)^(1/10000:ℝ) := by
  let δ : ℝ := 1/1000000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨Cτ,hCτ,hτ⟩ := AlpogeAquilaCutoffGap.card_divisors_le_const_rpow (δ/4) (by positivity)
  have hcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hC : ∀ᶠ N : ℕ in atTop, Cτ ≤ (N:ℝ)^(δ/2) :=
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).comp hcast |>.eventually
      (eventually_ge_atTop Cτ)
  have h2 : ∀ᶠ N : ℕ in atTop, (2:ℝ) ≤ (N:ℝ)^δ :=
    (tendsto_rpow_atTop hδ).comp hcast |>.eventually (eventually_ge_atTop 2)
  have hlog1 := (isLittleO_log_rpow_rpow_atTop 1 hδ).bound (show (0:ℝ) < 1/2 by norm_num)
  have hlog15 := (isLittleO_log_rpow_rpow_atTop 15 (show (0:ℝ) < 1/10 by norm_num)).bound zero_lt_one
  have hlog52 := (isLittleO_log_rpow_rpow_atTop 52 (show (0:ℝ) < 1/10000 by norm_num)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (4:ℕ), hC, h2, hcast.eventually hlog1,
    hcast.eventually hlog15, hcast.eventually hlog52] with N hN hCN h2N hL h15 h52
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hLn : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hn
  have h15eq : Real.log (N:ℝ)^(15:ℝ) = Real.log (N:ℝ)^(15:ℕ) :=
    Real.rpow_natCast _ 15
  have h52eq : Real.log (N:ℝ)^(52:ℝ) = Real.log (N:ℝ)^(52:ℕ) :=
    Real.rpow_natCast _ 52
  simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hLn,
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hL
  have hB : 1 + Real.log (N:ℝ) ≤ (N:ℝ)^δ := by linarith
  refine ⟨hN,hB,?_,?_,?_⟩
  · intro j hj
    by_cases h0 : j = 0
    · simp [h0, Real.rpow_nonneg]
    have hpow := Real.rpow_le_rpow (show 0 ≤ (j:ℝ) by positivity)
      (show (j:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast hj) (show 0 ≤ δ/4 by positivity)
    calc
      _ ≤ Cτ*(j:ℝ)^(δ/4) := hτ j (Nat.pos_of_ne_zero h0)
      _ ≤ Cτ*((N:ℝ)^2)^(δ/4) := by gcongr
      _ = Cτ*(N:ℝ)^(δ/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        congr 2
        ring
      _ ≤ (N:ℝ)^(δ/2)*(N:ℝ)^(δ/2) := by gcongr
      _ = _ := by rw [← Real.rpow_add hn0, show δ/2+δ/2=δ by ring]
  · simpa only [Real.norm_eq_abs, h15eq, abs_of_nonneg (pow_nonneg hLn _),
      abs_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] using h15
  · simpa only [Real.norm_eq_abs, h52eq, abs_of_nonneg (pow_nonneg hLn _),
      abs_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] using h52

private lemma absorb_exponents {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) :
    (x^(1/1000000:ℝ))^10*x^(1/20000:ℝ)*
      (16*C*x^(-(1/5000:ℝ))*(x^(1/1000000:ℝ))^2 +
        (x^(1/1000000:ℝ))^3*x^(-(1/100:ℝ))) ≤
        (16*C+1)*x^(-(1/10000:ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hp (p : ℝ) (n : ℕ) : (x^p)^n = x^(p*(n:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  rw [hp _ 10, hp _ 2, hp _ 3]
  norm_num
  rw [← Real.rpow_add hx0, mul_add]
  have h1 :
      x^(1/100000+1/20000:ℝ)*(16*C*x^(-(1/5000:ℝ))*x^(1/500000:ℝ)) =
        16*C*x^(-(138/1000000:ℝ)) := by
    rw [show x^(1/100000+1/20000:ℝ)*(16*C*x^(-(1/5000:ℝ))*x^(1/500000:ℝ)) =
      16*C*(x^(1/100000+1/20000:ℝ)*x^(-(1/5000:ℝ))*x^(1/500000:ℝ)) by ring]
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have h2 : x^(1/100000+1/20000:ℝ)*(x^(3/1000000:ℝ)*x^(-(1/100:ℝ))) =
      x^(-(9937/1000000:ℝ)) := by
    rw [← mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  rw [h1,h2,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))

private theorem raw_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → 1 ≤ R → (h:ℝ) ≤ Real.log (N:ℝ)^15 →
        let U := ⌊(N:ℝ)^(1/100:ℝ)⌋₊
        let M := ⌊(N:ℝ)^(11/20:ℝ)⌋₊
        let J := ⌊(N:ℝ)^(1/2000:ℝ)⌋₊
        let K := ⌊(N:ℝ)^(1/250:ℝ)⌋₊
        let G := ⌊(N:ℝ)^(1/10000:ℝ)⌋₊
        let G₀ := ⌊(N:ℝ)^(1/20000:ℝ)⌋₊
        let H := ⌊(N:ℝ)^(1/10:ℝ)⌋₊
        |raw N a h U V W M J K R G G₀ H| ≤ C * (N:ℝ)^2 / ((R:ℝ)*Real.log (N:ℝ)^52) := by
  obtain ⟨C,hC,hAP⟩ := ChowlaReflectedTypeIProof.ap_moebius_coprime_bound
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventual_bounds
  refine ⟨16*C+1,by linarith,max 4 T,le_max_left _ _,?_⟩
  intro N hN a h V W R ha hh hR hlogh
  obtain ⟨hN4,hB,hτ,h15,h52⟩ := hT N ((le_max_right _ _).trans hN)
  intro U M J K G G₀ H
  have hn : 1 ≤ N := by omega
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hhDry : 0 < h*N := Nat.mul_pos hh hn
  have hG : (G₀:ℝ) ≤ (N:ℝ)^(1/20000:ℝ) := Nat.floor_le (by positivity)
  rw [raw_expanded N a h U V W M J K R G G₀ H hhDry]
  have hb := expanded_bound C hC (by simpa only [mu] using hAP) N a h U V W M J K R G G₀ H hn ha hh hR
    (hlogh.trans h15) rfl hG _ hB hτ
  refine hb.trans ?_
  have hAbs := absorb_exponents hnR (show 0 ≤ C by linarith)
  have hRpos : 0 < (R:ℝ) := by exact_mod_cast hR
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h52pos : 0 < Real.log (N:ℝ)^52 := by positivity
  have hinv : (N:ℝ)^(-(1/10000:ℝ)) ≤ (Real.log (N:ℝ)^52)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg N)]
    exact inv_anti₀ h52pos h52
  calc
    _ = ((N:ℝ)^2/(R:ℝ))*(((N:ℝ)^(1/1000000:ℝ))^10*(N:ℝ)^(1/20000:ℝ)*
      (16*C*(N:ℝ)^(-(1/5000:ℝ))*((N:ℝ)^(1/1000000:ℝ))^2 +
        ((N:ℝ)^(1/1000000:ℝ))^3*(N:ℝ)^(-(1/100:ℝ)))) := by ring
    _ ≤ ((N:ℝ)^2/(R:ℝ))*((16*C+1)*(N:ℝ)^(-(1/10000:ℝ))) :=
      mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ ≤ ((N:ℝ)^2/(R:ℝ))*((16*C+1)*(Real.log (N:ℝ)^52)⁻¹) := by gcongr
    _ = _ := by ring

end AquilaUnitFactor

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityUnitFactor : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l R : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k),
          ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) R I| ≤ C * (N : ℝ)^2 / ((R : ℝ)*L^52)) := by
  classical
  obtain ⟨C,hC,N₀,hN₀,h⟩ := AquilaUnitFactor.raw_bound
  refine ⟨C,hC,N₀,hN₀,?_⟩
  intro N hN _
  dsimp only
  intro a h₁ V W R ha hh _ _ _ hhlog _ _ _ hR _
  have hb := h N hN a h₁ V W R ha hh hR hhlog
  dsimp only [AquilaUnitFactor.raw,AquilaUnitFactor.A,AquilaUnitFactor.S,
    AquilaUnitFactor.w,AquilaUnitFactor.F,AquilaUnitFactor.productNat,
    AquilaUnitFactor.spaced] at hb
  convert hb using 1
  congr
