import Mathlib
/- From local SelbergOpt.lean, the checked fixed-even downward-closed Selberg square. Only the endpoint namespace is changed. -/

open Finset
open scoped Classical

private lemma intervalSigns (r e : Finset ℕ) :
    (∑ d ∈ e.powerset, if r ⊆ d then (-1:ℝ)^d.card else 0) =
      if r = e then (-1:ℝ)^r.card else 0 := by
  by_cases h : r ⊆ e
  · rw [←sum_filter]
    have hi : (∑ s ∈ (e \ r).powerset, (-1:ℝ)^s.card) = if e \ r = ∅ then 1 else 0 := by
      simpa using (prod_one_add (f:=fun _ : ℕ => (-1:ℝ)) (e \ r)).symm.trans
        (by simp [zero_pow_eq] : (∏ _x ∈ e \ r, (1+(-1:ℝ))) = if e \ r = ∅ then 1 else 0)
    have he : e \ r = ∅ ↔ r = e := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun he => Subset.antisymm h he,fun he => he.symm.subset⟩
    have hv : (if r = e then (-1:ℝ)^r.card else 0) =
        (-1:ℝ)^r.card * ∑ s ∈ (e \ r).powerset, (-1:ℝ)^s.card := by simp only [hi,he];split <;> simp
    rw [hv,mul_sum]
    symm
    have hd (s) (hs : s ∈ (e \ r).powerset) : Disjoint r s :=
      disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (mem_powerset.mp hs hv)).2 hu
    refine sum_bij (fun s _ => r ∪ s) ?_ ?_ ?_ ?_
    · intro s hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h ((mem_powerset.mp hs).trans
        sdiff_subset)),subset_union_left⟩
    · intro s hs t ht he
      ext p
      have hp := Finset.ext_iff.mp he p
      rw [mem_union,mem_union] at hp
      exact ⟨fun h => (hp.mp (.inr h)).resolve_left (fun hr => disjoint_left.mp (hd s hs) hr h),
        fun h => (hp.mpr (.inr h)).resolve_left (fun hr => disjoint_left.mp (hd t ht) hr h)⟩
    · intro d hd
      obtain ⟨hd,hr⟩ := mem_filter.mp hd
      exact ⟨d \ r,mem_powerset.mpr (fun p hp => mem_sdiff.mpr
        ⟨mem_powerset.mp hd (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩),union_sdiff_of_subset hr⟩
    intro s hs
    rw [card_union_of_disjoint (hd s hs),pow_add]
  rw [ite_eq_right (show r ≠ e from fun he => h he.subset)]
  exact sum_eq_zero fun d hd => ite_eq_right (fun hs => h (hs.trans (mem_powerset.mp hd)))

private lemma labelBound (D : Finset (Finset ℕ)) (a : Finset ℕ → ℝ)
    (ha : ∀ d ∈ D, |a d| ≤ 1) (S : Finset ℕ) :
    |∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = S), a d * a e| ≤ (3:ℝ)^S.card := by
  have h (d : Finset ℕ) (hd : d ∈ D) :
      |∑ e ∈ D.filter (fun e => d ∪ e = S), a d * a e| ≤
        if d ⊆ S then (2:ℝ)^d.card else 0 := by
    by_cases hs : d ⊆ S
    · rw [ite_eq_left hs]
      have hc : (D.filter (fun e => d ∪ e = S)).card ≤ d.powerset.card := by
        refine card_le_card_of_injOn (fun e => d ∩ e) (fun e _ => mem_powerset.mpr inter_subset_left) ?_
        intro e he f hf h
        have hu := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
        ext p
        have h1 := Finset.ext_iff.mp hu p
        have h2 := Finset.ext_iff.mp h p
        simp only [mem_union,mem_inter] at h1 h2
        tauto
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
      · intro e he
        rw [abs_mul]
        exact (mul_le_mul (ha d hd) (ha e (mem_filter.mp he).1) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      rw [sum_const,nsmul_eq_mul,mul_one]
      rw [card_powerset] at hc
      exact_mod_cast hc
    have he : D.filter (fun e => d ∪ e = S) = ∅ := filter_eq_empty_iff.mpr
      (fun e _ h => hs (h ▸ subset_union_left : d ⊆ S))
    simp [he,hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [←sum_filter]
  have hs : D.filter (fun d => d ⊆ S) ⊆ S.powerset := fun d hd =>
    mem_powerset.mpr (mem_filter.mp hd).2
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq ?_
  simpa [show (1:ℝ)+2=3 by norm_num] using (prod_one_add (f:=fun _ : ℕ => (2:ℝ)) S).symm

private lemma labelSum (D : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) (S : Finset ℕ) :
    (∑ f ∈ S.powerset, ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = f), a d * a e) =
      (∑ d ∈ D.filter (fun d => d ⊆ S), a d)^2 := by
  simp only [sum_filter]
  rw [sum_comm,sq,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : d ⊆ S <;> by_cases g : e ⊆ S <;>
    simp [mem_powerset,union_subset_iff,h,g]

private noncomputable def trSel (D : Finset (Finset ℕ)) (x : Finset ℕ → ℝ) (r : Finset ℕ) :=
  ∑ d ∈ D, if r ⊆ d then x d else 0

private lemma upperSwap (D : Finset (Finset ℕ)) (x y : Finset ℕ → ℝ)
    (hd : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D) :
    (∑ r ∈ D, y r * trSel D x r) = ∑ d ∈ D, (∑ r ∈ d.powerset, y r) * x d := by
  unfold trSel
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d h => ?_
  simp only [mul_ite,mul_zero,←sum_filter]
  have he : D.filter (fun r => r ⊆ d) = d.powerset := by
    ext r
    simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
    exact hd d h r
  rw [he,sum_mul]

private lemma invertSel (D : Finset (Finset ℕ)) (w x : Finset ℕ → ℝ) (G : ℝ)
    (hd : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D)
    (hx : ∀ d ∈ D, x d = (-1:ℝ)^d.card / G * trSel D w d) (r) (hr : r ∈ D) :
    trSel D x r = (-1:ℝ)^r.card / G * w r := by
  let y := fun d : Finset ℕ => if r ⊆ d then (-1:ℝ)^d.card / G else 0
  have he : trSel D x r = ∑ d ∈ D, y d * trSel D w d := by
    refine sum_congr rfl fun d h => ?_
    by_cases h' : r ⊆ d <;> simp [y,h',hx d h]
  rw [he,upperSwap D w y hd]
  have hh (d : Finset ℕ) : (∑ s ∈ d.powerset, y s) =
      (if r = d then (-1:ℝ)^r.card else 0) / G := by
    rw [←intervalSigns,sum_div]
    refine sum_congr rfl fun s _ => ?_
    simp only [y,ite_div,zero_div]
  simp_rw [hh]
  rw [sum_eq_single_of_mem r hr]
  · simp
  intro d _ h
  simp [h.symm]

private lemma diagSel (D : Finset (Finset ℕ)) (H w : Finset ℕ → ℝ)
    (hd : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D)
    (hk : ∀ d ∈ D, ∀ e ∈ D, H (d ∪ e) =
      H d * H e * ∑ r ∈ (d ∩ e).powerset, (w r)⁻¹) (b : Finset ℕ → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D, b d * b e * H (d ∪ e)) =
      ∑ r ∈ D, (w r)⁻¹ * (trSel D (fun d => b d * H d) r)^2 := by
  let x := fun d => b d * H d
  let y := fun r => (w r)⁻¹ * trSel D x r
  have he (r) : (w r)⁻¹ * (trSel D x r)^2 = y r * trSel D x r := by
    rw [sq,←mul_assoc]
  change _ = ∑ r ∈ D, (w r)⁻¹ * (trSel D x r)^2
  simp_rw [he]
  rw [upperSwap D x y hd]
  refine sum_congr rfl fun d h => ?_
  unfold y trSel
  simp only [mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun e h' => ?_
  rw [hk d h e h']
  simp only [mul_ite,mul_zero,←sum_filter]
  have hu : d.powerset.filter (fun r => r ⊆ e) = (d ∩ e).powerset := by
    ext r
    simp
  rw [hu,←sum_mul]
  unfold x
  ring

private lemma boxBound (D : Finset (Finset ℕ)) (g : ℕ → ℝ)
    (hd : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D)
    (hw : ∀ d ∈ D, 0 ≤ ∏ p ∈ d, g p) (d : Finset ℕ) :
    (∏ p ∈ d, (1+g p)) *
      (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), ∏ p ∈ b, g p) ≤
      ∑ b ∈ D, ∏ p ∈ b, g p := by
  let L := D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D)
  let T := d.powerset ×ˢ L
  let f := fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2
  have prop (x) (hx : x ∈ T) : f x ∈ D ∧ f x ∩ d = x.1 ∧ f x \ d = x.2 ∧ Disjoint x.1 x.2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    have hs := mem_powerset.mp hx
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hy
    refine ⟨hd _ hb _ (union_subset (hs.trans subset_union_right) subset_union_left),?_,?_,
      (ha.mono_right hs).symm⟩
    · ext p
      simp only [f,mem_inter,mem_union]
      have h1 : p ∈ x.1 → p ∈ d := fun h => hs h
      have h2 : p ∈ x.2 → p ∉ d := fun h => disjoint_left.mp ha h
      tauto
    ext p
    simp only [f,mem_sdiff,mem_union]
    have h1 : p ∈ x.1 → p ∈ d := fun h => hs h
    have h2 : p ∈ x.2 → p ∉ d := fun h => disjoint_left.mp ha h
    tauto
  have hi : Set.InjOn f (↑T) := by
    intro x hx y hy h
    have h1 := (prop x hx).2
    rw [h] at h1
    exact Prod.ext (h1.1.symm.trans (prop y hy).2.1) (h1.2.1.symm.trans (prop y hy).2.2.1)
  have hs : T.image f ⊆ D := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (prop x hx).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun b hb _ => hw b hb))
  rw [sum_image hi,prod_one_add,sum_mul_sum,←sum_product']
  exact le_of_eq (sum_congr rfl fun x hx => (prod_union (f:=g) (prop x hx).2.2.2).symm)

private lemma minSel (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (G : ℝ)
    (he : G = ∑ d ∈ D,w d) (hg : 0 < G) (hw : ∀ d ∈ D, 0 < w d)
    (x : Finset ℕ → ℝ) (hx : ∑ r ∈ D, (-1:ℝ)^r.card * x r = 1) :
    1/G ≤ ∑ r ∈ D, (w r)⁻¹ * (x r)^2 := by
  have hh : ∀ r ∈ D, 2/G*((-1:ℝ)^r.card*x r) - w r/G^2 ≤ (w r)⁻¹ * (x r)^2 := by
    intro r hr
    have hp := hw r hr
    have ht : ((-1:ℝ)^r.card)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
    have hs := sq_nonneg (G*x r - (-1:ℝ)^r.card*w r)
    rw [sub_sq,mul_pow,mul_pow,ht] at hs
    field_simp
    linarith only [hs]
  apply le_trans _ (sum_le_sum hh)
  rw [sum_sub_distrib,←mul_sum,←sum_div,←he,hx]
  exact le_of_eq (by field_simp;ring)

private lemma supSel (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (G : ℝ)
    (he : G = ∑ d ∈ D,w d) (hg : 0 < G) (hw : ∀ d ∈ D, 0 < w d)
    (x : Finset ℕ → ℝ) (hx : ∀ r ∈ D, x r = (-1:ℝ)^r.card/G*w r) :
    (∑ r ∈ D, (w r)⁻¹ * (x r)^2) = 1/G := by
  calc
    _ = ∑ r ∈ D,w r/G^2 := by
      refine sum_congr rfl fun r hr => ?_
      have hp := hw r hr
      have ht : ((-1:ℝ)^r.card)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
      rw [hx r hr,mul_pow,div_pow,ht]
      field_simp
    _ = _ := by rw [←sum_div,←he];field_simp

private lemma superSum (D : Finset (Finset ℕ)) (g : ℕ → ℝ)
    (hd : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D) (d : Finset ℕ) :
    trSel D (fun b => ∏ p ∈ b, g p) d =
      (∏ p ∈ d, g p) * ∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), ∏ p ∈ b, g p := by
  unfold trSel
  rw [←sum_filter,mul_sum]
  refine sum_bij' (fun b _ => b \ d) (fun b _ => b ∪ d) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨h,hs⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hd b h _ sdiff_subset,sdiff_disjoint,by rwa [sdiff_union_of_subset hs]⟩
  · intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).2.2,subset_union_right⟩
  · intro b hb
    exact sdiff_union_of_subset (mem_filter.mp hb).2
  · intro b hb
    have hh := (mem_filter.mp hb).2.1
    ext p
    simp only [mem_sdiff,mem_union]
    have h : p ∈ b → p ∉ d := fun h => disjoint_left.mp hh h
    tauto
  intro b hb
  rw [mul_comm,prod_sdiff (mem_filter.mp hb).2]

theorem JT.optimal : (by
  classical
  exact ∀ (P : Finset ℕ) (D : Finset (Finset ℕ)) (h : ℕ → ℝ),
    ∅ ∈ D → D ⊆ P.powerset →
    (∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D) →
    (∀ p ∈ P, 0 < h p ∧ h p < 1) →
    let g := fun p : ℕ => h p / (1-h p)
    let w := fun d : Finset ℕ => ∏ p ∈ d, g p
    let G := ∑ d ∈ D, w d
    let F := fun a : Finset ℕ → ℝ =>
      ∑ d ∈ D, ∑ e ∈ D, a d * a e * (∏ p ∈ d ∪ e, h p)
    let a := fun d : Finset ℕ =>
      (-1 : ℝ)^d.card / G * (∏ p ∈ d, (1+g p)) *
        (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)
    let c := fun f : Finset ℕ =>
      ∑ d ∈ D, ∑ e ∈ D.filter (fun e => d ∪ e = f), a d * a e
    (∀ b : Finset ℕ → ℝ, b ∅ = 1 → 1/G ≤ F b) ∧
    a ∅ = 1 ∧ F a = 1/G ∧ (∀ d ∈ D, |a d| ≤ 1) ∧
    (∀ S ∈ P.powerset, |c S| ≤ (3 : ℝ)^S.card ∧
      (∑ f ∈ S.powerset, c f) = (∑ d ∈ D.filter (fun d => d ⊆ S), a d)^2)) := by
  classical
  intro P D h he hs hd hp g w G F a c
  let H := fun d : Finset ℕ => ∏ p ∈ d, h p
  have hg (p) (h' : p ∈ P) : 0 < g p := div_pos (hp p h').1 (sub_pos.mpr (hp p h').2)
  have hw (d) (h' : d ∈ D) : 0 < w d := prod_pos fun p hq => hg p (mem_powerset.mp (hs h') hq)
  have hG : 0 < G := sum_pos hw ⟨∅,he⟩
  have hk (d) (hd' : d ∈ D) (e) (_ : e ∈ D) :
      H (d ∪ e) = H d * H e * ∑ r ∈ (d ∩ e).powerset, (w r)⁻¹ := by
    have hh : H (d ∩ e) * (∑ r ∈ (d ∩ e).powerset, (w r)⁻¹) = 1 := by
      unfold w H
      simp_rw [←prod_inv_distrib]
      rw [←prod_one_add,←prod_mul_distrib]
      refine prod_eq_one fun p hq => ?_
      obtain ⟨h1,h2⟩ := hp p (mem_powerset.mp (hs hd') (mem_inter.mp hq).1)
      unfold g
      rw [inv_div]
      field_simp
      ring
    have hu : H (d ∪ e) * H (d ∩ e) = H d * H e := prod_union_inter
    rw [←hu,mul_assoc,hh,mul_one]
  have ha (d) (hh : d ∈ D) : a d * H d = (-1:ℝ)^d.card / G * trSel D w d := by
    have hu : (∏ p ∈ d, (1+g p)) * H d = w d := by
      unfold H w
      rw [←prod_mul_distrib]
      refine prod_congr rfl fun p hq => ?_
      obtain ⟨h1,h2⟩ := hp p (mem_powerset.mp (hs hh) hq)
      have hl := sub_pos.mpr h2
      unfold g
      field_simp
      ring
    have ht := superSum D g hd d
    change trSel D w d = w d * ∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b at ht
    rw [ht,←hu]
    unfold a
    ring
  have habs (d) (hh : d ∈ D) : |a d| ≤ 1 := by
    have hx : 0 ≤ (∏ p ∈ d, (1+g p)) := prod_nonneg fun p hq => add_nonneg zero_le_one (hg p (mem_powerset.mp (hs hh) hq)).le
    have hy : 0 ≤ ∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b :=
      sum_nonneg fun b hb => (hw b (mem_filter.mp hb).1).le
    unfold a
    rw [abs_mul,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos hG,
      abs_of_nonneg hx,abs_of_nonneg hy,mul_assoc,one_div,inv_mul_le_iff₀ hG,mul_one]
    exact boxBound D g hd (fun b hb => (hw b hb).le) d
  refine ⟨?_,?_,?_,habs,fun S _ => ⟨labelBound D a habs S,labelSum D a S⟩⟩
  · intro b hb
    unfold F
    rw [diagSel D H w hd hk b]
    apply minSel D w G rfl hG hw
    rw [upperSwap D _ _ hd]
    have hh (d : Finset ℕ) : (∑ s ∈ d.powerset, (-1:ℝ)^s.card) = if d = ∅ then 1 else 0 := by
      simpa using (prod_one_add (f:=fun _ : ℕ => (-1:ℝ)) d).symm.trans
        (by simp [zero_pow_eq] : (∏ _x ∈ d, (1+(-1:ℝ))) = if d = ∅ then 1 else 0)
    simp_rw [hh]
    simp [he,hb,H]
  · have ht : D.filter (fun b => Disjoint b (∅:Finset ℕ) ∧ b ∪ ∅ ∈ D) = D := by
      ext b
      simp
    unfold a
    rw [ht]
    change (-1:ℝ)^(∅:Finset ℕ).card / G * (∏ p ∈ (∅:Finset ℕ), (1+g p)) * G = 1
    simp [hG.ne']
  · unfold F
    rw [diagSel D H w hd hk a]
    exact supSel D w G rfl hG hw _ (invertSel D w _ G hd ha)
