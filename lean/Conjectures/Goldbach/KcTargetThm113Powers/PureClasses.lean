import Conjectures.Goldbach.KcTargetThm113Powers.ChangedTop

namespace GoldbachAppendixC.Pure
open Finset ChowlaRMC ChowlaRUON Classical
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

private def products (T : Fin 7 → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset T).image (fun f => ∏ i, f i)

private lemma products_card (T : Fin 7 → Finset ℕ) (N : ℕ) (h : ∀ i, (T i).card≤N) :
    (products T).card≤N^7 := by
  calc _ ≤ (Fintype.piFinset T).card := card_image_le
       _ = ∏ i, (T i).card := Fintype.card_piFinset _
       _ ≤ ∏ _i : Fin 7,N := prod_le_prod fun i _ => h i
       _ = _ := by simp

/-- All b' come from the single terminal memory of a row. -/
def departingProducts (P : KcThm26.CM.MomentParams) (m : ℕ) (r : SplitRow P) : Finset ℕ :=
  let M := P.stored (storeMemory P r.1 r.2.val)
  if M.card ≤ m then products (fun _ => M) else ∅

theorem departingProducts_card (P : KcThm26.CM.MomentParams) (m : ℕ) (r : SplitRow P) :
    (departingProducts P m r).card ≤ m^7 := by
  dsimp only [departingProducts]
  split_ifs with h
  · exact products_card _ m (fun _ => h)
  · simp

theorem mem_departingProducts (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Changed.LiveFork P m keep r) (hH : 4≤P.H) (hJ : P.Jp=range 7) :
    f.1.1.1.val.2/f.1.2.val∈departingProducts P m r := by
  obtain ⟨hr,hf⟩ := (mem_filter.mp f.2.property).2
  let M := P.stored (storeMemory P r.1 r.2.val)
  have hmem := terminal_memory P m keep r hr
  have hms : M.card ≤ m := by
    rw [show M=P.stored f.2.val.2 by rw [hmem],P.stored_card]
    by_contra hh
    have hraw := hr.1.1.2.2.2.2.2
    simp [raw,KcThm26.CM.MomentParams.kernelMatrix,hh] at hraw
  change _∈ if M.card ≤ m then products (fun _ => M) else ∅
  rw [ite_eq_left hms]
  let b := f.1.1.1.val.2/f.1.2.val
  have ha := hf.1.1.2.2.1.1
  rw [show f.1.1.1.val.2.gcd f.2.val.1.val.2=f.1.2.val from hf.2] at ha
  have ha' := (mem_filter.mp ha).2
  let t (i : Fin 7) := markAt P i.val b
  refine mem_image.mpr ⟨t,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    have hi : i.val∈P.Jp := hJ ▸ mem_range.mpr i.isLt
    have hpin := ((KcThm26.CM.factors_spec ha').1 i.val hi).1
    have hd := KcThm26.CM.factor_dvd ha' hi
    have hl := departing_line P m keep _ _ hf (t i) hpin hd hH
    change t i∈P.stored (storeMemory P r.1 r.2.val)
    rw [←hmem,P.stored_iff]
    rw [hl]; simp
  · have hh : b=∏ i∈P.Jp,markAt P i b := (KcThm26.CM.factors_spec ha').2
    change (∏ i : Fin 7,markAt P i.val b)=b
    rw [Fin.prod_univ_eq_prod_range (fun i => markAt P i b)]
    simpa only [hJ] using hh.symm

/-- A changed part chooses at most one active mark in each interval. -/
def quotientProducts (P : KcThm26.CM.MomentParams) (r : SplitRow P) : Finset ℕ :=
  (products (fun i => insert 1 (KcThm26.CM.members P.lam P.H r.2.val i.val))).erase 1

private theorem memberCount (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4≤P.H)
    (i : ℕ) (hi : i∈P.Jp) : (KcThm26.CM.members P.lam P.H r.2.val i).card≤P.Jn := by
  let c := r.1.1.val.2
  let d := r.2.val
  obtain ⟨b,hb,hd⟩ := mem_image.mp r.2.property
  obtain ⟨hbd,hbA,_⟩ := mem_filter.mp hb
  have hbc := (Nat.mem_divisors.mp hbd).1
  have hc := KcThm26.CM.prodcard_members hH (mem_filter.mp (P.state_props r.1.1.property).2.2.2.1).2
  have hprod : d*b=c := by change _ = d at hd; rw [←hd]; exact Nat.div_mul_cancel hbc
  have hcop := (Nat.squarefree_mul_iff.mp (show Squarefree (d*b) from hprod.symm ▸ hc.1)).1
  let p := markAt P i b
  have hact := (mem_filter.mp hbA).2
  have hpr := (KcThm26.CM.factors_spec hact).1 i hi
  have hpb : p∣b := KcThm26.CM.factor_dvd hact hi
  have hpc : p∈KcThm26.CM.members P.lam P.H c i := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hpr.1,hpb.trans hbc,(P.state_props r.1.1.property).2.1⟩,hpr⟩
  have hsub : KcThm26.CM.members P.lam P.H d i ⊆ (KcThm26.CM.members P.lam P.H c i).erase p := by
    intro l hl
    obtain ⟨hl₁,hl₂⟩ := mem_filter.mp hl
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨Nat.primeFactors_mono (show d∣c from ⟨b,hprod.symm⟩)
      (P.state_props r.1.1.property).2.1 hl₁,hl₂⟩⟩
    rintro rfl
    exact hpr.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hl₁) hpb)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hpc,(mem_powersetCard.mp (hc.2.1 i hi)).2] at hcard
  simpa using hcard

theorem quotientProducts_card (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4≤P.H)
    (hJ : P.Jp=range 7) : (quotientProducts P r).card≤(P.Jn+1)^7 := by
  exact card_erase_le.trans (products_card _ _ fun i => (card_insert_le ..).trans
    (Nat.add_le_add_right (memberCount P r hH i.val (hJ ▸ mem_range.mpr i.isLt)) 1))

private theorem subset_marks (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4≤P.H)
    (hJ : P.Jp=range 7) {a e : ℕ} (ha : a∈P.active) (hea : e∣a) (hed : e∣r.2.val)
    (hd : r.2.val≠0) (hsq : Squarefree e) (he : 1<e) : e∈quotientProducts P r := by
  classical
  let t i := markAt P i a
  let I := (range 7).filter fun i => t i∣e
  have hact := (mem_filter.mp ha).2
  have spec := KcThm26.CM.factors_spec hact
  have hmem (i : ℕ) (hi : i<7) : KcThm26.CM.inIntP P.lam P.H i (t i) := spec.1 _ (hJ ▸ mem_range.mpr hi)
  have hposA : 0<a := by
    rw [spec.2]
    exact prod_pos fun i hi => (spec.1 i hi).1.pos
  have himage : I.image t=e.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨hi,hie⟩ := mem_filter.mp hi
      exact Nat.mem_primeFactors.mpr ⟨(hmem i (mem_range.mp hi)).1,hie,by omega⟩
    · intro hp
      have hpa := Nat.primeFactors_mono hea hposA.ne' hp
      rw [KcThm26.CM.factors_image hH hact] at hpa
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hpa
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hJ ▸ hi,Nat.dvd_of_mem_primeFactors hp⟩,rfl⟩
  have hinj : Set.InjOn t (I:Set ℕ) := by
    intro i hi j hj heq
    by_contra hne
    have h₁ := hmem _ (mem_range.mp (mem_filter.mp hi).1)
    have h₂ := hmem _ (mem_range.mp (mem_filter.mp hj).1)
    rw [heq] at h₁
    exact KcThm26.CM.ADPARAMS_inInt_disjoint (lam:=P.lam) hH hne h₁.2.2 h₂.2.2
  let ch (i : ℕ) := if t i∣e then t i else 1
  have prod_eq : (∏i : Fin 7, ch i.val)=e := by
    rw [Fin.prod_univ_eq_prod_range ch]
    change (∏i∈range 7,if t i∣e then t i else 1)=e
    rw [←prod_filter]
    change (∏i∈I,t i)=_
    calc (∏i∈I,t i) = ∏p∈I.image t,p := (prod_image (f:=fun p : ℕ => p) hinj).symm
         _ = e := by rw [himage,Nat.prod_primeFactors_of_squarefree hsq]
  apply mem_erase.mpr
  refine ⟨by omega,mem_image.mpr ⟨fun i => ch i.val,Fintype.mem_piFinset.mpr ?_,prod_eq⟩⟩
  intro i
  by_cases hp : t i.val∣e
  · simp only [ch,ite_eq_left hp]
    exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hmem _ i.isLt).1,hp.trans hed,hd⟩,hmem _ i.isLt⟩)
  · simp [ch,hp]

theorem mem_quotientProducts (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (r : SplitRow P) (f : Changed.LiveFork P m keep r) (hH : 4≤P.H) (hD : 1≤P.D)
    (hJ : P.Jp=range 7) (hneq : f.1.2.val≠r.2.val) :
    1<r.2.val/(r.2.val.gcd f.1.2.val) ∧ r.2.val/(r.2.val.gcd f.1.2.val)∈quotientProducts P r := by
  let d := r.2.val
  let d' := f.1.2.val
  let c := f.2.val.1.val.2
  let g := d.gcd d'
  let e := d/g
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp f.2.property).2
  have hd₁ : P.D≤d := by change P.D≤r.2.val; exact h₁.2 ▸ h₁.1.1.2.2.1.2.2.1
  have hd₂ : d'<2*P.D := by change f.1.2.val<_; exact h₂.2 ▸ h₂.1.1.2.2.1.2.2.2.1
  have hd₂' : P.D≤d' := by change _≤f.1.2.val; exact h₂.2 ▸ h₂.1.1.2.2.1.2.2.1
  have hdp : 0<d := hD.trans hd₁
  have hdp' : 0<d' := hD.trans hd₂'
  have hq : g*e=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')
  have hdvd : e∣d := ⟨g,by rw [←hq,mul_comm]⟩
  have hge : 1<e := by
    have hep := Nat.pos_of_mul_pos_left (hq.symm ▸ hdp)
    by_contra! h
    have he : e=1 := by omega
    rw [he,mul_one] at hq
    have hgdd : g∣d' := Nat.gcd_dvd_right d d'
    rw [hq] at hgdd
    obtain ⟨k,hk⟩ := hgdd
    have hk1 : 0<k := Nat.pos_of_mul_pos_left (hk ▸ hdp')
    have hk2 : k<2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=d)
      rw [←hk]; omega
    have : k=1 := by omega
    exact hneq (by change d'=d; rwa [this,mul_one] at hk)
  obtain ⟨_,_,_,_,hcol,_,ha',_⟩ := fork_arithmetic P m keep r f hH hD
  have ha := h₂.1.1.2.2.1.2.1
  rw [show f.1.1.1.val.2.gcd c=d' from h₂.2] at ha
  have hsq := (KcThm26.CM.prodcard_members hH (mem_filter.mp (P.state_props f.2.val.1.property).2.2.2.1).2).1
  have hcd : d∣c := by change r.2.val ∣ c; exact h₁.2 ▸ Nat.gcd_dvd_right _ _
  have hea : e ∣ c/d' := by rw [ha']; exact dvd_mul_right .. 
  exact ⟨hge,subset_marks P r hH hJ ha hea hdvd hdp.ne' (hsq.squarefree_of_dvd (hdvd.trans hcd)) hge⟩

/-- The weighted cardinal estimate (C.17), using one optional prime per
marking interval and discarding the all-empty product. -/
theorem quotientProducts_reciprocal (P : KcThm26.CM.MomentParams) (r : SplitRow P) (hH : 4≤P.H)
    (hJ : P.Jp=range 7) (hscale : (P.Jn:ℝ)*Real.exp (-P.firstScale)≤1) :
    (∑e∈quotientProducts P r, (1:ℝ)/e) ≤ 128*P.Jn*Real.exp (-P.firstScale) := by
  classical
  let M (i : Fin 7) := KcThm26.CM.members P.lam P.H r.2.val i.val
  let T i := insert 1 (M i)
  let u := (P.Jn:ℝ)*Real.exp (-P.firstScale)
  have hu : 0≤u := by dsimp [u]; positivity
  have hweight (i : Fin 7) : ∑ p∈T i, (1:ℝ)/p ≤ 1+u := by
    have hi : i.val∈P.Jp := hJ ▸ mem_range.mpr i.isLt
    have h1 : 1∉M i := fun h => Nat.not_prime_one ((mem_filter.mp h).2.1)
    rw [sum_insert h1]; norm_num
    calc (∑ p∈M i, (p:ℝ)⁻¹) ≤ ∑ _p∈M i, Real.exp (-P.firstScale) := by
           apply sum_le_sum
           intro p hp
           have hmark := (mem_filter.mp hp).2
           have hlow := (Real.exp_le_exp.mpr (P.firstScale_le hi)).trans hmark.2.2.1.le
           rw [Real.exp_neg]
           exact inv_anti₀ (Real.exp_pos _) hlow
         _ = ((M i).card:ℝ)*Real.exp (-P.firstScale) := by simp
         _ ≤ u := mul_le_mul_of_nonneg_right (by exact_mod_cast memberCount P r hH i.val hi) (Real.exp_pos _).le
  have hprod : (∑ e∈products T, (1:ℝ)/e) ≤ (1+u)^7 := by
    have hh := sum_image_le_of_nonneg (s:=Fintype.piFinset T) (g:=fun f => ∏ i,f i) (f:=fun n : ℕ => (1:ℝ)/n) (by intro a ha; positivity)
    have heq : (∑ f∈Fintype.piFinset T, (1:ℝ)/(∏ i, f i:ℕ))=∏ i,∑ p∈T i,(1:ℝ)/p := by
      rw [prod_univ_sum]; simp [one_div]
    calc (∑ e∈products T, (1:ℝ)/e) ≤ _ := hh
         _ = _ := heq
         _ ≤ ∏ _i : Fin 7,(1+u) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun i _ => hweight i)
         _ = _ := by simp
  have h1 : 1∈products T := mem_image.mpr ⟨fun _ => 1,Fintype.mem_piFinset.mpr (fun i => mem_insert_self ..),by simp⟩
  have hsum := sum_erase_add (products T) (fun e => (1:ℝ)/e) h1
  change (∑ e∈(products T).erase 1,(1:ℝ)/e)≤_
  have hpoly (n : ℕ) (hn : 1≤n) : u^n ≤ u := by simpa using pow_le_pow_of_le_one hu hscale hn
  have hbin : (1+u)^7 ≤ 1+127*u := by
    nlinarith only [hpoly 2 (by decide),hpoly 3 (by decide),hpoly 4 (by decide),hpoly 5 (by decide),
      hpoly 6 (by decide),hpoly 7 (by decide)]
  have hh := hprod.trans hbin
  simp only [Nat.cast_one,div_one] at hsum
  change (∑ e∈(products T).erase 1,(1:ℝ)/e)≤128*(P.Jn:ℝ)*Real.exp (-P.firstScale)
  dsimp only [u] at hh hu; linarith

end
end GoldbachAppendixC.Pure
