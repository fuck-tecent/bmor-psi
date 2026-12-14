import Mathlib

open Finset
namespace TripleDeform

private theorem many {k : ℕ} (hk : k = 5) (t : Fin k → ℝ)
    (bound : ∀ A : Finset (Fin k), A.card = 4 →
      (∑ i ∈ A, t i) < 1) :
    6 ≤ (((univ : Finset (Fin k)).powersetCard 2).filter
      (fun A => (∑ i ∈ A, t i) < (1)/2)).card := by
  classical
  let U : Finset (Fin k) := univ
  have hU : U.card = 5 := by simp [U, hk]
  obtain ⟨a, ha, hm⟩ := U.exists_max_image t (card_pos.mp (by omega))
  let p := fun A : Finset (Fin k) => (∑ i ∈ A, t i) < (1)/2
  change 6 ≤ ((U.powersetCard 2).filter p).card
  by_cases h : ∀ A ∈ (U.erase a).powersetCard 2, p A
  · have he : ((U.erase a).powersetCard 2).card = 6 := by
      rw [card_powersetCard, card_erase_of_mem ha, hU]; decide
    rw [← he]
    exact card_le_card (fun A hA => mem_filter.mpr
      ⟨powersetCard_mono (erase_subset a U) hA, h A hA⟩)
  push Not at h
  obtain ⟨A, hA, hL⟩ := h
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hA
  have haA : a ∉ A := fun h' => (mem_erase.mp (hsub h')).1 rfl
  have hs : ((U.powersetCard 2).filter (fun B => ¬p B)) ⊆ (insert a A).powersetCard 2 := by
    intro B hB
    obtain ⟨hB, hb⟩ := mem_filter.mp hB
    obtain ⟨hBU, h2⟩ := mem_powersetCard.mp hB
    refine mem_powersetCard.mpr ⟨?_, h2⟩
    intro i hi
    by_contra hi'
    simp only [mem_insert, not_or] at hi'
    have h4 : (insert i (insert a A)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hi']), card_insert_of_notMem haA, hc]
    have hlt := bound _ h4
    rw [sum_insert (by simp [hi']), sum_insert haA] at hlt
    have hu := sum_le_card_nsmul (B.erase i) t (t a)
      (fun j hj => hm j (hBU (mem_of_mem_erase hj)))
    rw [card_erase_of_mem hi, h2, show 2-1=1 by rfl, one_smul] at hu
    have he := sum_erase_add B t hi
    unfold p at hb hL
    linarith
  have h3 := card_le_card hs
  rw [card_powersetCard, card_insert_of_notMem haA, hc, show Nat.choose (2+1) 2 = 3 by decide] at h3
  have h10 := card_filter_add_card_filter_not (s := U.powersetCard 2) p
  rw [card_powersetCard, hU, show Nat.choose 5 2 = 10 by decide] at h10
  omega

private theorem cost (u K : ℝ) (hu : 1 ≤ u) (hv : u ≤ 5) (R : ℕ) (hR : R ≤ 4) :
    let C := fun h : ℝ => h - K * max h 0
    C (6-(1+u)*R) - C (6-(1+1)*R) =
      (u-1) * ((K-1)*(R : ℝ) - 3*K*(Nat.choose R 3 : ℝ) +
        8*K*(Nat.choose R 4 : ℝ)) - (if R = 2 then 2*K*max (u-2) 0 else 0) := by
  intro C
  unfold C
  interval_cases R <;> norm_num [Nat.choose]
  · rw [max_eq_left (by linarith)]
    ring
  · by_cases h : u ≤ 2
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      ring
    rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

variable {k : ℕ} (t : Fin k → ℝ)
private noncomputable def cnt (j : ℕ) : ℝ :=
  (((univ : Finset (Fin k)).powersetCard j).filter fun A => (∑ i ∈ A, t i) < 1/2).card

private theorem formula (ht : ∀ i, 1/8 < t i) (u : ℝ) :
    (∑ A ∈ (univ : Finset (Fin k)).powerset.filter (fun A => (∑ i ∈ A, t i) < 1/2),
      (-1:ℝ)^A.card * (if A.card = 3 then u else 1)) =
    1 - cnt t 1 + cnt t 2 - u * cnt t 3 := by
  classical
  let S := (univ : Finset (Fin k)).powerset.filter (fun A => (∑ i ∈ A, t i) < 1/2)
  have hS : ∀ A ∈ S, A.card ∈ range 4 := by
    intro A hA
    rw [mem_range]
    by_contra! ha
    have hd := sum_lt_sum_of_nonempty (s := A) (f := fun _ => (1:ℝ)/8) (g := t)
      (card_pos.mp (by omega)) (fun i _ => ht i)
    rw [sum_const,nsmul_eq_mul] at hd
    linarith only [hd,(mem_filter.mp hA).2,show (4:ℝ) ≤ A.card by exact_mod_cast ha]
  have main : (∑ A ∈ S, (-1:ℝ)^A.card * (if A.card = 3 then u else 1)) =
      ∑ j ∈ range 4, cnt t j * ((-1:ℝ)^j * (if j = 3 then u else 1)) := by
    rw [←sum_fiberwise_of_maps_to (g:=Finset.card) hS]
    apply sum_congr rfl
    intro j _
    have hh : S.filter (fun A => A.card = j) =
        ((univ : Finset (Fin k)).powersetCard j).filter (fun A => (∑ i ∈ A, t i) < 1/2) := by
      ext A
      simp [S,mem_powersetCard,and_comm]
    rw [hh]
    unfold cnt
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro A ha
    rw [(mem_powersetCard.mp (mem_filter.mp ha).1).2]
  rw [main]
  have h0 : cnt t 0 = 1 := by
    have h : (univ : Finset (Fin k)).powersetCard 0 = {∅} := by
      ext A
      simp
    unfold cnt
    rw [h,filter_eq_self.mpr]
    · simp
    intro A hA
    obtain rfl := mem_singleton.mp hA
    norm_num
  norm_num [sum_range_succ,h0]
  <;> ring

private theorem counts (ht : ∀ i, 1/8 < t i) (hs : (∑ i, t i) = 1)
    (hav : ∀ A : Finset (Fin k), A ≠ univ → (∑ i ∈ A, t i) ≠ 1/2) :
    let R := (((univ : Finset (Fin k)).powersetCard 2).filter (fun A => 1/2 < ∑ i ∈ A, t i)).card
    (k = 2 → cnt t 1 = 1 ∧ cnt t 2 = 0 ∧ cnt t 3 = 0) ∧
    (k = 3 → cnt t 1 + cnt t 2 = 3 ∧ cnt t 3 = 0) ∧
    (k = 4 → cnt t 1 + cnt t 3 = 4 ∧ cnt t 2 = 3) ∧
    (k = 5 → cnt t 1 = 5 ∧ cnt t 2 + R = 10 ∧ cnt t 3 = R ∧ R ≤ 4) ∧
    (k = 6 → cnt t 1 = 6 ∧ cnt t 2 = 15 ∧ cnt t 3 = 10) := by
  classical
  intro R
  let U : Finset (Fin k) := univ
  let T := fun A : Finset (Fin k) => ∑ i ∈ A, t i
  let ν : ℝ := 1/8
  have cu : U.card = k := by simp [U]
  have tc (A : Finset (Fin k)) : T A + T Aᶜ = 1 := (sum_add_sum_compl A t).trans hs
  have lt (A : Finset (Fin k)) (h : A.card < k) :
      T A < 1 - ((k - A.card : ℕ) : ℝ) * ν := by
    have cc : Aᶜ.card = k - A.card := by rw [card_compl, Fintype.card_fin]
    have H := sum_lt_sum_of_nonempty (s := Aᶜ) (f := fun _ => ν) (g := t)
      (card_pos.mp (by omega)) (fun i _ => ht i)
    rw [sum_const, nsmul_eq_mul, cc] at H
    change _ < T Aᶜ at H
    linarith [tc A]
  have full (j : ℕ) (hj : j < k)
      (hx : 1 - ((k - j : ℕ) : ℝ) * ν ≤ (1/2)) : cnt t j = k.choose j := by
    have hf : (U.powersetCard j).filter (fun A => T A < (1/2)) = U.powersetCard j := by
      apply filter_eq_self.mpr
      intro A hA
      have he := (mem_powersetCard.mp hA).2
      exact lt_of_lt_of_le (lt A (by omega)) (by rwa [he])
    unfold cnt
    unfold U T at hf
    rw [hf, card_powersetCard, cu]
  have zero (j : ℕ) (hj : k ≤ j) (hx : (1:ℝ)/2 ≤ 1) : cnt t j = 0 := by
    have hf : (U.powersetCard j).filter (fun A => T A < (1/2)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hm, H⟩ := mem_filter.mp ha
      obtain ⟨hsu, hcard⟩ := mem_powersetCard.mp hm
      have he := eq_of_subset_of_card_le hsu (by omega)
      rw [he] at H
      exact (not_lt.mpr (hx.trans_eq hs.symm)) H
    unfold cnt
    unfold U T at hf
    rw [hf]; simp
  have comp (j l : ℕ) (hj : 0 < j) (hl' : 0 < l) (he : j+l = k) :
      cnt t j + cnt t l = k.choose j := by
    let p := fun A => T A < 1/2
    have hh : ((U.powersetCard j).filter (fun A => ¬p A)).card =
        ((U.powersetCard l).filter p).card := by
      apply card_bij (fun A _ => Aᶜ)
      · intro A hA
        obtain ⟨hm, h⟩ := mem_filter.mp hA
        have ha := (mem_powersetCard.mp hm).2
        have hne : A ≠ U := by intro h; rw [h, cu] at ha; omega
        have ht' := hav A hne
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
        · rw [card_compl, Fintype.card_fin]; omega
        · unfold p at *
          have hbig : 1/2 < T A := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht')
          linarith [tc A]
      · intro A _ C _ h
        simpa using congrArg (fun D : Finset (Fin k) => Dᶜ) h
      · intro A hA
        obtain ⟨hm, h⟩ := mem_filter.mp hA
        have ha := (mem_powersetCard.mp hm).2
        refine ⟨Aᶜ, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, compl_compl _⟩
        · rw [card_compl, Fintype.card_fin]; omega
        · unfold p at *
          linarith [tc A]
    have H := card_filter_add_card_filter_not (s := U.powersetCard j) p
    rw [hh, card_powersetCard, cu] at H
    unfold cnt
    rw [← Nat.cast_add, H]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have ha := comp 1 1 (by decide) (by decide) (by omega)
    norm_num [h,Nat.choose] at ha
    exact ⟨by linarith,zero 2 (by omega) (by norm_num),zero 3 (by omega) (by norm_num)⟩
  · intro h
    have ha := comp 1 2 (by decide) (by decide) (by omega)
    norm_num [h,Nat.choose] at ha
    exact ⟨ha,zero 3 (by omega) (by norm_num)⟩
  · intro h
    have ha := comp 1 3 (by decide) (by decide) (by omega)
    have hb := comp 2 2 (by decide) (by decide) (by omega)
    norm_num [h,Nat.choose] at ha hb
    exact ⟨ha,by linarith⟩
  · intro h
    have ha := comp 2 3 (by decide) (by decide) (by omega)
    have hb := full 1 (by omega) (by norm_num [h,ν])
    norm_num [h,Nat.choose] at ha hb
    have hc : cnt t 2 + R = 10 := by
      have H := card_filter_add_card_filter_not (s := U.powersetCard 2) (fun A => T A < 1/2)
      have H' : (U.powersetCard 2).filter (fun A => ¬ T A < 1/2) =
          (U.powersetCard 2).filter (fun A => 1/2 < T A) := by
        apply filter_congr
        intro A hA
        have h2 := (mem_powersetCard.mp hA).2
        have hne : A ≠ U := by intro he; rw [he, cu] at h2; omega
        have hn := hav A hne
        exact ⟨fun hh => lt_of_le_of_ne (le_of_not_gt hh) hn.symm, fun hh => not_lt.mpr hh.le⟩
      rw [H', card_powersetCard, cu, show k.choose 2 = 10 by rw [h]; decide] at H
      unfold cnt R
      rw [← Nat.cast_add, H]
      norm_num
    have hd : 6 ≤ cnt t 2 := by
      unfold cnt
      norm_cast
      apply many h t
      intro A hA
      have H := lt A (by omega)
      rw [show k-A.card = 1 by omega] at H
      change T A < 1
      norm_num [ν] at H
      linarith
    exact ⟨hb,hc,by linarith,by exact_mod_cast (show (R:ℝ) ≤ 4 by linarith)⟩
  · intro h
    have ha := comp 3 3 (by decide) (by decide) (by omega)
    have hb := full 1 (by omega) (by norm_num [h,ν])
    have hc := full 2 (by omega) (by norm_num [h,ν])
    norm_num [h,Nat.choose] at ha hb hc
    exact ⟨hb,hc,by linarith⟩

private theorem singles (hk : 2 ≤ k) (ht : ∀ i, 1/8 < t i) (hs : (∑ i, t i) = 1)
    (hav : ∀ A : Finset (Fin k), A ≠ univ → (∑ i ∈ A, t i) ≠ 1/2) :
    ((∀ i, t i < 1/2) ∧ ¬(∃ i, 1/2 < t i) ∧ cnt t 1 = k) ∨
    (¬(∀ i, t i < 1/2) ∧ (∃ i, 1/2 < t i) ∧ cnt t 1 = (k:ℝ)-1) := by
  classical
  let U : Finset (Fin k) := univ
  let L := fun A : Finset (Fin k) => (∑ i ∈ A, t i) < 1/2
  by_cases hh : ∀ i, t i < 1/2
  · left
    refine ⟨hh,fun ⟨i,h⟩ => (hh i).not_ge h.le,?_⟩
    have he : (U.powersetCard 1).filter L = U.powersetCard 1 := by
      apply filter_eq_self.mpr
      intro A hA
      obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
      simpa [L] using hh i
    change (((U.powersetCard 1).filter L).card:ℝ) = k
    rw [he,card_powersetCard]
    simp [U]
  right
  refine ⟨hh,?_⟩
  push Not at hh
  obtain ⟨a,ha⟩ := hh
  have hne : ({a}:Finset (Fin k)) ≠ univ := by
    intro e
    have he := congrArg Finset.card e
    simp at he
    omega
  have ht' := hav {a} hne
  rw [sum_singleton] at ht'
  have hhi := lt_of_le_of_ne ha ht'.symm
  refine ⟨⟨a,hhi⟩,?_⟩
  have he : (U.powersetCard 1).filter (fun A => ¬ L A) = {{a}} := by
    ext A
    constructor
    · intro hA
      obtain ⟨hA,h⟩ := mem_filter.mp hA
      obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
      by_cases hi : i = a
      · simp [hi]
      have hb := sum_le_sum_of_subset_of_nonneg (s:=({i,a}:Finset (Fin k)))
        (t:=univ) (f:=t) (subset_univ _) (fun j _ _ => by linarith only [ht j])
      rw [sum_pair hi,hs] at hb
      exact False.elim (h (by unfold L;rw [sum_singleton];linarith))
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp⟩,by simpa [L] using ha⟩
  have hc := card_filter_add_card_filter_not (s:=U.powersetCard 1) L
  rw [he,card_singleton,card_powersetCard,Nat.choose_one_right] at hc
  have hu : U.card = k := by simp [U]
  rw [hu] at hc
  change (((U.powersetCard 1).filter L).card:ℝ) = (k:ℝ)-1
  exact eq_sub_of_add_eq (by exact_mod_cast hc)

end TripleDeform
open TripleDeform

theorem Conjectures.Goldbach.FixedEvenTripleDivisorDeformationCost : (by
  classical
  exact ∀ (k : ℕ) (t : Fin k → ℝ), 2 ≤ k → k ≤ 6 →
    (∀ i, 1/8 < t i) → (∑ i, t i) = 1 →
    let U : Finset (Fin k) := Finset.univ
    let T := fun A : Finset (Fin k) => ∑ i ∈ A, t i
    (∀ A : Finset (Fin k), A ≠ U → T A ≠ 1/2) →
    let H := fun u : ℝ =>
      ∑ A ∈ U.powerset.filter (fun A => T A < 1/2),
        (-1 : ℝ)^A.card * (if A.card = 3 then u else 1)
    ∀ (u K : ℝ), 1 ≤ u → u ≤ 5 → 1 ≤ K →
    let C := fun h : ℝ => h - K * max h 0
    let δ := C (H u) - C (H 1)
    let R := ((U.powersetCard 2).filter (fun A => 1/2 < T A)).card
    (k = 2 → H u = 0 ∧ δ = 0) ∧
    (k = 3 → H u = (if ∀ i, t i < 1/2 then -2 else 0) ∧ δ = 0) ∧
    (k = 4 → H u = (if ∃ i, 1/2 < t i then 1-u else 0) ∧ δ = H u) ∧
    (k = 5 → H u = 6 - (1+u)*(R : ℝ) ∧
      δ = (u-1) * ((K-1)*(R : ℝ) - 3*K*(Nat.choose R 3 : ℝ) +
            8*K*(Nat.choose R 4 : ℝ)) -
          (if R = 2 then 2*K*max (u-2) 0 else 0)) ∧
    (k = 6 → H u = -10*(u-1) ∧ δ = H u)) := by
  classical
  intro k t hk _ ht hs U T hav H u K hu hv _ C δ R
  have hf (x : ℝ) : H x = 1-cnt t 1+cnt t 2-x*cnt t 3 := formula t ht x
  obtain ⟨h2,h3,h4,h5,h6⟩ := counts t ht hs hav
  have h1 := singles t hk ht hs hav
  have hC (x : ℝ) (h : x ≤ 0) : C x = x := by simp [C,max_eq_right h]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨a,b,c⟩ := h2 h
    unfold δ
    simp [hf,a,b,c]
  · intro h
    obtain ⟨a,b⟩ := h3 h
    unfold δ
    rw [hf,hf,b,mul_zero,mul_zero,sub_self]
    rcases h1 with ⟨e,_,d⟩|⟨e,_,d⟩
    · rw [ite_eq_left e]
      conv_rhs at d => rw [h]
      norm_num at d
      exact ⟨by linarith, rfl⟩
    · rw [ite_eq_right e]
      conv_rhs at d => rw [h]
      norm_num at d
      exact ⟨by linarith, rfl⟩
  · intro h
    obtain ⟨a,b⟩ := h4 h
    have h0 : H 1 = 0 := by rw [hf]; linarith
    have hv' : H u = if ∃ i, 1/2 < t i then 1-u else 0 := by
      rw [hf]
      rcases h1 with ⟨_,e,d⟩|⟨_,e,d⟩
      · rw [ite_eq_right e]
        conv_rhs at d => rw [h]
        norm_num at d
        rw [show cnt t 3 = 0 by linarith];linarith
      · rw [ite_eq_left e]
        conv_rhs at d => rw [h]
        norm_num at d
        rw [show cnt t 3 = 1 by linarith];linarith
    have hn : H u ≤ 0 := by rw [hv'];split <;> linarith
    exact ⟨hv',by unfold δ;rw [h0,hC _ hn,hC 0 le_rfl,sub_zero]⟩
  · intro h
    obtain ⟨a,b,c,d⟩ := h5 h
    have he (x : ℝ) : H x = 6-(1+x)*R := by
      rw [hf,a,c]
      change 1-5+cnt t 2-x*R = _
      change cnt t 2 + R = 10 at b
      linarith
    refine ⟨he u,?_⟩
    unfold δ
    rw [he,he]
    exact cost u K hu hv R d
  · intro h
    obtain ⟨a,b,c⟩ := h6 h
    have he (x : ℝ) : H x = -10*(x-1) := by rw [hf,a,b,c];ring
    have hn : H u ≤ 0 := by rw [he];linarith
    have h0 : H 1 = 0 := by rw [he];ring
    exact ⟨he u,by unfold δ;rw [h0,hC _ hn,hC 0 le_rfl,sub_zero]⟩
