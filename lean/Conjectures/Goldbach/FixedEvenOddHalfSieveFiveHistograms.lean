import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace SieveFive

variable {n : ℕ} (t : Fin n → ℝ)

def I (n : ℕ) : Finset (Fin n) := univ
def C (A : Finset (Fin n)) : ℝ := ∑ i ∈ A, t i
abbrev S (x : ℝ) := 98 ≤ x ∧ x ≤ 151
abbrev M (x : ℝ) := 274 ≤ x ∧ x ≤ 301
def low := (I n).filter (fun i => S (t i))
def med := (I n).filter (fun i => M (t i))
def big := (I n).filter (fun i => 424 ≤ t i)
def light := (I n).powerset.filter (fun A => 2*C t A < C t (I n))

structure Bounds : Prop where
  sz : 3 ≤ n
  lo : 1000 ≤ C t (I n)
  hi : C t (I n) ≤ 1001
  half : ∀ i, 2*t i < C t (I n)
  bands : ∀ A ∈ (I n).powerset, A.Nonempty → A ≠ I n →
    S (C t A) ∨ M (C t A) ∨ 424 ≤ C t A

theorem ci : (I n).card = n := by simp [I]

variable {t}
theorem member (h : Bounds t) (i : Fin n) : S (t i) ∨ M (t i) ∨ 424 ≤ t i := by
  have hn : ({i}: Finset (Fin n)) ≠ I n := by
    intro he
    have hh := congrArg Finset.card he
    rw [card_singleton,ci] at hh
    have := h.sz
    omega
  simpa [C] using h.bands {i} (mem_powerset.mpr (subset_univ _)) (singleton_nonempty _) hn

theorem min_one (h : Bounds t) (i) : 98 ≤ t i := by
  rcases member h i with ha | ha | ha
  · exact ha.1
  · linarith [ha.1]
  · linarith

theorem min_two (h : Bounds t) {i j : Fin n} (hne : i ≠ j) : 274 ≤ t i + t j := by
  have hn : ({i,j}: Finset (Fin n)) ≠ I n := by
    intro he
    have hh := congrArg Finset.card he
    rw [card_pair hne,ci] at hh
    have := h.sz
    omega
  have hh := h.bands {i,j} (mem_powerset.mpr (subset_univ _)) (by simp) hn
  simp only [C,sum_pair hne,S,M] at hh
  rcases hh with ha|ha|ha
  · linarith [min_one h i, min_one h j]
  · exact ha.1
  · linarith

theorem indicator_sum (P : Fin n → Prop) [DecidablePred P] (c : ℝ) :
    (∑ i ∈ I n, if P i then c else 0) = ((I n).filter P).card * c := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem counts (h : Bounds t) :
    (low t).card + (med t).card + (big t).card = n ∧
    137*(low t).card+274*(med t).card+424*(big t).card ≤ 1040 ∧
    2000 ≤ 302*(low t).card+602*(med t).card+1001*(big t).card := by
  let L := fun i => S (t i)
  let D := fun i => M (t i)
  let B := fun i => 424 ≤ t i
  let E := fun i => t i < 137
  have hc : ((I n).filter E).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hne
    have hi' : t i < 137 := (mem_filter.mp hi).2
    have hj' : t j < 137 := (mem_filter.mp hj).2
    linarith [min_two h hne]
  have hL (i) : L i ∨ D i ∨ B i := member h i
  have hD (i) : L i → ¬ D i := by
    intro hi hj
    linarith [hi.2,hj.1]
  have hB (i) : L i → ¬ B i := by
    intro hi hj
    change 424 ≤ t i at hj
    linarith [hi.2]
  have hB' (i) : D i → ¬ B i := by
    intro hi hj
    change 424 ≤ t i at hj
    linarith [hi.2]
  have he (i) : (if L i then (1:ℝ) else 0)+(if D i then 1 else 0)+(if B i then 1 else 0) = 1 := by
    rcases hL i with hi|hi|hi
    · simp [hi,hD i hi,hB i hi]
    · simp [hi,mt (hD i) (not_not.mpr hi),hB' i hi]
    · simp [hi,mt (hB i) (not_not.mpr hi),mt (hB' i) (not_not.mpr hi)]
  have hl (i) : (if L i then (137:ℝ) else 0)+(if D i then 274 else 0)+(if B i then 424 else 0) ≤
      t i + (if E i then 39 else 0) := by
    rcases hL i with hi|hi|hi
    · simp only [ite_eq_left hi,ite_eq_right (hD i hi),ite_eq_right (hB i hi)]
      unfold E
      split <;> linarith [hi.1]
    · simp only [ite_eq_left hi,ite_eq_right (mt (hD i) (not_not.mpr hi)),ite_eq_right (hB' i hi)]
      split <;> linarith [hi.1]
    · simp only [ite_eq_left hi,ite_eq_right (mt (hB i) (not_not.mpr hi)),ite_eq_right (mt (hB' i) (not_not.mpr hi))]
      change 424 ≤ t i at hi
      split <;> linarith
  have hu (i) : 2*t i ≤ (if L i then (302:ℝ) else 0)+(if D i then 602 else 0)+(if B i then 1001 else 0) := by
    rcases hL i with hi|hi|hi
    · simp only [ite_eq_left hi,ite_eq_right (hD i hi),ite_eq_right (hB i hi)]
      linarith [hi.2]
    · simp only [ite_eq_left hi,ite_eq_right (mt (hD i) (not_not.mpr hi)),ite_eq_right (hB' i hi)]
      linarith [hi.2]
    · simp only [ite_eq_left hi,ite_eq_right (mt (hB i) (not_not.mpr hi)),ite_eq_right (mt (hB' i) (not_not.mpr hi))]
      linarith [h.half i,h.hi]
  have he' := sum_congr (s₁:=I n) rfl (fun i _ => he i)
  have hl' := sum_le_sum (s:=I n) (fun i _ => hl i)
  have hu' := sum_le_sum (s:=I n) (fun i _ => hu i)
  simp only [sum_add_distrib,indicator_sum,←mul_sum] at he' hl' hu'
  rw [sum_const,ci,nsmul_eq_mul] at he'
  simp only [mul_one] at he'
  change ((I n).filter L).card + ((I n).filter D).card + ((I n).filter B).card = n ∧ _
  refine ⟨by exact_mod_cast he',?_,?_⟩
  · have he'' : (((I n).filter E).card:ℝ) ≤ 1 := by exact_mod_cast hc
    have ha := h.hi
    unfold C at ha
    unfold low med big
    dsimp [L,D,B] at hl'
    exact_mod_cast (by linarith only [hl',he'',ha] :
      (137:ℝ)*((I n).filter (fun i => S (t i))).card+274*((I n).filter (fun i => M (t i))).card+
        424*((I n).filter (fun i => 424 ≤ t i)).card ≤ 1040)
  · have ha := h.lo
    unfold C at ha
    unfold low med big
    dsimp [L,D,B] at hu'
    exact_mod_cast (by linarith only [hu',ha] :
      (2000:ℝ) ≤ 302*((I n).filter (fun i => S (t i))).card+602*((I n).filter (fun i => M (t i))).card+
        1001*((I n).filter (fun i => 424 ≤ t i)).card)

def bins (t : Fin n → ℝ) (r : ℕ) := (light t).filter (fun A => A.card = r)
def tiny (t : Fin n → ℝ) := (I n).filter (fun i => ¬424 ≤ t i)

theorem mem_bins (r) (A : Finset (Fin n)) :
    A ∈ bins t r ↔ 2*C t A < C t (I n) ∧ A.card = r := by
  simp [bins,light,I]

theorem pair (h : Bounds t) (i j : Fin n) :
    2*(t i+t j) < C t (I n) ↔
      (¬424 ≤ t i ∧ ¬424 ≤ t j) ∧ ¬ (M (t i) ∧ M (t j)) := by
  constructor
  · intro ht
    refine ⟨⟨by linarith [min_one h j,h.hi],by linarith [min_one h i,h.hi]⟩,?_⟩
    rintro ⟨ha,hb⟩
    linarith [ha.1,hb.1,h.hi]
  · rintro ⟨⟨ha,hb⟩,hc⟩
    rcases member h i with h₁|h₁|h₁
    · rcases member h j with h₂|h₂|h₂
      · linarith [h₁.2,h₂.2,h.lo]
      · linarith [h₁.2,h₂.2,h.lo]
      · contradiction
    · rcases member h j with h₂|h₂|h₂
      · linarith [h₁.2,h₂.2,h.lo]
      · exact False.elim (hc ⟨h₁,h₂⟩)
      · contradiction
    · contradiction

theorem triple (h : Bounds t) {i j k : Fin n} (hi : i ≠ j) (hk : i ≠ k) (hj : j ≠ k) :
    2*(t i+(t j+t k)) < C t (I n) ↔ S (t i) ∧ S (t j) ∧ S (t k) := by
  constructor
  · intro ht
    have ha (u : Fin n) (hu : t u < 274) : S (t u) := by
      rcases member h u with h₁|h₁|h₁
      · exact h₁
      · linarith [h₁.1]
      · linarith
    exact ⟨ha i (by linarith [min_two h hj,h.hi]),ha j (by linarith [min_two h hk,h.hi]),
      ha k (by linarith [min_two h hi,h.hi])⟩
  · rintro ⟨ha,hb,hc⟩
    linarith [ha.2,hb.2,hc.2,h.lo]

theorem at_most (h : Bounds t) {A : Finset (Fin n)} (ha : A ∈ light t) : A.card < 4 := by
  by_contra! h₄
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq h₄
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp hc
  have hle : C t {i,j,k,l} ≤ C t A :=
    sum_le_sum_of_subset_of_nonneg hB (fun u _ _ => by linarith [min_one h u])
  have hm : C t {i,j,k,l} = t i+(t j+(t k+t l)) := by
    simp [C,hij,hik,hil,hjk,hjl,hkl]
  rw [hm] at hle
  linarith only [hle,min_two h hij,min_two h hkl,(mem_filter.mp ha).2,h.hi]

theorem bin0 (h : Bounds t) : (bins t 0).card = 1 := by
  have he : bins t 0 = {∅} := by
    ext A
    rw [mem_bins,card_eq_zero,mem_singleton]
    refine ⟨fun h => h.2,?_⟩
    rintro rfl
    exact ⟨by rw [show C t ∅ = 0 by simp [C]]; linarith [h.lo],rfl⟩
  rw [he,card_singleton]

theorem bin1 (h : Bounds t) : (bins t 1).card = n := by
  have he : bins t 1 = (I n).powersetCard 1 := by
    ext A
    rw [mem_bins,mem_powersetCard]
    constructor
    · exact fun h => ⟨subset_univ _,h.2⟩
    · rintro ⟨_,hc⟩
      refine ⟨?_,hc⟩
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      simpa [C] using h.half i
  rw [he,card_powersetCard,ci,Nat.choose_one_right]

theorem bin2 (h : Bounds t) :
    (bins t 2).card = (n-(big t).card).choose 2 - (med t).card.choose 2 := by
  have hs : med t ⊆ tiny t := by
    intro i hi
    obtain ⟨hi',hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',by linarith [hm.2]⟩
  have he : bins t 2 = (tiny t).powersetCard 2 \ (med t).powersetCard 2 := by
    ext A
    rw [mem_bins,Finset.mem_sdiff,mem_powersetCard,mem_powersetCard]
    by_cases hc : A.card = 2
    · simp only [hc,and_true]
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
      rw [C,sum_pair hij,pair h]
      simp [tiny,med,I,insert_subset_iff]
    · simp [hc]
  have ht : (tiny t).card = n-(big t).card := by
    have ha := card_filter_add_card_filter_not (s:=I n) (fun i => 424 ≤ t i)
    rw [ci] at ha
    unfold tiny big
    omega
  rw [he,card_sdiff_of_subset (powersetCard_mono hs),card_powersetCard,card_powersetCard,ht]

theorem bin3 (h : Bounds t) : (bins t 3).card = (low t).card.choose 3 := by
  have he : bins t 3 = (low t).powersetCard 3 := by
    ext A
    rw [mem_bins,mem_powersetCard]
    apply and_congr_left
    intro hc
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
    have hm : C t {i,j,k} = t i+(t j+t k) := by simp [C,hij,hik,hjk]
    rw [hm,triple h hij hik hjk]
    simp [low,I,insert_subset_iff]
  rw [he,card_powersetCard]

theorem bin4 (h : Bounds t) {r : ℕ} (hr : 4 ≤ r) : (bins t r).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro A ha
  obtain ⟨hA,hc⟩ := mem_filter.mp ha
  have := at_most h hA
  omega

theorem alternating (h : Bounds t) :
    (∑ A ∈ light t, (-1:ℤ)^A.card) =
      1 - (n:ℤ) + (bins t 2).card - (bins t 3).card := by
  have he : (∑ A ∈ light t, (-1:ℤ)^A.card) =
      ∑ r ∈ range 4, ((bins t r).card:ℤ)*(-1:ℤ)^r := by
    simp_rw [bins,←nsmul_eq_mul,←sum_const,sum_filter]
    rw [sum_comm (s:=range 4)]
    apply sum_congr rfl
    intro A ha
    simp [at_most h ha]
  rw [he]
  norm_num [sum_range_succ,bin0 h,bin1 h]
  ring

theorem choices (n i j k : ℕ) (_hn : 3 ≤ n) (ho : Odd n) (hs : i+j+k=n)
    (hl : 137*i+274*j+424*k ≤ 1040) (hu : 2000 ≤ 302*i+602*j+1001*k) :
    (i=1 ∧ j=0 ∧ k=2 ∧ n=3) ∨ (i=0 ∧ j=2 ∧ k=1 ∧ n=3) ∨
    (i=4 ∧ j=0 ∧ k=1 ∧ n=5) ∨ (i=3 ∧ j=2 ∧ k=0 ∧ n=5) ∨
    (i=7 ∧ j=0 ∧ k=0 ∧ n=7) := by
  obtain ⟨m,hm⟩ := ho
  have hk : k ≤ 2 := by omega
  have hj : j ≤ 3 := by omega
  interval_cases k <;> interval_cases j <;> omega

theorem histogram (h : Bounds t) (r : ℕ) : (bins t r).card =
    (if r = 0 then 1 else if r = 1 then n else
     if r = 2 then (n-(big t).card).choose 2 - (med t).card.choose 2 else
     if r = 3 then (low t).card.choose 3 else 0) := by
  by_cases hr : 4 ≤ r
  · rw [bin4 h hr]
    split_ifs <;> omega
  · have hr' : r ≤ 3 := by omega
    interval_cases r <;> simp only [bin0 h,bin1 h,bin2 h,bin3 h] <;> norm_num

end SieveFive
end

open SieveFive

theorem Conjectures.Goldbach.FixedEvenOddHalfSieveFiveHistograms : (by
  classical
  exact ∀ (n : ℕ) (t : Fin n → ℝ), 3 ≤ n → Odd n →
    let I : Finset (Fin n) := Finset.univ
    let cost := fun A : Finset (Fin n) => ∑ i ∈ A, t i
    let T := cost I
    let small := fun x : ℝ => 98 ≤ x ∧ x ≤ 151
    let mid := fun x : ℝ => 274 ≤ x ∧ x ≤ 301
    1000 ≤ T → T ≤ 1001 → (∀ i, 2*t i < T) →
    (∀ A ∈ I.powerset, A.Nonempty → A ≠ I →
      small (cost A) ∨ mid (cost A) ∨ 424 ≤ cost A) →
    let i := (I.filter (fun p => small (t p))).card
    let j := (I.filter (fun p => mid (t p))).card
    let k := (I.filter (fun p => 424 ≤ t p)).card
    let L := I.powerset.filter (fun A => 2 * cost A < T)
    let H := ∑ A ∈ L, (-1 : ℤ)^A.card
    let hist := fun b c d : ℕ =>
      ∀ r : ℕ, (L.filter (fun A => A.card = r)).card =
        (if r = 0 then 1 else if r = 1 then b else if r = 2 then c else if r = 3 then d else 0)
    ((i,j,k) = (1,0,2) ∧ hist 3 0 0 ∧ H = -2) ∨
    ((i,j,k) = (0,2,1) ∧ hist 3 0 0 ∧ H = -2) ∨
    ((i,j,k) = (4,0,1) ∧ hist 5 6 4 ∧ H = -2) ∨
    ((i,j,k) = (3,2,0) ∧ hist 5 9 1 ∧ H = 4) ∨
    ((i,j,k) = (7,0,0) ∧ hist 7 21 35 ∧ H = -20)) := by
  classical
  intro n t hn ho U cost T small mid hlo hhi hhalf hbands i j k L H hist
  have h : Bounds t := ⟨hn,hlo,hhi,hhalf,hbands⟩
  have hc : i+j+k=n ∧ 137*i+274*j+424*k ≤ 1040 ∧
      2000 ≤ 302*i+602*j+1001*k := counts h
  have hh : hist n ((n-k).choose 2 - j.choose 2) (i.choose 3) := histogram h
  have ha : H = 1 - (n:ℤ) + (((n-k).choose 2 - j.choose 2:ℕ):ℤ) - i.choose 3 := by
    have ht := alternating h
    rw [bin2 h,bin3 h] at ht
    exact ht
  rcases choices n i j k hn ho hc.1 hc.2.1 hc.2.2 with
    ⟨hi,hj,hk,hn'⟩|⟨hi,hj,hk,hn'⟩|⟨hi,hj,hk,hn'⟩|⟨hi,hj,hk,hn'⟩|⟨hi,hj,hk,hn'⟩
  · left
    refine ⟨by rw [hi,hj,hk],?_,?_⟩
    · rw [hi,hj,hk,hn'] at hh
      exact hh
    · rw [ha,hi,hj,hk,hn']
      decide
  · right; left
    refine ⟨by rw [hi,hj,hk],?_,?_⟩
    · rw [hi,hj,hk,hn'] at hh
      exact hh
    · rw [ha,hi,hj,hk,hn']
      decide
  · right; right; left
    refine ⟨by rw [hi,hj,hk],?_,?_⟩
    · rw [hi,hj,hk,hn'] at hh
      exact hh
    · rw [ha,hi,hj,hk,hn']
      decide
  · right; right; right; left
    refine ⟨by rw [hi,hj,hk],?_,?_⟩
    · rw [hi,hj,hk,hn'] at hh
      exact hh
    · rw [ha,hi,hj,hk,hn']
      decide
  · right; right; right; right
    refine ⟨by rw [hi,hj,hk],?_,?_⟩
    · rw [hi,hj,hk,hn'] at hh
      exact hh
    · rw [ha,hi,hj,hk,hn']
      decide
