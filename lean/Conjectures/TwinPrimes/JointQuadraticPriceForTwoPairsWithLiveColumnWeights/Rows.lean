import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics

namespace Joint
open Finset
noncomputable section
open scoped Classical

variable {s b R h C : ℝ}

def jr_raw (R h C u v q p : ℝ) :=
  q^2+p^2+2*h*q*p-R*(u*q+v*p)-C*(q+p)

lemma jr_split (R h C u v : ℝ) (q : Fin 4 → ℝ) :
    loss R h C u v q = jr_raw R h C u v (q 0) (q 1) +
      jr_raw R h C (1-v) (1-u) (q 3) (q 2) - m*(1-R)*(1+h)+5*C/4 := by
  simp [loss,Fin.sum_univ_four,y,jr_raw]
  ring

lemma jr_flip {a : ℝ} (ha : a ∈ unit) : 1-a ∈ unit :=
  ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩

lemma jr_ok {a d u v : ℝ} {q : Fin 4 → ℝ} :
    ok a d u v q ↔ a ∈ unit ∧ d ∈ unit ∧ u ∈ unit ∧ v ∈ unit ∧
      q 0 ∈ Set.Icc 0 (a*u) ∧ q 1 ∈ Set.Icc 0 ((1-a)*v) ∧
      q 2 ∈ Set.Icc 0 (d*(1-u)) ∧ q 3 ∈ Set.Icc 0 ((1-d)*(1-v)) := by
  constructor
  · rintro ⟨ha,hd,hu,hv,hq⟩
    exact ⟨ha,hd,hu,hv,hq 0,hq 1,hq 2,hq 3⟩
  · rintro ⟨ha,hd,hu,hv,h0,h1,h2,h3⟩
    refine ⟨ha,hd,hu,hv,?_⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

def jr_full (a d u v : ℝ) (q : Fin 4 → ℝ) :=
  q 0 = a*u ∧ q 1 = (1-a)*v ∧ q 2 = d*(1-u) ∧ q 3 = (1-d)*(1-v)

lemma jr_full_iff {a d u v : ℝ} {q : Fin 4 → ℝ} :
    jr_full a d u v q ↔ ∀ i, q i = x a d i * y u v i := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro he
    exact ⟨he 0,he 1,he 2,he 3⟩

lemma jr_slope (P : Params s b R h C) {u v z : ℝ} (hu : u ∈ unit) (hv : v ∈ unit)
    (hz : z ∈ unit) : 0 < 2*C+R*(u+v)-2*(1+h)*((1-z)*u+z*v) := by
  let w := (1-z)*u+z*v
  have hw : w ≤ 1 := by
    unfold w
    linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hu.2),
      mul_nonneg hz.1 (sub_nonneg.mpr hv.2)]
  have hw' : w ≤ u+v := by
    unfold w
    linarith only [mul_nonneg hz.1 hu.1,mul_nonneg (sub_nonneg.mpr hz.2) hv.1]
  have hr : 0 ≤ R := by linarith only [P.rb.1]
  have hl : 0 ≤ 2*(1+h)-R := by linarith only [P.hb.1,P.rb.2]
  change 0 < 2*C+R*(u+v)-2*(1+h)*w
  linarith only [P.cb.1,P.rb.1,P.hb.2,mul_le_mul_of_nonneg_left hw' hr,
    mul_le_mul_of_nonneg_left hw hl]

lemma jr_move (P : Params s b R h C) {u v q p z δ : ℝ}
    (hu : u ∈ unit) (hv : v ∈ unit) (hz : z ∈ unit)
    (hδ : 0 ≤ δ) (hx : q+δ=(1-z)*u) (hy : p+δ=z*v) :
    row R h C u v z ≤ jr_raw R h C u v q p ∧
      (row R h C u v z = jr_raw R h C u v q p → q=(1-z)*u ∧ p=z*v) := by
  let L := 2*C+R*(u+v)-2*(1+h)*((1-z)*u+z*v)+2*(1+h)*δ
  have hL : 0 < L := add_pos_of_pos_of_nonneg (jr_slope P hu hv hz)
      (mul_nonneg (by linarith only [P.hb.1]) hδ)
  have he : jr_raw R h C u v q p - row R h C u v z = δ * L := by
    unfold row jr_raw L
    rw [← hx,← hy]
    ring
  refine ⟨sub_nonneg.mp ((mul_nonneg hδ hL.le).trans he.ge),?_⟩
  intro h0
  have hd : δ = 0 := (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h0.symm))).resolve_right hL.ne'
  exact ⟨by linarith only [hd,hx],by linarith only [hd,hy]⟩

lemma jr_row (P : Params s b R h C) {u v q p a : ℝ}
    (hu : u ∈ unit) (hv : v ∈ unit) (ha : a ∈ unit)
    (hq : q ∈ Set.Icc 0 (a*u)) (hp : p ∈ Set.Icc 0 ((1-a)*v)) :
    ∃ z ∈ unit, row R h C u v z ≤ jr_raw R h C u v q p ∧
      (row R h C u v z = jr_raw R h C u v q p → q=(1-z)*u ∧ p=z*v) := by
  rcases (add_nonneg hu.1 hv.1).eq_or_lt with he|he
  · have hu0 : u=0 := by linarith only [hu.1,hv.1,he]
    have hv0 : v=0 := by linarith only [hu.1,hv.1,he]
    have hq0 : q=0 := le_antisymm (hq.2.trans_eq (by rw [hu0,mul_zero])) hq.1
    have hp0 : p=0 := le_antisymm (hp.2.trans_eq (by rw [hv0,mul_zero])) hp.1
    have hz : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
    exact ⟨0,hz,jr_move P hu hv hz (le_refl 0) (by simp [hu0,hq0]) (by simp [hv0,hp0])⟩
  let z := (p+u-q)/(u+v)
  have hq' : q ≤ u := hq.2.trans (mul_le_of_le_one_left hu.1 ha.2)
  have hp' : p ≤ v := hp.2.trans (mul_le_of_le_one_left hv.1 (sub_le_self _ ha.1))
  have hz : z ∈ unit := ⟨div_nonneg (by linarith only [hp.1,hq']) he.le,
    (div_le_one he).mpr (by linarith only [hp',hq.1])⟩
  have hz' : z*(u+v)=p+u-q := div_mul_cancel₀ _ he.ne'
  let δ := (1-z)*u-q
  have hx : q+δ=(1-z)*u := by unfold δ; ring
  have hy : p+δ=z*v := by unfold δ; linarith only [hz']
  have hd : 0 ≤ δ := by
    apply nonneg_of_mul_nonneg_left _ he
    have heq : δ*(u+v) = u*v-q*v-p*u := by
      linear_combination v * hx + u * hy
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hq.2 hv.1, mul_le_mul_of_nonneg_right hp.2 hu.1]
  exact ⟨z,hz,jr_move P hu hv hz hd hx hy⟩

def jr_cases (s b a d u v : ℝ) :=
  (a=1 ∧ d=1-b ∧ u=s ∧ v=0) ∨ (a=0 ∧ d=b ∧ u=0 ∧ v=s) ∨
  (a=1-b ∧ d=1 ∧ u=1-s ∧ v=1) ∨ (a=b ∧ d=0 ∧ u=1 ∧ v=1-s)

def jr_result (s b R h C u v : ℝ) :=
  ∀ a d q, ok a d u v q → 0 ≤ loss R h C u v q ∧
    (loss R h C u v q = 0 → jr_full a d u v q ∧ jr_cases s b a d u v)

lemma jr_col_cases {a d u v : ℝ} (he : jr_cases s b (1-a) (1-d) v u) :
    jr_cases s b a d u v := by
  rcases he with ⟨ha,hd,hv,hu⟩|⟨ha,hd,hv,hu⟩|⟨ha,hd,hv,hu⟩|⟨ha,hd,hv,hu⟩
  · exact Or.inr (Or.inl ⟨by linarith only [ha],by linarith only [hd],hu,hv⟩)
  · exact Or.inl ⟨by linarith only [ha],by linarith only [hd],hu,hv⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [ha],by linarith only [hd],hu,hv⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [ha],by linarith only [hd],hu,hv⟩))

lemma jr_row_cases {a d u v : ℝ} (he : jr_cases s b d a (1-u) (1-v)) :
    jr_cases s b a d u v := by
  rcases he with ⟨hd,ha,hu,hv⟩|⟨hd,ha,hu,hv⟩|⟨hd,ha,hu,hv⟩|⟨hd,ha,hu,hv⟩
  · exact Or.inr (Or.inr (Or.inl ⟨ha,hd,by linarith only [hu],by linarith only [hv]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,hd,by linarith only [hu],by linarith only [hv]⟩))
  · exact Or.inl ⟨ha,hd,by linarith only [hu],by linarith only [hv]⟩
  · exact Or.inr (Or.inl ⟨ha,hd,by linarith only [hu],by linarith only [hv]⟩)

lemma jr_col_swap {u v : ℝ} (hw : jr_result s b R h C v u) :
    jr_result s b R h C u v := by
  intro a d q hok
  obtain ⟨ha,hd,hu,hv,h0,h1,h2,h3⟩ := jr_ok.mp hok
  let q' : Fin 4 → ℝ := ![q 1,q 0,q 3,q 2]
  have hok' : ok (1-a) (1-d) v u q' := by
    apply jr_ok.mpr
    rw [sub_sub_cancel,sub_sub_cancel]
    exact ⟨jr_flip ha,jr_flip hd,hv,hu,h1,h0,h3,h2⟩
  have hl : loss R h C u v q = loss R h C v u q' := by
    simp [jr_split,jr_raw,q']
    ring
  rw [hl]
  obtain ⟨hpos,heq⟩ := hw _ _ _ hok'
  refine ⟨hpos,fun he => ?_⟩
  obtain ⟨hfull,hcases⟩ := heq he
  unfold jr_full at hfull
  rw [sub_sub_cancel,sub_sub_cancel] at hfull
  rcases hfull with ⟨h1',h0',h3',h2'⟩
  exact ⟨⟨h0',h1',h2',h3'⟩,jr_col_cases hcases⟩

lemma jr_row_swap {u v : ℝ} (hw : jr_result s b R h C (1-u) (1-v)) :
    jr_result s b R h C u v := by
  intro a d q hok
  obtain ⟨ha,hd,hu,hv,h0,h1,h2,h3⟩ := jr_ok.mp hok
  let q' : Fin 4 → ℝ := ![q 2,q 3,q 0,q 1]
  have hok' : ok d a (1-u) (1-v) q' := by
    apply jr_ok.mpr
    rw [sub_sub_cancel,sub_sub_cancel]
    exact ⟨hd,ha,jr_flip hu,jr_flip hv,h2,h3,h0,h1⟩
  have hl : loss R h C u v q = loss R h C (1-u) (1-v) q' := by
    simp [jr_split,jr_raw,q']
    ring
  rw [hl]
  obtain ⟨hpos,heq⟩ := hw _ _ _ hok'
  refine ⟨hpos,fun he => ?_⟩
  obtain ⟨hfull,hcases⟩ := heq he
  unfold jr_full at hfull
  rw [sub_sub_cancel,sub_sub_cancel] at hfull
  rcases hfull with ⟨h2',h3',h0',h1'⟩
  exact ⟨⟨h0',h1',h2',h3'⟩,jr_row_cases hcases⟩

lemma jr_reverse (P : Params s b R h C) {a d u v : ℝ} {q : Fin 4 → ℝ}
    (hfull : jr_full a d u v q) (hc : jr_cases s b a d u v) :
    loss R h C u v q = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := hfull
  rw [jr_split,h0,h1,h2,h3]
  unfold jr_raw
  have he := P.equal
  unfold basic row at he
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals linear_combination he

lemma jr_corner (P : Params s b R h C) {a d : ℝ} {q : Fin 4 → ℝ}
    (hok : ok a d s 0 q)
    (hx : q 0=(1-0)*s ∧ q 1=0*0)
    (hy : q 3=(1-(1-b))*(1-0) ∧ q 2=(1-b)*(1-s)) :
    jr_full a d s 0 q ∧ jr_cases s b a d s 0 := by
  obtain ⟨ha,_,_,_,h0,_,h2,h3⟩ := jr_ok.mp hok
  have hs : 0 < s := by linarith only [P.sb.1]
  have ht : 0 < 1-s := by linarith only [P.sb.2]
  have ha' : a = 1 := by
    refine le_antisymm ha.2 (le_of_mul_le_mul_right ?_ hs)
    linarith only [hx.1,h0.2]
  have hd' : d = 1-b := by
    refine le_antisymm (by linarith only [hy.1,h3.2]) (le_of_mul_le_mul_right ?_ ht)
    exact hy.2.ge.trans h2.2
  subst a
  subst d
  exact ⟨⟨by simpa using hx.1,by simpa using hx.2,hy.2,hy.1⟩,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩

lemma jr_sorted (P : Params s b R h C)
    (bound : ∀ u v z w : ℝ, 0 ≤ v → v ≤ u → u+v ≤ 1 → z ∈ unit → w ∈ unit →
      0 ≤ basic R h C u v z w ∧ (basic R h C u v z w = 0 → u=s ∧ v=0 ∧ z=0 ∧ w=1-b))
    {u v : ℝ} (hvu : v ≤ u) (huv : u+v ≤ 1) : jr_result s b R h C u v := by
  intro a d q hok
  obtain ⟨ha,hd,hu,hv,h0,h1,h2,h3⟩ := jr_ok.mp hok
  obtain ⟨z,hz,hzle,hzeq⟩ := jr_row P hu hv ha h0 h1
  have h2' : q 2 ∈ Set.Icc 0 ((1-(1-d))*(1-u)) := by rw [sub_sub_cancel]; exact h2
  obtain ⟨w,hw,hwle,hweq⟩ := jr_row P (jr_flip hv) (jr_flip hu) (jr_flip hd) h3 h2'
  obtain ⟨hl,huniq⟩ := bound u v z w hv.1 hvu huv hz hw
  rw [jr_split]
  unfold basic at hl
  refine ⟨by linarith only [hl,hzle,hwle],?_⟩
  intro hzero
  have hbc : basic R h C u v z w = 0 := by
    unfold basic
    linarith only [hl,hzle,hwle,hzero]
  have hx := hzeq (by linarith only [hl,hzle,hwle,hzero])
  have hy := hweq (by linarith only [hl,hzle,hwle,hzero])
  obtain ⟨hu',hv',hz',hw'⟩ := huniq hbc
  subst u
  subst v
  subst z
  subst w
  exact jr_corner P hok hx hy

theorem reduce {s b R h C : ℝ} (P : Params s b R h C)
    (bound : ∀ u v z w : ℝ, 0 ≤ v → v ≤ u → u+v ≤ 1 → z ∈ unit → w ∈ unit →
      0 ≤ basic R h C u v z w ∧ (basic R h C u v z w = 0 → u=s ∧ v=0 ∧ z=0 ∧ w=1-b)) :
    good R h C ∧ ∀ a d u v q, ok a d u v q →
    (loss R h C u v q=0 ↔ ((∀ i, q i=x a d i*y u v i) ∧
     ((a=1 ∧ d=1-b ∧ u=s ∧ v=0) ∨ (a=0 ∧ d=b ∧ u=0 ∧ v=s) ∨
     (a=1-b ∧ d=1 ∧ u=(1-s) ∧ v=1) ∨ (a=b ∧ d=0 ∧ u=1 ∧ v=(1-s))))) := by
  have half (u v : ℝ) (huv : u+v ≤ 1) : jr_result s b R h C u v := by
    rcases le_total v u with hle|hle
    · exact jr_sorted P bound hle huv
    · exact jr_col_swap (jr_sorted P bound hle (by linarith only [huv]))
  have allRows (u v : ℝ) : jr_result s b R h C u v := by
    rcases le_total (u+v) 1 with hle|hle
    · exact half u v hle
    · exact jr_row_swap (half _ _ (by linarith only [hle]))
  have hR : R ∈ unit := ⟨by linarith only [P.rb.1],by linarith only [P.rb.2]⟩
  have hh : h ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith only [P.hb.1],by linarith only [P.hb.2]⟩
  refine ⟨⟨hR,hh,fun a d u v q hok => (allRows u v a d q hok).1⟩,?_⟩
  intro a d u v q hok
  constructor
  · intro hz
    obtain ⟨hfull,hcases⟩ := (allRows u v a d q hok).2 hz
    exact ⟨jr_full_iff.mp hfull,hcases⟩
  · rintro ⟨hfull,hcases⟩
    exact jr_reverse P (jr_full_iff.mpr hfull) hcases

end
end Joint
