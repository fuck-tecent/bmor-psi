import Mathlib

namespace LmBudget
noncomputable section
open Finset
abbrev R := ℕ → ℝ
def u (i : ℕ) : ℝ := 1 / (i : ℝ)
def nval (i : ℕ) : ℝ := i
def wt (J : ℕ) (p : R) := (∀ i ∈ Icc 1 J, 0 ≤ p i) ∧ ∑ i ∈ Icc 1 J, p i = 1
def avg (J : ℕ) (p f : R) := ∑ i ∈ Icc 1 J, p i * f i
def v (J : ℕ) (A : R → Prop) := sInf {z : ℝ | ∃ p, wt J p ∧ A p ∧ z = avg J p u}
def mix (i j : ℕ) (t : ℝ) : R := fun k => (if i = k then t else 0) + (if j = k then 1-t else 0)
def d (f : R) (i : ℕ) := (i:ℝ)*(i+1)*(f (i+1)-f i)

variable {J i j : ℕ} {A B : R → Prop} {p f : R} {t : ℝ}

theorem mixwt (hi : i ∈ Icc 1 J) (hj : j ∈ Icc 1 J) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    wt J (mix i j t) := by
  constructor
  · intro k _
    unfold mix
    split_ifs <;> linarith
  · simp [mix, sum_add_distrib, hi, hj]

theorem mixavg (hi : i ∈ Icc 1 J) (hj : j ∈ Icc 1 J) (t : ℝ) (f : R) :
    avg J (mix i j t) f = t * f i + (1-t) * f j := by
  simp [avg, mix, add_mul, sum_add_distrib, ite_mul, hi, hj]

theorem upper (hp : wt J p) (ha : A p) : v J A ≤ avg J p u := by
  apply csInf_le _ (show avg J p u ∈ {z : ℝ | ∃ p, wt J p ∧ A p ∧ z = avg J p u} from
    ⟨p,hp,ha,rfl⟩)
  refine ⟨0, ?_⟩
  rintro z ⟨q,hq,_,rfl⟩
  exact sum_nonneg fun k hk => mul_nonneg (hq.1 k hk) (by unfold u; positivity)

theorem lower (hp : wt J p) (ha : A p) {x : ℝ}
    (h : ∀ q, wt J q → A q → x ≤ avg J q u) : x ≤ v J A := by
  apply le_csInf (show {z : ℝ | ∃ p, wt J p ∧ A p ∧ z = avg J p u}.Nonempty from
    ⟨_, p,hp,ha,rfl⟩)
  rintro z ⟨q,hq,hb,rfl⟩
  exact h q hq hb

theorem dual (hp : wt J p) (ha : A p) {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ q, wt J q → A q → a ≤ b + c * avg J q u) :
    a ≤ b + c * v J A := by
  rcases hc.eq_or_lt with he|he
  · subst c; simpa using h p hp ha
  rw [← sub_le_iff_le_add', ← div_le_iff₀' he]
  apply lower hp ha
  intro q hq hA
  rw [div_le_iff₀' he, sub_le_iff_le_add']
  exact h q hq hA

theorem integrate (hp : wt J p) (f g : R) (a b c : ℝ)
    (h : ∀ r ∈ Icc 1 J, a ≤ f r + b * g r + c * u r) :
    a ≤ avg J p f + b * avg J p g + c * avg J p u := by
  calc
    a = ∑ r ∈ Icc 1 J, p r * a := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ ∑ r ∈ Icc 1 J, p r * (f r + b * g r + c * u r) :=
      sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (h r hr) (hp.1 r hr)
    _ = _ := by
      simp only [avg, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring

theorem step (hi : 1 ≤ i) : d f i * (u i - u (i+1)) = f (i+1) - f i := by
  have h : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  unfold d u
  push_cast
  field_simp
  <;> ring

theorem dec (hi : 1 ≤ i) (hij : i < j) : u j < u i := by
  exact one_div_lt_one_div_of_lt (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ)) (by exact_mod_cast hij)

theorem chain (a b : ℕ) (hab : a ≤ b) (F : R)
    (h : ∀ r, a ≤ r → r < b → F r ≤ F (r+1)) : F a ≤ F b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact le_trans (ih (fun r hr hr' => h r hr (by omega))) (h k hk (by omega))

theorem support (hi : i ∈ Ico 1 J)
    (hd : MonotoneOn (d f) (Ico 1 J : Set ℕ)) (r : ℕ) (hr : r ∈ Icc 1 J) :
    f i + d f i * u i ≤ f r + d f i * u r := by
  have hi' := mem_Ico.mp hi
  have hr' := mem_Icc.mp hr
  rcases le_total i r with h|h
  · apply chain i r h (fun k => f k + d f i * u k)
    intro k hk hk'
    have hk1 : 1 ≤ k := by omega
    have hm := hd hi (show k ∈ Ico 1 J from mem_Ico.mpr ⟨hk1, by omega⟩) hk
    have hs := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (dec hk1 (Nat.lt_succ_self k)).le)
    linarith only [hs, step (f := f) hk1]
  · have h' := chain r i h (fun k => -(f k + d f i * u k)) (by
      intro k hk hk'
      have hk1 : 1 ≤ k := by omega
      have hm := hd (show k ∈ Ico 1 J from mem_Ico.mpr ⟨hk1, by omega⟩) hi hk'.le
      have hs := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (dec hk1 (Nat.lt_succ_self k)).le)
      linarith only [hs, step (f := f) hk1])
    exact neg_le_neg_iff.mp h'

theorem good (hi : i ∈ Ico 1 J) (hf : MonotoneOn f (Icc 1 J : Set ℕ))
    (hd : MonotoneOn (d f) (Ico 1 J : Set ℕ)) {b : ℝ} (hb : f 1 ≤ b)
    (ht : v J (fun q => avg J q f ≤ b) ≤ avg J (mix i (i+1) t) u) :
    avg J (mix i (i+1) t) f ≤ b := by
  have hi' := mem_Ico.mp hi
  have h1 : 1 ∈ Icc 1 J := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2 : i ∈ Icc 1 J := mem_Icc.mpr ⟨hi'.1, by omega⟩
  have h3 : i+1 ∈ Icc 1 J := mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : 0 ≤ d f i :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hf h2 h3 (by omega)))
  have hw := mixwt h1 h1 (t := 0) le_rfl zero_le_one
  have hw' : avg J (mix 1 1 0) f ≤ b := by simpa [mixavg h1 h1] using hb
  have hdual := dual (A := fun q => avg J q f ≤ b) hw hw' (a := f i + d f i * u i)
      (b := b) hc (by
        intro q hq hq'
        have hh := integrate hq f f (f i + d f i * u i) 0 (d f i) (by
          intro r hr
          simpa using support hi hd r hr)
        change avg J q f ≤ b at hq'
        linarith only [hh,hq'])
  have res := hdual.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht hc) b)
  rw [mixavg h2 h3] at res ⊢
  have eq := congrArg (fun x : ℝ => (1-t)*x) (step (f := f) hi'.1)
  linarith only [res,eq]

theorem bracket (hJ : 1 < J) {y : ℝ} (hy : u J ≤ y) (hy' : y ≤ u 1) :
    ∃ i ∈ Ico 1 J, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ avg J (mix i (i+1) t) u = y := by
  let S := (Ico 1 J).filter fun r => y ≤ u r
  have hS : S.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hJ⟩,hy'⟩⟩
  let k := S.max' hS
  obtain ⟨hk,hu⟩ := mem_filter.mp (show k ∈ S from max'_mem _ _)
  have hk' := mem_Ico.mp hk
  have hlow : u (k+1) ≤ y := by
    by_cases he : k+1 = J
    · rwa [he]
    by_contra! h
    have ht := le_max' S (k+1) (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h.le⟩)
    change k+1 ≤ k at ht
    omega
  have hpos := sub_pos.mpr (dec hk'.1 (Nat.lt_succ_self k))
  refine ⟨k,hk,(y-u (k+1))/(u k-u (k+1)),div_nonneg (sub_nonneg.mpr hlow) hpos.le,
    (div_le_one hpos).mpr (by linarith),?_⟩
  rw [mixavg (show k ∈ Icc 1 J from mem_Icc.mpr ⟨hk'.1,by omega⟩)
    (show k+1 ∈ Icc 1 J from mem_Icc.mpr ⟨by omega,by omega⟩)]
  field_simp
  <;> ring

def law (J : ℕ) (g : R) := ∀ s b : ℝ, 1 ≤ s → g 1 ≤ b →
    v J (fun p => avg J p nval ≤ s ∧ avg J p g ≤ b) =
    max (v J (fun p => avg J p nval ≤ s)) (v J (fun p => avg J p g ≤ b))

theorem sufficient (hJ : 1 ≤ J) (hg : MonotoneOn f (Icc 1 J : Set ℕ))
    (hd : MonotoneOn (d f) (Ico 1 J : Set ℕ)) : law J f := by
  intro s b hs hb
  let A := fun p => avg J p nval ≤ s
  let B := fun p => avg J p f ≤ b
  let y := max (v J A) (v J B)
  have h1 : 1 ∈ Icc 1 J := mem_Icc.mpr ⟨le_rfl,hJ⟩
  have hw := mixwt h1 h1 (t := 0) le_rfl zero_le_one
  have ha : A (mix 1 1 0) := by simpa [A,mixavg h1 h1,nval] using hs
  have hb' : B (mix 1 1 0) := by simpa [B,mixavg h1 h1] using hb
  have hu : avg J (mix 1 1 0) u = u 1 := by simp [mixavg h1 h1]
  have hlo : u J ≤ y := by
    refine le_trans (lower hw ha ?_) (le_max_left _ _)
    intro q hq _
    have hh := integrate hq u u (u J) 0 0 (by
      intro r hr
      obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
      rcases hr2.eq_or_lt with h|h
      · simp [h]
      · simpa using (dec hr1 h).le)
    simpa using hh
  have hhi : y ≤ u 1 := (max_le (upper hw ha) (upper hw hb')).trans hu.le
  apply le_antisymm
  · rcases hJ.eq_or_lt with h|h
    · exact (upper (A := fun p => A p ∧ B p) hw ⟨ha,hb'⟩).trans (hu.le.trans (by rwa [h]))
    obtain ⟨i,hi,t,ht,ht',he⟩ := bracket h hlo hhi
    have hh := mem_Ico.mp hi
    have hm : MonotoneOn nval (Icc 1 J : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.cast_le.mpr hab
    have hm' : MonotoneOn (d nval) (Ico 1 J : Set ℕ) := by
      intro a _ b _ hab
      simp [d,nval]
      <;> gcongr
    refine le_trans (upper (A := fun p => A p ∧ B p)
      (mixwt (i := i) (j := i+1) (J := J) (mem_Icc.mpr ⟨hh.1, by omega⟩) (mem_Icc.mpr ⟨by omega, by omega⟩) ht ht')
      ⟨good hi hm hm' (b := s) (by simpa [nval] using hs) (by rw [he]; exact le_max_left _ _),
       good hi hg hd hb (by rw [he]; exact le_max_right _ _)⟩) he.le
  · refine lower (A := fun p => A p ∧ B p) hw ⟨ha,hb'⟩ ?_
    intro q hq h
    exact max_le (upper hq h.1) (upper hq h.2)

theorem barrier (hg : MonotoneOn f (Icc 1 J : Set ℕ)) (hi : i ∈ Icc 1 J)
    (r : ℕ) (hr : r ∈ Icc 1 J) :
    let C := (i : ℝ) * (f i - f 1)
    f i + 2 * C * i ≤ f r + C * nval r + (C * (i:ℝ)^2) * u r := by
  intro C
  have hi' := mem_Icc.mp hi
  have hr' := mem_Icc.mp hr
  have h1 : 1 ∈ Icc 1 J := mem_Icc.mpr ⟨le_rfl,hi'.1.trans hi'.2⟩
  have hd := sub_nonneg.mpr (hg h1 hi hi'.1)
  have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hd
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have key : (f i - f r)*(r:ℝ) ≤ C * ((r:ℝ)-i)^2 := by
    rcases le_or_gt i r with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg hi hr h)) hr0.le)
        (by positivity)
    · have hri : (r:ℝ)+1 ≤ i := by exact_mod_cast h
      calc
        _ ≤ (f i - f 1) * (i:ℝ) :=
          mul_le_mul (sub_le_sub_left (hg h1 hr hr'.1) _) (by linarith) hr0.le hd
        _ = C := mul_comm _ _
        _ ≤ _ := le_mul_of_one_le_right hc (by nlinarith)
  unfold u nval
  field_simp
  linarith only [key]

theorem necessary (hg : MonotoneOn f (Icc 1 J : Set ℕ)) (hl : law J f) :
    MonotoneOn (d f) (Ico 1 J : Set ℕ) := by
  intro a ha b hb hab
  have ha' := mem_Ico.mp ha
  have hb' := mem_Ico.mp hb
  apply chain a b hab (d f)
  intro i hai hib
  have h1 : 1 ∈ Icc 1 J := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hi : i ∈ Icc 1 J := mem_Icc.mpr ⟨by omega,by omega⟩
  have hj : i+2 ∈ Icc 1 J := mem_Icc.mpr ⟨by omega,by omega⟩
  let k := i+1
  have hk : k ∈ Icc 1 J := mem_Icc.mpr ⟨by omega,by omega⟩
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let t : ℝ := i / (2 * ((i:ℝ)+1))
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2*((i:ℝ)+1))).mpr (by linarith)
  let p := mix i (i+2) t
  have hp : wt J p := mixwt hi hj ht ht'
  let z := avg J p f
  have hz : f 1 ≤ z := by
    change f 1 ≤ avg J (mix i (i+2) t) f
    rw [mixavg hi hj]
    linarith only [mul_le_mul_of_nonneg_left (hg h1 hi (by omega)) ht,
      mul_le_mul_of_nonneg_left (hg h1 hj (by omega)) (sub_nonneg.mpr ht')]
  have hu : avg J p u = u k := by
    unfold p
    rw [mixavg hi hj]
    unfold k t u
    push_cast
    field_simp
    <;> ring
  let q := mix k k 0
  have hq : wt J q := mixwt hk hk le_rfl zero_le_one
  have hq1 : avg J q nval ≤ (k:ℝ) := by simp [q,mixavg hk hk,nval]
  have hq2 : avg J q u = u k := by simp [q,mixavg hk hk]
  let A := fun w => avg J w nval ≤ (k:ℝ) ∧ avg J w f ≤ z
  have hv : v J A ≤ u k := by
    unfold A
    rw [hl _ _ (by exact_mod_cast (show 1 ≤ k by omega)) hz]
    exact max_le ((upper (A := fun w => avg J w nval ≤ (k:ℝ)) hq hq1).trans hq2.le)
      ((upper (A := fun w => avg J w f ≤ z) hp le_rfl).trans hu.le)
  let C := (k:ℝ) * (f k - f 1)
  have hc : 0 ≤ C := mul_nonneg hk0.le (sub_nonneg.mpr (hg h1 hk (by omega)))
  have hcc : 0 ≤ C * (k:ℝ)^2 := by positivity
  have hw := mixwt h1 h1 (t := 0) le_rfl zero_le_one
  have hw' : A (mix 1 1 0) := by
    simp only [A,mixavg h1 h1,zero_mul,sub_zero,one_mul,zero_add]
    exact ⟨by simpa [nval] using (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)),hz⟩
  have hv' := dual (A := A) hw hw' (a := f k + 2*C*k) (b := z + C*k) hcc (by
    intro w hw hA
    have h := integrate hw f nval (f k + 2*C*k) C (C * (k:ℝ)^2) (barrier hg hk)
    exact h.trans (add_le_add_left (add_le_add hA.2 (mul_le_mul_of_nonneg_left hA.1 hc)) _))
  have hfu : C * (k:ℝ)^2 * u k = C*k := by unfold u; field_simp
  have hfz : f k ≤ z := by linarith only [hv',mul_le_mul_of_nonneg_left hv hcc,hfu]
  change f (i+1) ≤ avg J (mix i (i+2) t) f at hfz
  rw [mixavg hi hj] at hfz
  unfold t at hfz
  field_simp at hfz
  unfold d
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hfz (by positivity : 0 ≤ (i:ℝ)+1)]

end
end LmBudget

open LmBudget


theorem Conjectures.TriangleLogSaving.Lm1 : (open scoped Classical in
∀ J : ℕ, 1 ≤ J → ∀ g : ℕ → ℝ, MonotoneOn g (Finset.Icc 1 J : Set ℕ) →
let I := Finset.Icc 1 J
let prob := fun p : ℕ → ℝ => (∀ i ∈ I, 0 ≤ p i) ∧ ∑ i ∈ I, p i = 1
let E := fun (p f : ℕ → ℝ) => ∑ i ∈ I, p i * f i
let val := fun (A : (ℕ → ℝ) → Prop) => sInf {z : ℝ | ∃ p, prob p ∧ A p ∧ z = E p (fun i => 1/(i:ℝ))}
(∀ s b : ℝ, 1 ≤ s → g 1 ≤ b →
 val (fun p => E p Nat.cast ≤ s ∧ E p g ≤ b) =
 max (val (fun p => E p Nat.cast ≤ s)) (val (fun p => E p g ≤ b))) ↔
MonotoneOn (fun i : ℕ => (i:ℝ)*(i+1)*(g (i+1)-g i)) (Finset.Ico 1 J : Set ℕ)) := by
  intro J hJ g hg
  exact ⟨necessary hg, sufficient hJ hg⟩

