import Mathlib

open Finset
noncomputable section
namespace PooledSupport

def Law (p : ℕ → ℝ) (u c : ℝ) :=
  ((∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ HasSum (fun i : ℕ => (i:ℝ)*p i) u) ∧
    HasSum (fun i => (i.choose 2:ℝ)*p i) c
def tri (j : ℕ) : ℝ := (j:ℝ)*(j+1)/2
def D (j : ℕ) (u s : ℝ) := (j:ℝ)*u - j*(j+1:ℝ)*s/2
def s (u t : ℝ) := min 1 (u/t)
def C (u t : ℝ) := D ⌊max u t⌋₊ u (s u t)

lemma dual {p : ℕ → ℝ} {u c : ℝ} (h : Law p u c) (j : ℕ) :
    D j u (1-p 0) ≤ c := by
  have a := (h.1.2.2.mul_left (j:ℝ)).sub
    ((h.1.2.1.sub (hasSum_ite_eq 0 (p 0))).mul_left (tri j))
  rw [show D j u (1-p 0) = j*u - tri j*(1-p 0) by unfold D tri; ring]
  refine hasSum_le (fun x => ?_) a h.2
  by_cases hx : x = 0
  · simp [hx]
  have hh : 0 ≤ ((x:ℝ)-j)*(x-j-1) := by
    rcases le_or_gt x j with l|l
    · have hv : (x:ℝ) ≤ j := by exact_mod_cast l
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hv : (j:ℝ)+1 ≤ x := by exact_mod_cast l
      exact mul_nonneg (by linarith) (by linarith)
  simp only [ite_eq_right hx, sub_zero, Nat.cast_choose_two, tri]
  nlinarith only [mul_nonneg hh (h.1.1 x)]

def atom (i : ℕ) (z : ℝ) (x : ℕ) : ℝ := if x=i then z else 0
lemma atom_sum (f : ℕ → ℝ) (i : ℕ) (z : ℝ) :
    HasSum (fun x => f x * atom i z x) (f i*z) := by
  simpa [atom] using (hasSum_single (f := fun x => f x * atom i z x) i
    (fun x h => by simp [atom,h]))

lemma realize {j : ℕ} {u b : ℝ} (hj : 1 ≤ j) (hb : b ≤ 1)
    (hl : j*b ≤ u) (hr : u ≤ (j+1:ℝ)*b) :
    ∃ p, Law p u (D j u b) ∧ 1-p 0 = b := by
  let x := 1-b
  let y := (j+1:ℝ)*b-u
  let z := u-j*b
  let p := fun i => atom 0 x i + atom j y i + atom (j+1) z i
  have hm (f : ℕ → ℝ) : HasSum (fun i => f i * p i)
      (f 0*x + f j*y + f (j+1)*z) := by
    simpa only [p, mul_add] using
      ((atom_sum f 0 x).add (atom_sum f j y)).add (atom_sum f (j+1) z)
  refine ⟨p, ⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro i
    have hx : 0 ≤ x := sub_nonneg.mpr hb
    have hy : 0 ≤ y := sub_nonneg.mpr hr
    have hz : 0 ≤ z := sub_nonneg.mpr hl
    unfold p atom
    split_ifs <;> positivity
  · have ha := hm (fun _ => 1)
    simp only [one_mul] at ha
    rwa [show x+y+z = 1 by unfold x y z; ring] at ha
  · have ha := hm (fun i => i)
    convert ha using 1
    unfold x y z
    push_cast
    ring
  · have ha := hm (fun i => (i.choose 2:ℝ))
    convert ha using 1
    unfold x y z D
    simp only [Nat.cast_choose_two]
    push_cast
    ring
  · have j0 : 0 ≠ j := by omega
    simp [p, atom, x, j0]

lemma specs {u t : ℝ} (hu : 0 < u) (ht : 1 ≤ t) :
    0 ≤ s u t ∧ s u t ≤ 1 ∧ max u t * s u t = u := by
  have ht0 : 0 < t := by linarith
  refine ⟨le_min zero_le_one (by positivity), min_le_left _ _, ?_⟩
  rcases le_total u t with h|h
  · rw [max_eq_right h,s,min_eq_right ((div_le_one ht0).mpr h)]
    field_simp
  · rw [max_eq_left h,s,min_eq_left ((one_le_div ht0).mpr h),mul_one]

lemma witness {u t : ℝ} (hu : 0 < u) (ht : 1 ≤ t) :
    ∃ p, Law p u (C u t) ∧ 1-p 0 = s u t := by
  obtain ⟨hs,hs',he⟩ := specs hu ht
  exact realize (Nat.le_floor (by simpa using ht.trans (le_max_right u t))) hs'
    ((mul_le_mul_of_nonneg_right (Nat.floor_le (le_max_of_le_left hu.le)) hs).trans he.le)
    (he.ge.trans (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hs))

lemma band {u t : ℝ} {r : ℕ} (hu : 0 < u) (hr : 1 ≤ r)
    (ht : t ∈ Set.Icc (r:ℝ) (r+1)) (h : u ≤ r+1) :
    C u t = D r u (s u t) := by
  have ht' : 1 ≤ t := le_trans (by exact_mod_cast hr : (1:ℝ) ≤ r) ht.1
  obtain ⟨hs,h1,he⟩ := specs hu ht'
  obtain ⟨p,hp,hp'⟩ := witness hu ht'
  obtain ⟨q,hq,hq'⟩ := realize hr h1
    ((mul_le_mul_of_nonneg_right (ht.1.trans (le_max_right u t)) hs).trans he.le)
    (he.ge.trans (mul_le_mul_of_nonneg_right (max_le h ht.2) hs))
  exact le_antisymm (by simpa only [hq', C] using dual hq ⌊max u t⌋₊)
    (by simpa only [hp'] using dual hp r)

lemma high {u t : ℝ} (ht : 1 ≤ t) (h : t ≤ u) :
    s u t = 1 ∧ C u t = D ⌊u⌋₊ u 1 := by
  have he : s u t = 1 := min_eq_left ((one_le_div (by linarith : 0 < t)).mpr h)
  exact ⟨he, by rw [C,he,max_eq_left h]⟩

lemma dualC {u t : ℝ} (hu : 0 < u) (ht : 1 ≤ t) (j : ℕ) :
    D j u (s u t) ≤ C u t := by
  obtain ⟨p,hp,hp'⟩ := witness hu ht
  simpa only [hp'] using dual hp j

lemma first {p : ℕ → ℝ} {u c : ℝ} (_hu : 0 < u) (hp : Law p u c) : C u 1 ≤ c := by
  rcases le_total 1 u with h|h
  · rw [(high le_rfl h).2]
    have hd := dual hp ⌊u⌋₊
    unfold D at *
    nlinarith only [hd,mul_nonneg (show 0 ≤ (⌊u⌋₊:ℝ)*(⌊u⌋₊+1) by positivity) (hp.1.1 0)]
  · have hn : 0 ≤ c := hp.2.nonneg (fun i => mul_nonneg (by positivity) (hp.1.1 i))
    rw [C,s,div_one,min_eq_right h,max_eq_right h,Nat.floor_one]
    norm_num [D]
    linarith

lemma slope {p : ℕ → ℝ} {u t c : ℝ} (hp : Law p u c) (ht : 1 ≤ t) :
    C u t + tri ⌊t⌋₊ * (s u t - (1-p 0)) ≤ c := by
  let j := ⌊max u t⌋₊
  have he : tri ⌊t⌋₊ * (s u t - (1-p 0)) ≤ tri j * (s u t - (1-p 0)) := by
    rcases le_total u t with h|h
    · simp [j,max_eq_right h]
    · have hj : (⌊t⌋₊:ℝ) ≤ j := by exact_mod_cast Nat.floor_mono (le_max_right u t)
      apply mul_le_mul_of_nonneg_right
      · unfold tri
        gcongr
      · rw [(high ht h).1]
        linarith [hp.1.1 0]
  change D j u (s u t) + _ ≤ c
  refine (add_le_add le_rfl he).trans ?_
  rw [show D j u (s u t)+tri j*(s u t-(1-p 0)) = D j u (1-p 0) by unfold D tri; ring]
  exact dual hp j

variable {n : ℕ} (w m : Fin n → ℝ)
def W (t : ℝ) := ∑ i, w i * C (m i) t
def U (t : ℝ) := ∑ i, w i * s (m i) t
def feasible (B : ℝ) : Set ℝ := {v | ∃ (p : Fin n → ℕ → ℝ) (c : Fin n → ℝ),
    (∀ i, Law (p i) (m i) (c i)) ∧ (∑ i, w i*c i) ≤ B ∧ v = ∑ i, w i*(1-p i 0)}

lemma cont (hm : ∀ i, 0 < m i) {r : ℕ} (hr : 1 ≤ r) :
    ContinuousOn (W w m) (Set.Icc (r:ℝ) (r+1)) := by
  apply continuousOn_finsetSum univ (f := fun i t => w i * C (m i) t)
  intro i _
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply continuousOn_const.mul
  by_cases hi : m i ≤ (r:ℝ)+1
  · have hv : ContinuousOn (fun t => m i / t) (Set.Icc (r:ℝ) (r+1)) :=
      continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le
        (lt_of_lt_of_le zero_lt_one hr') ht.1))
    have hc : ContinuousOn (fun t => D r (m i) (s (m i) t)) (Set.Icc (r:ℝ) (r+1)) :=
      continuousOn_const.sub ((continuousOn_const.mul (continuousOn_const.inf hv)).div_const _)
    exact hc.congr (fun t ht => band (hm i) hr ht hi)
  · apply (continuousOn_const (c := D ⌊m i⌋₊ (m i) 1)).congr
    intro t ht
    exact (high (hr'.trans ht.1) (ht.2.trans (le_of_not_ge hi))).2

lemma root (hm : ∀ i, 0 < m i) {B : ℝ} (h1 : W w m 1 ≤ B)
    {r : ℕ} (hr : 1 ≤ r) (hb : B ≤ W w m (r+1)) :
    ∃ t, 1 ≤ t ∧ W w m t = B := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num at hb
    have hc := cont w m hm (r:=1) le_rfl
    norm_num at hc
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc ⟨h1,hb⟩
    exact ⟨t,ht.1,he⟩
  | succ r hr ih =>
    rcases le_total B (W w m (r+1)) with hl|hl
    · exact ih hl
    have hcc := cont w m hm (r:=r+1) (by omega)
    have hb' : B ≤ W w m ((↑(r+1:ℕ):ℝ)+1) := hb
    have hl' : W w m (↑(r+1:ℕ)) ≤ B := by simpa using hl
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (le_add_of_nonneg_right zero_le_one)
      hcc ⟨hl',hb'⟩
    exact ⟨t,le_trans (by exact_mod_cast Nat.succ_pos r : (1:ℝ) ≤ ↑(r+1:ℕ)) ht.1,he⟩

lemma optimal (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i)
    {t B : ℝ} (ht : 1 ≤ t) (he : W w m t = B) :
    sInf (feasible w m B) = U w m t := by
  choose p hp hp' using fun i => witness (hm i) ht
  apply IsLeast.csInf_eq
  refine ⟨⟨p,fun i => C (m i) t,hp,he.le,?_⟩,?_⟩
  · simp only [hp',U]
  · rintro v ⟨q,c,hq,hc,rfl⟩
    have hv : W w m t + tri ⌊t⌋₊ * (U w m t - ∑ i, w i*(1-q i 0)) ≤ B := by
      unfold W U
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine le_trans (sum_le_sum (g:=fun i => w i * c i) ?_) hc
      intro i _
      convert mul_le_mul_of_nonneg_left (slope (hq i) ht) (hw i).le using 1
      ring
    have ht' : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa)
    have ht0 : 0 < (⌊t⌋₊:ℝ) := by exact_mod_cast ht'
    exact le_of_sub_nonpos (nonpos_of_mul_nonpos_right (by linarith : tri ⌊t⌋₊ *
      (U w m t - ∑ i, w i*(1-q i 0)) ≤ 0) (by unfold tri; positivity))

def T := ∑ i, w i*m i

lemma big (hm : ∀ i, 0 < m i) {r : ℕ} (hr : 1 ≤ r)
    (h : ∀ i, m i ≤ (r:ℝ)+1) :
    W w m ((r:ℝ)+1) = r*T w m/2 := by
  unfold W T
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hi : (r:ℝ)+1 ∈ Set.Icc (r:ℝ) (r+1) := ⟨by linarith,le_rfl⟩
  rw [band (hm i) hr hi (h i),D,s,min_eq_right ((div_le_one (by positivity)).mpr (h i))]
  field_simp
  ring

lemma sumD (k : ℕ) (t : ℝ) :
    (∑ i, w i * D k (m i) (s (m i) t)) = D k (T w m) (U w m t) := by
  unfold T U D
  rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma bandW (hm : ∀ i, 0 < m i) {t : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ht : t ∈ Set.Icc (k:ℝ) (k+1)) (h : ∀ i, m i ≤ (k:ℝ)+1) :
    W w m t = D k (T w m) (U w m t) := by
  rw [← sumD]
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (band (hm i) hk ht (h i))

lemma tight {u t : ℝ} {k : ℕ} (hu : 0 < u) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (he : D k u (s u t) = C u t) :
    u ≤ (k:ℝ)+1 ∧ max 0 (u-k) ≤ u-k*s u t := by
  have hi := (dualC hu ht (k+1)).trans he.ge
  have lo := (dualC hu ht (k-1)).trans he.ge
  have hs := (specs hu ht).2.1
  have hks := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) k)
  unfold D at hi lo
  rw [Nat.cast_succ] at hi
  rw [Nat.cast_sub hk,Nat.cast_one] at lo
  constructor
  · nlinarith only [hi,hks,hs]
  · exact max_le (by linarith only [lo]) (by linarith only [hks])

lemma totalExcess {k : ℕ} (hk : 1 ≤ k) :
    (∑ i, w i * max 0 (m i-k)) = T w m - k*U w m k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold T U
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (m i) (k:ℝ) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),s,min_eq_right ((div_le_one hk').mpr h)]
    field_simp
    ring
  · rw [max_eq_right (sub_nonneg.mpr h),s,min_eq_left ((one_le_div hk').mpr h)]
    ring

lemma equivalence (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i)
    {k : ℕ} (hk : 1 ≤ k) {t B b : ℝ} (ht : 1 ≤ t) (he : W w m t = B)
    (hb : D k (T w m) b = B) (hbig : B ≤ k*T w m/2) :
    sInf (feasible w m B) = b ↔ (∀ i, m i ≤ (k:ℝ)+1) ∧
      (∑ i, w i * max 0 (m i-k)) ≤ T w m-k*b := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := zero_lt_one.trans_le hk'
  constructor
  · intro hx
    have hu : U w m t = b := (optimal w m hw hm ht he).symm.trans hx
    have hall : ∀ i, D k (m i) (s (m i) t) = C (m i) t := by
      have aux : (∑ i, w i * D k (m i) (s (m i) t)) = ∑ i, w i * C (m i) t := by
        rw [sumD,hu,hb]
        exact he.symm
      intro i
      exact mul_left_cancel₀ (hw i).ne' ((sum_eq_sum_iff_of_le (fun a _ =>
        mul_le_mul_of_nonneg_left (dualC (hm a) ht k) (hw a).le)).mp aux i (mem_univ i))
    have hh i := tight (hm i) ht hk (hall i)
    refine ⟨fun i => (hh i).1, ?_⟩
    rw [← hu]
    unfold T U
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    convert mul_le_mul_of_nonneg_left (hh i).2 (hw i).le using 1
    ring
  · rintro ⟨hm',hc⟩
    rw [totalExcess w m hk] at hc
    have hleft : W w m k ≤ B := by
      rw [bandW w m hm hk ⟨le_rfl,by linarith⟩ hm',← hb]
      unfold D
      nlinarith only [hc,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) k)]
    have hright : B ≤ W w m ((k:ℝ)+1) := by rw [big w m hm hk hm']; exact hbig
    obtain ⟨z,hz,hwz⟩ := intermediate_value_Icc (le_add_of_nonneg_right zero_le_one)
      (cont w m hm hk) ⟨hleft,hright⟩
    rw [optimal w m hw hm (hk'.trans hz.1) hwz]
    rw [bandW w m hm hk hz hm'] at hwz
    have hpos : 0 < (k:ℝ)*(k+1) := by positivity
    apply mul_left_cancel₀ hpos.ne'
    unfold D at hwz hb
    linarith

end PooledSupport

open PooledSupport

theorem Conjectures.TriangleLogSaving.Lm3 : (
open scoped Classical in
let law := fun (p : ℕ → ℝ) (m : ℝ) =>
 (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ HasSum (fun i : ℕ => (i:ℝ)*p i) m
let F := fun (p : ℕ → ℝ) (k : ℕ) (x : ℝ) => HasSum (fun i => (i.choose k:ℝ)*p i) x
∀ n : ℕ, ∀ w m : Fin n → ℝ, (∀ i, 0 < w i ∧ 0 < m i) → ∑ i, w i = 1 → ∀ B : ℝ,
let S := {v : ℝ | ∃ (p : Fin n → ℕ → ℝ) (c : Fin n → ℝ),
 (∀ i, law (p i) (m i) ∧ F (p i) 2 (c i)) ∧ (∑ i, w i*c i) ≤ B ∧ v = ∑ i, w i*(1-p i 0)}
S.Nonempty →
let cost := fun (u t : ℝ) (j : ℕ) => (j:ℝ)*u - j*(j+1:ℝ)*t/2
let tot := ∑ i, w i*m i
let a := 1+2*B/tot
let k := ⌊a⌋₊
let base := (2*k*tot-2*B)/((k:ℝ)*(k+1))
(∃ t : ℝ, 1 ≤ t ∧
 (∑ i, w i*cost (m i) (min 1 (m i/t)) ⌊max (m i) t⌋₊) = B ∧
 sInf S = ∑ i, w i*min 1 (m i/t)) ∧
(sInf S = base ↔ (∀ i, m i ≤ (k:ℝ)+1) ∧
 (∑ i, w i * max 0 (m i-k)) ≤ tot*(a-k)/(k+1))
) := by
  intro law F n w m h hsum B S hne cost tot a k base
  have hw i := (h i).1
  have hm i := (h i).2
  have htot : 0 < tot := by
    obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum]; norm_num : ∑ i, w i ≠ 0)
    exact sum_pos (fun j _ => mul_pos (hw j) (hm j)) ⟨i,hi⟩
  change (feasible w m B).Nonempty at hne
  obtain ⟨_, p,c,hp,hc,_⟩ := hne
  have hB : 0 ≤ B := le_trans (sum_nonneg fun i _ =>
    mul_nonneg (hw i).le ((hp i).2.nonneg fun x => mul_nonneg (by positivity) ((hp i).1.1 x))) hc
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (by positivity) htot.le)
  have hk : 1 ≤ k := Nat.le_floor (by simpa using ha)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hal : a < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hbig : B ≤ k*T w m/2 := by
    change B ≤ k*tot/2
    have hdiv : 2*B/tot < k := by unfold a at hal; linarith
    linarith [(div_lt_iff₀ htot).mp hdiv]
  have h1 : W w m 1 ≤ B :=
    le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (first (hm i) (hp i)) (hw i).le)) hc
  have hfinal : B ≤ W w m ((k:ℝ)+1) := by
    refine hbig.trans ?_
    unfold T W
    rw [mul_sum,sum_div]
    refine sum_le_sum fun i _ => ?_
    have aux := dualC (hm i) (le_add_of_nonneg_left (Nat.cast_nonneg k) :
      (1:ℝ) ≤ (k:ℝ)+1) k
    have he : s (m i) ((k:ℝ)+1)*((k:ℝ)+1) ≤ m i :=
      (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp (min_le_right _ _)
    have hh : (k:ℝ)*m i/2 ≤ C (m i) ((k:ℝ)+1) := by
      unfold D at aux
      nlinarith only [aux,mul_le_mul_of_nonneg_left he hk'.le]
    convert mul_le_mul_of_nonneg_left hh (hw i).le using 1
    ring
  obtain ⟨t,ht,he⟩ := root w m hm h1 hk hfinal
  refine ⟨⟨t,ht,he,optimal w m hw hm ht he⟩,?_⟩
  have hb : D k (T w m) base = B := by
    change D k tot base = B
    unfold base D
    field_simp
    ring
  have heq : T w m-k*base = tot*(a-k)/(k+1) := by
    change tot-k*base = _
    unfold base a
    field_simp
    ring
  rw [← heq]
  exact equivalence w m hw hm hk ht he hb hbig

end
