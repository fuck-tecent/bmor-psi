import Mathlib
import Conjectures.Erdos.P52.Part031

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace EnergySample
noncomputable section
open Classical Finset
open Finsupp (single weight single_eq_of_ne single_eq_same weight_single sub_add_single_one_cancel)

variable {α : Type} {t u : Finset α} {w e : α → ℕ} {R : ℝ}

def density (e : α → ℕ) (R : ℝ) (x : α →₀ ℕ) := Real.exp (-(weight e x : ℝ) / R)
def center (R : ℝ) (k : ℕ) := (Real.exp (k / R) - 1)⁻¹

set_option maxHeartbeats 4000000 in
lemma balance {k : ℕ} (hr : 0 < R) (hk : 0 < k) :
    (center R k + 1) * Real.exp (-(k:ℝ)/R) = center R k := by
  have h : 1 < Real.exp (k/R) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne']
  unfold center
  linear_combination - inv_mul_cancel₀ (sub_pos.mpr h).ne'

set_option maxHeartbeats 4000000 in
lemma center_window {k : ℕ} (hr : 0 < R) (hk : 0 < k) :
    0 < center R k ∧ center R k ≤ R / k ∧ R / k ≤ center R k + 1 := by
  have hm : 0 < center R k := inv_pos.mpr (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity)))
  refine ⟨hm,?_,?_⟩
  · rw [← inv_div]
    exact inv_anti₀ (by positivity) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(k:ℝ)/R))
    (show 0 ≤ center R k+1 by positivity)
  rw [balance hr hk,neg_div] at hh
  rw [div_le_iff₀ (by positivity)]
  field_simp at hh
  linarith

variable {N : α →₀ ℕ} {j : α}
set_option maxHeartbeats 4000000 in
lemma shift (G : (α →₀ ℕ) → ℝ) (hb : ∀ x, x j = 0 → G x = 0)
    (ht : ∀ x, N j < x j → 0 ≤ G x) :
    ∑ x ∈ Iic N, (G x - G (x + single j 1)) ≤ 0 := by
  let f : (α →₀ ℕ) → (α →₀ ℕ) := (· + single j 1)
  have hf : Function.Injective f := fun x y he => add_right_cancel he
  let S := (Iic N).image f
  rw [sum_sub_distrib,sub_nonpos,← sum_image (f := G) hf.injOn]
  calc
    _ = ∑ x ∈ Iic N ∩ S, G x := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hn
      apply hb
      by_contra h
      exact hn (mem_inter.mpr ⟨hx,mem_image.mpr
        ⟨x-single j 1,mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
        sub_add_single_one_cancel h⟩⟩)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro y hy hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      apply ht
      by_contra! h
      apply hn
      refine mem_inter.mpr ⟨mem_Iic.mpr (fun i => ?_),hy⟩
      by_cases he : i = j
      · exact he.symm ▸ h
      simpa [f,he] using (mem_Iic.mp hx) i

variable {β : Type} [Fintype β]
variable {f : β → α} {a : β → ℕ}
def stat (f : β → α) (a : β → ℕ) (x : α →₀ ℕ) : ℕ := ∑ k, a k * x (f k)
def mean (e : α → ℕ) (R : ℝ) (f : β → α) (a : β → ℕ) :=
  ∑ k, (a k:ℝ)*center R (e (f k))
def err (e : α → ℕ) (R : ℝ) (f : β → α) (a : β → ℕ) (x : α →₀ ℕ) :=
  (stat f a x:ℝ) - mean e R f a

set_option maxHeartbeats 4000000 in
lemma err_step (e : α → ℕ) (R : ℝ) (hf : Function.Injective f)
    (a : β → ℕ) (x : α →₀ ℕ) (k : β) :
    err e R f a (x + single (f k) 1) = err e R f a x + a k := by
  have he : stat f a (x + single (f k) 1) = stat f a x + a k := by
    simp only [stat,Finsupp.add_apply,mul_add,sum_add_distrib]
    rw [sum_eq_single k (f := fun i => a i * single (f k) (1:ℕ) (f i))]
    · simp
    · intro i _ hn
      rw [single_eq_of_ne (hf.ne hn),mul_zero]
    · simp
  rw [err,err,he,Nat.cast_add]
  ring

def var (R : ℝ) (k a : ℕ) := (a:ℝ)^2 * center R k * (center R k + 1)

set_option maxHeartbeats 4000000 in
lemma one_moment (hr : 0 < R) (hf : Function.Injective f) (k : β)
    (he : 0 < e (f k)) (ht : mean e R f a ≤ (a k:ℝ) * N (f k)) :
    ∑ x ∈ Iic N, density e R x *
      ((a k:ℝ) * ((x (f k):ℝ) - center R (e (f k))) * err e R f a x -
        var R (e (f k)) (a k)) ≤ 0 := by
  let j := f k
  let c := center R (e j)
  have hc : 0 < c := (center_window hr he).1
  let G (x : α →₀ ℕ) := density e R x * (c+1) * (a k:ℝ) * (x j:ℝ) *
    (err e R f a x + a k*c)
  have hh : ∀ x : α →₀ ℕ, N j < x j → 0 ≤ G x := by
    intro x hx
    have htop : 0 ≤ err e R f a x := by
      apply sub_nonneg.mpr
      apply ht.trans
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx.le) (Nat.cast_nonneg _)).trans
      exact_mod_cast single_le_sum (f := fun i => a i * x (f i)) (fun i _ => Nat.zero_le _)
        (mem_univ k)
    unfold G density
    positivity
  apply le_trans _ (shift (j := j) G (fun x hx => by simp [G,hx]) hh)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have hb : density e R (x + single j 1) * (c+1) = density e R x * c := by
    rw [density,density,map_add,weight_single,one_smul,Nat.cast_add,neg_add,add_div,
      Real.exp_add,mul_assoc,mul_comm (Real.exp (-(e j:ℝ)/R)),balance hr he]
  unfold G var
  rw [hb]
  unfold j c
  rw [err_step _ _ hf,Finsupp.add_apply,single_eq_same,Nat.cast_add,Nat.cast_one]
  ring

set_option maxHeartbeats 4000000 in
theorem moment (hr : 0 < R) (hf : Function.Injective f)
    (he : ∀ k, 0 < e (f k)) (ht : ∀ k, mean e R f a ≤ (a k:ℝ) * N (f k)) :
    ∑ x ∈ Iic N, density e R x * (err e R f a x ^ 2 - ∑ k, var R (e (f k)) (a k)) ≤ 0 := by
  have hh := sum_nonpos (s := univ) (fun k _ => one_moment hr hf k (he k) (ht k))
  rw [sum_comm] at hh
  apply le_of_eq_of_le _ hh
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, sum_sub_distrib,← sum_mul]
  have h : ∑ k, (a k:ℝ) * ((x (f k):ℝ) - center R (e (f k))) = err e R f a x := by
    simp only [err,stat,mean,Nat.cast_sum,Nat.cast_mul,mul_sub,sum_sub_distrib]
  rw [h,pow_two]

set_option maxHeartbeats 4000000 in
lemma by_level {γ : Type} (s : Finset γ) (level : γ → ℕ) (score : γ → ℝ)
    (w : ℕ → ℝ) (hw : Antitone w) (h₀ : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ x ∈ s, w (level x) * score x) :
    ∃ L : ℕ, 0 < ∑ x ∈ s with level x ≤ L, score x := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    have hn : s.Nonempty := by
      by_contra! h
      simp [h] at hs
    obtain ⟨b,hb,hm⟩ := s.exists_max_image level hn
    by_cases ht : 0 < ∑ x ∈ s, score x
    · exact ⟨level b,by rw [filter_true_of_mem hm]; exact ht⟩
    let t := s.filter (fun i => level i < level b)
    have hts : t ⊂ s := ⟨filter_subset _ _,fun h => (lt_irrefl _) (mem_filter.mp (h hb)).2⟩
    let v (i : ℕ) := w (min i (level b)) - w (level b)
    have hv : Antitone v := fun _ _ h => sub_le_sub (hw (min_le_min h le_rfl)) le_rfl
    have hv0 : ∀ i, 0 ≤ v i := fun i => sub_nonneg.mpr (hw (min_le_right _ _))
    have hsum : 0 < ∑ x ∈ t, v (level x) * score x := by
      rw [sum_subset hts.1]
      · have he : ∀ x ∈ s, v (level x) * score x =
            w (level x) * score x - w (level b) * score x := by
          intro x hx
          unfold v
          rw [min_eq_left (hm x hx),sub_mul]
        rw [sum_congr rfl he,sum_sub_distrib,← mul_sum]
        exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (h₀ _) (not_lt.mp ht)).trans_lt hs)
      intro x hx hn
      simp [v,min_eq_right (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hx,hh⟩))]
    obtain ⟨L,hL⟩ := ih t hts v hv hv0 hsum
    refine ⟨min L (level b - 1),?_⟩
    by_cases h : level b = 0
    · simp [t,h] at hL
    have hh : s.filter (fun i => level i ≤ min L (level b - 1)) =
        t.filter (fun i => level i ≤ L) := by
      ext x
      simp only [t,mem_filter,le_min_iff]
      grind
    rwa [hh]

variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 4000000 in
lemma concentration {K : ℕ} {D V : ℝ} (hr : 0 < R)
    (ht : 64*(K:ℝ)*Fintype.card ι * V < D^2)
    (z : ι → (α →₀ ℕ) → ℝ)
    (hm : ∀ i, ∑ x ∈ Iic N, density e R x * (z i x ^ 2 - V) ≤ 0)
    (Bad : (α →₀ ℕ) → Prop)
    (hb : ∀ x, Bad x → ∃ i, D^2 ≤ 64 * (z i x)^2) :
    ∃ L : ℕ, let S := (Iic N).filter fun x => weight e x ≤ L
             K * (S.filter Bad).card < S.card := by
  let F := fun x => 1 - if Bad x then (K:ℝ) else 0
  let Z := fun x => ∑ i, z i x ^ 2
  let C : ℝ := Fintype.card ι * V
  have hE : ∑ x ∈ Iic N, density e R x * (Z x - C) ≤ 0 := by
    have hh := sum_nonpos (s := univ) (fun i _ => hm i)
    rw [sum_comm] at hh
    apply le_of_eq_of_le _ hh
    exact sum_congr rfl fun x _ => by rw [← mul_sum,sum_sub_distrib]; simp [Z,C]
  have hs (x : α →₀ ℕ) : -64*K * (density e R x * (Z x - C)) <
      D^2 * (density e R x * F x) := by
    have h₀ : 0 < density e R x := Real.exp_pos _
    have ha : 64*(K:ℝ)*C < D^2 := by unfold C; linarith
    have hm : -64*K * (Z x - C) < D^2 * F x := by
      unfold F
      split
      · rename_i h
        obtain ⟨i,hi⟩ := hb x h
        have hx : (z i x)^2 ≤ Z x := single_le_sum (fun i _ => sq_nonneg (z i x)) (mem_univ i)
        nlinarith only [ha,mul_le_mul_of_nonneg_left (show D^2 ≤ 64*Z x by linarith)
          (Nat.cast_nonneg (α := ℝ) K)]
      have hx : 0 ≤ Z x := sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hx]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_lt_mul_of_pos_left hm h₀
  have hpos := sum_lt_sum_of_nonempty (show (Iic N).Nonempty from ⟨N,mem_Iic.mpr le_rfl⟩)
    (fun x _ => hs x)
  rw [← mul_sum,← mul_sum] at hpos
  have htot := pos_of_mul_pos_right (lt_of_le_of_lt
    (mul_nonneg_of_nonpos_of_nonpos (by simp) hE) hpos) (sq_nonneg D)
  obtain ⟨L,hL⟩ := by_level (Iic N) (weight e) F (fun k => Real.exp (-(k:ℝ)/R))
    (fun i j h => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Nat.cast_le.mpr h)) hr.le)) (fun _ => (Real.exp_pos _).le) htot
  refine ⟨L,?_⟩
  unfold F at hL
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,
    sub_pos,mul_comm] at hL
  exact_mod_cast hL
end
end EnergySample
end

section
namespace SlotCounts
noncomputable section
open Classical Finset EnergySample
open Finsupp (weight)

variable {ι : Type} {p s K D B : ℕ}
abbrev Slot (ι : Type) (s : ℕ) := ι × Fin (s+1)
abbrev Expn (ι : Type) (s : ℕ) := Slot ι s →₀ ℕ

def wt (p : ℕ) (r : Slot ι s) := p ^ r.2.val
def energy (p : ℕ) (r : Slot ι s) := r.2.val * wt p r
def idx (i : ι) (j : Fin s) : Slot ι s := (i,j.succ)
def step (p : ℕ) (j : Fin s) := p ^ (j.val+1)
def Z (p : ℕ) (i : ι) (x : Expn ι s) := stat (idx i) (step p) x

def unitSize (s : ℕ) := ⌈4*(s:ℝ)*(harmonic s:ℝ)⌉₊
def temp (p s : ℕ) := 4*(s:ℝ)*(p:ℝ)^s

def Regular (p D : ℕ) (x : Expn ι s) :=
  ∀ i, D ≤ 8*Z p i x ∧ Z p i x ≤ 2*D

set_option maxHeartbeats 4000000 in
lemma harmonic_sum (s : ℕ) :
    ∑ j : Fin s, ((j.val+1:ℕ):ℝ)⁻¹ = (harmonic s:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k+1:ℕ):ℝ)⁻¹),harmonic]
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
lemma large_s (L : ℝ) : ∃ s : ℕ, 0 < s ∧ L < (harmonic s:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp L)
  have hn' : Real.exp L < ((n+1+1:ℕ):ℝ) := hn.trans (Nat.cast_lt.mpr (by omega))
  exact ⟨n+1,by omega,(Real.lt_log_iff_exp_lt (by positivity)).mpr hn' |>.trans_le
    (log_add_one_le_harmonic _)⟩

set_option maxHeartbeats 4000000 in
lemma temp_bounds (hs : 0 < s) (h : 1 ≤ (harmonic s:ℝ)) (p : ℕ) :
    temp p s * (harmonic s:ℝ) ≤ ((unitSize s*p^s:ℕ):ℝ) ∧
    ((unitSize s*p^s:ℕ):ℝ) ≤ 2*temp p s * (harmonic s:ℝ) := by
  have hs' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hh : 1 ≤ 4*(s:ℝ)*(harmonic s:ℝ) := by nlinarith
  rw [Nat.cast_mul,Nat.cast_pow]
  unfold temp unitSize
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil (4*(s:ℝ)*(harmonic s:ℝ)))
      (by positivity : 0 ≤ (p:ℝ)^s)]
  · have hu : (⌈4*(s:ℝ)*(harmonic s:ℝ)⌉₊:ℝ) ≤ 2*(4*(s:ℝ)*(harmonic s:ℝ)) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (p:ℝ)^s)]

set_option maxHeartbeats 4000000 in
lemma band {r a : ℕ} {R : ℝ} (hr : 0 < r) (ha : 0 < a)
    (h : 2*(r:ℝ)*a ≤ R) :
    R/2 * (r:ℝ)⁻¹ ≤ a * center R (r*a) ∧
    a * center R (r*a) ≤ R * (r:ℝ)⁻¹ ∧
    var R (r*a) a ≤ 2 * R^2 * (r:ℝ)⁻¹ := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h
  obtain ⟨hc,hu,hl⟩ := center_window hR (Nat.mul_pos hr ha)
  rw [Nat.cast_mul,le_div_iff₀ (by positivity)] at hu
  rw [Nat.cast_mul,div_le_iff₀ (by positivity)] at hl
  have hm : a * center R (r*a) ≤ R * (r:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_,hm,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have h1 : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have h2 : a * (center R (r*a)+1) ≤ 2*R := by
    nlinarith [show 0 ≤ (a:ℝ)*(center R (r*a)+1) by positivity]
  calc
    _ = (a * center R (r*a)) * (a * (center R (r*a)+1)) := by unfold var; ring
    _ ≤ (R * (r:ℝ)⁻¹) * (2*R) := mul_le_mul hm h2 (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma band_all (hp : 1 ≤ p) (i : ι) (j : Fin s) :
    let m := (step p j:ℝ) * center (temp p s) (energy p (idx i j))
    temp p s / 2 * ((j.val+1:ℕ):ℝ)⁻¹ ≤ m ∧
    m ≤ temp p s * ((j.val+1:ℕ):ℝ)⁻¹ ∧
    var (temp p s) (energy p (idx i j)) (step p j) ≤
      2 * (temp p s)^2 * ((j.val+1:ℕ):ℝ)⁻¹ := by
  apply band (Nat.succ_pos _) (pow_pos hp (j.val+1))
  have h1 : ((j.val+1:ℕ):ℝ) ≤ s := Nat.cast_le.mpr j.isLt
  have h2 : ((p^(j.val+1):ℕ):ℝ) ≤ (p:ℝ)^s := by
    exact_mod_cast Nat.pow_le_pow_right hp j.isLt
  unfold temp
  exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
lemma estimates (hp : 1 ≤ p) (hs : 0 < s) (h : 1 ≤ (harmonic s:ℝ)) (i : ι) :
    let M := mean (energy p) (temp p s) (idx i) (step p (s := s))
    let D := ((unitSize s*p^s:ℕ):ℝ)
    D ≤ 4*M ∧ M ≤ D ∧
      (∑ j : Fin s, var (temp p s) (energy p (idx i j)) (step p j)) ≤
        2*(temp p s)^2*(harmonic s:ℝ) := by
  obtain ⟨hl,hu⟩ := temp_bounds hs h p
  have h1 := sum_le_sum (s := univ) (fun j _ => (band_all hp i (j : Fin s)).1)
  have h2 := sum_le_sum (s := univ) (fun j _ => (band_all hp i (j : Fin s)).2.1)
  have h3 := sum_le_sum (s := univ) (fun j _ => (band_all hp i (j : Fin s)).2.2)
  rw [← mul_sum,harmonic_sum] at h1 h2 h3
  refine ⟨?_,h2.trans hl,h3⟩
  dsimp only [mean]
  linarith

variable [Fintype ι]
def box (ι : Type) [Fintype ι] (s B : ℕ) : Expn ι s :=
  Finsupp.equivFunOnFinite.symm fun r => if r.2.val = 0 then 0 else B

set_option maxHeartbeats 4000000 in
lemma box_at (r : Slot ι s) : box ι s B r = if r.2.val = 0 then 0 else B := rfl
def atypical (p D : ℕ) (x : Expn ι s) := ¬Regular p D x

set_option maxHeartbeats 4000000 in
lemma spill {u v D : ℝ} (hd : 0 ≤ D) (hl : D ≤ 4*u) (hu : u ≤ D)
    (hv : D ≤ 8*v → 2*D < v) : D^2 ≤ 64*(v-u)^2 := by
  by_cases h : D ≤ 8*v
  · have hh : D ≤ 8*(v-u) := by linarith [hv h]
    nlinarith only [pow_le_pow_left₀ hd hh 2]
  have hh : D ≤ 8*(u-v) := by linarith
  nlinarith only [pow_le_pow_left₀ hd hh 2]

set_option maxHeartbeats 4000000 in
lemma scaled_lt {R H M D : ℝ} (hr : 0 < R) (hh : 0 < H) (hm : 128*M < H) (hd : R*H ≤ D) :
    64*M*(2*R^2*H) < D^2 := by
  have h1 := mul_lt_mul_of_pos_right hm (show 0 < R^2*H by positivity)
  nlinarith only [h1,pow_le_pow_left₀ (by positivity) hd 2]

set_option maxHeartbeats 4000000 in
lemma adjust {α β : Type} [Fintype β] {e : α → ℕ} {R V : ℝ}
    {N : α →₀ ℕ} {f : β → α} {a : β → ℕ}
    (hr : 0 < R) (hf : Function.Injective f)
    (he : ∀ k, 0 < e (f k)) (ht : ∀ k, mean e R f a ≤ (a k:ℝ) * N (f k))
    (hv : (∑ k, var R (e (f k)) (a k)) ≤ V) :
    ∑ x ∈ Iic N, density e R x * (err e R f a x ^ 2 - V) ≤ 0 := by
  apply le_trans _ (moment (N := N) hr hf he ht)
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hv) (Real.exp_pos _).le

def sublevel {α : Type} (N : α →₀ ℕ) (e : α → ℕ) (L : ℕ) :=
  (Iic N).filter fun x => weight e x ≤ L

set_option maxHeartbeats 4000000 in
lemma select {α β : Type} [Fintype β] {e : α → ℕ} {R V : ℝ}
    {N : α →₀ ℕ} {f : ι → β → α} {a : β → ℕ} (Bad : (α →₀ ℕ) → Prop)
    (hr : 0 < R) (hs : 64*(K:ℝ)*Fintype.card ι * V < (D:ℝ)^2)
    (hf : ∀ i, Function.Injective (f i))
    (he : ∀ i k, 0 < e (f i k)) (ht : ∀ i k, (D:ℝ) ≤ (a k:ℝ) * N (f i k))
    (hm : ∀ i, let M := mean e R (f i) a
               (D:ℝ) ≤ 4*M ∧ M ≤ D ∧ (∑ k, var R (e (f i k)) (a k)) ≤ V)
    (hb : ∀ x, Bad x → ∃ i, D ≤ 8*stat (f i) a x → 2*D < stat (f i) a x) :
    ∃ L : ℕ, let S := sublevel N e L
             K * (S.filter Bad).card < S.card := by
  refine concentration (N := N) (e := e) hr hs (fun i => err e R (f i) a) ?_ Bad ?_
  · intro i
    exact adjust hr (hf i) (he i) (fun j => (hm i).2.1.trans (ht i j)) (hm i).2.2
  intro x hx
  obtain ⟨i,hi⟩ := hb x hx
  refine ⟨i,?_⟩
  unfold err
  apply spill (Nat.cast_nonneg _) (hm i).1 (hm i).2.1
  exact_mod_cast hi
def grid (ι : Type) [Fintype ι] (s p B L : ℕ) :=
  sublevel (box ι s B) (energy p) L
set_option maxHeartbeats 4000000 in
lemma big_box {i : ι} (j : Fin s) (hp : 1 ≤ p) (hb : D ≤ B) :
    (D:ℝ) ≤ (step p j:ℝ)* (box ι s B (idx i j)) := by
  have h : box ι s B (idx i j) = B := by simp [box_at,idx]
  rw [h,← Nat.cast_mul]
  exact Nat.cast_le.mpr (hb.trans (Nat.le_mul_of_pos_left _
    (pow_pos (show 0 < p from hp) _)))

set_option maxHeartbeats 4000000 in
theorem mostly_regular (hp : 1 ≤ p) (hs : 0 < s) (h : 1 ≤ (harmonic s:ℝ))
    (hh : 128*(K:ℝ)*Fintype.card ι < (harmonic s:ℝ))
    (hd : D = unitSize s*p^s) (hb : D ≤ B) :
    ∃ L : ℕ, let S := grid ι s p B L
             K * (S.filter (atypical p D)).card < S.card := by
  have hr : 0 < temp p s := by unfold temp; positivity
  have h0 := (temp_bounds hs h p).1
  rw [← hd] at h0
  have hh' : 64*(K:ℝ)*Fintype.card ι * (2*(temp p s)^2*(harmonic s:ℝ)) < (D:ℝ)^2 := by
    rw [mul_assoc 64]
    exact scaled_lt hr (by positivity) (by rw [← mul_assoc]; exact hh) h0
  refine select (e := energy p) (N := box ι s B) (a := step p)
    (f := idx) (atypical p D) hr hh' ?_ ?_ ?_ ?_ ?_
  · exact fun i j k he => Fin.succ_injective s (Prod.mk.inj he).2
  · exact fun i j => Nat.mul_pos (Nat.succ_pos _) (pow_pos hp _)
  · exact fun i k => big_box k hp hb
  · intro i
    rw [hd]
    exact estimates hp hs h i
  intro x hx
  unfold atypical Regular at hx
  push Not at hx
  exact hx
end
end SlotCounts
end

section
namespace MonomialGrid
noncomputable section
open Classical Finset SlotCounts
open Finsupp (weight)

variable {ι : Type} [Fintype ι] {s p D B L : ℕ}
variable {x y : Expn ι s}

set_option maxHeartbeats 4000000 in
lemma mem_sublevel {α : Type} {N x : α →₀ ℕ} {e : α → ℕ} :
    x ∈ sublevel N e L ↔ x ≤ N ∧ weight e x ≤ L := by
  simp [sublevel]

def takePos (x : Expn ι s) : Expn ι s :=
  Finsupp.equivFunOnFinite.symm fun r => if r.2.val = 0 then 0 else x r

def fill (x : Expn ι s) (b : ι → ℕ) : Expn ι s :=
  Finsupp.equivFunOnFinite.symm fun r => if r.2.val = 0 then b r.1 else x r

set_option maxHeartbeats 4000000 in
lemma pos_apply (x : Expn ι s) (r : Slot ι s) :
    takePos x r = if r.2.val = 0 then 0 else x r := rfl

set_option maxHeartbeats 4000000 in
lemma fill_apply (x : Expn ι s) (b : ι → ℕ) (r : Slot ι s) :
    fill x b r = if r.2.val = 0 then b r.1 else x r := rfl

set_option maxHeartbeats 4000000 in
lemma split_weight (w : Slot ι s → ℕ) (x : Expn ι s) :
    weight w x = ∑ i, (w (i,0)*x (i,0) + ∑ j : Fin s, w (idx i j)*x (idx i j)) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp [idx,mul_comm]

set_option maxHeartbeats 4000000 in
lemma weight_formula (p : ℕ) (x : Expn ι s) :
    weight (wt p) x = ∑ i, (x (i,0) + Z p i x) := by
  rw [split_weight]
  apply sum_congr rfl
  intro i _
  simp [Z,EnergySample.stat,step,wt,idx]

set_option maxHeartbeats 4000000 in
lemma energy_formula (p : ℕ) (x : Expn ι s) :
    weight (energy p) x = ∑ i, ∑ j : Fin s, energy p (idx i j)*x (idx i j) := by
  rw [split_weight]
  simp [energy]

set_option maxHeartbeats 4000000 in
lemma pos_energy (p : ℕ) (x : Expn ι s) :
    weight (energy p) (takePos x) = weight (energy p) x := by
  rw [energy_formula,energy_formula]
  simp [idx,pos_apply]

set_option maxHeartbeats 4000000 in
lemma fill_energy (p : ℕ) (x : Expn ι s) (b : ι → ℕ) :
    weight (energy p) (fill x b) = weight (energy p) x := by
  rw [energy_formula,energy_formula]
  simp [idx,fill_apply]

set_option maxHeartbeats 4000000 in
lemma pos_z (p : ℕ) (i : ι) (x : Expn ι s) : Z p i (takePos x) = Z p i x := by
  simp [Z,EnergySample.stat,pos_apply,idx]

set_option maxHeartbeats 4000000 in
lemma fill_z (p : ℕ) (i : ι) (x : Expn ι s) (b : ι → ℕ) :
    Z p i (fill x b) = Z p i x := by
  simp [Z,EnergySample.stat,fill_apply,idx]

set_option maxHeartbeats 4000000 in
lemma pos_mem (hp : 1 ≤ p) (hw : weight (wt p) x ≤ B)
    (he : weight (energy p) x ≤ L) : takePos x ∈ grid ι s p B L := by
  refine mem_sublevel.mpr ⟨?_,(pos_energy _ _).trans_le he⟩
  intro r
  rw [pos_apply,box_at]
  split
  · exact le_rfl
  exact (Finsupp.le_weight (wt p) (show wt p r ≠ 0 from (pow_pos hp _).ne') x).trans hw

set_option maxHeartbeats 4000000 in
lemma grid_zero {G : Finset (Expn ι s)} (hG : G ⊆ grid ι s p B L) {x : Expn ι s}
    (hx : x ∈ G) (i : ι) : x (i,0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := (mem_sublevel.mp (hG hx)).1 (i,0)
  simpa [box_at] using h

def blocks (G : Finset (Expn ι s)) (C : ℕ) : Finset (Expn ι s) :=
  (G ×ˢ (univ : Finset (ι → Fin (C+1)))).image fun z => fill z.1 (fun i => (z.2 i).val)

set_option maxHeartbeats 4000000 in
lemma mem_blocks {C : ℕ} {G : Finset (Expn ι s)} :
    x ∈ blocks G C ↔ ∃ y ∈ G, ∃ b : ι → ℕ, (∀ i, b i ≤ C) ∧ fill y b = x := by
  constructor
  · intro hx
    obtain ⟨⟨y,b⟩,hy,he⟩ := mem_image.mp hx
    exact ⟨y,(mem_product.mp hy).1,_,fun i => Nat.le_of_lt_succ (b i).isLt,he⟩
  rintro ⟨y,hy,b,hb,rfl⟩
  exact mem_image.mpr ⟨(y,fun i => ⟨b i,Nat.lt_succ_of_le (hb i)⟩),
    mem_product.mpr ⟨hy,mem_univ _⟩,rfl⟩

set_option maxHeartbeats 4000000 in
lemma count {G : Finset (Expn ι s)} (hG : G ⊆ grid ι s p B L) (C : ℕ) :
    (blocks G C).card = G.card * (C+1)^Fintype.card ι := by
  have hin : Set.InjOn (fun z : Expn ι s × (ι → Fin (C+1)) =>
      fill z.1 (fun i => (z.2 i).val)) ↑(G ×ˢ (univ : Finset (ι → Fin (C+1)))) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    apply Prod.ext
    · ext r
      rcases r with ⟨i,j⟩
      refine Fin.cases ?_ (fun k => ?_) j
      · exact (grid_zero hG (mem_product.mp hx).1 i).trans
          (grid_zero hG (mem_product.mp hy).1 i).symm
      · simpa [fill_apply] using DFunLike.congr_fun he (i,k.succ)
    funext i
    exact Fin.ext (by simpa [fill_apply] using DFunLike.congr_fun he (i,0))
  rw [blocks,card_image_of_injOn hin,card_product,card_univ,Fintype.card_fun,Fintype.card_fin]

set_option maxHeartbeats 4000000 in
lemma full {G : Finset (Expn ι s)} (hp : 1 ≤ p) (hw : weight (wt p) x ≤ B)
    (hx : takePos x ∈ G) : x ∈ blocks G B := by
  apply mem_blocks.mpr
  refine ⟨_,hx,fun i => x (i,0),fun i => ?_,?_⟩
  · exact (Finsupp.le_weight (wt p) (show wt p (i,(0 : Fin (s+1))) ≠ 0 from
      (pow_pos hp _).ne') x).trans hw
  ext ⟨i,j⟩
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [fill_apply,pos_apply]

structure Choices (ι : Type) [Fintype ι] (s p D Q : ℕ) (U V : Finset (Expn ι s)) (L : ℕ) : Prop where
  input : ∀ x ∈ U, weight (wt p) x ≤ 3 * Fintype.card ι * D ∧ weight (energy p) x ≤ L
  output : ∀ x, weight (wt p) x ≤ 6 * Fintype.card ι * D → weight (energy p) x ≤ L →
    x ∉ V → Regular p D x
  fewer : Q * V.card < U.card

def penalty (ι : Type) [Fintype ι] (Q : ℕ) :=
  Q * (6 * Fintype.card ι)^Fintype.card ι + 1

set_option maxHeartbeats 4000000 in
lemma separate {m Q a b : ℕ} (hm : 0 < m) (D : ℕ)
    (h : (Q*(6*m)^m+1)*a < b+a) :
    Q*(a * (6*m*D+1)^m) < b * (D+1)^m := by
  have hh : 6*m*D + 1 ≤ 6*m*(D+1) := by rw [mul_add,mul_one]; omega
  rw [add_mul,one_mul] at h
  calc
    _ ≤ Q*(a*(6*m*(D+1))^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m))
    _ = (Q*(6*m)^m*a)*(D+1)^m := by rw [mul_pow]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_add_lt_add_right h) (by positivity)

set_option maxHeartbeats 4000000 in
theorem choose_sets [Nonempty ι] {Q : ℕ} (hp : 1 ≤ p) (hs : 0 < s)
    (hh : 128*(penalty ι Q:ℝ)*Fintype.card ι < (harmonic s:ℝ))
    (h : 1 ≤ (harmonic s:ℝ)) (hd : D = unitSize s*p^s) :
    ∃ U V L, Choices ι s p D Q U V L := by
  let B := 6 * Fintype.card ι * D
  have hb : D ≤ B := Nat.le_mul_of_pos_left _ (by have := Fintype.card_pos (α := ι); positivity)
  obtain ⟨L,hL⟩ := mostly_regular hp hs h hh hd hb
  let S := grid ι s p B L
  let A := S.filter (atypical p D)
  let G := S.filter fun x => ¬atypical p D x
  have hg : G ⊆ grid ι s p B L := filter_subset _ _
  have ha : A ⊆ grid ι s p B L := filter_subset _ _
  refine ⟨blocks G D,blocks A B,L,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,b,hb,rfl⟩ := mem_blocks.mp hx
    have ht : Regular p D y := not_not.mp (mem_filter.mp hy).2
    refine ⟨?_,(fill_energy _ _ _).trans_le (mem_sublevel.mp (hg hy)).2⟩
    rw [weight_formula]
    calc
      _ ≤ ∑ _ : ι, (3*D) := by
        apply sum_le_sum
        intro i _
        rw [fill_z,fill_apply,ite_eq_left (by rfl)]
        have := ht i
        have hb' := hb i
        dsimp
        omega
      _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring
  · intro x hw he hn
    by_contra hnot
    apply hn
    apply full hp hw
    refine mem_filter.mpr ⟨pos_mem hp hw he,?_⟩
    simpa only [atypical,Regular,pos_z] using hnot
  rw [count hg,count ha]
  apply separate Fintype.card_pos D
  have he : G.card + A.card = S.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (atypical p D)
  rw [he]
  exact hL

set_option maxHeartbeats 4000000 in
theorem data (ι : Type) [Fintype ι] [Nonempty ι] (Q : ℕ) :
    ∃ s T : ℕ, 0 < s ∧ s+1 ≤ T ∧ ∀ p : ℕ, 1 ≤ p →
      ∃ U V L, Choices ι s p (T*p^s) Q U V L := by
  obtain ⟨s,hs,h⟩ := large_s (max 1 (128*(penalty ι Q:ℝ)*Fintype.card ι))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  refine ⟨s,unitSize s,hs,?_,fun p hp => choose_sets hp hs h2 h1.le rfl⟩
  have he := Nat.le_ceil (4*(s:ℝ)*(harmonic s:ℝ))
  have h' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  unfold unitSize
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith

open MvPolynomial
variable {R J : Type} [Field R]

def encode (U : Finset (Expn ι s)) : (↥U → R) →ₗ[R] MvPolynomial (Slot ι s) R where
  toFun c := ∑ x : ↥U, monomial x.val (c x)
  map_add' := by intro c d; simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by intro t c; simp only [Pi.smul_apply,smul_sum,RingHom.id_apply,map_smul]

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma coeff_encode (U : Finset (Expn ι s)) (c : ↥U → R) (x : ↥U) :
    (encode U c).coeff x.val = c x := by
  change (∑ y : ↥U, monomial y.val (c y)).coeff x.val = c x
  rw [coeff_sum,sum_eq_single x]
  · simp
  · intro y _ hy
    simp [coeff_monomial,show y.val ≠ x.val from fun h => hy (Subtype.ext h)]
  · simp

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma member (U : Finset (Expn ι s)) (c : ↥U → R) :
    (encode U c).support ⊆ U := by
  intro x hx
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp (support_sum
    (f := fun y : ↥U => monomial y.val (c y)) (s := univ) hx)
  rw [mem_support_iff,coeff_monomial] at hy
  split at hy
  · rename_i he
    rw [← he]
    exact y.property
  exact (hy rfl).elim

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
theorem eliminate [Fintype J] (U V : Finset (Expn ι s))
    (F : J → MvPolynomial (Slot ι s) R →ₗ[R] MvPolynomial (Slot ι s) R)
    (h : Fintype.card J * V.card < U.card) :
    ∃ f : MvPolynomial (Slot ι s) R, f ≠ 0 ∧ f.support ⊆ U ∧
      ∀ j x, x ∈ (F j f).support → x ∉ V := by
  let L : (↥U → R) →ₗ[R] ((J × ↥V) → R) :=
    LinearMap.pi fun z => (lcoeff R z.2.val).comp ((F z.1).comp (encode U))
  have hd : Module.finrank R ((J × ↥V) → R) < Module.finrank R (↥U → R) := by
    simpa [Module.finrank_pi,Fintype.card_prod] using h
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  refine ⟨encode U c,?_,member U c,?_⟩
  · intro hz
    apply hn
    funext x
    rw [← coeff_encode U c x,hz]
    simp
  intro j x hx hv
  exact mem_support_iff.mp hx (congrFun (LinearMap.mem_ker.mp hc) (j,⟨x,hv⟩))
end
end MonomialGrid
end

section
namespace SlotScaling
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α β K : Type} [Field K] {w : α → ℕ}
variable {f : MvPolynomial α K} {d : ℕ}

def dilate (w : α → ℕ) (t : K) : MvPolynomial α K →+* MvPolynomial α K :=
  (aeval (fun i => C (t ^ w i) * X i)).toRingHom

set_option maxHeartbeats 4000000 in
lemma dilate_X (w : α → ℕ) (t : K) (i : α) :
    dilate w t (X i) = C (t ^ w i) * X i := aeval_X _ _

set_option maxHeartbeats 4000000 in
lemma dilate_monomial (w : α → ℕ) (t : K) (x : α →₀ ℕ) (a : K) :
    dilate w t (monomial x a) = C (t ^ weight w x) * monomial x a := by
  rw [monomial_eq]
  change aeval (fun i => C (t ^ w i) * X i) _ = _
  simp only [map_mul,aeval_C,algebraMap_eq,Finsupp.prod,map_prod,map_pow,aeval_X,
    mul_pow,prod_mul_distrib]
  have he : ∏ i ∈ x.support, ((C t : MvPolynomial α K) ^ w i) ^ x i =
      C t ^ weight w x := by
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,Finsupp.weight_apply,Finsupp.sum,
      smul_eq_mul,mul_comm]
  rw [he]
  ring

set_option maxHeartbeats 4000000 in
lemma dilate_coeff (t : K) {x : α →₀ ℕ} (hx : x ∈ f.support) :
    (dilate w t f).coeff x = t ^ weight w x * f.coeff x := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  rw [coeff_sum,sum_eq_single x]
  · rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_left rfl]
  · intro i _ hi
    rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_right hi,mul_zero]
  · exact fun h => False.elim (h hx)

variable [Infinite K]

set_option maxHeartbeats 4000000 in
lemma weights_eq (h : ∀ t, dilate w t f = C (t^d)*f)
    {x : α →₀ ℕ} (hx : x ∈ f.support) : weight w x = d := by
  have he (t : K) := dilate_coeff (w := w) t hx
  have hp : (Polynomial.X : Polynomial K) ^ weight w x = Polynomial.X ^ d := by
    apply Polynomial.funext
    intro t
    have ht := he t
    rw [h,coeff_C_mul] at ht
    simpa using (mul_right_cancel₀ (mem_support_iff.mp hx) ht.symm)
  simpa using congrArg Polynomial.natDegree hp

set_option maxHeartbeats 4000000 in
lemma dilated_bound (h : ∀ t, dilate w t f = C (t^d)*f) {v : α → ℤ} {a : ℤ}
    (h1 : ∀ i, w i ≤ d → v i ≤ a * w i) : Bound v (a*d) f := by
  intro x hx
  have he := weights_eq h hx
  rw [← he,← stat_nat,← stat_mul]
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
  apply sum_le_sum
  intro i hi
  simp only [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact h1 i ((Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi)).trans_eq he)
end
end SlotScaling
end

section
namespace WittTools
noncomputable section
open Classical Finset
variable {p s n : ℕ} [Fact p.Prime]
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

abbrev W := TruncatedWittVector
abbrev cut (p n : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  (WittVector.truncate n : WittVector p A →+* W p n A)

set_option maxHeartbeats 4000000 in
lemma send_cut (f : A →+* B) (z : WittVector p A) :
    (TruncatedWittVector.mk p fun i => f (((cut p n A) z).coeff i)) =
      cut p n B (WittVector.map f z) := by
  ext j
  simp [cut]

def change (p n : ℕ) [Fact p.Prime] (f : A →+* B) : W p n A →+* W p n B where
  toFun x := TruncatedWittVector.mk p (fun j => f (x.coeff j))
  map_zero' := by ext; simp
  map_one' := by
    have he := send_cut (p := p) (n := n) f 1
    rw [map_one,map_one,map_one] at he
    exact he
  map_add' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p n A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p n A y
    rw [← map_add]
    exact (send_cut (n := n) f _).trans (by rw [map_add,map_add,← send_cut,← send_cut])
  map_mul' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p n A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p n A y
    rw [← map_mul]
    exact (send_cut (n := n) f _).trans (by rw [map_mul,map_mul,← send_cut,← send_cut])

@[simp] lemma change_apply (f : A →+* B) (x : W p n A) (j : Fin n) :
    (change p n f x).coeff j = f (x.coeff j) := rfl

def digit (p n : ℕ) [Fact p.Prime] (j : ℕ) (a : A) : W p n A :=
  cut p n A ((WittVector.verschiebung^[j]) (WittVector.teichmuller p a))

open WittVector (verschiebung frobenius teichmuller)

set_option maxHeartbeats 4000000 in
lemma digit_full (p : ℕ) [Fact p.Prime] (j : ℕ) (a : A) (i : ℕ) :
    ((verschiebung^[j]) (teichmuller p a)).coeff i = if i = j then a else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp
    | succ i => simp only [WittVector.verschiebung_coeff_succ,ih,Nat.succ_inj]

set_option maxHeartbeats 4000000 in
lemma coeff_digit (p n : ℕ) [Fact p.Prime] (j : ℕ) (a : A) (i : Fin n) :
    (digit p n j a).coeff i = if i.val = j then a else 0 := by
  rw [digit,cut,WittVector.coeff_truncate,digit_full]

set_option maxHeartbeats 4000000 in
lemma digit_zero (p n : ℕ) [Fact p.Prime] (j : ℕ) : digit p n j (0:A) = 0 := by
  ext i
  simp [coeff_digit]

set_option maxHeartbeats 4000000 in
lemma digit_over {j : ℕ} (h : n ≤ j) (a : A) : digit p n j a = 0 := by
  ext i
  simp [coeff_digit,ne_of_lt (i.isLt.trans_le h)]

set_option maxHeartbeats 4000000 in
lemma digit_sum_full (p : ℕ) [Fact p.Prime] (a : Fin n → A) (S : Finset (Fin n)) (k : ℕ) :
    (∑ j ∈ S, (verschiebung^[j.val]) (teichmuller p (a j))).coeff k =
    ∑ j ∈ S, if k = j.val then a j else 0 := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,WittVector.coeff_add_of_disjoint,digit_full,ih]
    intro m
    rw [digit_full,ih]
    by_cases hm : m = i.val
    · right
      apply sum_eq_zero
      intro j hj
      exact ite_eq_right (by rw [hm]; exact fun he => hi ((Fin.ext he).symm ▸ hj))
    exact Or.inl (ite_eq_right hm)

set_option maxHeartbeats 4000000 in
lemma representation (x : W p n A) :
    x = ∑ j : Fin n, digit p n j.val (x.coeff j) := by
  ext i
  simp only [digit,← map_sum,cut,WittVector.coeff_truncate,digit_sum_full]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    exact ite_eq_right (fun e => h (Fin.ext e.symm))
  · simp

set_option maxHeartbeats 4000000 in
lemma zero_slot (p n : ℕ) [Fact p.Prime] (a : A) : digit p n 0 a =
    cut p n A (teichmuller p a) := rfl

set_option maxHeartbeats 4000000 in
lemma one (p n : ℕ) [Fact p.Prime] : digit p n 0 (1:A) = 1 := by
  rw [zero_slot,map_one,map_one]

set_option maxHeartbeats 4000000 in
lemma change_digit (f : A →+* B) (a : A) (j : ℕ) :
    change p n f (digit p n j a) = digit p n j (f a) := by
  ext i
  rw [change_apply,coeff_digit,coeff_digit]
  split <;> simp

def base (p s : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : W p (s+1) A →+* A where
  toFun x := x.coeff 0
  map_one' := by
    rw [← one,coeff_digit]
    rfl
  map_zero' := by simp
  map_mul' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p (s+1) A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p (s+1) A y
    rw [← map_mul,WittVector.coeff_truncate,WittVector.coeff_truncate,WittVector.coeff_truncate]
    exact WittVector.mul_coeff_zero u v
  map_add' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p (s+1) A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p (s+1) A y
    rw [← map_add,WittVector.coeff_truncate,WittVector.coeff_truncate,WittVector.coeff_truncate]
    exact WittVector.add_coeff_zero u v

set_option maxHeartbeats 4000000 in
lemma base_apply (x : W p (s+1) A) : base p s A x = x.coeff 0 := rfl

variable [CharP A p]

set_option maxHeartbeats 4000000 in
lemma frobenius_unit (a : A) (k : ℕ) :
    (frobenius^[k]) (teichmuller p a) = teichmuller p (a^(p^k)) := by
  ext i
  rw [WittVector.iterate_frobenius_coeff]
  cases i with
  | zero => rw [WittVector.teichmuller_coeff_zero,WittVector.teichmuller_coeff_zero]
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),zero_pow
      (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)]

set_option maxHeartbeats 4000000 in
lemma digit_product (i j : ℕ) (a b : A) :
    digit p n i a * digit p n j b = digit p n (i+j) (a^(p^j)*b^(p^i)) := by
  unfold digit
  rw [← map_mul,WittVector.iterate_verschiebung_mul,frobenius_unit,frobenius_unit,map_mul]

set_option maxHeartbeats 4000000 in
lemma scale (a : A) (x : W p n A) (i : Fin n) :
    (digit p n 0 a * x).coeff i = a^(p^i.val) * x.coeff i := by
  have he : digit p n 0 a * x =
      TruncatedWittVector.mk p (fun j : Fin n => a^(p^j.val) * x.coeff j) := by
    conv_lhs => rw [representation x,mul_sum]
    rw [representation (TruncatedWittVector.mk p (fun j : Fin n => a^(p^j.val) * x.coeff j))]
    exact sum_congr rfl fun j _ => by rw [digit_product,zero_add,pow_zero,pow_one]; rfl
  rw [he]
  rfl

def Vanish (k : ℕ) (x : W p n A) := ∀ i : Fin n, i.val < k → x.coeff i = 0

omit [CharP A p] in
set_option maxHeartbeats 4000000 in
lemma sum_vanish {γ : Type} {z : γ → W p n A} {k : ℕ} {s : Finset γ}
    (h : ∀ i ∈ s, Vanish k (z i)) : Vanish k (∑ i ∈ s, z i) := by
  intro j hj
  have hv (i) (hi : i ∈ s) :
      WittVector.truncate (j.val+1) (z i).out = 0 := by
    apply (WittVector.mem_ker_truncate (j.val+1) _).mpr
    intro m hm
    let a : Fin n := ⟨m,(Nat.le_of_lt_succ hm).trans_lt j.isLt⟩
    exact (TruncatedWittVector.coeff_out _ a).trans (h i hi a (lt_of_le_of_lt
      (Nat.le_of_lt_succ hm) hj))
  have hh : WittVector.truncate (j.val+1) (∑ i ∈ s, (z i).out) = 0 := by
    rw [map_sum]
    exact sum_eq_zero hv
  have he : WittVector.truncate n (∑ i ∈ s, (z i).out) = ∑ i ∈ s, z i := by
    rw [map_sum]
    exact sum_congr rfl fun i _ => by
      ext t
      rw [WittVector.coeff_truncate,TruncatedWittVector.coeff_out]
  rw [← he,WittVector.coeff_truncate]
  exact (WittVector.mem_ker_truncate _ _).mp hh _ (Nat.lt_succ_self _)

set_option maxHeartbeats 4000000 in
lemma Vanish.product {x y : W p n A} {k l : ℕ} (hx : Vanish k x) (hy : Vanish l y) :
    Vanish (k+l) (x*y) := by
  rw [representation x,representation y,sum_mul]
  apply sum_vanish
  intro i _
  rw [mul_sum]
  apply sum_vanish
  intro j _ r hr
  rw [digit_product,coeff_digit]
  split
  · rename_i he
    have hp' := (Fact.out : Nat.Prime p).pos
    by_cases h : i.val < k
    · rw [hx _ h,zero_pow (pow_ne_zero _ hp'.ne'),zero_mul]
    rw [hy j (by omega),zero_pow (pow_ne_zero _ hp'.ne'),mul_zero]
  rfl

set_option maxHeartbeats 4000000 in
lemma nil {x : W p (s+1) A} (h : base p s A x = 0) : x^(s+1) = 0 := by
  have hx : Vanish 1 x := by
    intro i hi
    have he : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    rw [he]
    exact h
  have hh (k : ℕ) : Vanish k (x^k) := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih => rw [pow_succ]; exact ih.product hx
  ext i
  rw [hh _ i i.isLt,TruncatedWittVector.coeff_zero]

set_option maxHeartbeats 4000000 in
lemma divisor (x : W p (s+1) A) :
    x ∣ digit p (s+1) 0 ((x.coeff 0)^(s+1)) := by
  let y := digit p (s+1) 0 (x.coeff 0)
  have hv : base p s A (y-x) = 0 := by
    rw [map_sub,base_apply,base_apply]
    simp [y,coeff_digit]
  have hh := sub_dvd_pow_sub_pow y (y-x) (s+1)
  rw [nil hv,sub_zero,sub_sub_cancel] at hh
  simpa only [y,zero_slot,map_pow] using hh

set_option maxHeartbeats 4000000 in
lemma unit_of_base {x : W p (s+1) A} (h : IsUnit (x.coeff 0)) : IsUnit x := by
  obtain ⟨u,hu⟩ := h.pow (s+1)
  apply isUnit_iff_dvd_one.mpr
  apply dvd_trans (divisor x)
  refine ⟨digit p (s+1) 0 (↑u⁻¹:A),?_⟩
  rw [← hu,zero_slot,zero_slot,← map_mul,← map_mul,Units.mul_inv,map_one,map_one]
end
end WittTools
end

section
namespace WittGrading
noncomputable section
open Classical Finset MvPolynomial SignedWeights SlotScaling WittTools

variable {p n : ℕ} [Fact p.Prime]
variable {ι α β K : Type} [Field K] [CharP K p] [Infinite K]
variable {w : α → ℤ} {a b c : ℤ}

abbrev Poly (ι K : Type) [Field K] := MvPolynomial ι K
abbrev WP (p n : ℕ) (α K : Type) [Field K] := W p n (Poly α K)
variable {x y : WP p n α K}

def Gr (w : α → ℤ) (a b : ℤ) (x : WP p n α K) :=
  ∀ j : Fin n, Bound w ((a + b * j.val) * (p:ℤ)^j.val) (x.coeff j)

def wt (p : ℕ) (r : ι × Fin n) := p ^ r.2.val

def vars (p n : ℕ) (K : Type) [Field K] (i : ι) : WP p n (ι × Fin n) K :=
  TruncatedWittVector.mk p (fun j => X (i,j))

omit [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma coeff_vars (i : ι) (j : Fin n) : (vars p n K i).coeff j = X (i,j) := rfl

omit [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma scale_vars (i : ι) (t : K) :
    change p n (dilate (wt p) t) (vars p n K i) = digit p n 0 (C t) * vars p n K i := by
  ext j
  rw [change_apply,scale,coeff_vars,dilate_X,map_pow]
  rfl

def op {A : Type} [CommRing A] (b : Bool) (u v : A) := if b then u-v else u+v

omit [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma homogeneity (r : Bool) (j : Fin n) (t : K) :
    dilate (wt p) t ((op r (vars p n K false) (vars p n K true)).coeff j) =
      C (t^(p^j.val)) * (op r (vars p n K false) (vars p n K true)).coeff j := by
  rw [← change_apply,map_pow,← scale]
  unfold op
  split
  · rw [map_sub,scale_vars,scale_vars,mul_sub]
  rw [map_add,scale_vars,scale_vars,mul_add]

def pairs (x y : WP p n α K) (r : Bool × Fin n) : Poly α K :=
  if r.1 then y.coeff r.2 else x.coeff r.2

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma op_eval (x y : WP p n α K) (r : Bool) (j : Fin n) :
    aeval (pairs x y) ((op r (vars p n K false) (vars p n K true)).coeff j) =
      (op r x y).coeff j := by
  let T := (aeval (R := K) (pairs x y)).toRingHom
  have hx : change p n T (vars p n K false) = x := by
    apply TruncatedWittVector.ext
    intro k
    rw [change_apply,coeff_vars]
    exact aeval_X (R := K) (pairs x y) (false,k)
  have hy : change p n T (vars p n K true) = y := by
    apply TruncatedWittVector.ext
    intro k
    rw [change_apply,coeff_vars]
    exact aeval_X (R := K) (pairs x y) (true,k)
  change T _ = _
  rw [← change_apply]
  unfold op
  split <;> simp only [map_add,map_sub,hx,hy]

set_option maxHeartbeats 4000000 in
lemma Gr.combine (hx : Gr w a b x) (hy : Gr w a b y) (hb : 0 ≤ b) (r : Bool) :
    Gr w a b (op r x y) := by
  let v : Bool × Fin n → ℤ := fun k => (a + b*k.2.val)*(p:ℤ)^k.2.val
  intro j
  have hc : ∀ k : Bool × Fin n, wt p k ≤ p^j.val →
      v k ≤ (a + b * j.val) * (wt p k:ℤ) := by
    intro k hk
    have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hle : k.2.val ≤ j.val := (Nat.pow_le_pow_iff_right hp).mp hk
    unfold v wt
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hb)) (by positivity)
  rw [← op_eval]
  have h := dilated_bound (homogeneity (K := K) r j) hc
  rw [Nat.cast_pow] at h
  apply h.substitute
  intro k
  unfold pairs
  split
  · exact hy _
  · exact hx _

set_option maxHeartbeats 4000000 in
lemma Gr.add (hx : Gr w a b x) (hy : Gr w a b y) (hb : 0 ≤ b) :
    Gr w a b (x+y) := hx.combine hy hb false

set_option maxHeartbeats 4000000 in
lemma Gr.sub (hx : Gr w a b x) (hy : Gr w a b y) (hb : 0 ≤ b) :
    Gr w a b (x-y) := hx.combine hy hb true

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Gr.zero (p n : ℕ) [Fact p.Prime] (w : α → ℤ) (a b : ℤ) :
    Gr w a b (0 : WP p n α K) := by
  intro j
  rw [TruncatedWittVector.coeff_zero]
  exact Bound.zero _ _

set_option maxHeartbeats 4000000 in
lemma Gr.neg (hx : Gr w a b x) (hb : 0 ≤ b) : Gr w a b (-x) := by
  simpa using (Gr.zero p n w a b).sub hx hb

set_option maxHeartbeats 4000000 in
lemma Gr.sum {s : Finset β} {f : β → WP p n α K}
    (hf : ∀ i ∈ s, Gr w a b (f i)) (hb : 0 ≤ b) :
    Gr w a b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Gr.zero p n w a b 
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf _ (mem_insert_of_mem hj)) hb

set_option maxHeartbeats 4000000 in
lemma Gr.mul (hx : Gr w a b x) (hy : Gr w c b y) (hb : 0 ≤ b) :
    Gr w (a+c) b (x*y) := by
  rw [representation x,representation y,sum_mul]
  refine Gr.sum ?_ hb
  intro i _
  rw [mul_sum]
  refine Gr.sum ?_ hb
  intro j _ k
  rw [digit_product,coeff_digit]
  split
  · rename_i he
    have h := ((hx i).pow (p^j.val)).mul ((hy j).pow (p^i.val))
    convert h using 1
    rw [he,Nat.cast_add,pow_add,Nat.cast_pow,Nat.cast_pow]
    ring
  exact Bound.zero _ _

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Gr.one (p n : ℕ) [Fact p.Prime] (w : α → ℤ) (b : ℤ) :
    Gr w 0 b (1 : WP p n α K) := by
  intro j
  rw [← WittTools.one,coeff_digit]
  split
  · rename_i he
    rw [he]
    simpa using Bound.one (R := K) w
  exact Bound.zero _ _

set_option maxHeartbeats 4000000 in
lemma Gr.pow (hx : Gr w a b x) (hb : 0 ≤ b) (m : ℕ) :
    Gr w (m*a) b (x^m) := by
  induction m with
  | zero => simpa using (Gr.one (K := K) p n w b)
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx hb

omit [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Gr.mono (hx : Gr w a b x) (h : a ≤ c) : Gr w c b x := fun j =>
  (hx j).mono (mul_le_mul_of_nonneg_right (add_le_add h le_rfl) (by positivity))

set_option maxHeartbeats 4000000 in
lemma Gr.prod {s : Finset β} {f : β → WP p n α K} {A : β → ℤ}
    (hf : ∀ i ∈ s, Gr w (A i) b (f i)) (hb : 0 ≤ b) :
    Gr w (∑ i ∈ s, A i) b (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact Gr.one p n w b
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf _ (mem_insert_of_mem hj)) hb

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Gr.int (w : α → ℤ) (hb : 0 ≤ b) (t : ℤ) :
    Gr w 0 b (t : WP p n α K) := by
  rw [← map_intCast (change p n (C : K →+* Poly α K))]
  intro j
  rw [change_apply]
  exact (Bound.const _ _).mono (by positivity)

omit [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Gr.indet {u : ι → ℤ} (i : ι) :
    Gr (fun r : ι × Fin n => (u r.1 + b*r.2.val)*(p:ℤ)^r.2.val) (u i) b (vars p n K i) := by
  intro j
  rw [coeff_vars]
  exact Bound.var _ _

def place (w : ι → ℤ) (b : ℤ) (p : ℕ) (j : ι × Fin n) :=
  (w j.1 + b * j.2.val)*(p:ℤ)^j.2.val

def subst (g : ι → WP p n α K) :
    Poly (ι × Fin n) K →ₐ[K] Poly α K :=
  aeval (fun j => (g j.1).coeff j.2)

omit [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma substitute {m : ι → ℤ} {g : ι → WP p n α K} {f : Poly (ι × Fin n) K}
    (hf : Bound (place m b p) a f) (hg : ∀ i, Gr w (m i) b (g i)) :
    Bound w a (subst g f) :=
  hf.substitute (fun j => hg j.1 j.2)

omit [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma subst_X (g : ι → WP p n α K) (i : ι) (j : Fin n) :
    subst g (X (i,j)) = (g i).coeff j := aeval_X _ _

omit [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma subst_vars (f : Poly (ι × Fin n) K) :
    subst (vars p n K) f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => rw [map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,hf]; exact congrArg (f*·) (aeval_X _ i)

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma change_vars (g : ι → WP p n α K) (i : ι) :
    change p n (subst g).toRingHom (vars p n K i) = g i := by
  apply TruncatedWittVector.ext
  intro j
  exact subst_X _ _ _

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma subst_subst (g : ι → WP p n (β × Fin n) K) (h : β → WP p n α K)
    (f : Poly (ι × Fin n) K) :
    subst h (subst g f) = subst (fun i => change p n (subst h).toRingHom (g i)) f :=
  SignedWeights.compose _ _ f
end
end WittGrading
end

section
namespace PivotEnergy
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittGrading
open SlotCounts (Slot Expn Regular Z idx energy)
open Finsupp (weight)

variable {ι J K : Type} {p s L D b : ℕ} [Field K]
variable {x : Expn ι s}

abbrev Scalar (ι : Type) (s : ℕ) (K : Type) [Field K] := Poly (Slot ι s) K
abbrev Transform (ι : Type) (p s : ℕ) (K : Type) [Field K] :=
  ι → WP p (s+1) (Slot ι s) K

def deg (p : ℕ) : Slot ι s → ℤ := place (fun _ => 1) 0 p
def en (p : ℕ) : Slot ι s → ℤ := place (fun _ => 0) 1 p

set_option maxHeartbeats 4000000 in
lemma w_deg (p : ℕ) (x : Expn ι s) :
    weight (deg p) x = (weight (SlotCounts.wt p) x:ℤ) := by
  rw [← stat_nat]
  apply congrArg (fun u : Slot ι s → ℤ => weight u x)
  funext i
  simp [deg,place,SlotCounts.wt]

set_option maxHeartbeats 4000000 in
lemma w_en (p : ℕ) (x : Expn ι s) :
    weight (en p) x = (weight (energy p) x:ℤ) := by
  rw [← stat_nat]
  apply congrArg (fun u : Slot ι s → ℤ => weight u x)
  funext i
  simp [en,place,energy,SlotCounts.wt]

def score (g : ι) (Y : Finset ι) (i : ι) : ℤ :=
  (if i ∈ Y then 1 else 0) - (if i = g then 1 else 0)

def tax (p : ℕ) (g : ι) (Y : Finset ι) : Slot ι s → ℤ := place (score g Y) 0 p

variable [Fintype ι]
set_option maxHeartbeats 4000000 in
lemma w_stat (w : ι → ℤ) (x : Expn ι s) :
    weight (place w 0 p) x = ∑ i, w i * ((x (i,0):ℤ) + Z p i x) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [place,Z,EnergySample.stat,SlotCounts.step,idx,nsmul_eq_mul,Fin.val_zero,
    zero_mul,add_zero,pow_zero,mul_one,Fin.val_succ,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    mul_add,mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 4000000 in
lemma w_tax (g : ι) (Y : Finset ι) (x : Expn ι s) :
    weight (tax p g Y) x =
    (∑ i ∈ Y, ((x (i,0):ℤ) + Z p i x)) - ((x (g,0):ℤ) + Z p g x) := by
  rw [tax,w_stat]
  simp [score,sub_mul,sum_sub_distrib,ite_mul]

set_option maxHeartbeats 4000000 in
lemma force (g : ι) (Y : Finset ι) (hk : 8*b + 16 ≤ Y.card)
    (hr : Regular p D x) (ht : weight (tax p g Y) x ≤ 0) : b*D ≤ x (g,0) := by
  rw [w_tax,sub_nonpos] at ht
  have h : ∑ i ∈ Y, D ≤ ∑ i ∈ Y, 8*(x (i,0)+Z p i x) := by
    exact sum_le_sum fun i _ => (hr i).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  have hh : ∑ i ∈ Y, (x (i,0)+Z p i x) ≤ x (g,0) + Z p g x := by exact_mod_cast ht
  have := (Nat.mul_le_mul_right D hk).trans h
  have hb := (hr g).2
  nlinarith

structure Feasible (p b : ℕ) (g : ι) (Y : Finset ι) (T : Transform ι p s K) : Prop where
  length : 8*b + 16 ≤ Y.card
  first : ∀ i, Gr (deg p) 2 0 (T i)
  second : ∀ i, Gr (en p) 0 1 (T i)
  balance : ∀ i, Gr (tax p g Y) 0 0 (T i)

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma twice {f : Scalar ι s K} {T : Transform ι p s K}
    (hf : Bound (deg p) (D:ℤ) f) (hT : ∀ i, Gr (deg p) 2 0 (T i)) :
    Bound (deg p) (2 * D) (subst T f) := by
  have h := hf.scale (a := 2) (by decide)
  have he : (fun i : Slot ι s => (2:ℤ) * deg p i) = place (fun _ => 2) 0 p := by
    ext i
    simp [deg,place]
  rw [he] at h
  exact substitute h hT

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma bank {f : Scalar ι s K} {T : Transform ι p s K} {g : ι} {Y : Finset ι}
    (hT : ∀ i, Gr (tax p g Y) 0 0 (T i)) :
    Bound (tax p g Y) 0 (subst T f) := by
  have h : Bound (place (fun _ => 0) 0 p) 0 f :=
    Bound.by_var _ (fun _ => by simp [place])
  exact substitute h hT

variable [Fintype J]
set_option maxHeartbeats 4000000 in
theorem find_one (T : J → Transform ι p s K) (g : J → ι) (Y : J → Finset ι)
    (ht : ∀ j, Feasible p b (g j) (Y j) (T j))
    {U V : Finset (Expn ι s)}
    (hc : MonomialGrid.Choices ι s p D (Fintype.card J) U V L) :
    ∃ f : Scalar ι s K, f ≠ 0 ∧ Bound (deg p) ((3 * Fintype.card ι * D:ℕ):ℤ) f ∧
      ∀ j, X (g j,(0:Fin (s+1))) ^ (b*D) ∣ subst (T j) f := by
  obtain ⟨f,hf,hu,hv⟩ := MonomialGrid.eliminate U V
    (fun j => (subst (T j)).toLinearMap) hc.fewer
  have hd : Bound (deg p) ((3 * Fintype.card ι * D:ℕ):ℤ) f := by
    intro x hx
    rw [w_deg]
    exact Int.ofNat_le.mpr (hc.input x (hu hx)).1
  have he : Bound (en p) (L:ℤ) f := by
    intro x hx
    rw [w_en]
    exact Int.ofNat_le.mpr (hc.input x (hu hx)).2
  refine ⟨f,hf,hd,?_⟩
  intro j
  apply (power_dvd_iff ..).mpr
  intro x hx
  have h := (ht j)
  apply force _ _ h.length _ (bank h.balance x hx)
  refine hc.output x ?_ ?_ (hv j x hx)
  · have h₁ := twice hd h.first x hx
    rw [w_deg] at h₁
    rw [show 6 * Fintype.card ι * D = 2*(3 * Fintype.card ι * D) by ring]
    exact_mod_cast h₁
  have h₂ := substitute he h.second x hx
  rw [w_en] at h₂
  exact_mod_cast h₂
end
end PivotEnergy
end

section
namespace WittEvaluation
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy
open SlotCounts (Slot Expn)

abbrev Points (ι : Type) (p s : ℕ) (A : Type) [CommRing A] := ι → W p (s+1) A

variable {ι σ K A B : Type} {p s : ℕ} [Fact p.Prime] [Field K] [CommRing A] [CommRing B]

def run (φ : K →+* A) (z : Points ι p s A) : Scalar ι s K →+* A :=
  eval₂Hom φ (fun i => (z i.1).coeff i.2)

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma run_C (φ : K →+* A) (z : Points ι p s A) (a : K) : run φ z (C a) = φ a :=
  eval₂Hom_C _ _ _

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma run_X (φ : K →+* A) (z : Points ι p s A) (i : ι) (j : Fin (s+1)) :
    run φ z (X (i,j)) = (z i).coeff j :=
  by simp [run]

set_option maxHeartbeats 4000000 in
lemma run_nat (φ : K →+* A) (z : Points ι p s A) (ψ : A →+* B) (f : Scalar ι s K) :
    ψ (run φ z f) = run (ψ.comp φ) (fun i => change p (s+1) ψ (z i)) f :=
  map_eval₂Hom _ _ _ _

set_option maxHeartbeats 4000000 in
lemma run_vars (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :
    run C (vars p (s+1) K) f = f := subst_vars f

set_option maxHeartbeats 4000000 in
lemma run_ext {f g : Scalar ι s K} [Infinite K] (p : ℕ) [Fact p.Prime]
    (h : ∀ z : Points ι p s K, run (RingHom.id K) z f = run (RingHom.id K) z g) : f = g := by
  apply MvPolynomial.funext
  intro z
  exact h (fun i => TruncatedWittVector.mk p (fun j => z (i,j)))

set_option maxHeartbeats 4000000 in
lemma change_run (φ : K →+* A) (z : Points ι p s A) (i : ι) :
    change p (s+1) (run φ z) (vars p (s+1) K i) = z i := by
  apply TruncatedWittVector.ext
  exact fun j => run_X φ z i j

set_option maxHeartbeats 4000000 in
lemma change_comp {R : Type} [CommRing R] (φ : A →+* B) (ψ : R →+* A) (a : W p (s+1) R) :
    change p (s+1) φ (change p (s+1) ψ a) = change p (s+1) (φ.comp ψ) a := rfl

def shift (z : Points ι p s K) : Scalar ι s K →+* Scalar ι s K :=
  run C (fun i => vars p (s+1) K i + change p (s+1) C (z i))

set_option maxHeartbeats 4000000 in
lemma shift_C (z : Points ι p s K) (a : K) : shift z (C a) = C a := run_C _ _ _

set_option maxHeartbeats 4000000 in
lemma shift_run (φ : K →+* A) (z : Points ι p s K) (u : Points ι p s A)
    (f : Scalar ι s K) :
    run φ u (shift z f) = run φ (fun i => u i + change p (s+1) φ (z i)) f := by
  rw [shift,run_nat]
  have hc : (run φ u).comp C = φ := RingHom.ext (run_C φ u)
  simp only [map_add,change_run,change_comp,hc]

set_option maxHeartbeats 4000000 in
lemma shift_null (z : Points ι p s K) (f : Scalar ι s K) :
    (shift z f).coeff 0 = run (RingHom.id K) z f := by
  have he : (constantCoeff : Scalar ι s K →+* K) = run (RingHom.id K) (0 : Points ι p s K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [run_C]
      simp
    rintro ⟨i,j⟩
    rw [run_X]
    simp
  rw [← constantCoeff_eq,he,shift_run]
  simp only [Pi.zero_apply,zero_add]
  rfl

def indets (p s : ℕ) (A : Type) [CommRing A] (i : ι) :
    W p (s+1) (MvPolynomial (Slot ι s) A) :=
  TruncatedWittVector.mk p (fun j => X (i,j))

set_option maxHeartbeats 4000000 in
lemma change_indets (φ : A →+* B) (i : ι) :
    change p (s+1) (MvPolynomial.map φ) (indets p s A i) = indets p s B i := by
  apply TruncatedWittVector.ext
  exact fun j => map_X φ (i,j)

def series (φ : K →+* A) (z : Points ι p s A) :
    Scalar ι s K →+* MvPolynomial (Slot ι s) A :=
  run (C.comp φ) (fun i => indets p s A i + change p (s+1) C (z i))

def jet (p : ℕ) [Fact p.Prime] (x : Expn ι s) (f : Scalar ι s K) :=
  (series C (vars p (s+1) K) f).coeff x

set_option maxHeartbeats 4000000 in
lemma series_nat (φ : K →+* A) (z : Points ι p s A) (ψ : A →+* B) (f : Scalar ι s K) :
    MvPolynomial.map ψ (series φ z f) = series (ψ.comp φ) (fun i => change p (s+1) ψ (z i)) f := by
  rw [series,run_nat,series]
  simp only [map_add,change_indets,change_comp,← RingHom.comp_assoc,map_comp_C]

set_option maxHeartbeats 4000000 in
lemma run_jet (φ : K →+* A) (z : Points ι p s A) (x : Expn ι s) (f : Scalar ι s K) :
    run φ z (jet p x f) = (series φ z f).coeff x := by
  have h : (run φ z).comp C = φ := RingHom.ext (run_C φ z)
  rw [jet,← coeff_map,series_nat,h]
  simp only [change_run]

set_option maxHeartbeats 4000000 in
lemma at_jet (z : Points ι p s K) (x : Expn ι s) (f : Scalar ι s K) :
    run (RingHom.id K) z (jet p x f) = (shift z f).coeff x := run_jet _ _ _ _

set_option maxHeartbeats 4000000 in
lemma shift_jet (z : Points ι p s K) (x : Expn ι s) (f : Scalar ι s K) :
    shift z (jet p x f) = jet p x (shift z f) := by
  conv_lhs => rw [shift]
  rw [run_jet,jet,series,series,shift_run]
  simp only [map_add,change_comp,add_assoc]

set_option maxHeartbeats 4000000 in
lemma jet_zero [Infinite K] (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) : jet p 0 f = f := by
  apply run_ext p
  intro z
  rw [at_jet, shift_null]

set_option maxHeartbeats 4000000 in
lemma jet_mul [Infinite K] (p : ℕ) [Fact p.Prime] (f g : Scalar ι s K) (i : Slot ι s) :
    jet p (Finsupp.single i 1) (f*g) =
    f * jet p (Finsupp.single i 1) g + jet p (Finsupp.single i 1) f * g := by
  apply run_ext p
  intro z
  rw [map_add,map_mul,map_mul,at_jet,at_jet,at_jet,map_mul,PairedVariables.linear_mul,
    shift_null,shift_null]

set_option maxHeartbeats 4000000 in
lemma jet_add (p : ℕ) [Fact p.Prime] (f g : Scalar ι s K) (x : Expn ι s) :
    jet p x (f+g) = jet p x f + jet p x g := by
  simp [jet]

set_option maxHeartbeats 4000000 in
lemma jet_nil (p : ℕ) [Fact p.Prime] (x : Expn ι s) :
    jet p x (0 : Scalar ι s K) = 0 := by simp [jet]
end
end WittEvaluation
end
