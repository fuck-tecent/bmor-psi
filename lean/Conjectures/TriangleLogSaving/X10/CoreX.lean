import Conjectures.TriangleLogSaving.X10.BaseX

open Finset Polynomial
namespace X10
namespace CoreAux

noncomputable def wt (s i : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (s/2) / (2 * (s.choose (s/2) : ℝ))) *
    ((-1 : ℝ) ^ i * ((s+1).choose i : ℝ))

lemma wt_bound (s i : ℕ) : |wt s i| ≤ 1 := by
  have hp : 0 < (s.choose (s/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s/2 ≤ s by omega)
  have hl : (s+1).choose i ≤ 2 * s.choose (s/2) := by
    cases i with
    | zero =>
      rw [Nat.choose_zero_right]
      have := Nat.choose_pos (show s/2 ≤ s by omega)
      omega
    | succ i =>
      rw [Nat.choose_succ_succ, two_mul]
      exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)
  have hl' : ((s+1).choose i : ℝ) ≤ 2 * s.choose (s/2) := by exact_mod_cast hl
  rw [wt, abs_mul, abs_mul, abs_div, abs_neg_one_pow, abs_neg_one_pow,
    abs_of_pos (show 0 < 2 * (s.choose (s/2) : ℝ) by positivity),
    abs_of_nonneg (Nat.cast_nonneg _), one_mul, div_mul_eq_mul_div, one_mul]
  exact (div_le_one (by positivity)).2 hl'

lemma sq_sign (j : ℕ) : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num

lemma wt_first (s : ℕ) :
    (∑ i ∈ range (s / 2 + 1), wt s i) = 1 / 2 := by
  have hp : 0 < (s.choose (s/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s/2 ≤ s by omega)
  have h : (∑ i ∈ range (s / 2 + 1), (-1 : ℝ)^i * ((s+1).choose i : ℝ)) =
      (-1 : ℝ) ^ (s/2) * (s.choose (s/2) : ℝ) := by
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := s) (m := s / 2))
  unfold wt
  rw [← Finset.mul_sum, h]
  field_simp
  nlinarith [sq_sign (s/2)]

lemma wt_cancel (s : ℕ) (p : ℝ[X]) (hp : p.natDegree < s+1) :
    (∑ i ∈ range (s + 2), wt s i * p.eval (i : ℝ)) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add, Pi.zero_apply] at h
  let c := (-1 : ℝ) ^ (s/2) / (2 * (s.choose (s/2) : ℝ))
  calc
    _ = c * (-1 : ℝ) ^ (s+1) *
        (∑ i ∈ range (s + 2), (-1 : ℝ)^(s+1-i) * ((s+1).choose i : ℝ) * p.eval (i : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hl : i ≤ s+1 := by rw [Finset.mem_range] at hi; omega
      have eq : (-1 : ℝ)^(s+1) * (-1 : ℝ)^(s+1-i) = (-1 : ℝ)^i := by
        rw [← pow_add, show s+1+(s+1-i) = i + ((s+1-i)+(s+1-i)) by omega,
          pow_add, pow_add, sq_sign, mul_one]
      change c * ((-1 : ℝ)^i * ((s+1).choose i : ℝ)) * _ = _
      rw [← eq]
      ring
    _ = 0 := by rw [h, mul_zero]


def start (m s h k : ℕ) : ℕ := (m-k+1)/2 - (s/2+1)*h

def inds (m s h : ℕ) := range (m/2) ×ˢ (range h ×ˢ range (s+2))

def pt (m s h : ℕ) (a : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let j := start m s h a.1 + a.2.1 + a.2.2*h
  (a.1 + j,j)

lemma start_rel {m s h k : ℕ} (hm : m = 4*(s+1)*h) (hk : k < m/2) :
    start m s h k + (s/2+1)*h = (m-k+1)/2 := by
  have ht : (s/2+1)*h ≤ (s+1)*h := Nat.mul_le_mul_right _ (by omega)
  rw [mul_assoc] at hm
  unfold start
  omega

lemma inside {m s h k r : ℕ} (hm : m = 4*(s+1)*h) (hk : k < m/2) (hr : r < h) :
    k + (start m s h k + r) + (s+1)*h < m := by
  have hs := start_rel hm hk
  have hh : h ≤ (s/2+1)*h := by exact Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc] at hm
  omega

lemma inner_iff {m s h k r : ℕ} (hm : m = 4*(s+1)*h) (hk : k < m/2) (hr : r < h)
    (i : ℕ) :
    (pt m s h (k,r,i)).1 + (pt m s h (k,r,i)).2 < m ↔ i < s/2+1 := by
  have hs := start_rel hm hk
  simp only [pt]
  constructor
  · intro hx
    by_contra! hq
    have := Nat.mul_le_mul_right h hq
    omega
  · intro hi
    have hh := Nat.mul_le_mul_right h (show i+1 ≤ s/2+1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega

lemma covers {m s h : ℕ} (hm : m = 4*(s+1)*h) :
    (inds m s h).image (pt m s h) ⊆ range m ×ˢ range m := by
  intro z hz
  obtain ⟨⟨k,r,i⟩,hk,rfl⟩ := mem_image.mp hz
  simp only [inds,mem_product,mem_range] at hk
  have hi := inside hm hk.1 hk.2.1
  have hi' := Nat.mul_le_mul_right h (show i ≤ s+1 from Nat.le_of_lt_succ hk.2.2)
  simp only [pt,mem_product,mem_range]
  omega

def back (m s h : ℕ) (z : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let k := z.1 - z.2
  let a := z.2 - start m s h k
  (k, a % h, a / h)

lemma inverse {m s h : ℕ} (a : ℕ × ℕ × ℕ) (ha : a ∈ inds m s h) :
    back m s h (pt m s h a) = a := by
  obtain ⟨k,r,i⟩ := a
  simp only [inds,mem_product,mem_range] at ha
  have hr : r < h := ha.2.1
  simp only [back, pt, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_sub_cancel_left,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_mul_div_right _ _ (show h > 0 by omega),
    Nat.div_eq_of_lt hr, Nat.zero_add]

lemma pt_inj (m s h : ℕ) : Set.InjOn (pt m s h) ↑(inds m s h) := by
  intro a ha b hb eq
  exact (inverse a ha).symm.trans ((congrArg (back m s h) eq).trans (inverse b hb))


noncomputable def dataE (m s h x y : ℕ) : ℝ :=
  if (x,y) ∈ (inds m s h).image (pt m s h) then wt s (back m s h (x,y)).2.2 else 0

lemma dataE_bound (m s h x y : ℕ) : |dataE m s h x y| ≤ 1 := by
  unfold dataE
  split
  · exact wt_bound _ _
  · norm_num

lemma expandE {m s h : ℕ} (hm : m = 4*(s+1)*h) (F : ℕ → ℕ → ℝ) :
    quad m (fun x y => dataE m s h x y * F x y) =
      ∑ k ∈ range (m/2), ∑ r ∈ range h, ∑ i ∈ range (s+2),
        wt s i * F (pt m s h (k,r,i)).1 (pt m s h (k,r,i)).2 := by
  let g := fun z : ℕ × ℕ => dataE m s h z.1 z.2 * F z.1 z.2
  calc
    _ = ∑ z ∈ range m ×ˢ range m, g z := (Finset.sum_product _ _ g).symm
    _ = ∑ z ∈ (inds m s h).image (pt m s h), g z := by
      refine (Finset.sum_subset (covers hm) ?_).symm
      rintro ⟨x,y⟩ _ hz
      change dataE m s h x y * F x y = 0
      rw [dataE, ite_eq_right hz, zero_mul]
    _ = ∑ a ∈ inds m s h, g (pt m s h a) := Finset.sum_image (pt_inj m s h)
    _ = ∑ a ∈ inds m s h, wt s a.2.2 * F (pt m s h a).1 (pt m s h a).2 := by
      apply sum_congr rfl
      intro a ha
      have hin := mem_image_of_mem (pt m s h) ha
      dsimp only [g,dataE]
      rw [ite_eq_left hin, inverse a ha]
    _ = _ := by simp only [inds,Finset.sum_product]

lemma mass_zero {m s h : ℕ} (hm : m = 4*(s+1)*h) : quad m (dataE m s h) = 0 := by
  have hz := wt_cancel s 1 (by simp)
  simp only [Polynomial.eval_one,mul_one] at hz
  have hq := expandE hm (fun _ _ => 1)
  simpa only [mul_one,hz,Finset.sum_const_zero] using hq

lemma wt_tri {m s h k r : ℕ} (hm : m = 4*(s+1)*h) (hk : k < m/2) (hr : r < h) :
    (∑ i ∈ range (s+2), wt s i *
      (if (pt m s h (k,r,i)).1 + (pt m s h (k,r,i)).2 < m then (1:ℝ) else 0)) =
        1/2 := by
  have hrng : (range (s+2)).filter (fun i => i < s/2+1) = range (s/2+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [inner_iff hm hk hr, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    hrng,wt_first]

lemma mass_tri {m s h : ℕ} (hm : m = 4*(s+1)*h) :
    tr m (dataE m s h) = (m:ℝ)*h/4 := by
  have hh : (m/2:ℕ)*2 = m := by rw [mul_assoc] at hm; omega
  have hh' : ((m/2:ℕ):ℝ)*2 = m := by exact_mod_cast hh
  let F := fun x y : ℕ => if x+y < m then (1:ℝ) else 0
  calc
    _ = quad m (fun x y => dataE m s h x y * F x y) := by
      simp only [F, tr, mul_ite, mul_one, mul_zero]
    _ = ∑ _k ∈ range (m/2), ∑ _r ∈ range h, (1:ℝ) / 2 := by
      rw [expandE hm]
      refine sum_congr rfl fun k hk => sum_congr rfl fun r hr =>
        wt_tri hm (mem_range.mp hk) (mem_range.mp hr)
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      linear_combination (h:ℝ)/4 * hh'


lemma stencil_bound {s : ℕ} (f : ℕ → ℝ) (δ : ℝ) (p : ℝ[X])
    (hp : p.natDegree < s+1) (hf : ∀ i ≤ s+1, |f i - p.eval (i:ℝ)| ≤ δ) :
    |∑ i ∈ range (s+2), wt s i * f i| ≤ ∑ _i ∈ range (s+2), δ := by
  have heq : (∑ i ∈ range (s+2), wt s i * f i) =
      ∑ i ∈ range (s+2), wt s i * (f i - p.eval (i:ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, wt_cancel s p hp, sub_zero]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (wt_bound s i)).trans
    (hf i (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma estimate {m s h : ℕ} (hm : m = 4*(s+1)*h) (F : ℕ → ℕ → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ)
    (hF : ∀ x < m, ∀ y < m, x+(s+1)*h < m → y+(s+1)*h < m →
      ∃ p : ℝ[X], p.natDegree < s+1 ∧ ∀ i ≤ s+1, |F (x+i*h) (y+i*h) - p.eval (i:ℝ)| ≤ δ) :
    |quad m (fun x y => dataE m s h x y * F x y)| ≤ (m:ℝ)^2*δ := by
  rw [expandE hm]
  calc
    _ ≤ ∑ _k ∈ range (m/2), ∑ _r ∈ range h, ∑ _i ∈ range (s+2), δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro k hk
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro r hr
      have hi := inside hm (mem_range.mp hk) (mem_range.mp hr)
      obtain ⟨p,hp,hf⟩ := hF (k+(start m s h k+r)) (by omega) (start m s h k+r)
        (by omega) hi (by omega)
      simpa only [pt,Nat.add_assoc] using
        stencil_bound (fun i => F (k+(start m s h k+r)+i*h) (start m s h k+r+i*h)) δ p hp hf
    _ = ∑ _a ∈ inds m s h, δ := by simp only [inds,Finset.sum_product]
    _ ≤ (m:ℝ)^2*δ := by
      have hc := card_le_card (covers hm)
      rw [card_image_of_injOn (pt_inj m s h), card_product, card_range] at hc
      rw [Finset.sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd

end CoreAux
open CoreAux

theorem core (m t h : ℕ) (ht : 1 ≤ t) (_hh : 1 ≤ h) (hm : m = 4*t*h) :
    ∃ E, CoreWitness m t h E := by
  cases t with
  | zero => omega
  | succ s =>
    exact ⟨dataE m s h, fun x _ y _ => dataE_bound m s h x y,
      mass_zero hm, (mass_tri hm).ge, estimate hm⟩

end X10
