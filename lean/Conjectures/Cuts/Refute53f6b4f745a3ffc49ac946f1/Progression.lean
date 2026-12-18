import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Sampling
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.UnitCircle

/-!
Consider a two-sided sequence of normalized rows in the common
progression of frequencies. Each row has two
unit terms. Its remaining coefficients are triangular products
of the neighboring ratios. A long rectangular window bounds the
error of replacing a row by a short Laurent polynomial.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

structure Bilateral where
  X : ℤ → ℤ → ℂ
  tie : ∀ j, X j 0 = 1 ∧ X j 1 = 1
  bd : ∀ j n, ‖X j n‖ ≤ 1
  view : ∀ j W z, ‖z‖ = 1 → ‖Window.view W (X j) z‖ ≤ c₀
  left : ∀ j (n : ℕ), X j (-(n:ℤ)) = X j (-1)^n * X (j-1) (1-n)
  right : ∀ j (n : ℕ), X j (n+1) = X (j+1) (-1)^n * X (j+1) n
  energy : ∀ j, ‖X j (-1)‖^2 + ‖X j 2‖^2 ≤ c₀^2-2

namespace Bilateral
variable (P : Bilateral)

def w (j : ℤ) := P.X j (-1)
def neg (j : ℤ) (n : ℕ) := P.X j (-(n:ℤ))
def pos (j : ℤ) (n : ℕ) := P.X j (n+1)

theorem neg_zero (j : ℤ) : P.neg j 0 = 1 := by simp [neg,(P.tie j).1]
theorem pos_zero (j : ℤ) : P.pos j 0 = 1 := by simp [pos,(P.tie j).2]
theorem neg_succ (j : ℤ) (n : ℕ) :
    P.neg j (n+1) = P.w j ^ (n+1) * P.neg (j-1) n := by
  rw [neg,w,P.left j (n+1),neg,Nat.cast_succ,show 1-((n:ℤ)+1) = -(n:ℤ) by ring]
theorem pos_succ (j : ℤ) (n : ℕ) :
    P.pos j (n+1) = P.w (j+1) ^ (n+1) * P.pos (j+1) n := by
  rw [pos,w,P.right j (n+1),pos,Nat.cast_succ]

theorem neg_one (j : ℤ) : P.neg j 1 = P.w j := by simp [neg,w]
theorem pos_one (j : ℤ) : P.pos j 1 = P.w (j+1) := by
  simpa [pos_zero] using P.pos_succ j 0

theorem energy_bound (j : ℤ) : ‖P.w j‖^2 + ‖P.w (j+1)‖^2 ≤ 0.922 := by
  rw [← P.pos_one]
  exact (P.energy j).trans (by norm_num [c₀])

theorem adjacent_bound (j : ℤ) : ‖P.w j‖*‖P.w (j+1)‖ ≤ 0.461 := by
  nlinarith only [P.energy_bound j,sq_nonneg (‖P.w j‖-‖P.w (j+1)‖)]

theorem w_le (j : ℤ) : ‖P.w j‖ ≤ 1 := P.bd _ _

end Bilateral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def leftIdx (n : ℕ) := -(n:ℤ)
def rightIdx (n : ℕ) := (n:ℤ)+1

def wide (m : ℕ) : Window where
  base := Icc 0 m
  u := fun _ => 1
  pos := by
    apply sum_pos
    · intros; norm_num
    exact ⟨0,by simp⟩
  span := ((range (m+1)).image leftIdx) ∪ ((range (m+1)).image rightIdx)
  diff := by
    intro i hi j hj
    simp only [mem_Icc,mem_union,mem_image,mem_range,leftIdx,rightIdx] at *
    by_cases he : i ≤ j
    · exact Or.inl ⟨(j-i).toNat,by omega,by omega⟩
    exact Or.inr ⟨(i-j-1).toNat,by omega,by omega⟩

theorem wide_energy (m : ℕ) : (wide m).energy = (m:ℝ)+1 := by
  simp only [Window.energy,wide,one_pow,sum_const,nsmul_eq_mul,mul_one,Int.card_Icc]
  rw [show ((m:ℤ)+1-0).toNat=m+1 by omega]
  norm_num

theorem wide_corr (m : ℕ) (n : ℤ) :
    (wide m).corr n = ((m+1-n.natAbs:ℕ):ℝ)/(m+1) := by
  rw [Window.corr,wide_energy]
  congr 1
  change (∑ j ∈ Icc (0:ℤ) m, if n+j ∈ Icc (0:ℤ) m then (1:ℝ)*1 else 0) = _
  rw [← sum_filter]
  have he : ((Icc (0:ℤ) m).filter fun j => n+j ∈ Icc (0:ℤ) m) =
      Icc (max 0 (-n)) (min m ((m:ℤ)-n)) := by
    ext t
    simp only [mem_Icc,mem_filter]
    omega
  rw [he,sum_const,nsmul_eq_mul,Int.card_Icc,
    show (min (m:ℤ) ((m:ℤ)-n)+1-max 0 (-n)).toNat=m+1-n.natAbs by omega]
  ring

theorem wide_bdd (m : ℕ) (n : ℤ) : ‖((wide m).corr n:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,wide_corr,abs_of_nonneg (by positivity),
    div_le_one (by positivity)]
  exact_mod_cast Nat.sub_le (m+1) n.natAbs

theorem wide_close {m : ℕ} {n : ℤ} {k : ℕ} (h : n.natAbs ≤ k) (hk : k ≤ m+1) :
    ‖(1:ℂ)-((wide m).corr n:ℂ)‖ ≤ k/(m+1:ℝ) := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,wide_corr,
    Nat.cast_sub (h.trans hk),Nat.cast_add,Nat.cast_one,
    show 1 - ((m:ℝ)+1-n.natAbs)/(m+1) = n.natAbs/(m+1:ℝ) by field_simp; ring,
    abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

def tones (x : ℤ → ℂ) (z : ℂ) (f : ℕ → ℤ) (n : ℕ) := z^f n * x (f n)

def segment (x : ℤ → ℂ) (z : ℂ) (f : ℕ → ℤ) (m : ℕ) :=
  ∑ n ∈ range (m+1), ((wide m).corr (f n):ℂ) * tones x z f n

def band (x : ℤ → ℂ) (z : ℂ) (l r : ℕ) :=
  (∑ n ∈ range (l+1), tones x z leftIdx n) + ∑ n ∈ range (r+1), tones x z rightIdx n

theorem wide_view (x : ℤ → ℂ) (z : ℂ) (m : ℕ) :
    (wide m).view x z = segment x z leftIdx m + segment x z rightIdx m := by
  have hd : Disjoint ((range (m+1)).image leftIdx) ((range (m+1)).image rightIdx) := by
    refine disjoint_left.mpr ?_
    intro i h1 h2
    simp only [mem_image,leftIdx,rightIdx] at h1 h2
    obtain ⟨a,_,ha⟩ := h1
    obtain ⟨b,_,hb⟩ := h2
    omega
  have h1 : Function.Injective leftIdx := fun i j h => by unfold leftIdx at h; omega
  have h2 : Function.Injective rightIdx := fun i j h => by unfold rightIdx at h; omega
  rw [Window.view,show (wide m).span =
      ((range (m+1)).image leftIdx) ∪ ((range (m+1)).image rightIdx) from rfl,
    sum_union hd,sum_image h1.injOn,sum_image h2.injOn]
  simp only [segment,tones,mul_assoc]

theorem geom_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r < 1) (M : ℕ) :
    ∑ n ∈ range M, a*r^n ≤ a/(1-r) := by
  rw [← mul_sum,geom_sum_eq hr'.ne,le_div_iff₀ (by linarith : 0 < 1-r)]
  have he : a * ((r^M-1)/(r-1)) * (1-r) = a*(1-r^M) := by
    have h : r-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [he]
  exact mul_le_of_le_one_right ha (sub_le_self _ (pow_nonneg hr _))

theorem segment_bound {x : ℤ → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (f : ℕ → ℤ) (hf : ∀ n, (f n).natAbs ≤ n+1)
    (hb : ∀ n, ‖x n‖ ≤ 1) {l m : ℕ} (hl : l ≤ m)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r < 1)
    (ht : ∀ i : ℕ, ‖x (f (l+1+i))‖ ≤ a*r^i) :
    ‖(∑ n ∈ range (l+1), tones x z f n) - segment x z f m‖ ≤
    (l+1:ℝ)*((l+1:ℝ)/(m+1)) + a/(1-r) := by
  have hnorm (i : ℕ) : ‖tones x z f i‖ = ‖x (f i)‖ := by
    rw [tones,norm_mul,norm_zpow,hz,one_zpow,one_mul]
  unfold segment
  rw [show range (m+1) = range (l+1+(m-l)) by congr 1; omega,sum_range_add _ (l+1) (m-l),← sub_sub,
    ← sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_sum_le _ _).trans
    rw [show (l+1:ℝ)*((l+1:ℝ)/(m+1)) = ∑ _ ∈ range (l+1), (l+1:ℝ)/(m+1) by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← one_sub_mul,norm_mul,hnorm]
    apply (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans
    exact_mod_cast wide_close (m := m) ((hf i).trans (show i+1 ≤ l+1 by omega)) (by omega)
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (geom_le ha hr hr' (m-l)))
  intro i _
  rw [norm_mul,hnorm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (wide_bdd m _)).trans (ht i)

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def triN : ℕ → ℕ
  | 0 => 0
  | i+1 => i+1+triN i

def pairsN : ℕ → ℕ
  | 0 => 0
  | i+1 => (i+1)/2+pairsN i

theorem pairsN_step (n : ℕ) : pairsN (n+2) = n+1+pairsN n := by
  rw [pairsN,pairsN]
  omega

structure Arm (v : ℤ → ℕ → ℂ) (w : ℤ → ℂ) (s : ℤ → ℤ) : Prop where
  start : ∀ j, v j 0 = 1
  step : ∀ j n, v j (n+1) = w j ^ (n+1) * v (s j) n
  unit : ∀ j, ‖w j‖ ≤ 1
  pair : ∀ j, ‖w j‖ * ‖w (s j)‖ ≤ 0.461

namespace Arm
variable {v : ℤ → ℕ → ℂ} {w : ℤ → ℂ} {s : ℤ → ℤ}

theorem paired (h : Arm v w s) (j : ℤ) (n : ℕ) :
    ‖v j n‖ ≤ (0.461:ℝ)^pairsN n := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero => simp [h.start,pairsN]
  | one => simpa [h.step,h.start,pairsN] using h.unit j
  | more n ih _ =>
    rw [h.step,h.step,norm_mul,norm_mul,norm_pow,norm_pow,pairsN_step,pow_add (0.461:ℝ)]
    have hb := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h.pair j) (n+1)
    rw [mul_pow] at hb
    rw [← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) (h.unit j) (show n+1 ≤ n+2 by omega))
      (by positivity)).trans hb) (ih _) (by positivity) (by positivity)

theorem radius (h : Arm v w s) {R : ℝ} (hw : ∀ j, ‖w j‖ ≤ R) (j : ℤ) (n : ℕ) :
    ‖v j n‖ ≤ R^triN n := by
  have hr := (norm_nonneg _).trans (hw j)
  induction n generalizing j with
  | zero => simp [h.start,triN]
  | succ n ih =>
    rw [h.step,norm_mul,norm_pow,triN,pow_add R]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw j) _) (ih _)
      (norm_nonneg _) (pow_nonneg hr _)

theorem prod_ball {a b x y : ℂ} {R S : ℝ} (ha : ‖a‖ ≤ R) (_hb : ‖b‖ ≤ S)
    (hx : ‖x-a‖ ≤ R-‖a‖) (hy : ‖y-b‖ ≤ S-‖b‖) :
    ‖x*y-a*b‖ ≤ R*S-‖a*b‖ := by
  have hl : ‖y‖ ≤ S := by linarith [norm_sub_norm_le y b]
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring,norm_mul a b]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have h1 := mul_le_mul hx hl (norm_nonneg _) (sub_nonneg.mpr ha)
  have h2 := mul_le_mul_of_nonneg_left hy (norm_nonneg a)
  linarith only [h1,h2]

theorem power_ball {c x : ℂ} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x-c‖ ≤ r) (n : ℕ) :
    ‖x^n-c^n‖ ≤ (‖c‖+r)^n - ‖c^n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ]
    refine prod_ball ?_ (le_add_of_nonneg_right hr) ih (by simpa using hx)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hr) _

theorem centered (h : Arm v w s) {c d : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : ∀ j, ‖d*w j-c‖ ≤ r)
    (j : ℤ) (n : ℕ) : ‖d^triN n*v j n-c^triN n‖ ≤ (‖c‖+r)^triN n - ‖c^triN n‖ := by
  induction n generalizing j with
  | zero => simp [triN,h.start]
  | succ n ih =>
    rw [h.step,triN,pow_add c,pow_add (‖c‖+r),pow_add d,
      show d^(n+1)*d^triN n*(w j^(n+1)*v (s j) n) =
        (d*w j)^(n+1)*(d^triN n*v (s j) n) by rw [mul_pow]; ring]
    refine prod_ball ?_ ?_ (power_ball hr (hw j) _) (ih _)
    all_goals
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hr) _

end Arm

namespace Bilateral
variable (P : Bilateral)

theorem negArm : Arm P.neg P.w (fun j => j-1) :=
  ⟨P.neg_zero,P.neg_succ,P.w_le,fun j => by
    simpa only [sub_add_cancel,mul_comm] using P.adjacent_bound (j-1)⟩

theorem posArm : Arm P.pos (fun j => P.w (j+1)) (fun j => j+1) :=
  ⟨P.pos_zero,P.pos_succ,fun j => P.w_le (j+1),fun j => P.adjacent_bound (j+1)⟩

def tailRate (small : Bool) : ℝ := if small then 0.42^6 else 0.461^4
def tailStart (small : Bool) : ℝ := if small then 0.42^21 else 0.461^16
def kept (small : Bool) : ℕ := if small then 5 else 7
def fee (small : Bool) : ℝ := if small then 1.709111 else 1.709129

theorem tail_powers (b : Bool) (l : ℕ) (hl : kept b ≤ l) (i : ℕ) :
    (if b then (0.42:ℝ)^triN (l+1+i) else (0.461:ℝ)^pairsN (l+1+i)) ≤
    tailStart b * tailRate b ^ i := by
  cases b
  · have hp (n : ℕ) (hn : 8 ≤ n) : 16+4*(n-8) ≤ pairsN n := by
      induction n,hn using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pairsN]; omega
    norm_num [kept] at hl
    simp only [tailStart,tailRate,Bool.false_eq_true,↓reduceIte,← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by have hx := hp (l+1+i) (by omega); omega)
  have hp (n : ℕ) (hn : 6 ≤ n) : 21+6*(n-6) ≤ triN n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [triN]; omega
  norm_num [kept] at hl
  simp only [tailStart,tailRate,↓reduceIte,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by have hx := hp (l+1+i) (by omega); omega)

end Bilateral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

namespace Bilateral
variable (P : Bilateral)

def cap (b : Bool) : Prop := b = true → ∀ j, ‖P.w j‖ ≤ 0.42

theorem band_bound {b : Bool} (h : P.cap b) {l r : ℕ}
    (hl : kept b ≤ l) (hr : kept b ≤ r) (hl' : l ≤ 9) (hr' : r ≤ 9)
    (j : ℤ) {z : ℂ} (hz : ‖z‖ = 1) : ‖band (P.X j) z l r‖ ≤ fee b := by
  let m : ℕ := 10000000000
  let E := 10*(10/((m:ℝ)+1)) + tailStart b/(1-tailRate b)
  have hs (f : ℕ → ℤ) (hf : ∀ n, (f n).natAbs ≤ n+1)
      (k : ℕ) (kh : k ≤ 9) (hb : ∀ i : ℕ, ‖P.X j (f (k+1+i))‖ ≤ tailStart b*tailRate b^i) :
      ‖(∑ n ∈ range (k+1), tones (P.X j) z f n) - segment (P.X j) z f m‖ ≤ E := by
    refine (segment_bound hz f hf (P.bd j) (kh.trans (by decide : 9 ≤ m))
      (by cases b <;> norm_num [tailStart]) (by cases b <;> norm_num [tailRate])
      (by cases b <;> norm_num [tailRate]) hb).trans (add_le_add ?_ le_rfl)
    have hk : (k:ℝ)+1 ≤ 10 := by exact_mod_cast (show k+1 ≤ 10 by omega)
    gcongr
  have hv := P.view j (wide m) z hz
  apply (norm_le_norm_sub_add _ ((wide m).view (P.X j) z)).trans
  refine (add_le_add ?_ hv).trans (show E+E+c₀ ≤ fee b by
    cases b <;> norm_num [E,c₀,tailRate,tailStart,fee,m])
  rw [band,wide_view,add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add
    (hs leftIdx (by intro n; simp [leftIdx]) l hl' ?_)
    (hs rightIdx (by intro n; unfold rightIdx; omega) r hr' ?_))
  · intro i
    apply le_trans _ (tail_powers b _ hl i)
    cases b
    · exact P.negArm.paired j _
    exact P.negArm.radius (h rfl) j _
  intro i
  apply le_trans _ (tail_powers b _ hr i)
  cases b
  · exact P.posArm.paired j _
  exact P.posArm.radius (fun t => h rfl (t+1)) j _

end Bilateral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def Wave (g : ℤ → ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i : ℤ, ‖g i - (accuracy:ℂ)*z^i‖ ≤ 65536

def reflect (g : ℤ → ℂ) (i : ℤ) := g (1-i)

def rowsCost (b : Bool) : ℕ := if b then 1709112 else 1709130
def rowsCap (b : Bool) : ℝ := accuracy * (rowsCost b : ℝ) / 1000000

def angular (x : ℤ → ℂ) (g : ℤ → ℂ) (l r : ℕ) :=
  (∑ n ∈ range (l+1), g (leftIdx n) * x (leftIdx n)) +
    ∑ n ∈ range (r+1), g (rightIdx n) * x (rightIdx n)

theorem angular_approx {x : ℤ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1)
    {g : ℤ → ℂ} {z t : ℂ} (ht : ‖t‖ = 1)
    (hg : ∀ i : ℤ, ‖g i - (accuracy:ℂ)*t*z^i‖ ≤ 65536)
    {b : Bool} {l r : ℕ} (hl : l ≤ 9) (hr : r ≤ 9)
    (h : ‖band x z l r‖ ≤ Bilateral.fee b) : ‖angular x g l r‖ ≤ rowsCap b := by
  have hs (k : ℕ) (hk : k ≤ 9) (f : ℕ → ℤ) :
      ‖(∑ n ∈ range (k+1), g (f n)*x (f n)) -
       (accuracy:ℂ)*t*∑ n ∈ range (k+1), tones x z f n‖ ≤ 655360 := by
    rw [mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ ∈ range (k+1), (65536:ℝ)) ?_ ?_)
    · refine sum_le_sum fun i _ => ?_
      rw [tones,← mul_assoc,← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx _)).trans (hg _)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith [(show (k:ℝ) ≤ 9 by exact_mod_cast hk)]
  apply (norm_le_norm_sub_add _ ((accuracy:ℂ)*t*band x z l r)).trans
  rw [norm_mul,norm_mul,ht,mul_one,Complex.norm_natCast]
  refine (add_le_add ?_ (mul_le_mul_of_nonneg_left h accuracy_pos.le)).trans
    (show 655360 + 655360 + (accuracy:ℝ)*Bilateral.fee b ≤ rowsCap b by
      cases b <;> norm_num [Bilateral.fee,rowsCap,rowsCost,accuracy])
  rw [angular,band,mul_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (hs l hl _) (hs r hr _))

namespace Bilateral
variable (P : Bilateral)

theorem direct {b : Bool} (h : P.cap b) {l r : ℕ}
    (hl : kept b ≤ l) (hr : kept b ≤ r) (hl' : l ≤ 9) (hr' : r ≤ 9)
    (j : ℤ) {g : ℤ → ℂ} (hg : Wave g) : ‖angular (P.X j) g l r‖ ≤ rowsCap b := by
  obtain ⟨z,hz,hg⟩ := hg
  exact angular_approx (P.bd j) (norm_one (α := ℂ)) (by simpa using hg) hl' hr'
    (P.band_bound h hl hr hl' hr' j hz)

theorem reversed {b : Bool} (h : P.cap b) {l r : ℕ}
    (hl : kept b ≤ l) (hr : kept b ≤ r) (hl' : l ≤ 9) (hr' : r ≤ 9)
    (j : ℤ) {g : ℤ → ℂ} (hg : Wave g) :
    ‖angular (P.X j) (reflect g) l r‖ ≤ rowsCap b := by
  obtain ⟨z,hz,hg⟩ := hg
  refine angular_approx (P.bd j) hz ?_ hl' hr'
    (P.band_bound h hl hr hl' hr' j (show ‖z⁻¹‖ = 1 by simp [hz]))
  intro i
  rw [reflect,inv_zpow,← zpow_neg,mul_assoc,show z * z ^ (-i) = z ^ (1-i) by rw [sub_eq_add_neg,zpow_add₀ (unit_ne hz),zpow_one]]
  exact hg _

end Bilateral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

structure Scene where
  u : ℂ
  v : ℂ
  A : ℕ → ℂ
  B : ℕ → ℂ

namespace Scene
variable (S : Scene)

def swap : Scene := ⟨S.v, S.u, S.B, S.A⟩

def core (N : ℕ) (g : ℤ → ℂ) :=
  g 0 + g 1 +
    (∑ n ∈ range (N+1), g (leftIdx (n+1)) * (S.u^(n+1) * S.A n)) +
    ∑ n ∈ range (N+1), g (rightIdx (n+1)) * (S.v^(n+1) * S.B n)

def west (N : ℕ) (g : ℤ → ℂ) :=
  g 0 + g (-1)*S.u +
    (∑ n ∈ range (N+1), g (rightIdx n) * S.A n) +
    ∑ n ∈ range (N+1), g (leftIdx (n+2)) * (S.u^(n+2) * (S.v^(n+1)*S.B n))

theorem swapped (N : ℕ) (g : ℤ → ℂ) : S.swap.core N g = S.core N (reflect g) := by
  have hr (n : ℕ) : 1-rightIdx n = leftIdx n := by unfold rightIdx leftIdx; ring
  have hl (n : ℕ) : 1-leftIdx n = rightIdx n := by unfold rightIdx leftIdx; ring
  simp only [core,swap,reflect,hr,hl,sub_zero,sub_self]
  abel

structure Tested (b : Bool) : Prop where
  core : ∀ g, Wave g → ‖S.core (Bilateral.kept b) g‖ ≤ rowsCap b
  back : ∀ g, Wave g → ‖S.swap.core (Bilateral.kept b) g‖ ≤ rowsCap b
  west : ∀ g, Wave g → ‖S.west (Bilateral.kept b) g‖ ≤ rowsCap b
  east : ∀ g, Wave g → ‖S.swap.west (Bilateral.kept b) g‖ ≤ rowsCap b

theorem Tested.swap {S : Scene} {b : Bool} (h : S.Tested b) : S.swap.Tested b :=
  ⟨h.back,h.core,h.east,h.west⟩

end Scene

namespace Bilateral
variable (P : Bilateral)

def scene (j : ℤ) : Scene := ⟨P.w j,P.w (j+1),P.neg (j-1),P.pos (j+1)⟩

theorem as_core (j : ℤ) (N : ℕ) (g : ℤ → ℂ) :
    angular (P.X j) g (N+1) (N+1) = (P.scene j).core N g := by
  change (∑ n ∈ range (N+1+1), g (leftIdx n)*P.neg j n) +
    (∑ n ∈ range (N+1+1), g (rightIdx n)*P.pos j n) = _
  rw [sum_range_succ' _ (N+1),sum_range_succ' _ (N+1),P.neg_zero,P.pos_zero]
  simp only [P.neg_succ,P.pos_succ,mul_one,Scene.core,scene,
    show leftIdx 0 = 0 by decide,show rightIdx 0 = 1 by decide]
  abel

theorem as_west (j : ℤ) (N : ℕ) (g : ℤ → ℂ) :
    angular (P.X (j-1)) (reflect g) N (N+2) = (P.scene j).west N g := by
  have hp (n : ℕ) : P.pos (j-1) (n+2) = P.w j ^ (n+2) * (P.w (j+1)^(n+1) * P.pos (j+1) n) := by
    rw [P.pos_succ,sub_add_cancel,P.pos_succ]
  have hr (n : ℕ) : reflect g (rightIdx n) = g (leftIdx n) := by
    unfold reflect rightIdx leftIdx; congr 1; ring
  have hl (n : ℕ) : reflect g (leftIdx n) = g (rightIdx n) := by
    unfold reflect rightIdx leftIdx; congr 1; ring
  change (∑ n ∈ range (N+1), reflect g (leftIdx n)*P.neg (j-1) n) +
    (∑ n ∈ range (N+2+1), reflect g (rightIdx n)*P.pos (j-1) n) = _
  rw [sum_range_succ' _ (N+2),sum_range_succ' _ (N+1)]
  simp only [hr,hl,hp,P.pos_zero,P.pos_one,sub_add_cancel,mul_one,Scene.west,scene,
    show leftIdx 0 = 0 by decide,show leftIdx 1 = -1 by decide]
  abel

theorem as_east (j : ℤ) (N : ℕ) (g : ℤ → ℂ) :
    angular (P.X (j+1)) g (N+2) N = (P.scene j).swap.west N g := by
  have hp (n : ℕ) : P.neg (j+1) (n+2) = P.w (j+1) ^ (n+2) * (P.w j^(n+1) * P.neg (j-1) n) := by
    rw [P.neg_succ,add_sub_cancel_right,P.neg_succ]
  change (∑ n ∈ range (N+2+1), g (leftIdx n)*P.neg (j+1) n) +
    (∑ n ∈ range (N+1), g (rightIdx n)*P.pos (j+1) n) = _
  rw [sum_range_succ' _ (N+2),sum_range_succ' _ (N+1)]
  simp only [hp,P.neg_zero,P.neg_one,mul_one,Scene.west,Scene.swap,scene,
    show leftIdx 0 = 0 by decide,show leftIdx 1 = -1 by decide]
  abel

theorem tested {b : Bool} (h : P.cap b) (j : ℤ) : (P.scene j).Tested b := by
  have hn : kept b + 2 ≤ 9 := by cases b <;> decide
  constructor
  · intro g hg
    rw [← P.as_core]
    exact P.direct h (by omega) (by omega) (by omega) (by omega) _ hg
  · intro g hg
    rw [Scene.swapped,← P.as_core]
    exact P.reversed h (by omega) (by omega) (by omega) (by omega) _ hg
  · intro g hg
    rw [← P.as_west]
    exact P.reversed h (by omega) (by omega) (by omega) (by omega) _ hg
  intro g hg
  rw [← P.as_east]
  exact P.direct h (by omega) (by omega) (by omega) (by omega) _ hg

end Bilateral
end MaxTerm513
end
