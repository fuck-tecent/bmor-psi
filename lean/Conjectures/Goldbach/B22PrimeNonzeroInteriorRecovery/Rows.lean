import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Marks
import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Kernel
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology

def radius (n : ℕ) := ⌊(n:ℝ)^(1/32:ℝ)⌋₊
def offsets (n : ℕ) := (Icc 1 n).filter fun j =>
  j ≤ logCutoff n ∨ ⌊(n:ℝ)^(3/8:ℝ)⌋₊ < j.gcd n
def delta (n x y : ℕ) := ((x:ℤ)+y-n).natAbs
def bad (n x y : ℕ) := x+y ≠ n ∧ (delta n x y ∈ offsets n ∨ adjacent n x y)
def row (n x y : ℕ) : ℝ := if bad n x y then T (delta n x y) else 0

lemma row_nn (n x y : ℕ) : 0 ≤ row n x y := by
  unfold row
  split
  · exact tn _
  · exact le_rfl

lemma row_symm (n x y : ℕ) : row n x y = row n y x := by
  have hn (r s : ℕ) : near n r s → near n s r := by
    rintro ⟨u,v,w,a,b⟩
    exact ⟨v,u,Ne.symm w,b,a⟩
  have ha : adjacent n x y ↔ adjacent n y x := by
    constructor <;> rintro ⟨r,hr,s,hs,h⟩ <;> exact ⟨s,hs,r,hr,hn r s h⟩
  unfold row bad delta
  rw [ha,add_comm x y, add_comm (x:ℤ) (y:ℤ)]

lemma delta_bounds {n x y : ℕ} (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n) (he : x+y ≠ n) :
    delta n x y ∈ Icc 1 n := by
  unfold delta
  obtain ⟨_,_⟩ := mem_Icc.mp hx
  obtain ⟨_,_⟩ := mem_Icc.mp hy
  apply mem_Icc.mpr
  omega

lemma cut_bad {n x y : ℕ} (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hl : floorLow n ≤ logCutoff n) (hi : interiorCut n x y) (ho : ¬logInteriorCut n x y) :
    bad n x y := by
  have he : x+y ≠ n := by
    intro h
    exact ho ⟨⟨⟨hi,fun hc => hc.1 h⟩,fun hc => hc.1 h⟩,fun hc => hc.1 h⟩
  refine ⟨he,Or.inl (mem_filter.mpr ⟨delta_bounds hx hy he,?_⟩)⟩
  unfold delta
  by_contra! h
  apply ho
  refine ⟨⟨⟨hi,?_⟩,?_⟩,?_⟩
  · intro hc
    have hh := hc.2
    rw [Nat.cast_add] at hh
    exact (not_le.mpr h.1) (hh.trans hl)
  · intro hc
    have hh := hc.2
    rw [Nat.cast_add] at hh
    exact (not_lt.mpr h.2) hh
  · intro hc
    have hh := hc.2
    rw [Nat.cast_add] at hh
    exact (not_le.mpr h.1) hh

lemma quotient_small {n j d : ℕ} (hn : 1 ≤ n) (hj : j ∈ Icc 1 n)
    (hd : d ∣ j) (hl : (n:ℝ)^(3/8:ℝ) ≤ d) : j/d ∈ Icc 1 (floorLow n) := by
  obtain ⟨hj,hjn⟩ := mem_Icc.mp hj
  have hd' := Nat.pos_of_dvd_of_pos hd hj
  refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hd',Nat.le_floor ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ) by positivity)
  calc
    _ = (j:ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
    _ ≤ (n:ℝ) := by exact_mod_cast hjn
    _ = (n:ℝ)^(5/8:ℝ) * (n:ℝ)^(3/8:ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

lemma gcd_card {n : ℕ} (hn : 1 ≤ n) :
    ((offsets n).filter (fun j => ¬j ≤ logCutoff n)).card ≤ n.divisors.card * floorLow n := by
  let S := n.divisors ×ˢ Icc 1 (floorLow n)
  have hs : S.card = n.divisors.card * floorLow n := by simp [S]
  rw [← hs]
  refine le_trans (card_le_card (t := S.image (fun p => p.1 * p.2)) ?_) card_image_le
  intro j hj
  obtain ⟨hj,hu⟩ := mem_filter.mp hj
  obtain ⟨hj,hl⟩ := mem_filter.mp hj
  have hd := Nat.gcd_dvd_left j n
  exact mem_image.mpr ⟨(j.gcd n,j/(j.gcd n)),mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by omega⟩,
      quotient_small hn hj hd ((Nat.floor_lt (by positivity)).mp (hl.resolve_left hu)).le⟩,
    Nat.mul_div_cancel' hd⟩

lemma adjacent_card {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    ((Icc 1 n).filter (adjacent n x)).card ≤
      x.divisors.card * ((2*radius n+1) * floorLow n) := by
  let S := x.divisors ×ˢ Icc 0 (2*radius n) ×ˢ Icc 1 (floorLow n)
  have hs : S.card = x.divisors.card * ((2*radius n+1) * floorLow n) := by simp [S]
  rw [← hs]
  refine le_trans (card_le_card (t := S.image
    (fun p => (p.1 + p.2.1 - radius n) * p.2.2)) ?_) card_image_le
  intro y hy
  obtain ⟨hy,r,hr,s,hs,_,hsl,_,h₁,h₂⟩ := mem_filter.mp hy
  change r ≤ s + radius n at h₁
  change s ≤ r + radius n at h₂
  have hdiv := Nat.dvd_of_mem_divisors hs
  have hq := quotient_small hn hy hdiv ((Nat.le_ceil _).trans (Nat.cast_le.mpr hsl))
  refine mem_image.mpr ⟨(r,s+radius n-r,y/s),mem_product.mpr
    ⟨hr,mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),hq⟩⟩,?_⟩
  change (r+(s+radius n-r)-radius n)*(y/s)=y
  rw [show r+(s+radius n-r)-radius n=s by omega,Nat.mul_div_cancel' hdiv]

lemma moment {n b : ℕ} (hb : b ≤ n) (r : ℕ) :
    ∑ j ∈ Icc 1 b, T j ^ r ≤ b * logBudget n ^ (2^r : ℕ) := by
  have hh : divisorMoment b r ≤ logBudget n ^ (2^r : ℕ) := by
    rcases eq_or_ne b 0 with h | h
    · subst b
      have := lp n
      simpa [divisorMoment] using (show 0 ≤ logBudget n ^ (2^r : ℕ) by positivity)
    have hl := Real.log_le_log (by positivity : (0:ℝ) < b)
      (show (b:ℝ) ≤ n+2 by linarith [Nat.cast_le (α := ℝ) |>.mpr hb])
    refine (divisor_moment b r).trans (pow_le_pow_left₀ ?_ ?_ _)
    · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    · exact add_le_add_right hl _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b))
  unfold divisorMoment T
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h : 0 < (j:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hj).1
  rw [← mul_div_assoc, le_div_iff₀ h,mul_comm _ (j:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hj).2) (by positivity)

lemma row_offset (n x : ℕ) (S : Finset ℕ) (hs : ∀ y ∈ S, delta n x y ∈ offsets n) :
    ∑ y ∈ S, T (delta n x y) ≤ 2 * ∑ j ∈ offsets n, T j := by
  rw [← sum_filter_add_sum_filter_not S (fun y => x+y ≤ n),two_mul]
  apply add_le_add
  all_goals
    apply sum_le_sum_of_injOn (delta n x)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      unfold delta at he
      omega
    · intro j hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact hs _ (mem_filter.mp hy).1
    · intros; exact le_rfl
    · intros; exact tn _

lemma offset_sum {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hv : ∀ j ∈ Icc 1 n, T j ≤ V)
    (hl : logCutoff n ≤ n) :
    ∑ j ∈ offsets n, T j ≤ logCutoff n * logBudget n ^ 2 + V * floorLow n * V := by
  rw [← sum_filter_add_sum_filter_not (offsets n) (fun j => j ≤ logCutoff n)]
  apply add_le_add
  · have hm := moment hl 1
    simp only [pow_one] at hm
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => tn i)) hm
    intro j hj
    obtain ⟨hj,hle⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,hle⟩
  · have hv' := hv n (mem_Icc.mpr ⟨hn,le_rfl⟩)
    have hv0 := (tn n).trans hv'
    refine (sum_le_sum fun j hj => hv j (mem_filter.mp (mem_filter.mp hj).1).1).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    refine (Nat.cast_le.mpr (gcd_card hn)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg _)

lemma row_sum {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ Icc 1 n)
    {V : ℝ} (hv : ∀ j ∈ Icc 1 n, T j ≤ V) (hl : logCutoff n ≤ n) :
    ∑ y ∈ Icc 1 n, row n x y ≤
    2 * (logCutoff n * logBudget n ^ 2 + V * floorLow n * V) +
      V * ((2*(radius n:ℝ)+1)*floorLow n) * V := by
  unfold row
  rw [← sum_filter, ← sum_filter_add_sum_filter_not _ (fun y => delta n x y ∈ offsets n)]
  apply add_le_add
  · exact (row_offset n x _ (fun y hy => (mem_filter.mp hy).2)).trans
      (mul_le_mul_of_nonneg_left (offset_sum hn hv hl) (by norm_num))
  · have hv0 := (tn x).trans (hv x hx)
    refine (sum_le_sum fun y hy => hv _ (delta_bounds hx
      (mem_filter.mp (mem_filter.mp hy).1).1 (mem_filter.mp (mem_filter.mp hy).1).2.1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hv0
    refine le_trans (Nat.cast_le.mpr (le_trans (card_le_card ?_) (adjacent_card hn x))) ?_
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨hy,_,h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,h.resolve_left he⟩
    · push_cast
      exact mul_le_mul_of_nonneg_right (hv x hx) (by positivity)
end
end GBNZ
