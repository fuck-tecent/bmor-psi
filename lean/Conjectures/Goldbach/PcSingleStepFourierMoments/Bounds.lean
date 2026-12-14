import Conjectures.Goldbach.PcSingleStepFourierMoments.Tail

open Finset Real
noncomputable section
namespace PCMom

theorem capU_ok (q : ℕ) : cap (val q) ≤ val (capU q) := by
  have ht := divceil (q^7) (by decide : 0 < 8*D^6)
  push_cast at ht
  unfold cap val capU
  rw [Nat.cast_add,Nat.cast_one]
  have := dpos
  field_simp
  linarith only [ht]

theorem slope_ok {q : ℕ} (hq : 0 < q) :
    val (slopeL q) ≤ C (val q) ∧ C (val q) ≤ val (slopeU q) := by
  have h := divfloor (7*D^2) (8*q)
  have k := divceil (7*D^2) (show 0 < 8*q by positivity)
  push_cast at h k
  unfold C val slopeU slopeL
  rw [Nat.cast_add,Nat.cast_one]
  have := dpos
  have : (0:ℝ) < q := by positivity
  constructor <;> field_simp <;> linarith only [h,k]

theorem tail_sqrt {N n d : ℕ} {q : ℝ} {f : ℕ → ℝ}
    (hq : 0 < q) (hN : N ≤ n) (h1 : 1 ≤ N)
    (hf : ∀ i ∈ Ico N n, ∃ y : ℝ, (i:ℝ)+1/2 ≤ y ∧ f i ≤ fade d q y) :
    ∑ i ∈ Ico N n, f i ≤ (d:ℝ)*q/2000 * (1/√(N-1/2:ℝ)) := by
  let g := fun i : ℕ => -(1 / √((i:ℝ)-1/2))
  have h : ∑ i ∈ Ico N n, f i ≤ ∑ i ∈ Ico N n, (d:ℝ)*q/2000*(g (i+1)-g i) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨y,hy,hf'⟩ := hf i hi
    have hu : (1:ℝ) ≤ i := by exact_mod_cast (h1.trans (mem_Ico.mp hi).1)
    refine (hf'.trans (fade_step d hq (by linarith) hy)).trans_eq ?_
    unfold g
    rw [Nat.cast_add,Nat.cast_one,show (i:ℝ)+1-1/2=i+1/2 by ring,
      show (i:ℝ)+1/2-1=i-1/2 by ring]
    ring
  rw [← mul_sum,sum_Ico_eq_sub (fun i => g (i+1)-g i) hN,sum_range_sub,sum_range_sub,sub_sub_sub_cancel_right] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hh : g n ≤ 0 := neg_nonpos.mpr (by positivity)
  dsimp [g] at hh ⊢
  linarith

theorem few {J n : ℕ} {q : ℝ} {f : ℕ → ℝ} (hJn : J ≤ n)
    (hf : ∀ i, f i ≤ cap q) :
    ∑ i ∈ range n, f i ≤ ∑ i ∈ range J, f i + ((n:ℝ)-J)*cap q := by
  conv => lhs; rw [← sum_range_add_sum_Ico _ hJn]
  refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ (fun i _ => hf i)).trans_eq ?_)
  rw [Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hJn]

theorem many {J n r d : ℕ} {q : ℝ} {f : ℕ → ℝ}
    (hq : 0 < q) (hr : 0 < r) (hJ : J ≤ r^2+1) (hJn : J ≤ n)
    (hf : ∀ i, f i ≤ cap q)
    (ht : ∀ i < n, ∃ y : ℝ, (i:ℝ)+1/2 ≤ y ∧ f i ≤ fade d q y) :
    ∑ i ∈ range n, f i ≤ ∑ i ∈ range J, f i +
      ((↑(r^2+1-J:ℕ):ℝ)*cap q + (d:ℝ)*q/2000/r) := by
  let N := r^2+1
  rw [Nat.cast_sub hJ]
  by_cases hN : N ≤ n
  · conv => lhs; rw [← sum_range_add_sum_Ico _ hN]
    have he := tail_sqrt (f := f) hq hN (by unfold N; omega)
      (fun i hi => ht i (mem_Ico.mp hi).2)
    have h1 : (r:ℝ) ≤ √((N:ℝ)-1/2) := by
      apply le_sqrt_of_sq_le
      unfold N
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (show (0:ℝ) < r by positivity) h1) (show 0 ≤ (d:ℝ)*q/2000 by positivity)
    rw [show (d:ℝ)*q/2000*(1/r)=(d:ℝ)*q/2000/r by ring] at h2
    exact (add_le_add (few hJ hf) (he.trans h2)).trans_eq (add_assoc _ _ _)
  · have hu : (n:ℝ) ≤ ↑(r^2+1:ℕ) := by exact_mod_cast (lt_of_not_ge hN).le
    refine (few hJn hf).trans (add_le_add le_rfl ?_)
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (sub_le_sub hu le_rfl) (capNN hq.le)) (by positivity)

theorem costT {q r : ℕ} (d J : ℕ) (hr : 0 < r) :
    2 * ((↑(r^2+1-J:ℕ):ℝ)*cap (val q) + (d:ℝ)*val q/2000/r) ≤ val (tCost q J r d) := by
  have ht := divceil (d*q) (by positivity : 0 < 1000*r)
  push_cast at ht
  rw [tCost,va,vm,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (capU_ok q) (by positivity)) (by norm_num)) ?_
  rw [val,val,Nat.cast_add,Nat.cast_one]
  have := dpos
  have : (0:ℝ) < r := by positivity
  field_simp
  linarith only [ht]

def remainderN (b q J r d : ℕ) : ℝ :=
  if r = 0 then ((b:ℝ) - (2*J+1))*cap (val q) else val (tCost q J r d)

theorem remains {b q J r d : ℕ} {f g : ℕ → ℝ}
    (hb : 2*J+1 ≤ b) (hq : 0 < q) (hr : r = 0 ∨ J ≤ r^2+1)
    (hf : ∀ i, f i ≤ cap (val q)) (hg : ∀ i, g i ≤ cap (val q))
    (ht : r ≠ 0 → ∀ i < (b-1)/2, ∃ y : ℝ, (i:ℝ)+1/2 ≤ y ∧ f i ≤ fade d (val q) y)
    (hu : r ≠ 0 → ∀ i < b/2, ∃ y : ℝ, (i:ℝ)+1/2 ≤ y ∧ g i ≤ fade d (val q) y) :
    (∑ i ∈ range ((b-1)/2), f i) + ∑ i ∈ range (b/2), g i ≤
      (∑ i ∈ range J, f i) + (∑ i ∈ range J, g i) + remainderN b q J r d := by
  have hj : J ≤ (b-1)/2 := by omega
  have hj' : J ≤ b/2 := by omega
  unfold remainderN
  split
  · have he : (↑((b-1)/2:ℕ):ℝ) + ↑(b/2:ℕ) + 1 = b := by
      exact_mod_cast (show (b-1)/2+b/2+1=b by omega)
    linarith only [few hj hf,few hj' hg, congrArg (fun t => t*cap (val q)) he]
  · rename_i hne
    have hp := Nat.pos_of_ne_zero hne
    have hh := hr.resolve_left hne
    linarith only [many (vp hq) hp hh hj hf (ht hne),many (vp hq) hp hh hj' hg (hu hne),
      costT (q := q) d J hp]

end PCMom
