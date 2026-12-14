import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrAna
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrSize
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrMap

namespace Tr

open Finset
open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

noncomputable section

def wt (W b M : ℕ) (x : ZMod M) : ℝ :=
  ((Nat.totient W : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W*x.val+b)

def Restrict : Prop :=
    ∃ K : ℝ, 0 < K ∧
      ∀ (W b : ℕ), 1 ≤ W → b < W → Nat.Coprime b W →
        ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
          ∀ (f : G M → ℝ),
            (∀ x : G M, 0 ≤ f x) →
            (∀ x : G M, f x ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ)) →
            (∀ x : G M, f x ≠ 0 →
              (W * x.val + b).Prime ∧ Real.sqrt (M : ℝ) < ((W * x.val + b : ℕ) : ℝ)) →
            (∑ r : G M, ‖F f r‖ ^ ((9 : ℝ) / 4)) ≤ K ^ ((9 : ℝ) / 4)

def Fourier : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ w : ℕ, 5 ≤ w ∧
      ∀ W : ℕ, 1 ≤ W → (∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) →
      ∀ b : ℕ, 1 ≤ b → b < W → b.Coprime W →
      ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        let g := fun x : G M => if (W*x.val+b).Prime ∧ Real.sqrt (M:ℝ) < ((W*x.val+b:ℕ):ℝ)
          then wt W b M x else 0
        (∀ r : G M, r ≠ 0 → ‖F g r‖ ≤ ε) ∧ 1/2 ≤ E g

def Lower : Prop :=
    ∀ W b L : ℕ, 1 ≤ W → 1 ≤ b → b < W → b.Coprime W → 0 < L →
      ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        1 / (16 * (L : ℝ)) ≤ E (fun x : G M =>
          if x.val < M / (4 * L) ∧ (W*x.val+b).Prime ∧
            Real.sqrt (M:ℝ) < ((W*x.val+b:ℕ):ℝ) then wt W b M x else 0)

lemma wt_pos (W b M : ℕ) (x : ZMod M) : 0 ≤ wt W b M x :=
  mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg

lemma wt_cap (W b M : ℕ) (x : ZMod M) (h : (W*x.val+b).Prime) :
    wt W b M x ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W*x.val+b : ℕ):ℝ) := by
  rw [wt,ArithmeticFunction.vonMangoldt_apply_prime h]

lemma log_floor (W b M : ℕ) (x : ZMod M) (hb : 1 ≤ b) :
    0 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W*x.val+b : ℕ):ℝ) :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ W*x.val+b by omega)))

set_option maxHeartbeats 900000 in
theorem hit (hr : Restrict) (hu : Fourier) (hd : Lower) : QuadraticHits := by
  obtain ⟨k,hk,hr'⟩ := hr
  intro L A hl ha
  let K := k ^ ((9:ℝ)/4)
  have hk' : 0 < K := Real.rpow_pos_of_pos hk _
  let R := K+K+240000*(A:ℝ)
  have hR : 0 < R := by dsimp [R];positivity
  obtain ⟨δ,hδ,hgap⟩ := exists_between
    (show (0:ℝ) < (1/2 * (1/(16*(L:ℝ)))) / R by positivity)
  obtain ⟨w,hw,hu'⟩ := hu (δ^8) (by positivity)
  refine ⟨w,hw,?_⟩
  intro W hw0 hwp p q hp hpW hpc hq hqW hqc B C
  obtain ⟨N₁,hN₁⟩ := hr' W p hw0 hpW hpc
  obtain ⟨N₂,hN₂⟩ := hr' W q hw0 hqW hqc
  obtain ⟨N₃,hN₃⟩ := hd W p L hw0 hp hpW hpc hl
  obtain ⟨N₄,hN₄⟩ := hu' W hw0 hwp q hq hqW hqc
  obtain ⟨T,M,ht,hm,hN,hlM,hs,hsize,hbound⟩ := size L A B C (N₁+N₂+N₃+N₄) hl ha
  let : Fact M.Prime := ⟨hm⟩
  let f := fun x : G M =>
    if x.val < M / (4 * L) ∧ (W*x.val+p).Prime ∧
      Real.sqrt (M:ℝ) < ((W*x.val+p:ℕ):ℝ) then wt W p M x else 0
  let g := fun x : G M =>
    if (W*x.val+q).Prime ∧ Real.sqrt (M:ℝ) < ((W*x.val+q:ℕ):ℝ)
    then wt W q M x else 0
  have hf : (∑ r, ‖F f r‖^((9:ℝ)/4)) ≤ K := by
    apply hN₁ M (by omega) f
    · intro x;dsimp [f];split;exact wt_pos ..;exact le_rfl
    · intro x;dsimp [f];split
      · next h => exact wt_cap _ _ _ _ h.2.1
      · exact log_floor _ _ _ _ hp
    · intro x;dsimp [f];split
      · next h => exact fun _ => h.2
      · simp
  have hg : (∑ r, ‖F g r‖^((9:ℝ)/4)) ≤ K := by
    apply hN₂ M (by omega) g
    · intro x;dsimp [g];split;exact wt_pos ..;exact le_rfl
    · intro x;dsimp [g];split
      · next h => exact wt_cap _ _ _ _ h.1
      · exact log_floor _ _ _ _ hq
    · intro x;dsimp [g];split
      · next h => exact fun _ => h
      · simp
  obtain ⟨he,heg⟩ := hN₄ M (by omega)
  have hef : 1/(16*(L:ℝ)) ≤ E f := hN₃ M (by omega)
  have hgap' : δ*(K+K+10000*(M:ℝ)/(T:ℝ)^2) < E g * E f := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hbound _) hδ.le)
    exact ((lt_div_iff₀ hR).mp hgap).trans_le
      (mul_le_mul heg hef (by positivity) (by linarith [show 1/2 ≤ E g from heg]))
  have huL : IsUnit (L:ZMod M) :=
    isUnit_iff_ne_zero.mpr (fun heq =>
      (not_le_of_gt hlM) (Nat.le_of_dvd hl ((ZMod.natCast_eq_zero_iff L M).mp heq)))
  obtain ⟨t,ht',x,hx,hy⟩ := detect f g L huL A B C T (by omega) ht
    (by simpa using hs) hδ.le hf hg he hgap'
  have hx' : x.val < M / (4 * L) ∧ (W*x.val+p).Prime ∧
      Real.sqrt (M:ℝ) < ((W*x.val+p:ℕ):ℝ) := by
    by_contra hn; exact hx (if_neg hn)
  refine ⟨x.val,t,hx'.2.1,?_⟩
  have e : (L:ZMod M)*x + (((A:ℤ)*t^2+(B:ℤ)*t+C:ℤ):ZMod M) =
      ((L*x.val+A*t^2+B*t+C:ℕ):ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [e] at hy
  dsimp only [g] at hy
  rw [ZMod.val_cast_of_lt (hsize _ _ hx'.1 (mem_range.mp ht'))] at hy
  by_contra hn
  exact hy (if_neg (fun h => hn h.1))

end
end Tr
