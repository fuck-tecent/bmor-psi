import Mathlib
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- Count, Targets, Both
section
namespace JSP269

open Finset
open scoped Classical

variable {m : ℕ}

def value (k : ℕ) (x : Fin m → ℕ) : ℕ := ∑ i, x i ^ k

def box (P m : ℕ) := Fintype.piFinset (fun _ : Fin m => range P)

theorem box_card (P m : ℕ) : (box P m).card = P ^ m := by
  simp [box]
def values (k P m : ℕ) := (box P m).image (value k)
end JSP269
noncomputable section
open Finset Filter Real Asymptotics
open scoped Classical

namespace JSP269

def f (k m x : ℕ) : ℕ :=
  { n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k }.ncard

theorem represented {k m P x : ℕ} (h : m * P^k ≤ x) :
    (values k P m).card ≤ f k m x := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset (fun n hn => hn.1))
  intro n hn
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
  refine ⟨?_, z, rfl⟩
  have he (i : Fin m) : z i < P := mem_range.mp (Fintype.mem_piFinset.mp hz i)
  apply le_trans _ h
  simpa [value] using sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_left (he i).le k)

theorem choose_scale (k m N : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∀ᶠ x : ℕ in atTop, ∃ P : ℕ, N ≤ P ∧ 0 < P ∧ m * P^k ≤ x ∧
      x ≤ m * 2^k * P^k := by
  filter_upwards [eventually_ge_atTop (m*(N+1)^k)] with x hx
  have aux (p : ℕ) (hp : m*p^k ≤ x) : p ≤ x :=
    (Nat.le_self_pow (by omega) p).trans ((Nat.le_mul_of_pos_left _ hm).trans hp)
  let S := (range (x+1)).filter (fun p => m*p^k ≤ x)
  have mem (p : ℕ) (hp : m*p^k ≤ x) : p ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (aux p hp)),hp⟩
  have hs : S.Nonempty := ⟨N+1,mem _ hx⟩
  let P := S.max' hs
  have hP : N+1 ≤ P := le_max' S _ (mem _ hx)
  have hmax : x < m * (P+1)^k := lt_of_not_ge fun e =>
    (Nat.lt_succ_self P).not_ge (le_max' S _ (mem _ e))
  refine ⟨P,by omega,by omega,(mem_filter.mp (max'_mem S hs)).2,hmax.le.trans ?_⟩
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
end JSP269
end
noncomputable section
open Finset Filter Real Asymptotics
open scoped Classical
namespace JSP269

theorem singles {k : ℕ} (hk : 0 < k) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (f k 1 x : ℝ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [choose_scale k 1 1 hk one_pos] with x hx
  obtain ⟨P,_,_,hlo,hhi⟩ := hx
  have hi : Set.InjOn (value k) (box P 1 : Set (Fin 1 → ℕ)) := by
    intro a ha b hb he
    have he' : a 0 ^ k = b 0 ^ k := by simpa [value] using he
    funext i
    rw [Subsingleton.elim i 0]
    exact Nat.pow_left_injective hk.ne' he'
  have hcard := represented hlo
  unfold values at hcard
  rw [card_image_of_injOn hi, box_card, pow_one] at hcard
  have hh : x ≤ (2*P)^k := by simpa [mul_pow] using hhi
  have h₁ : (x:ℝ) ≤ (2*(P:ℝ))^k := by exact_mod_cast hh
  have h₂ := Real.rpow_le_rpow (Nat.cast_nonneg _) h₁
    (show (0:ℝ) ≤ 1/(k:ℝ) by positivity)
  rw [←Real.rpow_natCast_mul (by positivity),show (k:ℝ)*(1/k) = 1 by field_simp,
      Real.rpow_one] at h₂
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),Nat.abs_cast]
  exact h₂.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hcard)

theorem critical_one (ε : ℝ) (hε : 0 < ε) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f 1 1 x : ℝ)) := by
  apply IsBigO.trans _ (singles (k:=1) one_pos)
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul]
  apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
  simp [hε.le]
end JSP269
end
end

-- FinalTransferDot
section
noncomputable section
open Filter Finset Asymptotics
open scoped Classical
namespace JSP269

def BoundedGoodBoxes (m k : ℕ) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ᶠ P : ℕ in atTop,
    ∃ S : Finset (Fin m → ℕ),
      (∀ a ∈ S, ∀ i, a i ≤ P) ∧
      (P:ℝ)^((m:ℝ)-η) ≤ C * (S.card:ℝ) ∧
      ∀ n : ℕ, (S.filter (fun a => value k a = n)).card ≤ M

lemma image_bound_of_weak_box {m k P x : ℕ} {S : Finset (Fin m → ℕ)}
    (hS : ∀ a ∈ S, ∀ i, a i ≤ P) (hx : m*P^k ≤ x) :
    (S.image (value k)).card ≤ f k m x := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset (fun n hn => hn.1))
  intro n hn
  have hmem : n ∈ S.image (value k) := hn
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hmem
  refine ⟨?_,a,rfl⟩
  refine le_trans ?_ hx
  simpa [value] using Finset.sum_le_sum (s := univ)
    (fun i _ => Nat.pow_le_pow_left (hS a ha i) k)

theorem lower_of_bounded_good_boxes {m k : ℕ} {η : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hη : η ≤ m) (h : BoundedGoodBoxes m k η) :
    (fun x : ℕ => (x:ℝ)^(((m:ℝ)-η)/(k:ℝ))) =O[atTop]
      (fun x : ℕ => (f k m x:ℝ)) := by
  obtain ⟨C,hC,M,hM⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  let D : ℝ := (m:ℝ) * 2^k
  let e : ℝ := ((m:ℝ)-η)/(k:ℝ)
  have he : 0 ≤ e := by unfold e; exact div_nonneg (sub_nonneg.mpr hη) (by positivity)
  have hD : 0 ≤ D := by unfold D; positivity
  apply IsBigO.of_bound (D^e*C*(M:ℝ))
  filter_upwards [choose_scale k m N hk hm] with x hx
  obtain ⟨P,hP,hP0,hlo,hhi⟩ := hx
  obtain ⟨S,hS,hsize,hf⟩ := hN P hP
  have hFib : S.card ≤ M * (S.image (value k)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (fun _ ha => mem_image_of_mem _ ha) M
    intro n _
    exact hf n
  have hRep := image_bound_of_weak_box hS hlo
  have hboundN := hFib.trans (Nat.mul_le_mul_left M hRep)
  have hbound : (S.card:ℝ) ≤ (M:ℝ)*(f k m x:ℝ) := by exact_mod_cast hboundN
  have hX : (x:ℝ) ≤ D*(P:ℝ)^k := by unfold D; exact_mod_cast hhi
  have hr := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ x) hX he
  rw [Real.mul_rpow hD (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (k:ℝ)*e = (m:ℝ)-η by unfold e; field_simp] at hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast]
  refine hr.trans ((mul_le_mul_of_nonneg_left
    (hsize.trans (mul_le_mul_of_nonneg_left hbound hC.le)) (by positivity)).trans_eq ?_)
  ring

theorem critical_of_bounded_good_boxes {k : ℕ} (hk : 0 < k)
    (h : ∀ η : ℝ, 0 < η → η ≤ k → BoundedGoodBoxes k k η)
    (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℕ => (x:ℝ)^(1-ε)) =O[atTop] (fun x : ℕ => (f k k x:ℝ)) := by
  let η : ℝ := min 1 ((k:ℝ)*ε)
  have hη : 0 < η := by unfold η; positivity
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hηk : η ≤ k := (min_le_left _ _).trans hk1
  refine IsBigO.trans ?_ (lower_of_bounded_good_boxes hk hk hηk (h η hη hηk))
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    one_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
  rw [le_div_iff₀ (by positivity)]
  have he : η ≤ (k:ℝ)*ε := min_le_right _ _
  nlinarith

end JSP269
end
end

