import Conjectures.TriangleLogSaving.Lc3.BaseLC
import Conjectures.TriangleLogSaving.Lc3.TupleBase
import Conjectures.TriangleLogSaving.Lc3.Micro

noncomputable section
namespace LC3
open Finset
open scoped Classical

namespace CR

def index (M : ℕ) (Y : ℝ) : Finset ℕ :=
  (range (H M)).filter fun x => Y < ((n M x).minFac:ℝ)

theorem reindex (M : ℕ) (Y : ℝ) (hy : 2 ≤ Y) (a : (Fin (M/B M) → Bool) → Bool)
    (χ : DirichletCharacter ℂ 73) :
    (∑ x ∈ rough (N M) Y, χ (x : ZMod 73) * lab M (B M) a x) =
      ∑ x ∈ index M Y, if a (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0 := by
  have oddp (x : ℕ) (hx : x ∈ rough (N M) Y) : x % 2 = 1 := by
    apply Nat.two_dvd_ne_zero.mp
    intro he
    have h := (mem_filter.mp hx).2
    rw [(Nat.minFac_eq_two_iff x).mpr he] at h
    push_cast at h
    exact not_lt_of_ge hy h
  have bounds (i : ℕ) (hi : i ∈ index M Y) : n M i ∈ Icc (N M/2) (N M) := by
    have hi' := mem_range.mp (mem_filter.mp hi).1
    rw [mem_Icc]
    unfold n N
    omega
  symm
  apply sum_bij' (fun i _ => n M i) (fun x _ => (x - N M/2)/2)
  · exact fun i hi => mem_filter.mpr ⟨bounds i hi,(mem_filter.mp hi).2⟩
  · intro x hx
    have h := oddp x hx
    obtain ⟨hx,hy'⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_Icc.mp hx
    unfold N at ha hb
    have he : n M ((x - N M/2)/2) = x := by unfold n N; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold N; omega),by rwa [he]⟩
  · intro i _
    unfold n
    omega
  · intro x hx
    have h := oddp x hx
    have ha := (mem_Icc.mp (mem_filter.mp hx).1).1
    unfold N at ha
    unfold n N
    omega
  · intro i hi
    have he : (n M i - N M/2)/2 = i := by unfold n; omega
    have hb := bounds i hi
    unfold lab
    change (if a (tag M (B M) i) then χ ((n M i : ℕ) : ZMod 73) else 0) = χ ((n M i : ℕ) : ZMod 73) *
      (if n M i ∈ Icc (N M/2) (N M) then
        (if a (tag M (B M) ((n M i - N M/2)/2)) then 1 else 0) else 0)
    simp [hb,he]

theorem root_lt (M x k : ℕ) (hk : 0 < k) :
    (N M:ℝ)^(1/(k:ℝ)) < (x:ℝ) ↔ N M < x^k := by
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by exact_mod_cast hk : 0 < (k:ℝ)),
    ← Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_one,Real.rpow_natCast]
  norm_cast

theorem idx4 (M : ℕ) : index M ((N M:ℝ)^((1:ℝ)/4)) = R M := by
  ext x
  simp only [index,R,mem_filter]
  exact and_congr_right fun _ => by simpa using root_lt M (n M x).minFac 4 (by norm_num)

theorem idx2 (M : ℕ) : index M ((N M:ℝ)^((1:ℝ)/2)) = P M := by
  ext x
  simp only [index,P,mem_filter]
  refine and_congr_right fun hx => ?_
  have hr : (N M:ℝ)^((1:ℝ)/2) < ((n M x).minFac:ℝ) ↔ N M < (n M x).minFac^2 := by
    simpa using root_lt M (n M x).minFac 2 (by norm_num)
  rw [hr]
  have hx' := mem_range.mp hx
  have h : n M x ≤ N M := by unfold n N; omega
  have hl : N M < (n M x)^2 := by
    have hc : 2*H M+1 ≤ n M x := by unfold n N; omega
    have hh : 4*H M < (2*H M+1)^2 := by nlinarith only [sq_nonneg (H M)]
    exact hh.trans_le (Nat.pow_le_pow_left hc _)
  constructor
  · intro ht
    by_contra hp
    exact not_le_of_gt ht ((Nat.minFac_sq_le_self (by unfold n; omega) hp).trans h)
  · intro hp
    rwa [hp.minFac_eq]

theorem cutoff (M : ℕ) (hM : 100 ≤ M) : 2 ≤ (N M:ℝ)^((23:ℝ)/1000) := by
  have h : (2:ℕ)^44 ≤ N M := by
    apply le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 44 ≤ M))
    change H M ≤ 4*H M
    omega
  calc
    _ = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (2:ℝ)^((44:ℕ)*(23/1000:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = ((2:ℝ)^44)^(23/1000:ℝ) := Real.rpow_natCast_mul (by positivity) 44 _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

theorem idx_mono (M : ℕ) {Y Z : ℝ} (h : Y ≤ Z) : index M Z ⊆ index M Y := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h.trans_lt (mem_filter.mp hi).2⟩

end CR

theorem reduce_C (M : ℕ) (hM : 100 ≤ M)
    (a : (Fin (M/B M) → Bool) → Bool) (χ : DirichletCharacter ℂ 73) :
    let f := fun x : ℕ => χ (x : ZMod 73) * lab M (B M) a x
    let z := (N M:ℝ)
    (∑ x ∈ C M, if a (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0) =
      (∑ x ∈ rough (N M) (z ^ ((23:ℝ)/1000)), f x) -
      (∑ x ∈ rough (N M) (z ^ ((1:ℝ)/4)), f x) +
      (∑ x ∈ rough (N M) (z ^ ((1:ℝ)/2)), f x) := by
  dsimp only
  have hs : 1 ≤ (N M:ℝ) := by
    have hp : 0 < N M := by unfold N H; positivity
    exact_mod_cast (Nat.succ_le_of_lt hp)
  have h₁ := CR.cutoff M hM
  have h₂ : (N M:ℝ)^((23:ℝ)/1000) ≤ (N M:ℝ)^((1:ℝ)/4) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have h₃ : (N M:ℝ)^((1:ℝ)/4) ≤ (N M:ℝ)^((1:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  rw [CR.reindex M _ h₁ a χ,CR.reindex M _ (h₁.trans h₂) a χ,
    CR.reindex M _ ((h₁.trans h₂).trans h₃) a χ]
  change (∑ x ∈ CR.index M ((N M:ℝ)^((23:ℝ)/1000)) \ (R M \ P M), _) = _
  rw [← CR.idx4,← CR.idx2,sum_sdiff_eq_sub (sdiff_subset.trans (CR.idx_mono M h₂)),
    sum_sdiff_eq_sub (CR.idx_mono M h₃)]
  abel

end LC3
end
