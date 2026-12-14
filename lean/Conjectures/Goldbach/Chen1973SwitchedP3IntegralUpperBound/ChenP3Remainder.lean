import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenFrozenAssembly
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenProvedBlockControl
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli

open Finset
open scoped Classical
namespace ChenP3Remainder

def semiprod (y m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y≤p ∧ p≤q ∧ m=p*q
noncomputable def beta (y m : ℕ) : ℝ := if semiprod y m then 1 else 0
abbrev Pair := Σ _ : ℕ, ℕ
noncomputable def pairs (X y : ℕ) : Finset Pair :=
  (ChenMoving.finalBand X).sigma fun p =>
    (Icc 1 ((X-1)/p)).filter fun m => m.Coprime X ∧ semiprod y m
noncomputable def moduli (X D : ℕ) := (Icc 1 D).filter (fun d => d.Coprime X)
noncomputable def count (s : Finset Pair) (P : Pair→Prop) : ℝ := ((s.filter P).card:ℝ)
noncomputable def iv (d : ℕ) : ℝ := 1/d.totient

theorem counted (X y : ℕ) (H : ℕ→ℕ→Prop) :
    count (pairs X y) (fun t => H t.1 t.2) =
      ∑ p ∈ ChenMoving.finalBand X, ∑ m ∈ (Icc 1 ((X-1)/p)).filter (fun m =>
        m.Coprime X ∧ H p m), beta y m := by
  unfold count pairs beta
  simp only [← sum_boole, sum_sigma, sum_filter]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro m _
  by_cases h₁ : m.Coprime X <;> by_cases h₂ : semiprod y m <;>
    by_cases h₃ : H p m <;> simp [h₁,h₂,h₃]

theorem raw_BV (A : ℝ) (hA : 0<A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ (N y : ℕ), 16≤N →
      let X := 2*N; let S := pairs X y
      ∑ d ∈ moduli X (ChenMoving.finalLevel X B),
        |count S (fun t => d ∣ X-t.1*t.2) -
          iv d * count S (fun t => (t.1*t.2).Coprime d)| ≤ C*(X:ℝ)/(Real.log X)^A := by
  obtain ⟨B,C,hB,hC,h⟩ := ChenMoving.full_bound_of_blocks ChenMoving.chen_block_control A hA
  refine ⟨B,C,hB,hC,?_⟩; intro N y hN X S
  have hh := h N (beta y) hN (fun m => by unfold beta; split_ifs <;> norm_num)
  dsimp only at hh
  rw [ChenMoving.finalMass_expand] at hh
  have h₁ (d : ℕ) := counted X y (fun p m => d ∣ X-p*m)
  have h₂ (d : ℕ) := counted X y (fun p m => (p*m).Coprime d)
  simp only [S,h₁,h₂,moduli,iv]
  dsimp only [X]
  convert! hh using 1 <;> congr! 15

theorem multiples_totient {X D p : ℕ} (hp : 0<p) :
    (∑ d ∈ moduli X D, if p∣d then iv d else 0) ≤
      Real.exp 1*(1+Real.log D)/p.totient := by
  by_cases hD : D=0
  · subst D; simp [moduli]; positivity
  have hp₁ : 1≤p := hp
  have D₁ : 1≤D := by omega
  have h := ExceptionalModuli.sum_inv_totient_mul_le p D hp₁ D₁
  refine le_trans ?_ h
  rw [← sum_filter]
  let s := (moduli X D).filter fun d => p∣d
  have hi : Set.InjOn (fun d : ℕ => d/p) (s:Set ℕ) := by
    intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    have := congrArg (fun z => z*p) he
    simpa only [Nat.div_mul_cancel h₁,Nat.div_mul_cancel h₂] using this
  have sub : s.image (fun d : ℕ => d/p) ⊆ Icc 1 D := by
    intro k hk
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hk
    have hdm := mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.le_of_dvd hdm.1 (mem_filter.mp hd).2),
      (Nat.div_le_self _ _).trans hdm.2⟩
  calc
    ∑ d ∈ s, iv d = ∑ d ∈ s, iv (p*(d/p)) := by
      apply sum_congr rfl; intro d hd
      rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
    _ = ∑ k ∈ s.image (fun d : ℕ => d/p), iv (p*k) := by rw [sum_image hi]
    _ ≤ ∑ k ∈ Icc 1 D, iv (p*k) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold iv;positivity)

theorem one_product {X D z a p q : ℕ} (hz : 2≤z)
    (ha : a.Prime) (hp : p.Prime) (hq : q.Prime) (hza : z≤a) (hzp : z≤p) (hzq : z≤q) :
    (∑ d ∈ moduli X D, if (a*(p*q)).Coprime d then 0 else iv d) ≤
      3*(Real.exp 1*(1+Real.log D)/(z-1:ℝ)) := by
  let u (p d : ℕ) := if p∣d then iv d else 0
  have ht (d : ℕ) : (if (a*(p*q)).Coprime d then 0 else iv d) ≤ u a d+u p d+u q d := by
    have hnn : 0 ≤ iv d := by unfold iv;positivity
    simp only [Nat.coprime_mul_iff_left,ha.coprime_iff_not_dvd,hp.coprime_iff_not_dvd,
      hq.coprime_iff_not_dvd]
    by_cases h₁:a∣d <;> by_cases h₂:p∣d <;> by_cases h₃:q∣d <;> simp [u,h₁,h₂,h₃] <;> linarith
  let K := Real.exp 1*(1+Real.log D)/(z-1:ℝ)
  have bound (r : ℕ) (hr : r.Prime) (hzr : z≤r) : (∑d∈moduli X D,u r d)≤K := by
    refine (multiples_totient (X:=X) (D:=D) hr.pos).trans ?_
    have hr₁ := hr.two_le
    rw [Nat.totient_prime hr,Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
    apply div_le_div_of_nonneg_left
    · positivity [Real.log_natCast_nonneg D]
    · have h : (2:ℝ)≤z := by exact_mod_cast hz
      linarith
    · exact sub_le_sub_right (Nat.cast_le.mpr hzr) 1
  refine (sum_le_sum (fun d _ => ht d)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [bound a ha hza,bound p hp hzp,bound q hq hzq]

end ChenP3Remainder
