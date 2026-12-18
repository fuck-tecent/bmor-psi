import Conjectures.TriangleLogSaving.X10.ProjectX
open Finset Polynomial
open scoped Classical
namespace X10

def T (d q : ℕ) : Submodule ℝ (ℕ → ℕ → ℝ) := by
  refine { carrier := {f | ∃ w ∈ W d, ∀ a c : ℕ, ∃ p : ℝ[X], p.natDegree ≤ q ∧
    ∀ v : ℕ, f (v+a) (v+c) = p.eval (v:ℝ)+w (v+a) (v+c)}, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · rintro f g ⟨w,hw,hf⟩ ⟨z,hz,hg⟩
    refine ⟨w+z,(W d).add_mem hw hz,?_⟩
    intro a c
    obtain ⟨p,hp,ep⟩ := hf a c
    obtain ⟨u,hu,eu⟩ := hg a c
    refine ⟨p+u, (Polynomial.natDegree_add_le _ _).trans (max_le hp hu), ?_⟩
    intro v
    simp only [Pi.add_apply,ep,eu,Polynomial.eval_add]
    ring
  · refine ⟨0,(W d).zero_mem,fun _ _ => ⟨0,by simp,?_⟩⟩
    intro v
    simp
  · rintro r f ⟨w,hw,hf⟩
    refine ⟨r • w,(W d).smul_mem r hw,?_⟩
    intro a c
    obtain ⟨p,hp,ep⟩ := hf a c
    refine ⟨Polynomial.C r * p,(Polynomial.natDegree_C_mul_le _ _).trans hp,?_⟩
    intro v
    simp only [Pi.smul_apply,smul_eq_mul,ep,Polynomial.eval_mul,Polynomial.eval_C,mul_add]

namespace TestAux

lemma w_mem {d : ℕ} (q : ℕ) {w : ℕ → ℕ → ℝ} (hw : w ∈ W d) : w ∈ T d q := by
  refine ⟨w,hw,fun _ _ => ⟨0,by simp,?_⟩⟩
  intro
  simp


lemma mom_mem {q : ℕ} (d : ℕ) (k : ℤ) (p : ℝ[X]) (hp : p.natDegree ≤ q) :
    (fun x y : ℕ => if (x:ℤ)-y=k then p.eval ((x:ℝ)+y) else 0) ∈ T d q := by
  refine ⟨0,(W d).zero_mem,?_⟩
  intro a c
  have hk (v : ℕ) : ((↑(v+a):ℤ)-↑(v+c)) = (a:ℤ)-c := by omega
  by_cases h : (a:ℤ)-c=k
  · let g : ℝ[X] := (X + C (a:ℝ)) + (X + C (c:ℝ))
    have hg : g.natDegree ≤ 1 := by
      unfold g
      apply natDegree_add_le_of_degree_le <;> rw [natDegree_X_add_C]
    refine ⟨p.comp g, ?_, ?_⟩
    · rw [natDegree_comp]
      exact (Nat.mul_le_mul hp hg).trans (by simp)
    · intro v
      dsimp only
      rw [hk, ite_eq_left h]
      simp only [g,eval_comp,eval_add,eval_X,eval_C,Nat.cast_add,Pi.zero_apply,add_zero]
  · refine ⟨0, by simp, ?_⟩
    intro v
    dsimp only
    rw [hk,ite_eq_right h]
    simp

lemma bit_of_orth {L d q : ℕ} {F : ℕ → ℕ → ℝ}
    (hf : ∀ f ∈ T d q, quad L (fun x y => F x y * f x y) = 0) : Bits L d F := by
  intro A B hab u v
  have hm : cyl A B u v ∈ W d := by
    unfold W
    apply Submodule.subset_span
    exact ⟨A,B,hab,u,v,rfl⟩
  have h := hf _ (w_mem q hm)
  simpa only [cyl,mul_ite,mul_one,mul_zero] using h

lemma mom_of_orth {L d q : ℕ} {F : ℕ → ℕ → ℝ}
    (hf : ∀ f ∈ T d q, quad L (fun x y => F x y * f x y) = 0) : Moments L q F := by
  intro k p hp
  have h := hf _ (mom_mem d k p hp)
  simpa only [mul_ite,mul_zero] using h


lemma tr_error {L : ℕ} {R : ℕ → ℕ → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x < L, ∀ y < L, |R x y| ≤ δ) : tr L R ≤ (L:ℝ)^2 * δ := by
  calc
    _ ≤ ∑ _x ∈ range L, ∑ _y ∈ range L, δ := by
      unfold tr quad
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      dsimp only
      split
      · exact (le_abs_self _).trans (h x (mem_range.mp hx) y (mem_range.mp hy))
      · exact hd
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

lemma tr_sub (L : ℕ) (E R : ℕ → ℕ → ℝ) :
    tr L (fun x y => (E x y - R x y) / 2) = (tr L E - tr L R) / 2 := by
  simp only [tr,quad,← Finset.sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp

lemma quad_sub (L : ℕ) (E R f : ℕ → ℕ → ℝ)
    (he : quad L (fun x y => R x y * f x y) = quad L (fun x y => E x y * f x y)) :
    quad L (fun x y => (E x y - R x y) / 2 * f x y) = 0 := by
  unfold quad at he
  simp only [quad,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib,
    he,sub_self,zero_div]

end TestAux
open TestAux

theorem repaired (d q L : ℕ) (hL : 0 < L) (E : ℕ → ℕ → ℝ)
    (hE : ∀ x < L, ∀ y < L, |E x y| ≤ 1)
    (htri : 8*(L:ℝ)^2/(2:ℝ)^d ≤ tr L E)
    (hb : ∀ f ∈ T d q, ∀ ε : ℝ, 0 ≤ ε → (∀ x < L, ∀ y < L, |f x y| ≤ ε) →
      |quad L (fun x y => E x y * f x y)| ≤ (1/(2:ℝ)^d)*ε) :
    ∃ F, Inner L d q F := by
  have hd : 0 ≤ 1/(2:ℝ)^d := by positivity
  have hd' : 1/(2:ℝ)^d ≤ 1 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  obtain ⟨R,hR,hpair⟩ := repair (T d q) L E _ hd hb
  let F := fun x y => (E x y - R x y)/2
  have hf : ∀ f ∈ T d q, quad L (fun x y => F x y * f x y) = 0 :=
    fun f h => quad_sub L E R f (hpair f h)
  refine ⟨F,?_,bit_of_orth hf,mom_of_orth hf,?_⟩
  · intro x hx y hy
    dsimp only [F]
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have h1 := (abs_sub _ _).trans (add_le_add (hE x hx y hy) ((hR x hx y hy).trans hd'))
    linarith
  · dsimp only [F]
    rw [tr_sub]
    have he := tr_error hd hR
    have hp : 0 < (L:ℝ)^2/(2:ℝ)^d := by positivity
    rw [mul_div_assoc] at htri
    rw [← mul_div_assoc, mul_one] at he
    linarith

end X10
