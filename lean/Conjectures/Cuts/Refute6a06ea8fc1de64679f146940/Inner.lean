import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Geom
namespace GU
open Finset

private theorem phase_add (x y : ℝ) : e x * e y = e (x+y) := by
  unfold e
  rw [← Complex.exp_add,Complex.ofReal_add,mul_add]

private theorem phase_star (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def,← Complex.exp_conj]
  simp [show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]

private theorem phase_char {p : ℕ} [Fact p.Prime] (b x : ZMod p) :
    (ZMod.stdAddChar (-(b*x)) : ℂ) = e (-(b.val:ℝ) * x.val / p) := by
  have eq : (↑(-((b.val:ℤ) * x.val)) : ZMod p) = -(b*x) := by simp
  rw [← eq,ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

private theorem phase_prod {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : 2 ≤ m)
    (h b x : ZMod p) (H : ℤ) (hx : x.val < p/4) (hy : (x+h).val < p/4)
    (hh : ((x+h).val : ℤ) = x.val + H) :
    atom m (x+h) * star (atom m x) * ZMod.stdAddChar (-(b*x)) =
    e ((H:ℝ)^2 / (2*(m:ℝ)*p)) * e ((((H:ℝ)/m - b.val)/p)*(x.val:ℝ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have eq : ((x+h).val:ℝ) = x.val + (H:ℝ) := by exact_mod_cast hh
  simp only [atom,hx,hy,ite_true,phase_star,phase_char,phase_add,eq]
  congr 1
  field_simp
  ring

theorem inner_bound {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : 2 ≤ m) (h b : ZMod p)
    (far : ∀ H : ℤ, (H : ZMod p) = h → |H| ≤ (p : ℤ) →
      ∀ k : ℤ, (m:ℝ)/p ≤ |(((H:ℝ)/m - b.val)/p) - k|) :
    ‖inner m h b‖ ≤ (p : ℝ)/m := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hv := h.val_lt
  let U := univ.filter fun x : ZMod p => x.val < p/4 ∧ (x+h).val < p/4
  have supp : inner m h b =
      ∑ x ∈ U, atom m (x+h) * star (atom m x) * ZMod.stdAddChar (-(b*x)) := by
    unfold inner
    symm
    apply sum_subset (filter_subset _ _)
    intro x _ hn
    simp only [mem_filter,mem_univ,true_and,not_and] at hn
    by_cases hx : x.val < p/4
    · simp [atom,hn hx]
    · simp [atom,hx]
  suffices ∃ (H : ℤ) (a d : ℕ), (H : ZMod p) = h ∧ |H| ≤ (p:ℤ) ∧ d ≤ p ∧
      (∀ x : ZMod p, x ∈ U ↔ x.val ∈ Ico a d) ∧
      ∀ x ∈ U, ((x+h).val:ℤ) = x.val + H by
    obtain ⟨H,a,d,hh,hl,hd,memU,shift⟩ := this
    let w := ((H:ℝ)/m - b.val)/p
    have e1 : inner m h b = e ((H:ℝ)^2 / (2*(m:ℝ)*p)) *
        ∑ j ∈ Ico a d, e (w * (j:ℝ)) := by
      rw [supp,mul_sum]
      apply sum_bij (fun x _ => x.val)
      · exact fun x hx => (memU x).mp hx
      · exact fun _ _ _ _ he => ZMod.val_injective p he
      · intro j hj
        have hjp : j < p := (mem_Ico.mp hj).2.trans_le hd
        exact ⟨j,(memU _).mpr (by rwa [ZMod.val_natCast_of_lt hjp]),ZMod.val_natCast_of_lt hjp⟩
      · intro x hx
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
        exact phase_prod m hm h b x H h1 h2 (shift x hx)
    have en (t : ℝ) : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
    rw [e1,norm_mul,en,one_mul]
    simpa only [one_div,inv_div] using geom w a d ((m:ℝ)/p) (by positivity) (far H hh hl)
  by_cases sm : h.val < p/4
  · refine ⟨h.val,0,p/4-h.val,by simp,by rw [abs_of_nonneg (by positivity)]; omega,by omega,?_,?_⟩
    · intro x
      simp only [U,mem_filter,mem_univ,true_and,mem_Ico]
      by_cases hx : x.val < p/4
      · rw [ZMod.val_add_of_lt (show x.val + h.val < p by omega)]
        omega
      · omega
    · intro x hx
      have := (mem_filter.mp hx).2.1
      rw [ZMod.val_add_of_lt (show x.val + h.val < p by omega)]
      omega
  · refine ⟨(h.val:ℤ)-p,p-h.val,p/4,by simp,by rw [abs_of_nonpos (by omega)]; omega,by omega,?_,?_⟩
    · intro x
      simp only [U,mem_filter,mem_univ,true_and,mem_Ico]
      by_cases h1 : p ≤ x.val + h.val
      · rw [ZMod.val_add_of_le h1]
        omega
      · rw [ZMod.val_add_of_lt (lt_of_not_ge h1)]
        omega
    · intro x hx
      have h1 := (mem_filter.mp hx).2.2
      by_cases h2 : p ≤ x.val + h.val
      · rw [ZMod.val_add_of_le h2]
        omega
      · rw [ZMod.val_add_of_lt (lt_of_not_ge h2)] at h1
        omega
end GU
