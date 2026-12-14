import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

namespace ProbeSieve

private theorem factor_frame {A B C D : ℕ} (hA : 0 < A) (he : A*B = C*D) :
    ∃ u v g h : ℕ, A = g*u ∧ B = h*v ∧ C = g*v ∧ D = h*u := by
  obtain ⟨u,v,hcop,h₁,h₂⟩ := Nat.exists_coprime A C
  let g := A.gcd C
  have hg : 0 < g := Nat.gcd_pos_of_pos_left C hA
  have e₁ : A = g*u := h₁.trans (mul_comm _ _)
  have e₂ : C = g*v := h₂.trans (mul_comm _ _)
  have hu : 0 < u := Nat.pos_of_mul_pos_left (e₁ ▸ hA : 0 < g*u)
  have e : u*B = v*D := by
    apply Nat.mul_left_cancel hg
    rw [← mul_assoc, ← mul_assoc, ← e₁, ← e₂, he]
  obtain ⟨h,hh⟩ := hcop.dvd_of_dvd_mul_left (show u ∣ v*D by rw [← e]; exact dvd_mul_right _ _)
  refine ⟨u,v,g,h,e₁,?_,e₂,hh.trans (mul_comm _ _)⟩
  apply Nat.mul_left_cancel hu
  rw [e,hh]
  ac_rfl

private theorem opposite_sq {N a b : ℕ} (hab : a*b < N) (hb : N < b^2) : a^2 ≤ N := by
  have h : a ≤ b := by
    by_contra! e
    exact (not_lt_of_ge (Nat.mul_le_mul_right b e.le)) (by simpa only [sq] using hab.trans hb)
  rw [sq]
  exact (Nat.mul_le_mul_left a h).trans hab.le

private theorem width_of_mul {N g u : ℕ} (hu : 0 < u) (h : g*u < N) : g < Width N u :=
  Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).2 h.le)

theorem normalize {N A B C D : ℕ} (ha : A < N) (hb : B < N) (hc : C < N) (hd : D < N)
    (he : A*B = C*D) (hr : Regular ((A,B),(C,D))) :
    ∃ u v h g : ℕ, ValidBase N u v h ∧ g < Width N u ∧ ((A,B),(C,D)) ∈ forms u v h g := by
  obtain ⟨hA,hB,hAC,hAD⟩ : 0 < A ∧ 0 < B ∧ A ≠ C ∧ A ≠ D := hr
  obtain ⟨u,v,g,h,rfl,rfl,rfl,rfl⟩ := factor_frame hA he
  have hg := Nat.pos_of_mul_pos_right hA
  have hh := Nat.pos_of_mul_pos_right hB
  have hu := Nat.pos_of_mul_pos_left hA
  have hv := Nat.pos_of_mul_pos_left hB
  have huv : u ≠ v := fun e => hAC (congrArg (g * ·) e)
  have hgh : g ≠ h := fun e => hAD (congrArg (· * u) e)
  by_cases hs : u^2 ≤ N ∧ v^2 ≤ N
  · rcases lt_or_gt_of_ne huv with e | e
    · refine ⟨v,u,h,g,⟨hu,e,hs.2,hh,hb⟩,width_of_mul hv hc,?_⟩
      simp [forms]
    · refine ⟨u,v,h,g,⟨hv,e,hs.1,hh,hd⟩,width_of_mul hu ha,?_⟩
      simp [forms]
  have hsmall : g^2 ≤ N ∧ h^2 ≤ N := by
    by_cases s : u^2 ≤ N
    · have e : N < v^2 := lt_of_not_ge (fun f => hs ⟨s,f⟩)
      exact ⟨opposite_sq hc e, opposite_sq hb e⟩
    · exact ⟨opposite_sq ha (lt_of_not_ge s), opposite_sq hd (lt_of_not_ge s)⟩
  rcases lt_or_gt_of_ne hgh with e | e
  · refine ⟨h,g,v,u,⟨hg,e,hsmall.2,hv,by rwa [mul_comm]⟩,
      width_of_mul hh (by rwa [mul_comm]),?_⟩
    rw [mul_comm g u,mul_comm h v,mul_comm g v,mul_comm h u]
    simp [forms]
  · refine ⟨g,h,v,u,⟨hh,e,hsmall.1,hv,by rwa [mul_comm]⟩,
      width_of_mul hg (by rwa [mul_comm]),?_⟩
    rw [mul_comm g u,mul_comm h v,mul_comm g v,mul_comm h u]
    simp [forms]

end ProbeSieve
