import Conjectures.Goldbach.FctCube9.QuadBMod

open NumberField FctCube9.PureCubic

namespace FctCube9.Quad

theorem int_cop_six {x : ℤ} (hx : x % 2=1) (hx' : ¬ (3:ℤ) ∣ x) : IsCoprime x 6 := by
  have h2 : IsCoprime 2 x := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h3 := Int.prime_three.coprime_iff_not_dvd.mpr hx'
  convert (h2.mul_left h3).symm using 1
  norm_num

theorem cop_adj_zero {k v : ℤ} (hc : IsCoprime (2*k) v) (hv : v % 2=1) (hk : ¬ (3:ℤ) ∣ 2*k) :
    IsCoprime (expr (4*k+9*v) (4*k+8*v) (k+2*v)) (adj (4*k+9*v) (4*k+8*v) (k+2*v)) := by
  apply expr_cop_adj (r:=2*k+3*v) (s:=v) (int_cop_six (by omega) (by omega))
    (hc.add_mul_right_left 3) (A-1) (A^2+4*A+4)
  · unfold expr; push_cast
    linear_combination ((k:𝓞 K)+2*v)*A_relation
  · unfold adj expr; push_cast
    linear_combination (A*(-(k:𝓞 K)*v-2*v^2)+2*k^2+3*k*v-2*v^2)*A_relation

theorem cop_adj_one {k v : ℤ} (hc : IsCoprime (2*k) v) (hv : v % 2=1) (hk : ¬ (3:ℤ) ∣ 2*k) :
    IsCoprime (expr (64*k+39*v) (54*k+33*v) (13*k+8*v))
      (adj (64*k+39*v) (54*k+33*v) (13*k+8*v)) := by
  have h3 := Int.prime_three.coprime_iff_not_dvd.mpr hk
  have hrs : IsCoprime (6*k+3*v) (4*k+3*v) := by
    have hp := (h3.symm.mul_right hc).add_mul_right_right 2
    convert hp.add_mul_right_left 1 using 1 <;> ring
  apply expr_cop_adj (int_cop_six (by omega) (by omega)) hrs (3*A^2+4*A-9) (7*A^2+30*A+36)
  · unfold expr; push_cast
    linear_combination (A*(39*k+24*v)+97*k+59*v)*A_relation
  · unfold adj expr; push_cast
    linear_combination (A*(-154*k^2-266*k*v-105*v^2)-282*k^2-531*k*v-219*v^2)*A_relation

theorem B_pair_even {s t u v : ℤ} (h : BPair s t u v) : 2 ∣ u ∧ v % 2=1 := by
  obtain ⟨hc,hp,hu,hs,ht⟩ := h
  have ht' := congrArg (fun j : ℤ => (j:ZMod 2)) ht
  push_cast at ht'
  have hy : ∀ i j l : ZMod 2, i≠j →
    2*l^2=i^3+6*i^2*j+9*i*j^2+6*j^3 → i=0 := by decide
  have hh (b : ℤ) : ((b:ZMod 2).val:ℤ)=b % 2 := by rw [ZMod.val_intCast]; omega
  have hne : (u:ZMod 2)≠v := by
    intro he
    have h1 := hh u
    rw [he] at h1
    have h2 := hh v
    omega
  have hz := hy u v t hne ht'
  have hv := hh u
  rw [hz,ZMod.val_zero] at hv
  omega

theorem B_pair_impossible {s t u v : ℤ} (h : BPair s t u v) : False := by
  obtain ⟨⟨k,rfl⟩,hv⟩ := B_pair_even h
  obtain ⟨hc,_,hk,hs,ht⟩ := h
  have hNt : FctCube9.PureCubic.N (4*k+9*v) (4*k+8*v) (k+2*v)=t^2 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    unfold FctCube9.PureCubic.N
    linear_combination -ht
  have hNs : FctCube9.PureCubic.N (64*k+39*v) (54*k+33*v) (13*k+8*v)=s^2 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    unfold FctCube9.PureCubic.N
    linear_combination -hs
  have ht' := norm_pattern (by omega) (cop_adj_zero hc hv hk) hNt
  have hs' := norm_pattern (by omega) (cop_adj_one hc hv hk) hNs
  omega

theorem branch_B_impossible {s t Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬ (3:ℤ) ∣ s) (hp : s % 2 ≠ t % 2)
    (hy : s^4-6*s^2*t^2-3*t^4=Y^3) (ht3 : ¬ (3:ℤ) ∣ t) : False := by
  obtain ⟨u,v,h⟩ := branch_B hst hs hp hy ht3
  exact B_pair_impossible h




end FctCube9.Quad
