import Conjectures.LonelyRunner.TenOpenFaceCompression.Bad
namespace TFace

lemma linePoint {N g a : ℕ} (hn : 12100<N) (hg : 0<g)
    (φ : ℚ) (U J n R q l : ℤ) (k z : ℕ) (dv : (N:ℤ) ∣ R*a-q)
    (hx : |(φ-n*((U:ℚ)+J*a/N)) + q*((l+(k:ℚ))/N)| ≤ 1/20) :
    bad 1 (φ + ((((-n*J+R*l+R*k+(N:ℤ)*z) % ((N*g:ℕ):ℤ)).toNat:ℕ):ℚ)*
      ((a*g:ℕ):ℚ)/((N*g:ℕ):ℚ)) = 1 := by
  obtain ⟨w,hw⟩ := dv
  let B := -n*J+R*l+R*k+(N:ℤ)*z
  let h := ((N*g:ℕ):ℤ)
  have hh : 0<h := by unfold h; positivity
  have hc : ((B % h).toNat:ℚ) = (B:ℚ) - (N:ℚ)*g*(B/h:ℤ) := by
    have he : ((B % h).toNat:ℤ) = B - (N:ℤ)*g*(B/h) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg B hh.ne'),Int.emod_def]
      simp only [h,Nat.cast_mul]
    exact_mod_cast he
  have hw' : (R:ℚ)*a-q = (N:ℚ)*w := by exact_mod_cast hw
  have e : Int.fract (φ + ((B % h).toNat:ℚ) * ((a*g:ℕ):ℚ)/((N*g:ℕ):ℚ)) =
      Int.fract ((φ-n*((U:ℚ)+J*a/N)) + q*((l+(k:ℚ))/N)) := by
    refine Int.fract_eq_fract.mpr ⟨n*U + w*(l+k) + (z:ℤ)*a - (B/h)*(a*g), ?_⟩
    rw [hc]
    generalize B/h = M
    unfold B
    push_cast
    have hn' : (0:ℚ)<N := by positivity
    field_simp
    linear_combination (l+(k:ℚ))*hw'
  rw [badOne,e,ite_eq_right]
  rw [abs_le] at hx
  unfold Int.fract
  intro hh'
  generalize ⌊(_ : ℚ)⌋ = j at hh'
  rcases le_or_gt 0 j with h|h
  · linarith [show (0:ℚ) ≤ j by exact_mod_cast h]
  · linarith [show (j:ℚ) ≤ -1 by exact_mod_cast (show j ≤ -1 by omega)]

lemma stepNear {N k : ℕ} (hn : 12100<N) (hk : k<N/1000) (t : ℚ) :
    |((⌊(N:ℚ)*(t-1/2000)⌋:ℤ)+(k:ℚ))/N-t| ≤ 1/1700 := by
  have hn' : (12100:ℚ)<N := by exact_mod_cast hn
  have hk' : (k:ℚ)*1000 ≤ N := by exact_mod_cast (show k*1000 ≤ N by omega)
  have hf := Int.floor_le ((N:ℚ)*(t-1/2000))
  have hf' := Int.lt_floor_add_one ((N:ℚ)*(t-1/2000))
  rw [abs_le,le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [Nat.cast_nonneg (α := ℚ) k]
end TFace
