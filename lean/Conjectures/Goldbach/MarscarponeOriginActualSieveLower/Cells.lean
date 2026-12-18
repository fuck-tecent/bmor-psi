import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Dyadic

namespace OriginSieve
open Finset
noncomputable section
abbrev Tri := ℕ × ℕ × ℕ
def prod3 (t : Tri) := t.1*t.2.1*t.2.2
def small (N j : ℕ) := band (z N) (y N-1) j
def large (N j : ℕ) := band (y N) N j
def cell (N : ℕ) (d : Tri) :=
  (small N d.1 ×ˢ (large N d.2.1 ×ˢ large N d.2.2)).filter fun t => t.2.1 ≤ t.2.2
def lo (N T : ℕ) := N - 5*T/4
def hi (N T : ℕ) := N-T-1
def selected (N T : ℕ) (d : Tri) :=
  (cell N d).filter fun t => lo N T ≤ prod3 t ∧ prod3 t ≤ hi N T
def labels (N : ℕ) :=
  let R := range (Nat.log 2 N + 1)
  R ×ˢ (R ×ˢ R)

lemma dyadic_range {l u j p : ℕ} (hp : p ∈ band l u j) :
    2^j ≤ p ∧ p ≤ 2^j * 2 := by
  obtain ⟨⟨_,h⟩,⟨_,h'⟩,_⟩ := show (l ≤ p ∧ 2^j ≤ p) ∧
      (u ≥ p ∧ p ≤ 2^(j+1)-1) ∧ p.Prime by
        simpa [band,max_le_iff,le_min_iff,and_assoc] using hp
  rw [pow_succ] at h'
  omega

lemma cell_size {N : ℕ} {d : Tri}
    (hprod : 2^d.1 * 2^d.2.1 * 2^d.2.2 ≤ N) :
    (cell N d).card ≤ N := by
  have hc (l u j : ℕ) : (band l u j).card ≤ 2^j := by
    have h' := card_band l u j
    unfold r at h'
    rw [Real.mul_self_sqrt (by positivity)] at h'
    exact_mod_cast h'
  unfold cell
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_product,← mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (hc ..) (hc ..)) (hc ..)).trans hprod

lemma size_le {N : ℕ} {d t : Tri} (ht : t ∈ cell N d) :
    2^d.1 * 2^d.2.1 * 2^d.2.2 ≤ prod3 t ∧ prod3 t ≤ (2^d.1 * 2^d.2.1 * 2^d.2.2)*8 := by
  obtain ⟨ha,hbc⟩ := mem_product.mp (mem_filter.mp ht).1
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  obtain ⟨a,a'⟩ := dyadic_range ha
  obtain ⟨b,b'⟩ := dyadic_range hb
  obtain ⟨c,c'⟩ := dyadic_range hc
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul a b) c,
    (Nat.mul_le_mul (Nat.mul_le_mul a' b') c').trans_eq (by ring)⟩

lemma cell_wave {q N : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) (d : Tri)
    (K : ℝ) (hk : 1 ≤ K)
    (hs : ∀ l u j, u ≤ N → ‖∑ p ∈ band l u j, wave s p * χ (p : ZMod q)‖ ≤ K*r j)
    (hprod : 2^d.1 * 2^d.2.1 * 2^d.2.2 ≤ N) :
    ‖∑ t ∈ cell N d, wave s (prod3 t)*χ (prod3 t : ZMod q)‖ ≤ K^3 * Real.sqrt N := by
  let w (p : ℕ) := wave s p * χ (p : ZMod q)
  have hw (p : ℕ) : ‖w p‖ ≤ 1 := by
    unfold w wave
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact DirichletCharacter.norm_le_one _ _
  have he : (∑ t ∈ cell N d, wave s (prod3 t)*χ (prod3 t : ZMod q)) =
      (∑ a ∈ small N d.1, w a) * (∑ b ∈ large N d.2.1, ∑ c ∈ large N d.2.2,
        if b ≤ c then w b*w c else 0) := by
    rw [cell,sum_filter,sum_product,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_product,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have pa := (mem_band.mp ha).2.2.1.pos
    have pb := (mem_band.mp hb).2.2.1.pos
    have pc := (mem_band.mp hc).2.2.1.pos
    simp only [prod3,w,wave_mul s (Nat.mul_pos pa pb) pc,wave_mul s pa pb,
      Nat.cast_mul,map_mul,mul_ite,mul_zero]
    split <;> ring
  rw [he,norm_mul]
  have hk' : 0 ≤ K := by linarith
  have hy : y N - 1 ≤ N := by
    have hN : 1 ≤ N := le_trans (by change 0 < _; positivity) hprod
    have h : (N:ℝ)^(1/3:ℝ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N) (by norm_num : (1/3:ℝ) ≤ 1)
    exact (Nat.sub_le _ _).trans (Nat.ceil_le.mpr h)
  refine (mul_le_mul (hs _ _ _ hy) (tri_bound _ _ _ _ w K hk hw (hs _ _ _ le_rfl) (hs _ _ _ le_rfl))
    (norm_nonneg _) (mul_nonneg hk' (rpos _))).trans ?_
  calc
    _ = K^3 * Real.sqrt (↑(2^d.1 * 2^d.2.1 * 2^d.2.2 : ℕ) : ℝ) := by
      unfold r
      rw [Nat.cast_mul,Nat.cast_mul,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
      ring
    _ ≤ _ := by gcongr
end
end OriginSieve
