import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellBounds

open Set Filter
noncomputable section
namespace Shift18

private theorem lattice_count {I : Type} [Fintype I] [DecidableEq I] {N : ℕ}
    {Q R : ℝ} (hr : 1 ≤ R) (hQ : 5 ≤ Q) (hQI : 8*(Fintype.card I : ℝ) ≤ Q)
    (S : Finset ℝ) (hs : (N:ℝ) ≤ S.card*Q^2) (hn : 0 < (N:ℝ))
    (f : ℝ → I × ℕ) (hf : ∀ s ∈ S, ((f s).2:ℝ) ≤ 6*R) :
    ∃ p : I × ℕ, (N:ℝ) ≤ ((S.filter fun s => f s = p).card:ℝ)*(Q^2*R*Q^2) := by
  classical
  have hp : 0 < Q := by linarith
  have hr0 : 0 < R := by linarith
  let t := (Finset.univ : Finset I) ×ˢ Finset.range (⌊6 * R⌋₊+1)
  have ht (s : ℝ) (hs : s ∈ S) : f s ∈ t :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (Nat.le_floor (hf s hs)))⟩
  have ht' : (t.card:ℝ) < (Q^2*R) := by
    have h₁ := Nat.floor_le (show 0 ≤ 6*R by positivity)
    have h₂ : (↑⌊6 * R⌋₊ : ℝ)+1 ≤ 7*R := by
      linarith
    simp only [t, Finset.card_product,Finset.card_univ,Finset.card_range]
    push_cast
    calc
      _ ≤ (Q/8)*(7*R) := mul_le_mul (by linarith) h₂ (by positivity) (by positivity)
      _ < (Q^2*R) := by
        linarith only [mul_lt_mul_of_pos_right (show Q/8*7 < Q^2 by nlinarith)
          hr0]
  have hi : t.card • (N/(Q^2*R*Q^2) : ℝ) < ∑ _s ∈ S, (1 : ℝ) := by
    rw [nsmul_eq_mul, Finset.sum_const,nsmul_eq_mul,mul_one]
    calc
      _ < (Q^2*R) * ((N:ℝ)/(Q^2*R*Q^2)) := mul_lt_mul_of_pos_right ht' (by positivity)
      _ = (N:ℝ)/Q^2 := by field_simp
      _ ≤ S.card := (div_le_iff₀ (by positivity)).mpr hs
  obtain ⟨p,_,h⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum ht hi
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact ⟨p, (div_le_iff₀ (by positivity)).mp h.le⟩

private theorem lattice_aux (I : Type) [Fintype I] (N : ℕ)
    (Q R : ℝ) (hQ : 5 ≤ Q) (hQI : 8*(Fintype.card I : ℝ) ≤ Q)
    (hr : 1 ≤ R) (hN : 100 ≤ (N:ℝ)) (hQN : Q ≤ N)
    (S : Finset ℝ) (hs : (N:ℝ) ≤ S.card*Q^2)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3*Q ≤ |s-t|)
    (i : ℝ → I) (y : ℝ → ℝ)
    (hy : ∀ s ∈ S, (N:ℝ) ≤ s ∧ s ≤ 2*N ∧ y s ∈ Icc s (s+Q)) :
    ∃ (T : Finset ℕ) (r : ℝ) (i₀ : I), (N:ℝ) ≤ T.card*(Q^2*R*Q^2) ∧
      ∀ j ∈ T, 5 ≤ j ∧ (j:ℝ) ≤ N ∧
        ∃ s ∈ S, i s = i₀ ∧ |r+(j:ℝ)*a-y s| ≤ 1/R := by
  classical
  have hn : 0 < (N:ℝ) := by linarith
  have hr0 : 0 < R := by linarith
  let J (s : ℝ) := ⌊y s / a⌋₊
  let Z (s : ℝ) := y s - (J s:ℝ)*a
  let f (s : ℝ) := (i s, ⌊Z s*R⌋₊)
  have hz (s : ℝ) (h : s ∈ S) : 0 ≤ Z s ∧ Z s ≤ 6 := by
    obtain ⟨h₁,_,h₃,h₄⟩ := hy s h
    have h₀ := Nat.floor_le (div_nonneg (show 0 ≤ y s by linarith) a_pos.le)
    have h₅ := (div_lt_iff₀ a_pos).mp (Nat.lt_floor_add_one (y s/a))
    unfold Z J
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ a_pos).mp h₀), by linarith [a_bounds.2]⟩
  have hf (s : ℝ) (h : s ∈ S) : ((f s).2:ℝ) ≤ 6*R :=
    (Nat.floor_le (mul_nonneg (hz s h).1 hr0.le)).trans
      (mul_le_mul_of_nonneg_right (hz s h).2 hr0.le)
  obtain ⟨p,hp⟩ := lattice_count hr hQ hQI S hs hn f hf
  let A := S.filter fun s => f s = p
  have hinj : Set.InjOn J A := by
    intro s hs t ht he
    have hs' := (Finset.mem_filter.mp hs).1
    have ht' := (Finset.mem_filter.mp ht).1
    by_contra hst
    have h := hsep s hs' t ht' hst
    have h₀ := hz s hs'
    have h₁ := hz t ht'
    unfold Z at h₀ h₁
    rw [he] at h₀
    obtain ⟨_,_,hs₁,hs₂⟩ := hy s hs'
    obtain ⟨_,_,ht₁,ht₂⟩ := hy t ht'
    exact (not_lt.mpr h) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  refine ⟨A.image J, (p.2:ℝ)/R, p.1, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact hp
  intro j hj
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hs',he⟩ := Finset.mem_filter.mp hs
  obtain ⟨hs₀,hs₁,hs₂,hs₃⟩ := hy s hs'
  have hp' := hz s hs'
  have hq := hp'
  unfold Z at hq
  refine ⟨?_, ?_, s, hs', congrArg Prod.fst he, ?_⟩
  · have hja : 5*a ≤ (J s:ℝ)*a := by linarith [a_bounds.2]
    exact_mod_cast (le_of_mul_le_mul_right hja a_pos)
  · have hja : (J s:ℝ)*a ≤ N*a := by nlinarith [a_bounds.1]
    exact le_of_mul_le_mul_right hja a_pos
  · have h₁ := Nat.floor_le (mul_nonneg hp'.1 hr0.le)
    have h₂ := Nat.lt_floor_add_one (Z s * R)
    have he' : ⌊Z s*R⌋₊ = p.2 := congrArg Prod.snd he
    rw [he'] at h₁ h₂
    unfold Z at h₁ h₂
    rw [abs_le]
    constructor <;> field_simp <;> linarith

theorem lattice (I : Type) [Fintype I] :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℝ, (N:ℝ) ≤ S.card*q N^2 →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3*q N ≤ |s-t|) →
      ∀ (i : ℝ → I) (y : ℝ → ℝ),
      (∀ s ∈ S, (N:ℝ) ≤ s ∧ s ≤ 2*N ∧ y s ∈ Icc s (s+q N)) →
      ∃ (T : Finset ℕ) (r : ℝ) (i₀ : I), (N:ℝ) ≤ T.card*q N^94 ∧
        ∀ j ∈ T, 5 ≤ j ∧ (j:ℝ) ≤ N ∧
          ∃ s ∈ S, i s = i₀ ∧ |r+(j:ℝ)*a-y s| ≤ 1/q N^90 := by
  filter_upwards [Shell.q_large.eventually (eventually_ge_atTop 5),
    Shell.q_large.eventually (eventually_ge_atTop (8*(Fintype.card I:ℝ))),
    eventually_ge_atTop 100] with N hq hi hN
  have hn : (100:ℝ) ≤ N := by exact_mod_cast hN
  have ht : 1 ≤ q N := by linarith
  have hl : q N ≤ N :=
    calc
      _ ≤ q N^100 := le_self_pow₀ ht (by decide)
      _ = Real.log N := Shell.q_power hN
      _ ≤ N := by linarith [Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by linarith)]
  rw [show q N^94 = q N^2*q N^90*q N^2 by rw [←pow_add, ←pow_add]]
  exact lattice_aux I N (q N) (q N^90) hq hi (one_le_pow₀ ht) hn hl

end Shift18
