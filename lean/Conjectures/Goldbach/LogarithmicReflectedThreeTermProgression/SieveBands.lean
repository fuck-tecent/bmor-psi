import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Harmonic

/-! Capped endpoints and reciprocal prime densities for the sieve bands. -/

noncomputable section
namespace ShortAP.Sieve
open Finset

def slope (j : ℕ) : ℝ := 1 / 2^(60+j)
def rad (X j : ℕ) : ℝ := (X:ℝ) ^ slope j
def edge (X D j : ℕ) : ℕ := max D ⌊rad X j⌋₊
def ps (X D j : ℕ) : Finset ℕ :=
  (edge X D j).primesLE \ (edge X D (j+1)).primesLE
def dens (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - 1 / (p:ℝ))
def cost (z : ℕ) : ℝ := (primorial z : ℝ) / (primorial z).totient

variable {X D j z : ℕ}

theorem rad_nn (X j : ℕ) : 0 ≤ rad X j := Real.rpow_nonneg (by positivity) _

theorem rad_pow (X j : ℕ) : rad X j ^ (2^(60+j) : ℕ) = X := by
  rw [rad, ← Real.rpow_mul_natCast (by positivity)]
  simp [slope]

theorem rad_sq (X j : ℕ) : (rad X (j+1)) ^ 2 = rad X j := by
  rw [rad, ← Real.rpow_mul_natCast (by positivity),rad]
  congr 1
  rw [slope, slope, ← Nat.add_assoc, pow_succ]
  push_cast
  ring

theorem rad_ge (hx : 1 ≤ X) (j : ℕ) : 1 ≤ rad X j := by
  exact Real.one_le_rpow (by exact_mod_cast hx) (by unfold slope; positivity)

theorem edge_ge (X D j : ℕ) : D ≤ edge X D j := le_max_left _ _

theorem edge_mono (hx : 1 ≤ X) (D : ℕ) : Antitone (edge X D) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold edge
  apply max_le_max le_rfl
  apply Nat.floor_mono
  rw [← rad_sq X n]
  exact le_self_pow₀ (rad_ge hx _) (by decide)

theorem edge_end (X : ℕ) (hD : 2 ≤ D) : edge X D X = D := by
  have hb : X < 2^(2^(60+X)) := (show X < 2^X from Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (by
      exact le_trans (by omega : X ≤ 60+X) Nat.lt_two_pow_self.le))
  have hr : rad X X < 2 := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn (2^(60+X))
    rw [rad_pow X X] at hp
    exact hb.not_ge (by exact_mod_cast hp)
  have h : ⌊rad X X⌋₊ < 2 := (Nat.floor_lt (rad_nn X X)).mpr (by simpa using hr)
  exact max_eq_left (h.le.trans hD)

theorem rad_le_edge_sq (X : ℕ) (hD : 2 ≤ D) (j : ℕ) :
    rad X j ≤ (edge X D j : ℝ)^2 := by
  have h : 2 ≤ (edge X D j:ℝ) := by exact_mod_cast hD.trans (edge_ge X D j)
  have hf : (⌊rad X j⌋₊ : ℝ) ≤ edge X D j := by
    exact_mod_cast (le_max_right D ⌊rad X j⌋₊)
  nlinarith [Nat.lt_floor_add_one (rad X j)]

theorem edge_four (X : ℕ) (hD : 2 ≤ D) (j : ℕ) :
    edge X D j ≤ edge X D (j+1)^4 := by
  apply max_le
  · exact (edge_ge X D _).trans (Nat.le_self_pow (by decide) _)
  · have hr := rad_le_edge_sq X hD (j+1)
    have h := pow_le_pow_left₀ (rad_nn X (j+1)) hr 2
    rw [rad_sq,← pow_mul] at h
    exact_mod_cast (Nat.floor_le (rad_nn X j)).trans h

theorem mem_ps {p : ℕ} : p ∈ ps X D j ↔
    p.Prime ∧ edge X D (j+1) < p ∧ p ≤ edge X D j := by
  simp only [ps,mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp,h⟩,hl⟩
    exact ⟨h,lt_of_not_ge fun h' => hl ⟨h',h⟩,hp⟩
  · rintro ⟨h,hl,hp⟩
    exact ⟨⟨hp,h⟩,fun h' => hl.not_ge h'.1⟩

theorem ps_prime (X D j : ℕ) : ∀ p ∈ ps X D j, Nat.Prime p :=
  fun _ hp => (mem_ps.mp hp).1

theorem ps_lower {p : ℕ} (h : p ∈ ps X D j) : rad X (j+1) < p :=
  (Nat.floor_lt (rad_nn X (j+1))).mp
    (lt_of_le_of_lt (le_max_right _ _) (mem_ps.mp h).2.1)

theorem ps_upper {p : ℕ} (h : p ∈ ps X D j) : (p:ℝ) ≤ rad X j := by
  obtain ⟨_,hl,hu⟩ := mem_ps.mp h
  have hp := (le_max_iff.mp hu).resolve_left ((edge_ge X D _).trans_lt hl).not_ge
  exact (Nat.le_floor_iff (rad_nn X j)).mp hp

theorem ps_disjoint (hx : 1 ≤ X) (D : ℕ) {i j : ℕ} (h : i < j) :
    Disjoint (ps X D i) (ps X D j) :=
  disjoint_left.mpr fun _ hi hj =>
    (mem_ps.mp hi).2.1.not_ge ((mem_ps.mp hj).2.2.trans (edge_mono hx D h))

private theorem prim_sum (hz : 2 ≤ z) : FixedCluster.A (primorial z) z = 1 := by
  have h : (Icc 1 z).filter (fun n => Squarefree n ∧ n.Coprime (primorial z)) = {1} := by
    ext n
    simp only [mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨hn,hnz⟩,_,hc⟩
      by_contra hn'
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn'
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd
        (hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd hn hd).trans hnz)) hc
    · rintro rfl
      exact ⟨⟨le_rfl,by omega⟩,squarefree_one,Nat.coprime_one_left _⟩
  simp [FixedCluster.A,h]

theorem cost_one (z : ℕ) : 1 ≤ cost z := by
  have h := Nat.totient_pos.mpr (primorial_pos z)
  rw [cost,one_le_div (by positivity)]
  exact_mod_cast Nat.totient_le _

theorem cost_pos (z : ℕ) : 0 < cost z := zero_lt_one.trans_le (cost_one z)

theorem cost_bounds (hz : 2 ≤ z) :
    Real.log (z:ℝ) ≤ cost z ∧ cost z ≤ 20*Real.log (z:ℝ) := by
  have hp := primorial_pos z
  have ht := Nat.totient_pos.mpr hp
  have h₁ := FixedCluster.A_lower hp (show 1 ≤ z by omega)
  have h₂ := FixedCluster.A_upper_explicit hp hz (by
    rw [primeFactors_primorial]
    exact fun p h => Nat.le_of_mem_primesLE h)
  rw [prim_sum hz] at h₁ h₂
  unfold cost
  field_simp at h₁ h₂ ⊢
  constructor <;> nlinarith

theorem dens_mul_cost (z : ℕ) : dens z.primesLE * cost z = 1 := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (primorial z))
  rw [primeFactors_primorial] at h
  have hp := primorial_pos z
  have ht := Nat.totient_pos.mpr hp
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv] at h
  unfold dens cost
  simp only [one_div]
  rw [← mul_div_assoc,mul_comm,← h,div_self (by positivity)]

theorem ps_cost (hx : 1 ≤ X) (D j : ℕ) :
    dens (ps X D j) * cost (edge X D j) = cost (edge X D (j+1)) := by
  have hs : (edge X D (j+1)).primesLE ⊆ (edge X D j).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans
      (edge_mono hx D (Nat.le_succ j)),Nat.prime_of_mem_primesLE hp⟩
  have h : dens (ps X D j) * dens (edge X D (j+1)).primesLE = dens (edge X D j).primesLE :=
    prod_sdiff hs
  have eq : dens (edge X D (j+1)).primesLE ≠ 0 := by
    intro he
    simpa [he] using dens_mul_cost (edge X D (j+1))
  apply mul_left_cancel₀ eq
  rw [← mul_assoc,mul_comm (dens (edge X D (j+1)).primesLE),h,dens_mul_cost,dens_mul_cost]

theorem ps_dens (hx : 1 ≤ X) (hD : 2 ≤ D) (j : ℕ) : 1/80 ≤ dens (ps X D j) := by
  have h0 := hD.trans (edge_ge X D j)
  have h1 := hD.trans (edge_ge X D (j+1))
  have hz : 0 < (edge X D j : ℝ) := by exact_mod_cast (show 0 < edge X D j by omega)
  have hl := Real.log_le_log hz
    (by exact_mod_cast edge_four X hD j : (edge X D j:ℝ) ≤ (edge X D (j+1):ℝ)^4)
  rw [Real.log_pow] at hl
  norm_num at hl
  apply (mul_le_mul_iff_left₀ (cost_pos (edge X D j))).mp
  rw [ps_cost hx D j]
  linarith [(cost_bounds h0).2,(cost_bounds h1).1]

end ShortAP.Sieve
