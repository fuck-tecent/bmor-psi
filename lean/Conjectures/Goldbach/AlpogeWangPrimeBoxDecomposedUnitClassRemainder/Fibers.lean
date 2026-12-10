import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Ranks
import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Window

open Finset
open scoped Classical
noncomputable section
namespace BoxClasses
variable {k : ℕ}

def slice (p : Fin k → ℕ) (X Z l u : ℕ) :=
  (primes X Z).filter (fun a => StrictMono (append p a) ∧ mult p*a ∈ Ioc l u)

def chamber (p : Fin k → ℕ) (X Z l u : ℕ) (W : Walls k) (j : ℕ) :=
  (slice p X Z l u).filter (fun a => rank p W a = j)

lemma endpoints {p : Fin k → ℕ} {X Z l u : ℕ} {W : Walls k} {j : ℕ}
    (h : (chamber p X Z l u W j).Nonempty) :
    ∃ a b : ℕ, a ∈ chamber p X Z l u W j ∧ b ∈ chamber p X Z l u W j ∧ a ≤ b ∧
      chamber p X Z l u W j = (Icc a b).filter Nat.Prime := by
  let S := chamber p X Z l u W j
  let a := S.min' h
  let b := S.max' h
  have ha : a ∈ S := min'_mem S h
  have hb : b ∈ S := max'_mem S h
  have amin (n : ℕ) (hn : n ∈ S) : a ≤ n := min'_le _ n hn
  have bmax (n : ℕ) (hn : n ∈ S) : n ≤ b := le_max' _ n hn
  refine ⟨a, b, ha, hb, amin b hb, ?_⟩
  ext n
  constructor
  · intro hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨amin n hn, bmax n hn⟩,
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).2⟩
  · intro hn
    obtain ⟨han,hnb⟩ := mem_Icc.mp (mem_filter.mp hn).1
    obtain ⟨ha',ra⟩ := mem_filter.mp ha
    obtain ⟨hb',rb⟩ := mem_filter.mp hb
    obtain ⟨pa,sa,wa⟩ := mem_filter.mp ha'
    obtain ⟨pb,_,wb⟩ := mem_filter.mp hb'
    have hpa := mem_filter.mp pa
    have hpb := mem_filter.mp pb
    have hpr := (mem_filter.mp hn).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hpa.1).1.trans han, hnb.trans (mem_Icc.mp hpb.1).2⟩, hpr⟩,
      mono_append sa han, mem_Ioc.mpr ⟨(mem_Ioc.mp wa).1.trans_le (Nat.mul_le_mul_left _ han),
        (Nat.mul_le_mul_left _ hnb).trans (mem_Ioc.mp wb).2⟩⟩, ?_⟩
    exact le_antisymm ((rank_mono p W hpr.pos hnb).trans_eq rb)
      (ra.symm.trans_le (rank_mono p W hpa.2.pos han))

variable {X Z l u q : ℕ} [NeZero q] {C t M : ℝ} {W : Walls k}
  {score : (Fin (k+1) → ℝ) → ℝ} {p : Fin k → ℕ}

lemma chamber_bound (hC : 0 < C) (hs : shortBound C)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 2 ≤ X) (hq : q ≤ X) (hl : X ≤ 4*l) (hu : u ≤ X)
    (ht : 0 < t) (hz : (X:ℝ)^t ≤ Z) (hM : 0 ≤ M)
    (hscore : ∀ x ∈ ordered (k+1) t, |score x| ≤ M)
    (hconst : ∀ x ∈ ordered (k+1) t, ∀ y ∈ ordered (k+1) t, same (k+1) W x y → score x = score y)
    (hp : p ∈ box k (primes X Z)) (j : ℕ) :
    ‖∑ n ∈ chamber p X Z l u W j,
      χ ((mult p*n : ℕ) : ZMod q) * (score (coord p n):ℂ)‖ ≤
        M*(1+2*C)*Real.sqrt ((X:ℝ)/mult p)*(logs X)^3 := by
  have hlogs := logs_ge (show 1 ≤ X by omega)
  by_cases h : (chamber p X Z l u W j).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, norm_zero]
    positivity
  obtain ⟨a,b,ha,hb,hab,he⟩ := endpoints h
  have hp' := mult_pos hp
  have mem (n : ℕ) (hn : n ∈ chamber p X Z l u W j) :
      coord p n ∈ ordered (k+1) t := by
    obtain ⟨hn',hn''⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact in_order hp hn' (by exact_mod_cast (show 1 < X by omega)) ht hz hn''.1
      ((mem_Ioc.mp hn''.2).2.trans hu)
  obtain ⟨pa,_,wa⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨pb,_,wb⟩ := mem_filter.mp (mem_filter.mp hb).1
  have ha' := (mem_filter.mp pa).2
  have hbx := (mem_Icc.mp (mem_filter.mp pb).1).2
  have hma := (mem_Ioc.mp wa).1
  have hmb := (mem_Ioc.mp wb).2.trans hu
  have hba : b ≤ 4*a := by
    apply le_of_mul_le_mul_left _ hp'
    calc
      mult p*b ≤ X := hmb
      _ ≤ 4*l := hl
      _ ≤ 4*(mult p*a) := Nat.mul_le_mul_left _ hma.le
      _ = _ := by ring
  have hd : (b:ℝ) ≤ (X:ℝ)/mult p := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < mult p)).mpr
    rw [mul_comm]
    exact_mod_cast hmb
  have hex :
      (∑ n ∈ chamber p X Z l u W j,
        χ ((mult p*n:ℕ):ZMod q)*(score (coord p n):ℂ)) =
        χ (mult p:ZMod q) * (∑ n ∈ chamber p X Z l u W j, χ (n:ZMod q)) *
          (score (coord p a):ℂ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl ?_
    intro n hn
    have han := (mem_Icc.mp (mem_filter.mp (he ▸ hn : n ∈ (Icc a b).filter Nat.Prime)).1).1
    have hr := (mem_filter.mp ha).2.trans (mem_filter.mp hn).2.symm
    have hv := hconst _ (mem a ha) _ (mem n hn) (rank_same hp' ha'.two_le han hr)
    rw [Nat.cast_mul, map_mul, hv]
  rw [hex, he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (mul_le_mul (mul_le_mul (χ.norm_le_one _)
    (prime_span hC hs χ hχ hX hq ha' hab hba hbx hd) (norm_nonneg _) zero_le_one)
    (hscore _ (mem a ha)) (abs_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma slice_bound (hC : 0 < C) (hs : shortBound C)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 2 ≤ X) (hq : q ≤ X) (hl : X ≤ 4*l) (hu : u ≤ X)
    (ht : 0 < t) (hz : (X:ℝ)^t ≤ Z) (hM : 0 ≤ M)
    (hscore : ∀ x ∈ ordered (k+1) t, |score x| ≤ M)
    (hconst : ∀ x ∈ ordered (k+1) t, ∀ y ∈ ordered (k+1) t, same (k+1) W x y → score x = score y)
    (hp : p ∈ box k (primes X Z)) :
    ‖∑ n ∈ slice p X Z l u, χ ((mult p*n:ℕ):ZMod q)*(score (coord p n):ℂ)‖ ≤
      (((2*(W.card:ℝ)+1)*M*(1+2*C)*(logs X)^3)*Real.sqrt ((X:ℝ)/mult p)) := by
  have hw : ∀ n ∈ slice p X Z l u, rank p W n ∈ range (2*W.card+1) :=
    fun n _ => mem_range.mpr (Nat.lt_succ_of_le (rank_le _ _ _))
  rw [← sum_fiberwise_of_maps_to hw]
  refine (norm_sum_le_of_le _ (fun j _ =>
    chamber_bound hC hs χ hχ hX hq hl hu ht hz hM hscore hconst hp j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_range]
  push_cast
  exact le_of_eq (by ring)

end BoxClasses
end
