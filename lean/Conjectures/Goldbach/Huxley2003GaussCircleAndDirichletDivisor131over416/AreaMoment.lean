import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.TopBandReduction
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.AuthorJacobi
import Mathlib.Analysis.Real.Pi.Leibniz
import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.AreaMomentBase

/- JacobiBlock -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open JacobiTwoSquaresPort

def chi (d : ℕ) : ℝ := (ZMod.χ₄ d : ℤ)

theorem gauss_mem_nat {p : ℤ × ℤ} {N : ℕ} :
    p ∈ gaussCircleFinset N ↔ p.1 ^ 2 + p.2 ^ 2 ≤ (N:ℤ) := by
  rw [mem_gaussCircleFinset]
  exact_mod_cast (Iff.rfl : p.1 ^ 2 + p.2 ^ 2 ≤ (N:ℤ) ↔ _)

theorem jacobi_summatory (N : ℕ) :
    latticeCount N = 1 + 4 * ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, chi d := by
  classical
  rw [latticeCount_eq]
  unfold gaussCircleCount
  induction N with
  | zero =>
    have h0 : gaussCircleFinset (0:ℕ) = {(0,0)} := by
      ext ⟨i,j⟩
      rw [gauss_mem_nat,Nat.cast_zero,mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨by nlinarith [sq_nonneg j], by nlinarith [sq_nonneg i]⟩
      · rintro ⟨rfl,rfl⟩
        norm_num
    rw [h0]
    simp
  | succ N ih =>
    have he : gaussCircleFinset (↑(N+1:ℕ)) =
        gaussCircleFinset N ∪ repTwoSquaresFinset (N+1) := by
      ext p
      rw [gauss_mem_nat,mem_union,gauss_mem_nat,mem_repTwoSquaresFinset]
      omega
    have hd : Disjoint (gaussCircleFinset N) (repTwoSquaresFinset (N+1)) := by
      rw [disjoint_left]
      intro p hp hq
      rw [gauss_mem_nat] at hp
      rw [mem_repTwoSquaresFinset] at hq
      omega
    have hj : ((repTwoSquaresFinset (N+1)).card:ℝ) =
        4 * ∑ d ∈ (N+1).divisors, chi d := by
      unfold chi
      rw [repTwoSquaresFinset_card]
      exact_mod_cast (repTwoSquares_eq_four_mul_sum_chi4 (Nat.succ_pos N))
    rw [he,card_union_of_disjoint hd,Nat.cast_add,ih,hj,sum_Icc_succ_top (by omega)]
    ring

def region (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)

theorem weighted_region (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d) =
      ∑ p ∈ region N, f p.1 := by
  have hin : ∀ p ∈ region N, p.1 * p.2 ∈ Icc 1 N := by
    rintro ⟨i,j⟩ h
    simp only [region,mem_filter,mem_product,mem_Icc] at h
    exact mem_Icc.mpr ⟨Nat.mul_pos h.1.1.1 h.1.2.1,h.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun p:ℕ×ℕ => p.1*p.2) hin]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
  symm
  refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨i,j⟩ h
    simp only [mem_filter] at h
    exact Nat.mem_divisors.mpr ⟨⟨j,h.2.symm⟩,by omega⟩
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
    change i = k at he
    subst k
    simp only [region,mem_filter,mem_product,mem_Icc] at h h'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left h.1.1.1.1 (h.2.trans h'.2.symm))
  · intro i hi
    have hd := (Nat.mem_divisors.mp hi).1
    have hip := Nat.pos_of_dvd_of_pos hd hn1
    have hin' := Nat.le_of_dvd hn1 hd
    have hprod : i * (n/i) = n := Nat.mul_div_cancel' hd
    refine ⟨(i,n/i),?_,rfl⟩
    simp only [region,mem_filter,mem_product,mem_Icc]
    exact ⟨⟨⟨⟨hip,hin'.trans hnN⟩,Nat.div_pos hin' hip,(Nat.div_le_self n i).trans hnN⟩,
      hprod.le.trans hnN⟩,hprod⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JacobiHyperbola -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem weighted_hyperbola (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d) =
      (∑ i ∈ Icc 1 N.sqrt, (N / i : ℕ) * f i) +
      (∑ i ∈ Icc 1 N.sqrt, ∑ j ∈ Icc 1 (N/i), f j) -
      (N.sqrt:ℝ) * ∑ i ∈ Icc 1 N.sqrt, f i := by
  classical
  let M := N.sqrt
  let A := ((Icc 1 M) ×ˢ (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  let B := A.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hMN : M ≤ N := Nat.sqrt_le_self _
  have hML : M * M ≤ N := Nat.sqrt_le _
  have hMU : N < (M+1) * (M+1) := Nat.lt_succ_sqrt _
  have hB (i j : ℕ) : (i,j) ∈ B ↔ (j,i) ∈ A := mem_map_equiv
  have hunion : A ∪ B = region N := by
    ext ⟨i,j⟩
    simp only [mem_union,hB,A,region,mem_filter,mem_product,mem_Icc,mul_comm j i]
    constructor
    · omega
    · rintro ⟨⟨⟨hi,hiN⟩,⟨hj,hjN⟩⟩,hij⟩
      by_cases hiM : i ≤ M
      · left;omega
      · right
        have hjM : j ≤ M := by
          by_contra! hh
          exact hMU.not_ge ((Nat.mul_le_mul (by omega) (by omega)).trans hij)
        omega
  have hinter : A ∩ B = Icc 1 M ×ˢ Icc 1 M := by
    ext ⟨i,j⟩
    simp only [mem_inter,hB,A,mem_filter,mem_product,mem_Icc,mul_comm j i]
    constructor
    · omega
    · rintro ⟨⟨hi,hiM⟩,hj,hjM⟩
      have := (Nat.mul_le_mul hiM hjM).trans hML
      omega
  have hstrip (g : ℕ × ℕ → ℝ) :
      (∑ p ∈ A, g p) = ∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 (N/i), g (i,j) := by
    unfold A
    rw [sum_filter,sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter]
    have hi0 := (mem_Icc.mp hi).1
    have hrow : (Icc 1 N).filter (fun j => i * j ≤ N) = Icc 1 (N/i) := by
      ext j
      simp only [mem_filter,mem_Icc]
      have hmul : j ≤ N / i ↔ i * j ≤ N := by
        simpa only [mul_comm] using (Nat.le_div_iff_mul_le (x:=j) (y:=N) hi0)
      exact ⟨fun ⟨⟨hj,_⟩,hm⟩ => ⟨hj,hmul.mpr hm⟩,
        fun ⟨hj,hd⟩ => ⟨⟨hj,hd.trans (Nat.div_le_self N i)⟩,hmul.mp hd⟩⟩
    rw [hrow]
  have ha : (∑ p ∈ A, f p.1) =
      ∑ i ∈ Icc 1 M, (N / i : ℕ) * f i := by
    rw [hstrip]
    refine sum_congr rfl fun i hi => ?_
    simp [nsmul_eq_mul,Nat.card_Icc]
  have hb : (∑ p ∈ B, f p.1) =
      ∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 (N/i), f j := by
    unfold B
    rw [sum_map]
    exact hstrip (fun p => f p.2)
  have hc : (∑ p ∈ Icc 1 M ×ˢ Icc 1 M, f p.1) =
      (M:ℝ) * ∑ i ∈ Icc 1 M, f i := by
    rw [sum_product,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp [nsmul_eq_mul,Nat.card_Icc]
  have hcount := sum_union_inter (s₁:=A) (s₂:=B) (f:=fun p:ℕ×ℕ => f p.1)
  rw [hunion,hinter,ha,hb,hc] at hcount
  rw [weighted_region,eq_sub_iff_add_eq]
  exact hcount

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JacobiCharacter -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def F (m : ℕ) : ℝ := ∑ i ∈ Icc 1 m, chi i

def centered (m : ℕ) : ℝ := F m - 1/2

def correction (m : ℕ) : ℝ :=
  if m % 4 = 1 then 0 else if m % 4 = 3 then 1 else 1/2

theorem chi_residue (i : ℕ) : chi i =
    (if i % 4 = 1 then (1:ℝ) else 0) - (if i % 4 = 3 then (1:ℝ) else 0) := by
  unfold chi
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> first | omega | norm_num

theorem F_succ (m : ℕ) : F (m+1) = F m + chi (m+1) :=
  sum_Icc_succ_top (by omega) _

theorem F_mod (m : ℕ) : F m = if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0 := by
  induction m with
  | zero => norm_num [F]
  | succ m ih =>
    rw [F_succ,ih,chi_residue]
    split_ifs <;> first | omega | norm_num

theorem correction_bound (m : ℕ) : 0 ≤ correction m ∧ correction m ≤ 1 := by
  unfold correction
  split_ifs <;> norm_num

theorem centered_bound (m : ℕ) : |centered m| ≤ 1/2 := by
  rw [centered,F_mod]; split_ifs <;> norm_num

theorem correction_succ (m : ℕ) : correction (m+1) = correction m + centered m := by
  rw [centered,F_mod]
  unfold correction
  split_ifs <;> first | omega | norm_num

theorem floor_four {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x/4 + k/4⌋ = (((⌊x⌋₊ + k) / 4 : ℕ) : ℤ) := by
  let m := ⌊x⌋₊
  let y := (⌊x⌋₊ + k) / 4
  have hy : 4 * y ≤ m + k := by dsimp [m,y]; omega
  have hy' : m + k < 4 * (y+1) := by dsimp [m,y]; omega
  have hm : (m:ℝ) ≤ x := Nat.floor_le hx
  have hm' : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  have h : 4 * (y:ℝ) ≤ (m:ℝ) + k := by exact_mod_cast hy
  have h' : (m:ℝ) + k + 1 ≤ 4*((y:ℝ)+1) := by
    exact_mod_cast (show m + k + 1 ≤ 4 * (y+1) from hy')
  change ⌊x/4 + k/4⌋ = (y:ℤ)
  rw [Int.floor_eq_iff,Int.cast_natCast]
  constructor <;> linarith

theorem F_floor {x : ℝ} (hx : 0 ≤ x) :
    F ⌊x⌋₊ = 1/2 + saw (x/4 + 1/4) - saw (x/4 + 3/4) := by
  let m := ⌊x⌋₊
  have h1 := floor_four hx 1
  have h3 := floor_four hx 3
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h1 h3
  have hmod : ((m+3)/4:ℕ) = (m+1)/4 + (if m % 4=1 ∨ m % 4=2 then 1 else 0) := by
    split_ifs <;> omega
  unfold saw Int.fract
  rw [h1,h3,F_mod]
  unfold m at hmod
  rw [hmod]
  split_ifs <;> push_cast <;> ring

theorem F_div (N i : ℕ) :
    F (N/i) = 1/2 + saw (hyperbolaPhase N i / 4 + 1/4) -
      saw (hyperbolaPhase N i / 4 + 3/4) := by
  unfold hyperbolaPhase
  rw [← Nat.floor_div_eq_div (K:=ℝ)]
  exact F_floor (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JacobiBeta -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def beta (m : ℕ) : ℝ := ∑ i ∈ Icc 1 m, chi i / i

def width (m : ℕ) : ℝ := 1 / ((m:ℝ) * (m+1))

def lower (m : ℕ) : ℝ := beta m - centered m / m - correction m * width m

def upper (m : ℕ) : ℝ := lower m + width m

theorem beta_succ (m : ℕ) :
    beta (m+1) = beta m + chi (m+1) / ((m:ℝ)+1) := by
  unfold beta
  rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]

theorem beta_even (k : ℕ) :
    beta (2*k) = ∑ i ∈ range k, (-1:ℝ)^i / (2*i+1) := by
  induction k with
  | zero => simp [beta]
  | succ k ih =>
    have he : chi (2*k+1+1) = 0 := by
      rw [chi_residue]
      split_ifs <;> first | omega | norm_num
    have ho : chi (2*k+1) = (-1:ℝ)^k := by
      unfold chi
      rw [ZMod.χ₄_eq_neg_one_pow (by omega : (2*k+1) % 2 = 1),show (2*k+1)/2=k by omega]
      push_cast
      rfl
    rw [show 2*k.succ=2*k+1+1 by omega,beta_succ,beta_succ,he,ho,ih,sum_range_succ]
    push_cast
    ring

theorem beta_tendsto : Tendsto (fun k => beta (2*k)) atTop (nhds (Real.pi/4)) := by
  simp_rw [beta_even]
  exact Real.tendsto_sum_pi_div_four

theorem width_pos {m : ℕ} (hm : 1 ≤ m) : 0 < width m := by
  unfold width; positivity

theorem width_anti {m : ℕ} (hm : 1 ≤ m) : width (m+1) ≤ width m := by
  unfold width
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem width_le {m : ℕ} (hm : 1 ≤ m) : width m ≤ 1/(m:ℝ) := by
  unfold width
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem lower_step {m : ℕ} (hm : 1 ≤ m) :
    lower (m+1) - lower m = correction (m+1) * (width m - width (m+1)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold lower
  rw [beta_succ,correction_succ]
  unfold centered width
  rw [F_succ]
  push_cast
  field_simp
  ring

theorem beta_trap_step {m : ℕ} (hm : 1 ≤ m) :
    lower m ≤ lower (m+1) ∧ upper (m+1) ≤ upper m := by
  have hw := sub_nonneg.mpr (width_anti hm)
  obtain ⟨h0,h1⟩ := correction_bound (m+1)
  constructor
  · rw [← sub_nonneg,lower_step hm]
    exact mul_nonneg h0 hw
  · unfold upper
    linarith only [lower_step hm,mul_le_mul_of_nonneg_right h1 hw]

theorem beta_trap_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    lower m ≤ lower n ∧ upper n ≤ upper m := by
  induction n,hmn using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n hn ih =>
    obtain ⟨ha,hb⟩ := beta_trap_step (hm.trans hn)
    exact ⟨ih.1.trans ha,hb.trans ih.2⟩

theorem beta_trap_near {m : ℕ} (hm : 1 ≤ m) :
    lower m - 1/m ≤ beta m ∧ beta m ≤ upper m + 1/m := by
  have hh := width_pos hm
  have hdiv := (div_le_div_of_nonneg_right (centered_bound m)
    (by positivity : (0:ℝ) ≤ m))
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ m)] at hdiv
  rw [← abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)] at hdiv
  obtain ⟨h0,h1⟩ := abs_le.mp hdiv
  obtain ⟨hc0,hc1⟩ := correction_bound m
  unfold upper lower
  have h3 := div_le_div_of_nonneg_right (by norm_num : (1:ℝ)/2 ≤ 1) (by positivity : (0:ℝ) ≤ m)
  constructor <;> linarith only [h0,h1,h3,mul_nonneg hc0 hh.le,
    mul_le_mul_of_nonneg_right hc1 hh.le,show 0 ≤ 1/(m:ℝ) by positivity]

theorem beta_trap {m : ℕ} (hm : 1 ≤ m) : lower m ≤ Real.pi/4 ∧ Real.pi/4 ≤ upper m := by
  have he : ∀ᶠ k : ℕ in atTop,
      lower m ≤ beta (2*k) + 1/((2*k:ℕ):ℝ) ∧
      beta (2*k) - 1/((2*k:ℕ):ℝ) ≤ upper m := by
    filter_upwards [eventually_ge_atTop m] with k hk
    obtain ⟨ha,hb⟩ := beta_trap_mono hm (show m ≤ 2*k by omega)
    obtain ⟨hc,hd⟩ := beta_trap_near (show 1 ≤ 2*k by omega)
    constructor <;> linarith
  have hi : Tendsto (fun k : ℕ => 1/((2*k:ℕ):ℝ)) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
        (f:=fun k : ℕ => k) (g:=fun k : ℕ => 2*k) (by intro k;omega) tendsto_id))
  have hlo := ge_of_tendsto (beta_tendsto.add hi) (he.mono fun _ h => h.1)
  have hhi := le_of_tendsto (beta_tendsto.sub hi) (he.mono fun _ h => h.2)
  exact ⟨by simpa using hlo,by simpa using hhi⟩

theorem beta_sharp {m : ℕ} (hm : 1 ≤ m) :
    |beta m - Real.pi/4 - centered m/m| ≤ width m := by
  obtain ⟨ha,hb⟩ := beta_trap hm
  obtain ⟨hc,hd⟩ := correction_bound m
  have hw := (width_pos hm).le
  unfold upper at hb
  unfold lower at ha hb
  exact abs_le.mpr ⟨by linarith only [hb,mul_nonneg hc hw],
    by linarith only [ha,mul_le_mul_of_nonneg_right hd hw]⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JacobiPolar -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def polar (N i : ℕ) : ℝ :=
  chi i * saw (hyperbolaPhase N i) +
    saw (hyperbolaPhase N i/4 + 3/4) - saw (hyperbolaPhase N i/4 + 1/4)

def polarSum (N : ℕ) : ℝ := ∑ i ∈ Icc 1 N.sqrt, polar N i

theorem weighted_row (N i : ℕ) :
    (N / i : ℕ) * chi i + F (N/i) + polar N i =
      (N:ℝ)*(chi i/i) + 1/2 - chi i/2 := by
  have hh : ((N/i:ℕ):ℝ) = hyperbolaPhase N i - 1/2 - saw (hyperbolaPhase N i) := by
    unfold hyperbolaPhase
    rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact nat_floor_eq_sub_half_sub_sawtooth (by positivity)
  rw [hh,F_div,polar]
  unfold hyperbolaPhase
  ring

theorem exact_polar (N : ℕ) :
    circleError N + 4*polarSum N =
      4*((N:ℝ)*(beta N.sqrt - Real.pi/4) - (N.sqrt + (1:ℝ)/2)*centered N.sqrt) := by
  let m := N.sqrt
  have h : (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, chi d) + polarSum N =
      (N:ℝ)*beta m + (m:ℝ)/2 - F m/2 - m*F m := by
    rw [weighted_hyperbola]
    unfold polarSum
    change ((∑ i ∈ Icc 1 m, (N/i:ℕ)*chi i) + (∑ i ∈ Icc 1 m, F (N/i)) -
      m * F m) + ∑ i ∈ Icc 1 m, polar N i = _
    rw [sub_add_eq_add_sub,← sum_add_distrib,← sum_add_distrib]
    have he := Finset.sum_congr (s₁:=Icc 1 m) rfl (fun i _ => weighted_row N i)
    rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,← sum_div,nsmul_eq_mul,
      Nat.card_Icc]
    simp only [Nat.add_sub_cancel,beta,F]
    ring
  rw [circleError,jacobi_summatory,centered]
  unfold m at h
  linarith only [h]

theorem residual_bound {m N : ℕ} (hm : 1 ≤ m) (hlo : m*m ≤ N) (hhi : N < (m+1)*(m+1)) :
    |(N:ℝ)*(beta m - Real.pi/4) - (m + (1:ℝ)/2)*centered m| ≤ 13/4 := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hl : (m:ℝ)*m ≤ N := by exact_mod_cast hlo
  have hu : (N:ℝ) < (m+1:ℝ)*(m+1:ℝ) := by exact_mod_cast hhi
  have h1 : |(N:ℝ)*(beta m - Real.pi/4 - centered m/m)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ N)]
    refine (mul_le_mul_of_nonneg_left (beta_sharp hm) (by positivity : (0:ℝ) ≤ N)).trans ?_
    unfold width
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : |(N:ℝ)/m - m - 1/2| ≤ 5/2 := by
    have hL : (m:ℝ) ≤ (N:ℝ)/m := (le_div_iff₀ hm0).mpr hl
    have hH : (N:ℝ)/m ≤ (m:ℝ)+3 := (div_le_iff₀ hm0).mpr (by nlinarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show (N:ℝ)*(beta m - Real.pi/4) - (m + (1:ℝ)/2)*centered m =
    (N:ℝ)*(beta m - Real.pi/4 - centered m/m) +
      ((N:ℝ)/m - m - 1/2) * centered m by ring]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_ |>.trans (by norm_num : (2:ℝ)+5/4 ≤ 13/4))
  rw [abs_mul]
  exact (mul_le_mul h2 (centered_bound m) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Unconditional reciprocal-only circle reduction with an absolute endpoint error. -/
theorem circle_polar {N : ℕ} (hN : 1 ≤ N) :
    |circleError N + 4*polarSum N| ≤ 13 := by
  rw [exact_polar,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h := residual_bound (Nat.sqrt_pos.mpr hN) (Nat.sqrt_le N) (Nat.lt_succ_sqrt N)
  linarith

theorem circle_saw_polar {N : ℕ} (hN : 1 ≤ N) :
    |2*circleSawSum N - polarSum N| ≤ 21/4 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (circle_polar hN)
  obtain ⟨h3,h4⟩ := abs_le.mp (abs_circleError_add_sawSum_le N hN)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ReciprocalEnvelope -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

/-- Five sectors: 0 is the plain divisor sum, 1 and 3 are its two odd residue
classes, and 2 and 4 denote the shifts 1/4 and 3/4 at argument N/(4m). -/
abbrev Sector := Fin 5

def owns (s : Sector) (m : ℕ) : Bool :=
  if s = 1 then m % 4 == 1 else if s = 3 then m % 4 == 3 else true

def den (s : Sector) : ℝ := if s = 2 ∨ s = 4 then 4 else 1

def shift (s : Sector) : ℝ := if s = 2 then 1/4 else if s = 4 then 3/4 else 0

def row (s : Sector) (N : ℕ) : Finset ℕ :=
  (Icc 1 N.sqrt).filter (fun m => owns s m)

def arg (s : Sector) (N m : ℕ) : ℝ :=
  hyperbolaPhase N m / den s + shift s

def oscillation (s : Sector) (N : ℕ) : ℝ :=
  ∑ m ∈ row s N, saw (arg s N m)

theorem plain_eq (N : ℕ) : divisorSawSum N = oscillation 0 N := by
  simp [divisorSawSum,oscillation,row,arg,owns,den,shift]

theorem polar_eq (N : ℕ) : polarSum N =
    oscillation 1 N - oscillation 3 N + oscillation 4 N - oscillation 2 N := by
  unfold polarSum oscillation row
  simp only [sum_filter]
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  norm_num [arg,polar,owns,den,shift,chi_residue]
  split_ifs <;> ring

def safeBound (N K : ℕ) (Y : ℝ) : ℝ :=
  (200 * ((N.sqrt:ℝ) / K) + 36 * Y) * (1 + Real.log K)

theorem oscillations_le {N K : ℕ} {Y : ℝ} (hK : 2 ≤ K) (hY : 0 ≤ Y)
    (hp : ∀ s : Sector, Prefix (row s N) (arg s N) K Y) (s : Sector) :
    |oscillation s N| ≤ safeBound N K Y := by
  have hcard : ((row s N).card:ℝ) ≤ N.sqrt := by
    exact_mod_cast (show (row s N).card ≤ N.sqrt by
      refine (card_filter_le _ _).trans ?_
      simp [Nat.card_Icc])
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega) : (1:ℝ) ≤ K)
  refine (signed_saw _ _ hK hY (hp s)).trans ?_
  unfold safeBound
  gcongr

/-- The same finite family of reciprocal sums controls both errors. -/
theorem reciprocal_envelope {N K : ℕ} {Y : ℝ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hY : 0 ≤ Y)
    (hp : ∀ s : Sector, Prefix (row s N) (arg s N) K Y) :
    |circleError N| ≤ 20 + 16 * safeBound N K Y ∧
    |divisorError Real.eulerMascheroniConstant N| ≤ 20 + 16 * safeBound N K Y := by
  have h := oscillations_le hK hY hp
  obtain ⟨h0,h0'⟩ := abs_le.mp (h 0)
  obtain ⟨h1,h1'⟩ := abs_le.mp (h 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (h 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (h 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (h 4)
  have hc := circle_polar hN
  have hd := abs_divisorError_add_sawSum_le N hN
  rw [plain_eq] at hd
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ReciprocalClosure -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def height (N : ℕ) : ℕ := max 2 (cut N N.sqrt)

def ReciprocalInput (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s : Sector,
    Prefix (row s N) (arg s N) (height N) (C * huxleyBound Λ N)

theorem height_bounds {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ height N ∧ height N ≤ N ∧ (N.sqrt:ℝ) / height N ≤ 2 * U N := by
  obtain ⟨hkN,haU⟩ := cut_bounds hN (Nat.sqrt_le_self N)
  have h2 : 2 ≤ height N := le_max_left _ _
  have h1 : (1:ℝ) ≤ height N := by exact_mod_cast (by omega : 1 ≤ height N)
  have hm : (cut N N.sqrt : ℝ) ≤ height N := by exact_mod_cast le_max_right 2 (cut N N.sqrt)
  have hu : 0 ≤ U N := by unfold U; positivity
  refine ⟨h2,max_le hN hkN,?_⟩
  rw [div_le_iff₀ (by linarith : (0:ℝ) < height N)]
  nlinarith

theorem reciprocal_scale {Λ C : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      20 + 16*safeBound N (height N) (C*huxleyBound Λ N) ≤ D*huxleyBound (Λ+1) N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (Real.log 2)^(-(Λ+1))
  let B := (Real.log 2)^(-Λ)
  let D := 20*A + 16*(400*B + 36*C)*(1+1/Real.log 2)
  refine ⟨D,by dsimp [D,A,B]; positivity, fun N hN => ?_⟩
  obtain ⟨hk,hkN,hdiv⟩ := height_bounds hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : 1 ≤ U N := Real.one_le_rpow hN1 (by norm_num)
  have hUA : 1 ≤ A * huxleyBound (Λ+1) N :=
    hU.trans (rpow_131_le_huxleyBound (by linarith) hN)
  have hUB : U N ≤ B * huxleyBound Λ N := rpow_131_le_huxleyBound hΛ hN
  have hnn := huxleyBound_nonneg Λ N
  have hk1 : (1:ℝ) ≤ height N := by exact_mod_cast (show 1 ≤ height N by omega)
  have hk0 : (0:ℝ) < height N := by linarith
  have hlg : 1 + Real.log (height N) ≤ (1 + 1 / Real.log 2) * Real.log (N:ℝ) := by
    have h1 := Real.log_le_log hk0 (by exact_mod_cast hkN : (height N:ℝ) ≤ N)
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hN : (2:ℝ) ≤ N)
    have h3 := (le_div_iff₀ hl2).mpr (show 1*Real.log 2 ≤ Real.log (N:ℝ) by linarith)
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith
  have hlk := Real.log_nonneg hk1
  unfold safeBound
  calc
    _ ≤ 20*(A*huxleyBound (Λ+1) N) +
        16*((400*(B*huxleyBound Λ N) + 36*(C*huxleyBound Λ N))*
        ((1+1/Real.log 2) * Real.log (N:ℝ))) := by
      refine add_le_add (by linarith only [hUA]) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact mul_le_mul (by linarith only [hdiv,hUB]) hlg (by positivity) (by dsimp [B]; positivity)
    _ = D*huxleyBound (Λ+1) N := by
      rw [huxleyBound_add_one _ _ hN]
      dsimp only [D]
      ring

/-- Conditional assembly. The sole remaining estimate is a uniform signed
initial sum over the five reciprocal sectors, all summing to exactly floor(sqrt N). -/
theorem frozen_of_reciprocal_prefixes {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : ReciprocalInput Λ) :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) := by
  obtain ⟨C,hC,hp⟩ := h
  obtain ⟨D,hD,hd⟩ := reciprocal_scale hΛ hC
  refine frozen_iff.mpr ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε hε => ?_⟩
  obtain ⟨E,hE,he⟩ := huxleyBound_le_eps (Λ+1) ε hε
  refine ⟨D*E,by positivity,fun N hN => ?_⟩
  obtain ⟨ha,hb⟩ := reciprocal_envelope (by omega : 1 ≤ N) (height_bounds hN).1
    (mul_nonneg hC.le (huxleyBound_nonneg Λ N)) (hp N hN)
  have hi := (hd N hN).trans (mul_le_mul_of_nonneg_left (he N hN) hD.le)
  rw [← mul_assoc] at hi
  exact ⟨ha.trans hi,hb.trans hi⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MomentGap -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def slope (s : Sector) (n m : ℕ) : ℝ := (n:ℝ)/(den s * m)

def coeff (s : Sector) (n m N : ℕ) : ℂ :=
  if m*m ≤ N then e (N * slope s n m) else 0

def menu (s : Sector) (n X : ℕ) : Finset ℕ :=
  (Icc 1 X.sqrt).filter (fun m => owns s m ∧ 2*n < m)

def bulk (s : Sector) (n X N : ℕ) : ℂ :=
  ∑ m ∈ menu s n X, coeff s n m N

def corr (s : Sector) (n X m r : ℕ) : ℝ :=
  ‖∑ N ∈ Icc 1 X, coeff s n m N * star (coeff s n r N)‖

theorem den_bounds (s : Sector) : 1 ≤ den s ∧ den s ≤ 4 := by
  unfold den; split_ifs <;> norm_num

theorem e_neg (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  change starRingEnd ℂ (Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I)) =
    Complex.exp (2 * Real.pi * ((-x : ℝ) : ℂ) * Complex.I)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem geom_wave {a b : ℕ} (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 1/2) :
    ‖∑ j ∈ Icc a b, e (j*x)‖ ≤ 1/(2*x) := by
  by_cases hab : a ≤ b+1
  · have hchar := char_lower x
    rw [min_eq_left (by linarith : x ≤ 1-x)] at hchar
    have he (j : ℕ) : e (j*x) = e x ^ j := by
      unfold e
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    have hset : Icc a b = Ico a (b+1) := by ext j; simp
    have haux : ‖∑ j ∈ Icc a b, e (j*x)‖ * ‖e x-1‖ ≤ 2 := by
      simp_rw [he]
      rw [← norm_mul,hset,sum_Ico_eq_sub _ hab,sub_mul,geom_sum_mul,geom_sum_mul,
        sub_sub_sub_cancel_right]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow,norm_pow,norm_e,one_pow,one_pow]
      norm_num
    rw [le_div_iff₀ (by positivity : 0 < 2*x)]
    linarith only [haux,mul_le_mul_of_nonneg_left hchar
      (norm_nonneg (∑ j ∈ Icc a b, e (j*x)))]
  · rw [Icc_eq_empty_of_lt (by omega : b<a),sum_empty,norm_zero]
    positivity

theorem slope_gap {s : Sector} {n X m r : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ menu s n X) (hr : r ∈ menu s n X) (hmr : m < r) :
    0 < slope s n m - slope s n r ∧
    slope s n m - slope s n r ≤ 1/2 ∧
    1/(2*(slope s n m - slope s n r)) ≤ 2*(X:ℝ)*(1/((r-m:ℕ):ℝ)) := by
  simp only [menu,mem_filter,mem_Icc] at hm hr
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd : 0 < den s := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm2 : 2*(n:ℝ) < m := by exact_mod_cast hm.2.2
  have hm' : (0:ℝ) < m := by linarith
  have hmr' : (m:ℝ) < r := by exact_mod_cast hmr
  have hr' : (0:ℝ) < r := by linarith
  have hx : (m:ℝ)*r ≤ X := by
    exact_mod_cast (Nat.mul_le_mul hm.1.2 hr.1.2).trans (Nat.sqrt_le X)
  have h1 : 0 < slope s n m - slope s n r := by
    rw [sub_pos,slope,slope]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left hmr' hd)
  have h2 : slope s n m - slope s n r ≤ 1/2 := by
    refine (sub_le_self _ (by unfold slope;positivity)).trans ?_
    rw [slope,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨h1,h2,?_⟩
  rw [Nat.cast_sub hmr.le]
  have h3 : 1/(2*(slope s n m - slope s n r)) =
      (den s*m*r)/(2*n*((r:ℝ)-m)) := by
    unfold slope
    field_simp
  rw [h3,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : den s * m * r ≤ 4*(X:ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul hd4 hx (by positivity) (by norm_num)
  have h5 : 4*(X:ℝ) ≤ 4*X*(n:ℝ) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right (h4.trans h5) (sub_nonneg.mpr hmr'.le)]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MomentCorr -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem corr_symm (s : Sector) (n X m r : ℕ) :
    corr s n X m r = corr s n X r m := by
  unfold corr
  rw [← norm_star (∑ N ∈ Icc 1 X, coeff s n m N * star (coeff s n r N)),star_sum]
  simp_rw [star_mul,star_star]

theorem corr_diag (s : Sector) (n X m : ℕ) :
    corr s n X m m ≤ X := by
  unfold corr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _N ∈ Icc 1 X, (1:ℝ) := by
      refine sum_le_sum fun N hN => ?_
      rw [norm_mul,norm_star]
      unfold coeff
      split_ifs <;> simp [norm_e]
    _ = _ := by simp [Nat.card_Icc]

theorem corr_gap {s : Sector} {n X m r : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ menu s n X) (hr : r ∈ menu s n X) (hmr : m < r) :
    corr s n X m r ≤ 2*(X:ℝ)*(1/((r-m:ℕ):ℝ)) := by
  have him : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hr1 : 1 ≤ r := by omega
  have hrr : 1 ≤ r*r := Nat.mul_pos hr1 hr1
  have hmr' : m*m ≤ r*r := Nat.mul_le_mul hmr.le hmr.le
  have hset : (Icc 1 X).filter (fun N => r*r ≤ N) = Icc (r*r) X := by
    ext N
    simp only [mem_filter,mem_Icc]
    omega
  have he : corr s n X m r =
      ‖∑ N ∈ Icc (r*r) X, e (N * (slope s n m - slope s n r))‖ := by
    unfold corr
    rw [← hset,sum_filter]
    congr 1
    refine sum_congr rfl fun N _ => ?_
    by_cases h : r*r ≤ N
    · rw [coeff,coeff,if_pos h,if_pos (hmr'.trans h),if_pos h,e_neg,← e_add,
        mul_sub,sub_eq_add_neg]
    · simp [coeff,h]
  obtain ⟨h1,h2,h3⟩ := slope_gap hn hm hr hmr
  rw [he]
  exact (geom_wave _ h1 h2).trans h3

def directional (X m r : ℕ) : ℝ := if m<r then 2*(X:ℝ)*(1/((r-m:ℕ):ℝ)) else 0

theorem corr_le {s : Sector} {n X m r : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ menu s n X) (hr : r ∈ menu s n X) :
    corr s n X m r ≤ (if m = r then (X:ℝ) else 0) + directional X m r + directional X r m := by
  rcases lt_trichotomy m r with h|h|h
  · simpa [directional, h, h.ne, not_lt.mpr h.le] using corr_gap hn hm hr h
  · subst r
    simpa [directional] using corr_diag s n X m
  · rw [corr_symm]
    simpa [directional, h, h.ne', not_lt.mpr h.le] using corr_gap hn hr hm h

theorem directional_row {s : Sector} {n X : ℕ} (hX : 1 ≤ X) (m : ℕ) :
    (∑ r ∈ menu s n X, directional X m r) ≤ 2*(X:ℝ)*(1+Real.log X) := by
  let S := (menu s n X).filter (fun r => m < r)
  have hsub : S.image (fun r => r-m) ⊆ Icc 1 X := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    simp only [S,menu,mem_filter,mem_Icc] at hr
    have := Nat.sqrt_le_self X
    rw [mem_Icc]
    omega
  have hinj : Set.InjOn (fun r => r-m) (S : Set ℕ) := by
    intro i hi j hj he
    have hmi := (mem_filter.mp hi).2
    have hmj := (mem_filter.mp hj).2
    dsimp only at he
    omega
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ => (1:ℝ)/i) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image hinj] at hsum
  unfold directional
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hsum.trans (sum_Icc_inv_le X hX)) (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MomentMean -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem bulk_double (s : Sector) (n X : ℕ) :
    (∑ N ∈ Icc 1 X, ‖bulk s n X N‖^2) ≤
      ∑ m ∈ menu s n X, ∑ r ∈ menu s n X, corr s n X m r := by
  let z := fun N => bulk s n X N
  have he (N : ℕ) : z N * star (z N) = ((‖z N‖^2:ℝ):ℂ) := by
    change z N * starRingEnd ℂ (z N) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    _ = ‖∑ N ∈ Icc 1 X, z N * star (z N)‖ := by
      simp_rw [he]
      rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    _ = ‖∑ m ∈ menu s n X, ∑ r ∈ menu s n X,
        ∑ N ∈ Icc 1 X, coeff s n m N * star (coeff s n r N)‖ := by
      congr 1
      simp only [z,bulk,star_sum,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

theorem bulk_mean (s : Sector) {n X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) :
    (∑ N ∈ Icc 1 X, ‖bulk s n X N‖^2) ≤
      5 * X * (X.sqrt:ℝ) * (1+Real.log X) := by
  let S := menu s n X
  have hln : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hcard : (S.card:ℝ) ≤ X.sqrt := by
    exact_mod_cast (show S.card ≤ X.sqrt by
      refine (card_filter_le _ _).trans ?_
      simp [Nat.card_Icc])
  have hdiag : (∑ m ∈ S, ∑ r ∈ S, if m = r then (X:ℝ) else 0) = (S.card:ℝ)*X := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun m hm => ?_
    simp [hm]
  have hrow : (∑ m ∈ S, ∑ r ∈ S, directional X m r) ≤
      (S.card:ℝ) * (2 * X * (1+Real.log X)) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun m _ => directional_row hX m
  have hflip : (∑ m ∈ S, ∑ r ∈ S, directional X r m) =
      ∑ m ∈ S, ∑ r ∈ S, directional X m r := sum_comm
  refine (bulk_double s n X).trans ?_
  calc
    _ ≤ ∑ m ∈ S, ∑ r ∈ S,
        ((if m = r then (X:ℝ) else 0) + directional X m r + directional X r m) := by
      exact sum_le_sum fun m hm => sum_le_sum fun r hr => corr_le hn hm hr
    _ ≤ 5 * X * (S.card:ℝ) * (1+Real.log X) := by
      simp only [sum_add_distrib]
      rw [hdiag,hflip]
      linarith only [hrow,show 0 ≤ S.card * (X:ℝ) * Real.log X by positivity]
    _ ≤ _ := by gcongr

def energy (X K N : ℕ) : ℝ :=
  ∑ s : Sector, ∑ n ∈ Icc 1 K, (1/(n:ℝ)) * ‖bulk s n X N‖^2

theorem energy_nonneg (X K N : ℕ) : 0 ≤ energy X K N := by unfold energy; positivity

theorem energy_mean {X K : ℕ} (hX : 1 ≤ X) (hK : 1 ≤ K) :
    (∑ N ∈ Icc 1 X, energy X K N) ≤
      25 * X * (X.sqrt:ℝ) * (1+Real.log X) * (1+Real.log K) := by
  let B := 5 * X * (X.sqrt:ℝ) * (1+Real.log X)
  have hln : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hb : 0 ≤ B := by unfold B; positivity
  unfold energy
  rw [sum_comm]
  calc
    _ ≤ ∑ _s : Sector, (1+Real.log K)*B := by
      refine sum_le_sum fun s _ => ?_
      rw [sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_Icc_inv_le K hK) hb)
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bulk_mean s (mem_Icc.mp hn).1 hX) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      unfold B
      push_cast
      ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MomentEnergyPrefix -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem bulk_eq {N X : ℕ} (hNX : N ≤ X) (s : Sector) (n : ℕ) :
    (∑ m ∈ row s N with 2*n < m, e (n * arg s N m)) =
      e (n*shift s) * bulk s n X N := by
  have hs : (row s N).filter (fun m => 2*n < m) =
      (menu s n X).filter (fun m => m*m ≤ N) := by
    ext m
    have := Nat.sqrt_le_sqrt hNX
    simp only [row,menu,mem_filter,mem_Icc,← Nat.le_sqrt]
    have hh : m ≤ N.sqrt → m ≤ X.sqrt := fun h => h.trans this
    tauto
  rw [hs,bulk]
  unfold coeff
  rw [← sum_filter,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← e_add]
  congr 1
  unfold arg hyperbolaPhase slope
  ring

theorem freq_le_bulk {N X : ℕ} (hNX : N ≤ X) (s : Sector) (n : ℕ) :
    ‖freq (row s N) (arg s N) n‖ ≤ 2*(n:ℝ) + ‖bulk s n X N‖ := by
  have hcard : ((row s N).filter (fun m => ¬ 2 * n < m)).card ≤ 2*n := by
    have hsub : (row s N).filter (fun m => ¬ 2 * n < m) ⊆ Icc 1 (2*n) := by
      intro i hi
      simp only [mem_filter,row,mem_Icc] at hi
      exact mem_Icc.mpr ⟨hi.1.1.1,by omega⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hh : ‖∑ m ∈ row s N with ¬ 2 * n < m, e (n * arg s N m)‖ ≤ 2*(n:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hcard
  unfold freq
  rw [← sum_filter_add_sum_filter_not _ (fun m => 2*n < m),bulk_eq hNX]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_e,one_mul,add_comm]
  exact add_le_add hh le_rfl

theorem sum_bulk_le {K L : ℕ} (X N : ℕ) (hLK : L ≤ K) (s : Sector) :
    ∑ n ∈ Icc 1 L, ‖bulk s n X N‖ ≤ (L:ℝ)*Real.sqrt (energy X K N) := by
  let g := fun n : ℕ => 1/(n:ℝ) * ‖bulk s n X N‖^2
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g];positivity
  have hsum : (∑ n ∈ Icc 1 L, ‖bulk s n X N‖)^2 ≤
      (∑ n ∈ Icc 1 L, (n:ℝ)) * (∑ n ∈ Icc 1 L, g n) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ => by positivity)
      (fun n _ => hg n) ?_
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    have hi0 : (0:ℝ) < i := by exact_mod_cast hi'
    unfold g
    exact le_of_eq (by field_simp)
  have h1 : (∑ n ∈ Icc 1 L, (n:ℝ)) ≤ (L:ℝ)^2 := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 L, (L:ℝ) := sum_le_sum fun n hn =>
        by exact_mod_cast (mem_Icc.mp hn).2
      _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul,sq]
  have h2 : (∑ n ∈ Icc 1 L, g n) ≤ energy X K N := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hLK)
      (fun i _ _ => hg i)).trans ?_
    unfold energy
    exact single_le_sum (f:=fun t:Sector => ∑ n ∈ Icc 1 K, 1/(n:ℝ) * ‖bulk t n X N‖^2)
      (fun _ _ => by positivity) (mem_univ s)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (energy_nonneg X K N)]
  exact hsum.trans (mul_le_mul h1 h2 (sum_nonneg (fun n _ => hg n)) (by positivity))

theorem prefix_by_energy {N X : ℕ} (hNX : N ≤ X) (K : ℕ) (s : Sector) :
    Prefix (row s N) (arg s N) K (2*K + Real.sqrt (energy X K N)) := by
  intro L _ hLK
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 L, (2*(K:ℝ) + ‖bulk s n X N‖) := by
      refine sum_le_sum fun n hn => (freq_le_bulk hNX s n).trans ?_
      have hnk := (mem_Icc.mp hn).2.trans hLK
      gcongr
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_add]
      exact add_le_add le_rfl (sum_bulk_le X N hLK s)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MomentPointwise -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def span (X : ℕ) : ℕ := max 2 X.sqrt.sqrt

def bothErrors (N : ℕ) : ℝ := max |circleError N| |divisorError Real.eulerMascheroniConstant N|

theorem span_bounds {X : ℕ} (hX : 2 ≤ X) :
    2 ≤ span X ∧ span X ≤ X ∧ (span X:ℝ) ≤ 2*Real.sqrt X.sqrt ∧
      (X.sqrt:ℝ) / span X ≤ 2*Real.sqrt X.sqrt := by
  let m := X.sqrt
  have hm : 1 ≤ m := Nat.sqrt_pos.mpr (by omega)
  have hr : 1 ≤ m.sqrt := Nat.sqrt_pos.mpr hm
  have h1 : (1:ℝ) ≤ m.sqrt := by exact_mod_cast hr
  have h2 : (m.sqrt:ℝ) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' m)
  have h3 : (m:ℝ) < (m.sqrt+1:ℝ)*(m.sqrt+1:ℝ) := by exact_mod_cast Nat.lt_succ_sqrt m
  have h4 : (m.sqrt:ℝ) ≤ span X := by exact_mod_cast (le_max_right 2 m.sqrt)
  have h5 : (span X:ℝ) ≤ 2 * m.sqrt := by
    exact_mod_cast (show span X ≤ 2*m.sqrt by change max 2 m.sqrt ≤ _; omega)
  have hk : 2 ≤ span X := le_max_left _ _
  have hkr : (0:ℝ) < span X := by linarith
  have h6 : Real.sqrt m ≤ (m.sqrt:ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by simpa [sq] using h3.le⟩
  refine ⟨hk, max_le hX ((Nat.sqrt_le_self m).trans (Nat.sqrt_le_self X)),
    by change (span X:ℝ) ≤ 2*Real.sqrt m; linarith, ?_⟩
  change (m:ℝ) / span X ≤ 2 * Real.sqrt m
  rw [div_le_iff₀ hkr]
  have hh : Real.sqrt m ≤ 2 * (span X:ℝ) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg m),
    Real.sq_sqrt (Nat.cast_nonneg m)]

theorem moment_pointwise {N X : ℕ} (hX : 2 ≤ X) (hN : 1 ≤ N) (hNX : N ≤ X) :
    bothErrors N ^ 2 ≤ 100000000 *
      ((X.sqrt:ℝ) + energy X (span X) N) * (1+Real.log X)^2 := by
  let K := span X
  let W := energy X K N
  let R := Real.sqrt ((X.sqrt:ℝ) + W)
  have hw : 0 ≤ W := energy_nonneg _ _ _
  have hn : 1 ≤ X.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hm : (1:ℝ) ≤ X.sqrt := by exact_mod_cast hn
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith)
  have hmr : Real.sqrt X.sqrt ≤ R :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right hw)
  have hwr : Real.sqrt W ≤ R :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  obtain ⟨hK,hKX,hk1,hk2⟩ := span_bounds hX
  have hka : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ span X by omega)
  have hlk : 0 ≤ Real.log K := Real.log_nonneg hka
  have hlx : Real.log K ≤ Real.log X := Real.log_le_log (by linarith)
    (by exact_mod_cast hKX)
  have hsm : (N.sqrt:ℝ) / K ≤ 2*Real.sqrt X.sqrt := by
    refine le_trans ?_ hk2
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sqrt_le_sqrt hNX)
      (by positivity)
  have henv : bothErrors N ≤ 20 + 16 * safeBound N K (2*K + Real.sqrt W) := by
    obtain ⟨hc,hd⟩ := reciprocal_envelope hN hK (by positivity) (prefix_by_energy hNX K)
    exact max_le hc hd
  have hsafe : safeBound N K (2*K + Real.sqrt W) ≤ 580 * R * (1+Real.log X) := by
    have hr' : 0 ≤ R := by linarith
    unfold safeBound
    refine mul_le_mul ?_ (by linarith only [hlx]) (by positivity) (by positivity)
    change (K:ℝ) ≤ 2*Real.sqrt X.sqrt at hk1
    linarith only [hsm,hk1,hmr,hwr]
  have hbig : 1 ≤ R * (1+Real.log X) := one_le_mul_of_one_le_of_one_le hr (by linarith)
  have hfinal : bothErrors N ≤ 10000 * R * (1+Real.log X) := by
    linarith only [henv,hsafe,hbig]
  refine (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hfinal 2).trans ?_
  rw [mul_pow,mul_pow]
  unfold R
  rw [Real.sq_sqrt (by positivity)]
  change (10000:ℝ)^2 * ((X.sqrt:ℝ)+W) * (1+Real.log X)^2 ≤
    100000000 * ((X.sqrt:ℝ)+W) * (1+Real.log X)^2
  norm_num

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MeanSquare -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem moment_total {X : ℕ} (hX : 2 ≤ X) :
    (∑ N ∈ Icc 1 X, bothErrors N ^ 2) ≤
      2600000000 * (X:ℝ) ^ ((3:ℝ)/2) * (1+Real.log X)^4 := by
  let M := (X.sqrt:ℝ)
  let L := 1 + Real.log X
  have hx1 : 1 ≤ X := by omega
  have hx0 : (0:ℝ) < X := by exact_mod_cast hx1
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hx1))
  have hl' : 0 ≤ L := by linarith
  have hm : 0 ≤ M := by unfold M; positivity
  have hmx : M ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by unfold M; exact_mod_cast Nat.sqrt_le' X)
  obtain ⟨hk,hkx,-,-⟩ := span_bounds hX
  have hk1 : 1 ≤ span X := by omega
  have hlg : 1+Real.log (span X) ≤ L := add_le_add le_rfl
    (Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkx))
  have he : (∑ N ∈ Icc 1 X, energy X (span X) N) ≤ 25*X*M*L*L := by
    refine (energy_mean hx1 hk1).trans ?_
    exact mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ 25*X*M*L)
  have hsum : (∑ N ∈ Icc 1 X, (M + energy X (span X) N)) ≤ 26*X*M*L^2 := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    have hxx : (X:ℝ)*M ≤ X*M*L^2 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hl)
    linarith only [he,hxx]
  have hrpow : (X:ℝ)*Real.sqrt X = (X:ℝ)^((3:ℝ)/2) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hx0,Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc
    _ ≤ ∑ N ∈ Icc 1 X, 100000000*(M+energy X (span X) N)*L^2 := by
      refine sum_le_sum fun N hN => ?_
      exact moment_pointwise hX (mem_Icc.mp hN).1 (mem_Icc.mp hN).2
    _ = 100000000 * (∑ N ∈ Icc 1 X, (M + energy X (span X) N)) * L^2 := by
      rw [← sum_mul,← mul_sum]
    _ ≤ 100000000 * (26*X*M*L^2) * L^2 := by gcongr
    _ ≤ 100000000 * (26*X*Real.sqrt X*L^2) * L^2 := by gcongr
    _ = 2600000000 * (X:ℝ) ^ ((3:ℝ)/2) * (1+Real.log X)^4 := by
      rw [← hrpow]
      unfold L
      ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- MomentException -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def bad (N : ℕ) : Prop := U N < bothErrors N

noncomputable def exceptions (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 X).filter bad

theorem mem_exceptions {N X : ℕ} :
    N ∈ exceptions X ↔ 2 ≤ N ∧ N ≤ X ∧ U N < bothErrors N := by
  classical
  simp only [exceptions,mem_filter,mem_Icc,bad,and_assoc]

def upperHalf (X : ℕ) : Finset ℕ := (exceptions X).filter (fun N => X < 2*N)

theorem upperHalf_point {X N : ℕ} (h : N ∈ upperHalf X) :
    (X:ℝ)^((131:ℝ)/208) ≤ 2 * bothErrors N ^ 2 := by
  obtain ⟨he,h2⟩ := mem_filter.mp h
  obtain ⟨hN,hNX,hbad⟩ := mem_exceptions.mp he
  have hX : (X:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast h2.le
  have hp : (2:ℝ)^((131:ℝ)/208) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (131:ℝ)/208 ≤ 1)
  have hu : (N:ℝ)^((131:ℝ)/208) = (U N)^2 := by
    unfold U
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity)]
    norm_num
  calc
    _ ≤ (2*(N:ℝ))^((131:ℝ)/208) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
    _ = (2:ℝ)^((131:ℝ)/208) * (U N)^2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),hu]
    _ ≤ _ := mul_le_mul hp (pow_le_pow_left₀ (by unfold U;positivity) hbad.le 2)
      (sq_nonneg _) (by norm_num)

theorem upperHalf_bound {X : ℕ} (hX : 2 ≤ X) :
    ((upperHalf X).card:ℝ) ≤ 5200000000*(X:ℝ)^((181:ℝ)/208)*(1+Real.log X)^4 := by
  have hx0 : (0:ℝ) < X := by positivity
  have hsub : upperHalf X ⊆ Icc 1 X := by
    intro N hN
    obtain ⟨h1,h2,-⟩ := mem_exceptions.mp (mem_filter.mp hN).1
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have he : (X:ℝ)^((181:ℝ)/208) * (X:ℝ)^((131:ℝ)/208) = (X:ℝ)^((3:ℝ)/2) := by
    rw [← Real.rpow_add hx0]
    norm_num
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (X:ℝ)^((131:ℝ)/208))
  calc
    _ = ∑ _N ∈ upperHalf X, (X:ℝ)^((131:ℝ)/208) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ N ∈ upperHalf X, 2*bothErrors N^2 := sum_le_sum fun _ h => upperHalf_point h
    _ ≤ ∑ N ∈ Icc 1 X, 2*bothErrors N^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2*(2600000000 * (X:ℝ)^((3:ℝ)/2) * (1+Real.log X)^4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment_total hX) (by norm_num)
    _ = _ := by rw [← he];ring

theorem exceptions_split (X : ℕ) :
    (exceptions X).card = (exceptions (X/2)).card + (upperHalf X).card := by
  have hu : exceptions X = exceptions (X/2) ∪ upperHalf X := by
    ext i
    simp only [mem_union,upperHalf,mem_filter,mem_exceptions]
    constructor
    · rintro ⟨h2,hX,hb⟩
      by_cases h : X < 2*i
      · exact Or.inr ⟨⟨h2,hX,hb⟩,h⟩
      · exact Or.inl ⟨h2,by omega,hb⟩
    · rintro (⟨h2,hX,hb⟩|⟨h,-⟩)
      · exact ⟨h2,by omega,hb⟩
      · exact h
  have hd : Disjoint (exceptions (X/2)) (upperHalf X) := by
    rw [disjoint_left]
    intro N hN h'
    have h1 := (mem_exceptions.mp hN).2.1
    have h2 := (mem_filter.mp h').2
    omega
  rw [hu,card_union_of_disjoint hd]

theorem halve_power (X : ℕ) :
    ((X/2:ℕ):ℝ)^((181:ℝ)/208) ≤ 3/4*(X:ℝ)^((181:ℝ)/208) := by
  have hl : (4:ℝ)/3 ≤ (2:ℝ)^((181:ℝ)/208) := by
    have h : (4:ℝ)/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [Real.sqrt_eq_rpow] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h2 : (2:ℝ)*((X/2:ℕ):ℝ) ≤ X := by
    exact_mod_cast (show 2*(X/2) ≤ X by omega)
  have hh := Real.rpow_le_rpow (by positivity) h2 (by norm_num : 0 ≤ (181:ℝ)/208)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hh
  have hh' := (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ ((X/2:ℕ):ℝ)^((181:ℝ)/208))).trans hh
  linarith only [hh']

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ExceptionalSet -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

/-- Number of arguments up to X where at least one of the two exact
errors exceeds N^(131/416). No epsilon loss or extra hypothesis. -/
theorem exception_count (X : ℕ) :
    ((exceptions X).card:ℝ) ≤
      20800000000*(X:ℝ)^((181:ℝ)/208)*(1+Real.log X)^4 := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : 2 ≤ X
    · have h1 : 1 ≤ X/2 := by omega
      have h2 : X/2 < X := by omega
      have h3 : (1:ℝ) ≤ ((X/2:ℕ):ℝ) := by exact_mod_cast h1
      have h4 : (0:ℝ) < ((X/2:ℕ):ℝ) := by linarith
      have hl := Real.log_le_log h4 (by exact_mod_cast h2.le : ((X/2:ℕ):ℝ) ≤ X)
      have hl0 := Real.log_nonneg h3
      have hh : ((exceptions (X/2)).card:ℝ) ≤
          20800000000*(3/4*(X:ℝ)^((181:ℝ)/208))*(1+Real.log X)^4 := by
        refine (ih (X/2) h2).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (halve_power X) (by norm_num))
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hl) 4)
          (by positivity) (by positivity)
      rw [exceptions_split,Nat.cast_add]
      linarith only [hh,upperHalf_bound hX]
    · have he : exceptions X = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro N hN
        obtain ⟨h1,h2,-⟩ := mem_exceptions.mp hN
        omega
      rw [he,card_empty,Nat.cast_zero]
      positivity

theorem exception_density_bound {X : ℕ} (hX : 2 ≤ X) :
    ((exceptions X).card:ℝ) / X ≤
      (20800000000 * (1+1/((27:ℝ)/1664))^4) * (X:ℝ)^(-((27:ℝ)/416)) := by
  let δ := (27:ℝ)/1664
  have hd : 0 < δ := by dsimp [δ]; norm_num
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0:ℝ) < X := by linarith
  have hl : 0 ≤ Real.log X := Real.log_nonneg hx
  have hg : (1+Real.log X)^4 ≤ (1+1/δ)^4 * (X:ℝ)^((27:ℝ)/416) := by
    have hg1 := Real.log_le_rpow_div hx0.le hd
    have hg2 := Real.one_le_rpow hx hd.le
    have hh : 1 + Real.log X ≤ (1+1/δ)*(X:ℝ)^δ := by
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      exact add_le_add hg2 hg1
    refine (pow_le_pow_left₀ (by positivity) hh 4).trans ?_
    rw [mul_pow,← Real.rpow_natCast ((X:ℝ)^δ) 4,← Real.rpow_mul hx0.le,
      show δ*((4:ℕ):ℝ) = (27:ℝ)/416 by unfold δ; norm_num]
  have he : (X:ℝ)^((181:ℝ)/208) * (X:ℝ)^((27:ℝ)/416) =
      (X:ℝ)^(-((27:ℝ)/416)) * X := by
    rw [← Real.rpow_add hx0]
    conv_rhs => rhs; rw [← Real.rpow_one (X:ℝ)]
    rw [← Real.rpow_add hx0]
    norm_num
  rw [div_le_iff₀ hx0]
  refine (exception_count X).trans ?_
  calc
    _ ≤ 20800000000*(X:ℝ)^((181:ℝ)/208)*((1+1/δ)^4*(X:ℝ)^((27:ℝ)/416)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 20800000000*(1+1/δ)^4*((X:ℝ)^((181:ℝ)/208)*(X:ℝ)^((27:ℝ)/416)) := by ring
    _ = _ := by rw [he]; unfold δ; ring

theorem exception_density_zero :
    Tendsto (fun X : ℕ => ((exceptions X).card:ℝ) / X) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (27:ℝ)/416)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := h.const_mul (20800000000 * (1+1/((27:ℝ)/1664))^4)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall (fun X => by positivity)
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact exception_density_bound hX

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ModerateModes -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def V (N : ℕ) : ℝ := (N:ℝ)^((1:ℝ)/3)

def Moderate (P : ℕ → ℕ → ℝ) (cap : ℕ → ℕ) : Prop :=
  ∀ N a b : ℕ, 2 ≤ N → 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ cap N →
    ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ a/V N → modes (Icc a b) (P N) n ≤ 5200*V N

theorem moderate_circle : Moderate circlePhase circleCut := by
  intro N a b hN ha hab hb2a hb n hn hnV
  have hx : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : (N:ℝ)^((1:ℝ)/4) ≤ V N := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hv : 0 < V N := by unfold V; positivity
  have ha' : (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    have ha'' : (a:ℝ) ≤ circleCut N := by exact_mod_cast hab.trans hb
    exact ha''.trans ((Nat.floor_le (Real.sqrt_nonneg _)).trans
      (Real.sqrt_le_sqrt (by linarith)))
  have hn' : Real.sqrt n ≤ (N:ℝ)^((1:ℝ)/12) := by
    have hn'' := hnV.trans (div_le_div_of_nonneg_right ha' hv.le)
    unfold V at hn''
    rw [← Real.rpow_sub hx] at hn''
    refine (Real.sqrt_le_sqrt hn'').trans ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
    norm_num
  have hlead : (a:ℝ) * Real.sqrt n * (N:ℝ)^(-(1:ℝ)/4) ≤ V N := by
    calc
      _ ≤ (N:ℝ)^((1:ℝ)/2) * (N:ℝ)^((1:ℝ)/12) * (N:ℝ)^(-(1:ℝ)/4) := by gcongr
      _ = V N := by
        rw [← Real.rpow_add hx,← Real.rpow_add hx,V]
        norm_num
  have htail : (N:ℝ)^((1:ℝ)/4) / Real.sqrt n ≤ V N :=
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))).trans hq
  exact (norm_circle_expSum_vdc2 hN (by omega) hab hb2a hb hn).trans
    (by linarith only [hlead,htail,hv])

theorem moderate_hyperbola : Moderate hyperbolaPhase Nat.sqrt := by
  intro N a b hN ha hab hb2a hb n hn hnV
  have hx : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : (N:ℝ)^((1:ℝ)/4) ≤ V N := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hv : 0 < V N := by unfold V; positivity
  have ha' : (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    have haux := (Nat.pow_le_pow_left (hab.trans hb) 2).trans (Nat.sqrt_le' N)
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast haux)
  have hlead : Real.sqrt ((n:ℝ)*N/a) ≤ V N := by
    calc
      _ ≤ Real.sqrt (((a:ℝ)/V N)*N/a) := by gcongr
      _ = Real.sqrt ((N:ℝ)/V N) := by congr 1; field_simp
      _ = V N := by
        unfold V
        rw [Real.sqrt_eq_rpow]
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (N:ℝ)]
        rw [← Real.rpow_sub hx,← Real.rpow_mul hx.le]
        norm_num
  have ht : (N:ℝ)^((1:ℝ)/2) ≤ Real.sqrt ((n:ℝ)*N) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hx.le (by exact_mod_cast hn))
  have htail : (a:ℝ)^((3:ℝ)/2) / Real.sqrt ((n:ℝ)*N) ≤ V N := by
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/2))^((3:ℝ)/2) / (N:ℝ)^((1:ℝ)/2) :=
        div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) ha' (by norm_num))
          (by positivity) ht
      _ = (N:ℝ)^((1:ℝ)/4) := by
        rw [← Real.rpow_mul hx.le,← Real.rpow_sub hx]
        norm_num
      _ ≤ V N := hq
  exact (norm_hyperbola_expSum_vdc2 hN ha hab hb2a hn).trans
    (by linarith only [hlead,htail])

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ModerateBound -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def budget (N : ℕ) : ℝ := 188000*V N*(1+Real.log N)

theorem moderate_block {P : ℕ → ℕ → ℝ} {cap : ℕ → ℕ} (h : Moderate P cap)
    {N a b : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hc : b ≤ cap N) (haN : a ≤ N) :
    |∑ i ∈ Icc a b, saw (P N i)| ≤ budget N := by
  let K := ⌊(a:ℝ) / V N⌋₊
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hV : 1 ≤ V N := Real.one_le_rpow hN1 (by norm_num)
  have hv : 0 < V N := by linarith
  have hlog := Real.log_nonneg hN1
  have hkle : (K:ℝ) ≤ (a:ℝ)/V N := Nat.floor_le (by positivity)
  have hka : K ≤ a := by exact_mod_cast hkle.trans (div_le_self (by positivity) hV)
  have hku : (a:ℝ) < ((K:ℝ)+1)*V N := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one _)
  by_cases hk : 2 ≤ K
  · have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hk0 : (0:ℝ) < K := by linarith
    have hcard : ((Icc a b).card:ℝ) ≤ 2*(a:ℝ) := by
      exact_mod_cast (show (Icc a b).card ≤ 2*a by rw [Nat.card_Icc]; omega)
    have hdiv : ((Icc a b).card:ℝ) / K ≤ 4 * V N := by
      rw [div_le_iff₀ hk0]
      nlinarith
    have hp : Prefix (Icc a b) (P N) K (5200 * V N) := by
      intro L _ hL
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _n ∈ Icc 1 L, 5200 * V N := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hn1,hnL⟩ := mem_Icc.mp hn
          exact h N a b hN (hk.trans hka) hab hb hc n hn1
            ((by exact_mod_cast hnL.trans hL : (n:ℝ) ≤ K).trans hkle)
        _ = (L:ℝ) * (5200 * V N) := by simp [Nat.card_Icc,nsmul_eq_mul]
    have hl := Real.log_nonneg hk1
    have hl' := Real.log_le_log hk0 (by exact_mod_cast hka.trans haN : (K:ℝ) ≤ N)
    refine (signed_saw _ _ hk (by positivity) hp).trans ?_
    exact mul_le_mul (by linarith only [hdiv]) (add_le_add le_rfl hl')
      (by positivity) (by positivity)
  · have hh : (K:ℝ) ≤ 1 := by exact_mod_cast (show K ≤ 1 by omega)
    refine (abs_sum_saw_Icc_le_of_small (P N) ha hb).trans ?_
    unfold budget
    nlinarith

def globalBudget (N : ℕ) : ℝ := budget N * (2 / Real.log 2 * Real.log N)

theorem moderate_global {P : ℕ → ℕ → ℝ} {cap : ℕ → ℕ} (h : Moderate P cap)
    {N : ℕ} (hN : 2 ≤ N) (hcap : cap N ≤ N) :
    |∑ i ∈ Icc 1 (cap N), saw (P N i)| ≤ globalBudget N := by
  have hln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hbud : 0 ≤ budget N := by unfold budget V; positivity
  refine (abs_sum_Icc_le_of_blocks (fun i => saw (P N i)) (budget N) hbud (cap N)
    (fun a b ha hab hb hc => moderate_block h hN ha hab hb hc (hab.trans (hc.trans hcap)))).trans ?_
  exact mul_le_mul_of_nonneg_left (natLog_add_one_le N (cap N) hN hcap) hbud

theorem moderate_all {N : ℕ} (hN : 2 ≤ N) : bothErrors N ≤ 20 + 8*globalBudget N := by
  have h1 : 1 ≤ N := by omega
  have hc : |circleSawSum N| ≤ globalBudget N :=
    moderate_global moderate_circle hN (circleCut_le N hN)
  have hd : |divisorSawSum N| ≤ globalBudget N :=
    moderate_global moderate_hyperbola hN (Nat.sqrt_le_self N)
  obtain ⟨h1,h2⟩ := abs_le.mp (abs_circleError_add_sawSum_le N h1)
  obtain ⟨h3,h4⟩ := abs_le.mp (abs_divisorError_add_sawSum_le N (by omega))
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ProvedRanges -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem total_of_wide_epsilon {ε : ℝ} (hε : 23/1248 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := (ε-23/1248)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 20 + 8 * (188000*(1+1/δ)) * (2 / Real.log 2 * (1/δ))
  refine ⟨C, by dsimp [C]; positivity, fun N hN => ?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0:ℝ) < N := by linarith
  have hl := Real.log_nonneg h1
  have hd1 := Real.one_le_rpow h1 hd.le
  have hv : 0 < V N := by unfold V; positivity
  have hlg : Real.log N ≤ 1/δ * (N:ℝ)^δ := by
    rw [one_div,inv_mul_eq_div]
    exact Real.log_le_rpow_div hx.le hd
  have hlg1 : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul]
    exact add_le_add hd1 hlg
  have hr : V N * (N:ℝ)^δ * (N:ℝ)^δ = (N:ℝ)^(((131:ℝ)/416)+ε) := by
    unfold V
    rw [← Real.rpow_add hx,← Real.rpow_add hx]
    congr 1
    unfold δ
    ring
  have hr1 : 1 ≤ (N:ℝ)^(((131:ℝ)/416)+ε) :=
    Real.one_le_rpow h1 (by linarith)
  refine (moderate_all hN).trans ?_
  unfold globalBudget budget
  calc
    _ ≤ 20*(N:ℝ)^(((131:ℝ)/416)+ε) +
        8*(188000*V N*((1+1/δ)*(N:ℝ)^δ)*(2/Real.log 2*(1/δ*(N:ℝ)^δ))) := by
      exact add_le_add (by linarith only [hr1]) (by gcongr)
    _ = _ := by rw [← hr]; unfold C; ring

/-- This is unconditional on the indicated argument/epsilon ranges.
The complementary range, not an auxiliary assumption, is what remains open. -/
theorem frozen_on_proved_ranges :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → (23/1248 < ε ∨ N ∉ exceptions N) →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) := by
  refine ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  have hh : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (23/1248 < ε ∨ N ∉ exceptions N) →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
    by_cases hwide : 23/1248 < ε
    · obtain ⟨C,hC,hbed⟩ := total_of_wide_epsilon hwide
      exact ⟨C,hC,fun N hN _ => hbed N hN⟩
    · refine ⟨1,one_pos,fun N hN h => ?_⟩
      have hgood := h.resolve_left hwide
      have ha : bothErrors N ≤ U N := le_of_not_gt (fun hb =>
        hgood (mem_exceptions.mpr ⟨hN,le_rfl,hb⟩))
      rw [one_mul]
      exact ha.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith))
  obtain ⟨C,hC,hbed⟩ := hh
  exact ⟨C,hC,fun N hN h => max_le_iff.mp (hbed N hN h)⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
