import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055
import Conjectures.TwinPrimes.RefinedChenCount1715218.PascadiPack076
import Conjectures.TwinPrimes.RefinedChenCount1715218.LirawPack071
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RefinedChenCount1715218.PascadiPack077
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

open TwinSwitch.Disp

section PartPoissonReflect

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Chen1715.Pascadi
open scoped Classical

namespace Chen1715.High

noncomputable section

theorem bumpC_reflect (x : ℝ) : bumpC (3-x) = bumpC x := by
  unfold bumpC bumpFun
  exact_mod_cast (show smoothBump (3-x) = smoothBump x from by
    convert smoothBump.sub (x-3/2) using 2 <;> ring)

private theorem reflected_divisibility {d i M m : ℕ} (hm : m ≤ 3*M) :
    d ∣ m*i+2 ↔
      ((3*M-m:ℕ):ℤ)*(i:ℤ)-(3*(M:ℤ))*(i:ℤ) ≡ 2 [ZMOD (d:ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have he : 2-(((3*M-m:ℕ):ℤ)*(i:ℤ)-(3*(M:ℤ))*(i:ℤ)) = ((m*i+2:ℕ):ℤ) := by
    rw [Int.ofNat_sub hm]
    push_cast
    ring
  rw [he,Int.natCast_dvd_natCast]

private theorem sum_open_endpoint (M : ℕ) (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Icc 1 (3*M)).filter P, bumpC ((n:ℝ)/M)) =
      ∑ n ∈ (Ioo 0 (3*M)).filter P, bumpC ((n:ℝ)/M) := by
  symm
  apply sum_subset (filter_subset_filter _ (fun n hn => by
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hn
    exact mem_Icc.mpr ⟨h₁,h₂.le⟩))
  intro n hn hn'
  have hmem := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem.1
  have he : n = 3*M := by
    by_contra h
    exact hn' (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h₁,lt_of_le_of_ne h₂ h⟩,hmem.2⟩)
  subst n
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hh : ((3*M:ℕ):ℝ)/M = 3 := by push_cast; field_simp
  rw [hh,bumpC,bumpFun_eq_zero_of_ge (by norm_num),Complex.ofReal_zero]

theorem pairCount_reflected {M q t u i j : ℕ} {μ : ℤ} (hM : 0 < M)
    (hμ : ∀ z : ℤ,
      (z*(i:ℤ) ≡ 2 [ZMOD (q:ℤ)*t]) ∧ (z*(j:ℤ) ≡ 2 [ZMOD (q:ℤ)*u]) ↔
      z ≡ μ [ZMOD (q:ℤ)*t*u]) :
    pairCount M q t u i j =
      ∑ n ∈ (Icc 1 (3*M)).filter (fun n : ℕ =>
        (n:ℤ) ≡ 3*(M:ℤ)+μ [ZMOD ((q*t*u:ℕ):ℤ)]), bumpC ((n:ℝ)/M) := by
  unfold pairCount
  rw [sum_open_endpoint M hM, sum_open_endpoint M hM]
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have refl (m : ℕ) (hm : m ≤ 3*M) :
      (q*t ∣ m*i+2 ∧ q*u ∣ m*j+2) ↔
        ((3*M-m:ℕ):ℤ) ≡ 3*(M:ℤ)+μ [ZMOD ((q*t*u:ℕ):ℤ)] := by
    rw [reflected_divisibility (i := i) hm,reflected_divisibility (i := j) hm]
    push_cast
    simp_rw [← sub_mul]
    rw [hμ]
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    rw [show μ-(↑(3*M-m)-3*(M:ℤ)) = 3*(M:ℤ)+μ-↑(3*M-m) by ring]
  refine sum_nbij' (fun m => 3*M-m) (fun n => 3*M-n) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm',hd⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hm'
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,(refl m h₂.le).mp hd⟩
  · intro n hn
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hn'
    have he : 3*M-(3*M-n) = n := by omega
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
      (refl (3*M-n) (by omega)).mpr (he.symm ▸ hd)⟩
  · intro m hm
    have := (mem_Ioo.mp (mem_filter.mp hm).1).2
    omega
  · intro n hn
    have := (mem_Ioo.mp (mem_filter.mp hn).1).2
    omega
  · intro m hm
    have h := (mem_Ioo.mp (mem_filter.mp hm).1).2.le
    have hr : ((3*M-m:ℕ):ℝ)/M = 3-(m:ℝ)/M := by
      rw [Nat.cast_sub h]
      push_cast
      field_simp
    rw [hr,bumpC_reflect]

private theorem coprime_pair_q {q i j : ℕ} (hij : i.Coprime j) (hm : i ≡ j [MOD q]) :
    i.Coprime q ∧ j.Coprime q := by
  have h (i j : ℕ) (hij : i.Coprime j) (hm : i ≡ j [MOD q]) : i.Coprime q := by
    let d := i.gcd q
    have hd : d ∣ i := Nat.gcd_dvd_left _ _
    have hq : d ∣ q := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.modEq_zero_iff_dvd.mp ((hm.of_dvd hq).symm.trans hd.modEq_zero_nat)
    have h1 : d ∣ 1 := by rw [← hij.gcd_eq_one]; exact Nat.dvd_gcd hd hdj
    exact Nat.dvd_one.mp h1
  exact ⟨h i j hij hm,h j i hij.symm hm.symm⟩

theorem pairCount_poisson (P : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {M H q t u i j : ℕ},
    0 < M → 0 < q → 0 < t → 0 < u → 0 < i → 0 < j →
    pairCond q i j → modCond i j t u →
    ‖pairCount M q t u i j -
      (jointZero M q t u+(M:ℂ)*pairKernel M (freqs H) (fun _ => 1) q i j t u)‖ ≤
      C*((q*t*u:ℕ):ℝ)/M * (((q*t*u:ℕ):ℝ)/(((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hPoisson⟩ := finite_poisson_bump P
  refine ⟨C,hC,?_⟩
  intro M H q t u i j hM hq ht hu hi hj hp hg
  obtain ⟨hiQ,hjQ⟩ := coprime_pair_q hp.2.1 hp.2.2
  obtain ⟨μ,hμ,harg⟩ := jointResidue hq ht hu hi hj hp.2.1 hg.1
    (hiQ.mul_right hg.2.2.2.1) (hjQ.mul_right hg.2.2.2.2) hp.2.2
  let d := q*t*u
  have he := hPoisson d (3*M) H (3*(M:ℤ)+μ) 0 M
    (Nat.mul_pos (Nat.mul_pos hq ht) hu) le_rfl (by positivity) (by push_cast; ring_nf; rfl)
  have hD : (d:ℝ) = (q:ℝ)*t*u := by simp [d,Nat.cast_mul]
  have hphase (h : ℤ) :
      eC ((h:ℝ)*((((3*(M:ℤ)+μ):ℤ):ℝ)-0)/d) =
        eC ((h:ℝ)*(3*(M:ℝ))/d) * jointPhase q t u i j h := by
    unfold jointPhase phaseInv
    rw [← eC_add,← eC_add]
    congr 1
    have h' : (μ:ℝ)/(d:ℝ) =
        2*(compDiv q i j:ℝ)*WeakChen17693.rChen_zmodInvNat (i*u) (j*t)/((i:ℝ)*u)
          + 2/((d:ℝ)*i) := by simpa only [hD,compDiv] using harg
    push_cast
    rw [← hD]
    calc
      _ = (h:ℝ)*(3*(M:ℝ))/d+(h:ℝ)*((μ:ℝ)/d) := by ring
      _ = _ := by rw [h']; ring
  have hzero : (0:ℤ) ∈ Icc (-(H:ℤ)) H := by simp
  have hsum :
      (((M:ℝ)/d:ℝ):ℂ) * ∑ h ∈ Icc (-(H:ℤ)) H,
        bumpHat ((h:ℝ)*M/d)*eC ((h:ℝ)*((((3*(M:ℤ)+μ):ℤ):ℝ)-0)/d) =
        jointZero M q t u+(M:ℂ)*pairKernel M (freqs H) (fun _ => 1) q i j t u := by
    rw [← add_sum_erase _ _ hzero,mul_add]
    congr 1
    · simp [jointZero,d,eC_zero]
    · unfold pairKernel
      simp only [← hD]
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [hphase]
      simp only [one_mul,Complex.ofReal_div,Complex.ofReal_natCast]
      ring
  simp only [sub_zero] at he
  have hsame : (∑ m ∈ (Icc 1 (3*M)).filter (fun m : ℕ => (m:ℤ) ≡ 3*(M:ℤ)+μ [ZMOD (d:ℤ)]),
      bumpC ((m:ℝ)/M)) = pairCount M q t u i j := (pairCount_reflected hM hμ).symm
  rw [hsame] at he
  norm_num only [sub_zero] at hsum
  rw [hsum] at he
  exact he.trans_eq (by unfold d; ring)

end
end Chen1715.High

end PartPoissonReflect

section PartPoissonFold

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Chen1715.Pascadi
open scoped Classical ComplexConjugate

namespace Chen1715.High

noncomputable section

def shortWeight (N : ℕ) (F : ℕ → ℝ) (i : ℕ) : ℂ :=
  if i ∈ Ioc N (2*N) then (F i:ℂ) else 0

def supportedWeight (T : Finset ℕ) (e : ℕ) (β : ℕ → ℂ) (t : ℕ) : ℂ :=
  if t ∈ inner T e then β t else 0

private theorem rawInner_kernel (β : ℕ → ℂ) (M H T q i j : ℕ) :
    rawInner β M H T (-3*(M:ℝ)) q i j =
      ∑ t ∈ Icc T (4*T), ∑ u ∈ Icc T (4*T),
        if modCond i j t u then β t * conj (β u) *
          pairKernel M (freqs H) (fun _ => 1) q i j t u else 0 := by
  unfold rawInner
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro u hu
  by_cases hg : modCond i j t u
  · rw [ite_eq_left hg,ite_eq_left hg]
    simp only [pairKernel,mul_sum,smoothPhase,jointPhase,one_mul]
    apply sum_congr rfl
    intro h hh
    push_cast
    have he : -(h:ℝ)*(-3*(M:ℝ))/((q:ℝ)*t*u) =
        (h:ℝ)*(3*(M:ℝ))/((q:ℝ)*t*u) := by ring
    rw [he]
    ring
  · simp [hg]

private theorem subwindow {N : ℕ} : Ioc N (2*N) ⊆ Icc N (2*N) :=
  fun _ hi => mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩

theorem weightedPairs_kernel_eq_rawE (M H N Q R S e : ℕ) {T : Finset ℕ}
    (hT : T ⊆ bulkT R S) (β : ℕ → ℂ) (F : ℕ → ℝ) :
    weightedPairs N Q T β F e
      (fun q t u i j => pairKernel M (freqs H) (fun _ => 1) q i j t u) =
      Li.rawE (shortWeight N F) (supportedWeight T e β) e M N Q R S H (-3*(M:ℝ)) := by
  have hOuter : Li.outerE e N Q =
      (qWindow Q ×ˢ (Icc N (2*N) ×ˢ Icc N (2*N))).filter (fun p =>
        p.1.Coprime e ∧ p.2.1.Coprime e ∧ p.2.2.Coprime e ∧
          p.2.1 % e = p.2.2 % e ∧ pairCond p.1 p.2.1 p.2.2) := by
    ext p
    simp only [Li.outerE,mem_filter,mem_outerSet,mem_product]
    tauto
  unfold Li.rawE weightedPairs outer
  rw [hOuter]
  simp only [sum_filter,sum_product]
  apply sum_congr rfl
  intro q hq
  by_cases hqe : q.Coprime e
  · rw [ite_eq_left hqe]
    rw [mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset subwindow ?_)
    · intro i hi
      rw [mul_sum]
      refine (sum_congr rfl ?_).trans (sum_subset subwindow ?_)
      · intro j hj
        by_cases hp : pairCond q i j
        · by_cases he : i.Coprime e ∧ j.Coprime e ∧ i % e = j % e
          · have he' : i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j :=
              ⟨he.1,he.2.1,he.2.2,hp⟩
            have he'' : q.Coprime e ∧ i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧
                pairCond q i j := ⟨hqe,he'⟩
            rw [ite_eq_left he',ite_eq_left he'',rawInner_kernel]
            simp only [shortWeight,ite_eq_left hi,ite_eq_left hj,Complex.conj_ofReal,bumpC]
            have hsub : inner T e ⊆ Icc (R*S) (4*(R*S)) := fun t ht =>
              (mem_filter.mp (hT (mem_filter.mp ht).1)).1
            have hf (t : ℕ) (ht : t ∈ inner T e) :
                (∑ u ∈ inner T e, if modCond i j t u then β t*conj (β u)*
                    pairKernel M (freqs H) (fun _ => 1) q i j t u else 0) =
                ∑ u ∈ Icc (R*S) (4*(R*S)),
                  if modCond i j t u then supportedWeight T e β t*conj (supportedWeight T e β u)*
                    pairKernel M (freqs H) (fun _ => 1) q i j t u else 0 := by
              refine (sum_congr rfl ?_).trans (sum_subset hsub ?_)
              · intro u hu
                simp only [supportedWeight,ite_eq_left ht,ite_eq_left hu]
              · intro u _ hu
                by_cases h : modCond i j t u <;> simp [h,supportedWeight,hu]
            have hf' :
                (∑ t ∈ inner T e, ∑ u ∈ inner T e,
                  if modCond i j t u then β t*conj (β u)*
                    pairKernel M (freqs H) (fun _ => 1) q i j t u else 0) =
                ∑ t ∈ Icc (R*S) (4*(R*S)), ∑ u ∈ Icc (R*S) (4*(R*S)),
                  if modCond i j t u then supportedWeight T e β t*conj (supportedWeight T e β u)*
                    pairKernel M (freqs H) (fun _ => 1) q i j t u else 0 := by
              refine (sum_congr rfl hf).trans (sum_subset hsub ?_)
              intro t _ ht
              apply sum_eq_zero
              intro u hu
              by_cases h : modCond i j t u <;> simp [h,supportedWeight,ht]
            rw [hf']
            ring
          · have he' : ¬(i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j) :=
              fun h => he ⟨h.1,h.2.1,h.2.2.1⟩
            simp [he',hp,he,hqe]
        · simp [hp,hqe]
      · intro j _ hj
        simp [shortWeight,hj]
    · intro i _ hi
      simp [shortWeight,hi]
  · rw [ite_eq_right hqe]
    apply Eq.symm
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right (fun h => hqe h.1)

theorem weightedPairs_sub (N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ)
    (F : ℕ → ℝ) (e : ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    weightedPairs N Q T β F e (fun q t u i j => f q t u i j-g q t u i j) =
      weightedPairs N Q T β F e f-weightedPairs N Q T β F e g := by
  unfold weightedPairs
  simp only [← sum_sub_distrib,← mul_sub]
  apply sum_congr rfl
  intro q hq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split_ifs with hp
  · rw [← mul_sub,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    split_ifs <;> ring
  · ring

theorem weightedPairs_mul (N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ)
    (F : ℕ → ℝ) (e : ℕ) (c : ℂ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    weightedPairs N Q T β F e (fun q t u i j => c*g q t u i j) =
      c*weightedPairs N Q T β F e g := by
  unfold weightedPairs
  simp only [mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split_ifs with hp
  · simp only [mul_sum]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro u hu
    split_ifs <;> ring
  · simp

def poissonError (M H q t u i j : ℕ) : ℂ :=
  pairCount M q t u i j - (jointZero M q t u+
    (M:ℂ)*pairKernel M (freqs H) (fun _ => 1) q i j t u)

theorem weightedPairs_poisson (M H N Q R S e : ℕ) {T : Finset ℕ}
    (hT : T ⊆ bulkT R S) (β : ℕ → ℂ) (F : ℕ → ℝ) :
    weightedPairs N Q T β F e (pairCount M) -
      weightedPairs N Q T β F e (fun q t u _ _ => jointZero M q t u) =
        (M:ℂ)*Li.rawE (shortWeight N F) (supportedWeight T e β) e M N Q R S H (-3*(M:ℝ)) +
          weightedPairs N Q T β F e (poissonError M H) := by
  rw [← weightedPairs_kernel_eq_rawE M H N Q R S e hT β F,← weightedPairs_mul]
  unfold poissonError
  have h (q t u i j : ℕ) :
      pairCount M q t u i j - (jointZero M q t u+
        (M:ℂ)*pairKernel M (freqs H) (fun _ => 1) q i j t u) =
      (pairCount M q t u i j-jointZero M q t u) -
        (M:ℂ)*pairKernel M (freqs H) (fun _ => 1) q i j t u := by ring
  simp_rw [h,weightedPairs_sub]
  ring

end
end Chen1715.High

end PartPoissonFold

section PartPoissonError

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.High

noncomputable section

theorem weightedPairs_norm_le {N Q R S e : ℕ} {T : Finset ℕ} (hT : T ⊆ bulkT R S)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) {A B E : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ A)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ B)
    (hg : ∀ q ∈ outer Q e, ∀ i ∈ Ioc N (2*N), ∀ j ∈ Ioc N (2*N),
      ∀ t ∈ inner T e, ∀ u ∈ inner T e,
      pairCond q i j → modCond i j t u → ‖g q t u i j‖ ≤ E) :
    ‖weightedPairs N Q T β F e g‖ ≤
      (3*(Q:ℝ))*N^2*(4*(R:ℝ)*S)^2*A^2*B^2*E := by
  have hOut : ((outer Q e).card:ℝ) ≤ 3*Q := by
    have h₀ : outer Q e ⊆ Icc 1 (3*Q) := fun q hq =>
      (mem_filter.mp (mem_filter.mp hq).1).1
    exact_mod_cast ((card_le_card h₀).trans (by simp))
  have hIn : ((inner T e).card:ℝ) ≤ 4*(R:ℝ)*S := by
    have h₀ : inner T e ⊆ Icc (R*S) (4*(R*S)) := fun t ht =>
      (mem_filter.mp (hT (mem_filter.mp ht).1)).1
    have hPos : 0 < R*S ∨ inner T e = ∅ := by
      by_cases ht : R*S = 0
      · right
        apply eq_empty_iff_forall_notMem.mpr
        intro t hg
        have hh := mem_filter.mp (hT (mem_filter.mp hg).1)
        have hzero : t = 0 := by
          have := (mem_Icc.mp hh.1).2
          omega
        simpa [hzero] using hh.2
      · exact Or.inl (Nat.pos_of_ne_zero ht)
    rcases hPos with hPos | hEmpty
    · have h₁' : (Icc (R*S) (4*(R*S))).card ≤ 4*(R*S) := by rw [Nat.card_Icc]; omega
      exact_mod_cast ((card_le_card h₀).trans (by simpa only [mul_assoc] using h₁'))
    · simp [hEmpty]
      positivity
  have hShort : ((Ioc N (2*N)).card:ℝ) = N := by simp [Nat.card_Ioc]; omega
  have hInner (q : ℕ) (hq : q ∈ outer Q e) (i : ℕ) (hi : i ∈ Ioc N (2*N))
      (j : ℕ) (hj : j ∈ Ioc N (2*N)) (hp : pairCond q i j) :
      ‖∑ t ∈ inner T e, ∑ u ∈ inner T e, if modCond i j t u then
        β t*conj (β u)*g q t u i j else 0‖ ≤ (4*(R:ℝ)*S)^2*B^2*E := by
    have hh (t : ℕ) (ht : t ∈ inner T e) (u : ℕ) (hu : u ∈ inner T e) :
        ‖if modCond i j t u then β t*conj (β u)*g q t u i j else 0‖ ≤ B^2*E := by
      split_ifs with h
      · rw [norm_mul,norm_mul,RCLike.norm_conj,pow_two]
        exact mul_le_mul (mul_le_mul (hβ t (mem_filter.mp ht).1) (hβ u (mem_filter.mp hu).1)
          (norm_nonneg _) hB) (hg q hq i hi j hj t ht u hu hp h) (norm_nonneg _) (by positivity)
      · simpa using mul_nonneg (sq_nonneg B) hE
    calc
      _ ≤ ∑ t ∈ inner T e, ∑ u ∈ inner T e,
          ‖if modCond i j t u then β t*conj (β u)*g q t u i j else 0‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _t ∈ inner T e, ∑ _u ∈ inner T e, B^2*E := sum_le_sum fun t ht =>
        sum_le_sum fun u hu => hh t ht u hu
      _ = ((inner T e).card:ℝ)^2*B^2*E := by simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have hTerm (q : ℕ) (hq : q ∈ outer Q e) (i : ℕ) (hi : i ∈ Ioc N (2*N))
      (j : ℕ) (hj : j ∈ Ioc N (2*N)) :
      ‖if i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j then
        (F i:ℂ)*(F j:ℂ)*∑ t ∈ inner T e, ∑ u ∈ inner T e,
          if modCond i j t u then β t * conj (β u) * g q t u i j else 0 else 0‖ ≤
      A^2*((4*(R:ℝ)*S)^2*B^2*E) := by
    split_ifs with h
    · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,pow_two]
      exact mul_le_mul (mul_le_mul (hF i hi) (hF j hj) (abs_nonneg _) hA)
        (hInner q hq i hi j hj h.2.2.2) (norm_nonneg _) (by positivity)
    · simp; positivity
  unfold weightedPairs
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ outer Q e, (N:ℝ)^2*(A^2*((4*(R:ℝ)*S)^2*B^2*E)) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul]
      have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
        simp only [bumpC,Complex.norm_real,Real.norm_of_nonneg (bumpFun_nonneg _)]
        exact bumpFun_le_one _
      have hs := (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans (sum_le_sum fun j hj => hTerm q hq i hi j hj))
      refine (mul_le_mul hb hs (norm_nonneg _) zero_le_one).trans_eq ?_
      simp only [one_mul,sum_const,nsmul_eq_mul,hShort]
      ring
    _ = ((outer Q e).card:ℝ)*N^2*(4*(R:ℝ)*S)^2*A^2*B^2*E := by
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr

theorem weightedPairs_poisson_error {M H N Q R S e : ℕ} {T : Finset ℕ} (hT : T ⊆ bulkT R S)
    (β : ℕ → ℂ) (F : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 < M) (hR : 0 < R) (hS : 0 < S)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ A) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ‖weightedPairs N Q T β F e (poissonError M H)‖ ≤
        (3*(Q:ℝ))*N^2*(4*(R:ℝ)*S)^2*A^2*B^2 *
          (C*(48*baseModulus Q R S/M)*
            (48*baseModulus Q R S/(((H+1:ℕ):ℝ)*M))^P) := by
  obtain ⟨C,hC,hP⟩ := pairCount_poisson P
  refine ⟨C,hC,?_⟩
  have hbase : 0 ≤ baseModulus Q R S := by unfold baseModulus; positivity
  apply weightedPairs_norm_le hT β F _ hA hB (by positivity) hF hβ
  intro q hq i hi j hj t ht u hu hp hg
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp (mem_filter.mp (hT (mem_filter.mp ht).1)).1
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (mem_filter.mp (hT (mem_filter.mp hu).1)).1
  have hT₀ := Nat.mul_pos hR hS
  have hi₁ : 0 < i := (Nat.zero_le N).trans_lt (mem_Ioc.mp hi).1
  have hj₁ : 0 < j := (Nat.zero_le N).trans_lt (mem_Ioc.mp hj).1
  have hh := hP (H := H) hM hq₁ (hT₀.trans_le ht₁) (hT₀.trans_le hu₁) hi₁ hj₁ hp hg
  have hd : ((q*t*u:ℕ):ℝ) ≤ 48*baseModulus Q R S := by
    unfold baseModulus
    push_cast
    have hq' : (q:ℝ) ≤ 3*Q := by exact_mod_cast hq₂
    have ht' : (t:ℝ) ≤ 4*((R:ℝ)*S) := by exact_mod_cast ht₂
    have hu' : (u:ℝ) ≤ 4*((R:ℝ)*S) := by exact_mod_cast hu₂
    calc
      _ ≤ (3*(Q:ℝ))*(4*((R:ℝ)*S))*(4*((R:ℝ)*S)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ C*((q*t*u:ℕ):ℝ)/M * (((q*t*u:ℕ):ℝ)/(((H+1:ℕ):ℝ)*M))^P := hh
    _ ≤ _ := by
      rw [mul_div_assoc]
      gcongr

theorem eventually_weightedPairs_poisson_error (A B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℕ, ∀ᶠ x : ℝ in atTop, ∀ {M H N Q R S e : ℕ} {T : Finset ℕ}
      (hT : T ⊆ bulkT R S) (β : ℕ → ℂ) (F : ℕ → ℝ),
      0 < M → 0 < R → 0 < S → (N:ℝ) ≤ 2*x → (Q:ℝ) ≤ 2*x →
      (R:ℝ) ≤ 2*x → (S:ℝ) ≤ 2*x →
      x^δ*baseModulus Q R S/M ≤ ((H+1:ℕ):ℝ) →
      (∀ i ∈ Ioc N (2*N), |F i| ≤ x^B) →
      (∀ t ∈ T, ‖β t‖ ≤ x^B) →
      ‖weightedPairs N Q T β F e (poissonError M H)‖ ≤ (log x)^(-((A:ℕ):ℝ)) := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((13+4*(B:ℝ))/δ)
  have hP' : 13+4*(B:ℝ) < (P:ℝ)*δ := (div_lt_iff₀ hδ).mp hP
  let g : ℝ := (P:ℝ)*δ-(12+4*(B:ℝ))
  have hg : 0 < g := by dsimp [g]; linarith only [hP']
  obtain ⟨C,hC,hCerr⟩ := pairCount_poisson P
  let L : ℝ := 24*16^2*1536*C*48^P
  refine ⟨P,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_power_log_le L 0 (A:ℝ) hg] with x hx hL
  intro M H N Q R S e T hT β F hM hR hS hN hQ hRR hSS hHY hF hβ
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hMp : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hbase : 0 ≤ baseModulus Q R S := by unfold baseModulus; positivity
  have hratio : 48*baseModulus Q R S/(((H+1:ℕ):ℝ)*M) ≤ 48*x^(-δ) := by
    rw [rpow_neg hx₀.le, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (rpow_pos_of_pos hx₀ _)).mpr
    have hh := (div_le_iff₀ hMp).mp hHY
    linarith only [hh, show 48*baseModulus Q R S*x^δ = 48*(x^δ*baseModulus Q R S) by ring,
      show (48:ℝ)*(((H+1:ℕ):ℝ)*M) = 48*(((H+1:ℕ):ℝ)*M) by rfl]
  have hD : 48*baseModulus Q R S/M ≤ 1536*x^5 := by
    unfold baseModulus
    calc
      _ ≤ 48*((2*x)*(2*x)^2*(2*x)^2)/1 := by
        have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
        gcongr
      _ = _ := by ring
  have hE : ∀ q ∈ outer Q e, ∀ i ∈ Ioc N (2*N), ∀ j ∈ Ioc N (2*N),
      ∀ t ∈ inner T e, ∀ u ∈ inner T e,
      pairCond q i j → modCond i j t u → ‖poissonError M H q t u i j‖ ≤
        C*(1536*x^5)*(48*x^(-δ))^P := by
    intro q hq i hi j hj t ht u hu hp hd
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp (mem_filter.mp (hT (mem_filter.mp ht).1)).1
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (mem_filter.mp (hT (mem_filter.mp hu).1)).1
    have hT₀ := Nat.mul_pos hR hS
    have hi₁ : 0 < i := (Nat.zero_le N).trans_lt (mem_Ioc.mp hi).1
    have hj₁ : 0 < j := (Nat.zero_le N).trans_lt (mem_Ioc.mp hj).1
    have hD' : ((q*t*u:ℕ):ℝ) ≤ 48*baseModulus Q R S := by
      unfold baseModulus
      push_cast
      have hq' : (q:ℝ) ≤ 3*Q := by exact_mod_cast hq₂
      have ht' : (t:ℝ) ≤ 4*((R:ℝ)*S) := by exact_mod_cast ht₂
      have hu' : (u:ℝ) ≤ 4*((R:ℝ)*S) := by exact_mod_cast hu₂
      calc
        _ ≤ (3*(Q:ℝ))*(4*((R:ℝ)*S))*(4*((R:ℝ)*S)) := by gcongr
        _ = _ := by ring
    refine (hCerr hM hq₁ (hT₀.trans_le ht₁) (hT₀.trans_le hu₁) hi₁ hj₁ hp hd).trans ?_
    have h₁ := (div_le_div_of_nonneg_right hD' hMp.le).trans hD
    have h₂ := (div_le_div_of_nonneg_right hD' (by positivity)).trans hratio
    rw [mul_div_assoc]
    gcongr
  refine (weightedPairs_norm_le hT β F _ (A := x^B) (B := x^B)
    (by positivity) (by positivity) (by positivity) hF hβ hE).trans ?_
  calc
    _ ≤ (3*(2*x))*(2*x)^2*(4*(2*x)*(2*x))^2*(x^B)^2*(x^B)^2*
        (C*(1536*x^5)*(48*x^(-δ))^P) := by gcongr
    _ = L*x^(-g) := by
      unfold L g
      rw [mul_pow (48:ℝ) (x^(-δ)), ← rpow_mul_natCast hx₀.le]
      have hh : x^(12+4*B) = x^12*(x^B)^4 := by
        rw [pow_add,pow_mul']
      rw [show -(↑P*δ-(12+4*(B:ℝ))) = ((12+4*B:ℕ):ℝ)+(-δ)*(P:ℝ) by push_cast; ring,
        rpow_add hx₀,rpow_natCast,hh]
      ring
    _ ≤ _ := by simpa using hL

end
end Chen1715.High

end PartPoissonError

section PartPoissonSmooth

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Chen1715.Pascadi
open scoped Classical ComplexConjugate

namespace Chen1715.High

noncomputable section

theorem pairKernel_smooth_compare (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M q t u i j : ℕ}, 0 < H → 0 < M → 0 < q → 0 < t → 0 < u →
      ‖pairKernel M (freqs (2*H)) (cutoffWeight H) q i j t u -
        pairKernel M (freqs H) (fun _ => 1) q i j t u‖ ≤
        C/(M:ℝ) * (((q:ℝ)*t*u)/((H:ℝ)*M))^P := by
  obtain ⟨C,hC,hdec⟩ := bumpHat_decay (P+1)
  refine ⟨4*C,by positivity,?_⟩
  intro H M q t u i j hH hM hq ht hu
  let d : ℝ := (q:ℝ)*t*u
  have hd : 0 < d := by dsimp [d]; positivity
  have hM' : 0 < (M:ℝ) := by positivity
  have hH' : 0 < (H:ℝ) := by positivity
  let F (h : ℤ) : ℂ := cutoffWeight H h *
    (bumpHat ((h:ℝ)*M/d)*eC ((h:ℝ)*(3*(M:ℝ))/d)/(d:ℂ))*jointPhase q t u i j h
  have hF : pairKernel M (freqs H) (fun _ => 1) q i j t u = ∑ h ∈ freqs H,F h := by
    unfold pairKernel
    apply sum_congr rfl
    intro h hh
    simp only [F,cutoffWeight_one hH hh,d,one_mul]
  have hmem := freqs_subset (show H ≤ 2*H by omega)
  change ‖(∑ h ∈ freqs (2*H), F h) - pairKernel M (freqs H) (fun _ => 1) q i j t u‖ ≤ _
  rw [hF,← sum_sdiff_eq_sub hmem]
  have hCard' : (((freqs (2*H) \ freqs H).card : ℕ) : ℝ) ≤ 4*H := by
    have hh := card_le_card ((sdiff_subset : freqs (2*H) \ freqs H ⊆ freqs (2*H)))
    have hz : (0:ℤ) ∈ Icc (-((2*H:ℕ):ℤ)) ((2*H:ℕ):ℤ) := by simp
    have hb : (freqs (2*H)).card = 4*H := by
      rw [freqs,card_erase_of_mem hz,Int.card_Icc]
      push_cast
      omega
    exact_mod_cast (hh.trans_eq hb)
  have hFle (h : ℤ) (hh : h ∈ freqs (2*H) \ freqs H) :
      ‖F h‖ ≤ C/(d*(H*M/d)^(P+1)) := by
    have hn := (mem_erase.mp (mem_sdiff.mp hh).1).1
    have hlow := freq_abs_gt hn (mem_sdiff.mp hh).2
    have hArg : H*M/d ≤ 1+|(h:ℝ)*M/d| := by
      rw [abs_div,abs_mul,abs_of_pos hM',abs_of_pos hd]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hM'.le) hd.le).trans
        (le_add_of_nonneg_left zero_le_one)
    have hphase : ‖jointPhase q t u i j h‖ = 1 := by simp [jointPhase,phaseInv,norm_eC]
    have hbound := hdec ((h:ℝ)*M/d)
    have hB : ‖bumpHat ((h:ℝ)*M/d)‖ ≤ C/(H*M/d)^(P+1) :=
      hbound.trans (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hArg _))
    unfold F
    rw [norm_mul,hphase,mul_one,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,
      norm_mul,norm_eC,mul_one,← mul_div_assoc]
    rw [show C/(d*(H*M/d)^(P+1)) = (C/(H*M/d)^(P+1))/d by ring]
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using
        mul_le_mul (cutoffWeight_norm_le _ _) hB (norm_nonneg _) (by norm_num)) hd.le
  calc
    _ ≤ ∑ h ∈ freqs (2*H) \ freqs H, ‖F h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ freqs (2*H) \ freqs H, C/(d*(H*M/d)^(P+1)) := sum_le_sum hFle
    _ ≤ 4*H*(C/(d*(H*M/d)^(P+1))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard' (by positivity)
    _ = _ := by
      rw [pow_succ]
      have hr : (H*M/d : ℝ)⁻¹ = d/(H*M) := inv_div _ _
      rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← inv_pow, hr]
      change 4*(H:ℝ)*(C*((d/((H:ℝ)*M))*(d/((H:ℝ)*M))^P*d⁻¹)) =
        4*C/(M:ℝ)*(d/((H:ℝ)*M))^P
      field_simp

def poissonSmoothError (M H q t u i j : ℕ) : ℂ :=
  pairCount M q t u i j - (jointZero M q t u+
    (M:ℂ)*pairKernel M (freqs (2*H)) (cutoffWeight H) q i j t u)

theorem pairCount_poisson_smooth (P : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {M H q t u i j : ℕ},
    0 < H → 0 < M → 0 < q → 0 < t → 0 < u → 0 < i → 0 < j →
    pairCond q i j → modCond i j t u →
    ‖poissonSmoothError M H q t u i j‖ ≤
      C*(1+((q*t*u:ℕ):ℝ)/M) * (((q*t*u:ℕ):ℝ)/((H:ℝ)*M))^P := by
  obtain ⟨C,hC,hHard⟩ := pairCount_poisson P
  obtain ⟨D,hD,hSoft⟩ := pairKernel_smooth_compare P
  refine ⟨C+D,by positivity,?_⟩
  intro M H q t u i j hH hM hq ht hu hi hj hp hm
  let d : ℝ := (q:ℝ)*t*u
  let D₀ := pairKernel M (freqs H) (fun _ => 1) q i j t u
  let D₁ := pairKernel M (freqs (2*H)) (cutoffWeight H) q i j t u
  have hM' : 0 < (M:ℝ) := by positivity
  have hA := hHard (H := H) hM hq ht hu hi hj hp hm
  have hB := hSoft (i := i) (j := j) hH hM hq ht hu
  have he :
      poissonSmoothError M H q t u i j = poissonError M H q t u i j + (M:ℂ)*(D₀-D₁) := by
    unfold poissonSmoothError poissonError D₀ D₁
    ring
  rw [he]
  simp only [Nat.cast_mul]
  change ‖poissonError M H q t u i j + (M:ℂ)*(D₀-D₁)‖ ≤
    (C+D)*(1+d/M)*(d/((H:ℝ)*M))^P
  calc
    _ ≤ ‖poissonError M H q t u i j‖+‖(M:ℂ)*(D₀-D₁)‖ := norm_add_le _ _
    _ ≤ C*(d/M)*(d/((H:ℝ)*M))^P+D*(d/((H:ℝ)*M))^P := by
      apply add_le_add
      · have hHard' := hA.trans_eq (show
           C*↑(q*t*u:ℕ)/M*(↑(q*t*u:ℕ)/(((H+1:ℕ):ℝ)*M))^P =
           C*(d/M)*(d/(((H+1:ℕ):ℝ)*M))^P by simp only [d,Nat.cast_mul]; ring)
        refine hHard'.trans ?_
        gcongr
        push_cast
        linarith
      · rw [norm_mul,norm_sub_rev]
        have hNorm : ‖(M:ℂ)‖ = (M:ℝ) := by simp
        rw [hNorm]
        refine (mul_le_mul_of_nonneg_left hB hM'.le).trans_eq ?_
        dsimp [d]
        field_simp
    _ ≤ _ := by
      have hn : 0 ≤ (d/((H:ℝ)*M))^P := by unfold d; positivity
      have hK : C*(d/M)+D ≤ (C+D)*(1+d/M) := by
        nlinarith only [hC,hD,mul_nonneg hD.le (show 0 ≤ d/M by unfold d; positivity)]
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hK hn

theorem weightedPairs_kernel_eq_rawCut (M N Q R S : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    weightedPairs N Q (bulkT R S) β F 1
      (fun q t u i j => pairKernel M freq cut q i j t u) =
      rawCut (shortWeight N F) β M N Q R S freq cut := by
  have hOuter : outer Q 1 = qWindow Q := by simp [outer]
  have hInner : inner (bulkT R S) 1 = bulkT R S := by simp [inner]
  have hSub : Ioc N (2*N) ⊆ Icc N (2*N) :=
    fun _ hi => mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  unfold weightedPairs rawCut
  rw [hOuter,hInner]
  simp only [Nat.mod_one,true_and]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  refine (sum_congr rfl ?_).trans (sum_subset hSub ?_)
  · intro i hi
    rw [mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset hSub ?_)
    · intro j hj
      by_cases hp : pairCond q i j
      · have hp' : i.Coprime 1 ∧ j.Coprime 1 ∧ pairCond q i j :=
          ⟨Nat.coprime_one_right _,Nat.coprime_one_right _,hp⟩
        simp only [ite_eq_left hp,ite_eq_left hp',shortWeight,ite_eq_left hi,ite_eq_left hj,
          Complex.conj_ofReal]
        have he :
            (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if modCond i j t u then
              β t*conj (β u)*pairKernel M freq cut q i j t u else 0) =
             pairSum R S β (pairKernel M freq cut q i j) i j := by
          unfold pairSum
          apply sum_congr rfl
          intro t ht
          apply sum_congr rfl
          intro u hu
          have hto := (mem_filter.mp ht).2
          have huo := (mem_filter.mp hu).2
          unfold modCond
          simp only [hto,huo,true_and]
          split_ifs <;> simp
        rw [he]
        ring
      · simp [hp]
    · intro j _ hj
      simp [shortWeight,hj]
  · intro i _ hi
    simp [shortWeight,hi]

theorem weightedPairs_poisson_smooth (M H N Q R S : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) :
    weightedPairs N Q (bulkT R S) β F 1 (pairCount M) -
      weightedPairs N Q (bulkT R S) β F 1 (fun q t u _ _ => jointZero M q t u) =
        (M:ℂ)*rawCut (shortWeight N F) β M N Q R S (freqs (2*H)) (cutoffWeight H) +
          weightedPairs N Q (bulkT R S) β F 1 (poissonSmoothError M H) := by
  rw [← weightedPairs_kernel_eq_rawCut M N Q R S β F,← weightedPairs_mul]
  unfold poissonSmoothError
  have h (q t u i j : ℕ) :
      pairCount M q t u i j - (jointZero M q t u+
        (M:ℂ)*pairKernel M (freqs (2*H)) (cutoffWeight H) q i j t u) =
      (pairCount M q t u i j-jointZero M q t u) -
        (M:ℂ)*pairKernel M (freqs (2*H)) (cutoffWeight H) q i j t u := by ring
  simp_rw [h,weightedPairs_sub]
  ring

end
end Chen1715.High

end PartPoissonSmooth

section PartPoissonDecay

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Chen1715.Pascadi
open scoped Classical ComplexConjugate

namespace Chen1715.High

noncomputable section

theorem eventually_weightedPairs_poisson_smooth_error (A B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {M H N Q R S e : ℕ} {T : Finset ℕ}
      (hT : T ⊆ bulkT R S) (β : ℕ → ℂ) (F : ℕ → ℝ),
      0 < H → 0 < M → 0 < R → 0 < S → (N:ℝ) ≤ 2*x → (Q:ℝ) ≤ 2*x →
      (R:ℝ) ≤ 2*x → (S:ℝ) ≤ 2*x →
      x^δ*baseModulus Q R S/M ≤ (H:ℝ) →
      (∀ i ∈ Ioc N (2*N), |F i| ≤ x^B) →
      (∀ t ∈ T, ‖β t‖ ≤ x^B) →
      ‖weightedPairs N Q T β F e (poissonSmoothError M H)‖ ≤ (log x)^(-((A:ℕ):ℝ)) := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((13+4*(B:ℝ))/δ)
  have hP' : 13+4*(B:ℝ) < (P:ℝ)*δ := (div_lt_iff₀ hδ).mp hP
  let g : ℝ := (P:ℝ)*δ-(12+4*(B:ℝ))
  have hg : 0 < g := by dsimp [g]; linarith only [hP']
  obtain ⟨C,hC,hCerr⟩ := pairCount_poisson_smooth P
  let L : ℝ := 24*16^2*1537*C*48^P
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_power_log_le L 0 (A:ℝ) hg] with x hx hL
  intro M H N Q R S e T hT β F hH hM hR hS hN hQ hRR hSS hHY hF hβ
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hMp : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hbase : 0 ≤ baseModulus Q R S := by unfold baseModulus; positivity
  have hratio : 48*baseModulus Q R S/((H:ℝ)*M) ≤ 48*x^(-δ) := by
    rw [rpow_neg hx₀.le, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (rpow_pos_of_pos hx₀ _)).mpr
    have hh := (div_le_iff₀ hMp).mp hHY
    linarith only [hh, show 48*baseModulus Q R S*x^δ = 48*(x^δ*baseModulus Q R S) by ring]
  have hD : 48*baseModulus Q R S/M ≤ 1536*x^5 := by
    unfold baseModulus
    calc
      _ ≤ 48*((2*x)*(2*x)^2*(2*x)^2)/1 := by
        have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
        gcongr
      _ = _ := by ring
  have hE : ∀ q ∈ outer Q e, ∀ i ∈ Ioc N (2*N), ∀ j ∈ Ioc N (2*N),
      ∀ t ∈ inner T e, ∀ u ∈ inner T e,
      pairCond q i j → modCond i j t u → ‖poissonSmoothError M H q t u i j‖ ≤
        C*(1537*x^5)*(48*x^(-δ))^P := by
    intro q hq i hi j hj t ht u hu hp hd
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp (mem_filter.mp (hT (mem_filter.mp ht).1)).1
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (mem_filter.mp (hT (mem_filter.mp hu).1)).1
    have hT₀ := Nat.mul_pos hR hS
    have hi₁ : 0 < i := (Nat.zero_le N).trans_lt (mem_Ioc.mp hi).1
    have hj₁ : 0 < j := (Nat.zero_le N).trans_lt (mem_Ioc.mp hj).1
    have hD' : ((q*t*u:ℕ):ℝ) ≤ 48*baseModulus Q R S := by
      unfold baseModulus
      push_cast
      have hq' : (q:ℝ) ≤ 3*Q := by exact_mod_cast hq₂
      have ht' : (t:ℝ) ≤ 4*((R:ℝ)*S) := by exact_mod_cast ht₂
      have hu' : (u:ℝ) ≤ 4*((R:ℝ)*S) := by exact_mod_cast hu₂
      calc
        _ ≤ (3*(Q:ℝ))*(4*((R:ℝ)*S))*(4*((R:ℝ)*S)) := by gcongr
        _ = _ := by ring
    refine (hCerr hH hM hq₁ (hT₀.trans_le ht₁) (hT₀.trans_le hu₁) hi₁ hj₁ hp hd).trans ?_
    have h₁ := (div_le_div_of_nonneg_right hD' hMp.le).trans hD
    have h₂ := (div_le_div_of_nonneg_right hD' (by positivity)).trans hratio
    have h₃ : 1+((q*t*u:ℕ):ℝ)/M ≤ 1537*x^5 := by linarith only [h₁,one_le_pow₀ hx (n := 5)]
    gcongr
  refine (weightedPairs_norm_le hT β F _ (A := x^B) (B := x^B)
    (by positivity) (by positivity) (by positivity) hF hβ hE).trans ?_
  calc
    _ ≤ (3*(2*x))*(2*x)^2*(4*(2*x)*(2*x))^2*(x^B)^2*(x^B)^2*
        (C*(1537*x^5)*(48*x^(-δ))^P) := by gcongr
    _ = L*x^(-g) := by
      unfold L g
      rw [mul_pow (48:ℝ) (x^(-δ)), ← rpow_mul_natCast hx₀.le]
      have hh : x^(12+4*B) = x^12*(x^B)^4 := by rw [pow_add,pow_mul']
      rw [show -(↑P*δ-(12+4*(B:ℝ))) = ((12+4*B:ℕ):ℝ)+(-δ)*(P:ℝ) by push_cast; ring,
        rpow_add hx₀,rpow_natCast,hh]
      ring
    _ ≤ _ := by simpa using hL

end
end Chen1715.High

end PartPoissonDecay

section PartPoissonCutoffs

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.High

noncomputable section

theorem supported_splitWeight (R S e : ℕ) (w : ℕ → ℕ → ℂ)
    (hw : ∀ r s, ¬ Odd (r*s) → w r s = 0) :
    supportedWeight (bulkT R S) e (splitWeight R S w) =
      splitWeight R S (fun r s => if (r*s).Coprime e then w r s else 0) := by
  funext t
  unfold supportedWeight
  by_cases ht : t ∈ inner (bulkT R S) e
  · rw [ite_eq_left ht]
    unfold splitWeight
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro r hr
    by_cases h : t = r*s
    · simp only [ite_eq_left h,ite_eq_left (h ▸ (mem_filter.mp ht).2)]
    · simp [h]
  · rw [ite_eq_right ht]
    symm
    unfold splitWeight
    apply sum_eq_zero
    intro s hs
    apply sum_eq_zero
    intro r hr
    by_cases h : t = r*s
    · rw [ite_eq_left h]
      by_cases he : (r*s).Coprime e
      · have hodd : ¬ Odd (r*s) := by
          intro hodd
          apply ht
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, h.symm ▸ hodd⟩,h.symm ▸ he⟩
          · exact h.symm ▸ Nat.mul_le_mul (mem_Icc.mp hr).1 (mem_Icc.mp hs).1
          · exact h.symm ▸ (Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2).trans_eq (by ring)
        simp only [ite_eq_left he,hw r s hodd]
      · simp only [ite_eq_right he]
    · simp [h]

theorem eventually_base_div_large {margin : ℝ} (hm : 0 < margin) :
    ∀ᶠ x : ℝ in atTop, ∀ {t q : ℝ} {M N Q R S : ℕ},
    q+margin ≤ t → x^t/2 ≤ N → (Q:ℝ) ≤ 2*x^q →
    1 ≤ M → 1 ≤ N → 1 ≤ Q → (N:ℝ)*M ≤ x →
    x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
    1 ≤ baseModulus Q R S/M := by
  have hη : 0 < (1-2/10000)*margin := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hη).eventually
    (eventually_ge_atTop (256:ℝ))] with x hx hz
  intro t q M N Q R S ht hN hQ hM hN1 hQ1 hNM hLarge
  have hx₀ := zero_lt_one.trans_le hx
  have hM₀ : (0:ℝ) < M := by exact_mod_cast hM
  have hN₀ : (0:ℝ) < N := by exact_mod_cast hN1
  have hQ₀ : (0:ℝ) < Q := by exact_mod_cast hQ1
  have hQM : (Q:ℝ)*M ≤ 4*x^(1-margin) := by
    have hh := mul_le_mul (disp_q_ratio hx ht hN hQ) hNM (by positivity) (by positivity)
    calc
      _ = ((Q:ℝ)/N)*((N:ℝ)*M) := by field_simp
      _ ≤ (4*x^(-margin))*x := hh
      _ = _ := by rw [show 1-margin = -margin+1 by ring,rpow_add hx₀,rpow_one]; ring
  have hProd : x^(1-2*(margin/10000)) ≤ 64*(Q:ℝ)*baseModulus Q R S := by
    have hh := pow_le_pow_left₀ (rpow_nonneg hx₀.le _) hLarge 2
    rw [← rpow_mul_natCast hx₀.le] at hh
    norm_num only [Nat.cast_ofNat] at hh
    convert hh using 1
    · congr 1
      ring
    · unfold baseModulus
      ring
  have hQM' : (Q:ℝ)*M ≤ (Q:ℝ)*baseModulus Q R S := by
    calc
      _ ≤ 4*x^(1-margin) := hQM
      _ ≤ x^((1-2/10000)*margin)*x^(1-margin)/64 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 64)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hz (rpow_nonneg hx₀.le (1-margin))]
      _ = x^(1-2*(margin/10000))/64 := by
        rw [← rpow_add hx₀]
        congr 2
        ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ) < 64)).mpr
        linarith only [hProd,show (Q:ℝ)*baseModulus Q R S*64 = 64*Q*baseModulus Q R S by ring]
  exact (le_div_iff₀ hM₀).mpr (by simpa only [one_mul] using le_of_mul_le_mul_left hQM' hQ₀)

theorem pascadi_cutoff_choice {x δ : ℝ} {M Q R S : ℕ} (hx : 1 ≤ x) (hδ : 0 ≤ δ)
    (hB : 1 ≤ baseModulus Q R S/M) :
    let Y := x^δ
    let L := ⌊Y*baseModulus Q R S/M⌋₊
    let j := Nat.log 2 L+1
    0 < L ∧ 0 < (2^j:ℕ) ∧
      Y*baseModulus Q R S/M ≤ ((2^j:ℕ):ℝ) ∧
      (2:ℝ)^j ≤ 2*Y*baseModulus Q R S/M := by
  let Y := x^δ
  let L := ⌊Y*baseModulus Q R S/M⌋₊
  have hx' : 1 ≤ Y := one_le_rpow hx hδ
  have he : Y*baseModulus Q R S/M = Y*(baseModulus Q R S/M) := by ring
  have h₀ : 1 ≤ Y*baseModulus Q R S/M := by
    rw [he]
    exact one_le_mul_of_one_le_of_one_le hx' hB
  have hL : 0 < L := Nat.le_floor (n := 1) (by simpa using h₀)
  obtain ⟨hTop₁,hTop₂⟩ := freqTop_bounds hL
  have hT₁ : Y*baseModulus Q R S/M ≤ (freqTop L:ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (Nat.succ_le_of_lt hTop₁))
  have hT₂ : (freqTop L:ℝ) ≤ 2*Y*baseModulus Q R S/M := by
    calc
      _ ≤ 2*(L:ℝ) := by exact_mod_cast hTop₂
      _ ≤ 2*(Y*baseModulus Q R S/M) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith only [h₀])) (by norm_num)
      _ = _ := by ring
  refine ⟨hL,by positivity,hT₁,?_⟩
  simpa only [freqTop,Nat.cast_pow,Nat.cast_ofNat] using hT₂

end
end Chen1715.High

end PartPoissonCutoffs
