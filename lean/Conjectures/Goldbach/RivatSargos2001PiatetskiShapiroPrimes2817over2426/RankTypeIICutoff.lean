import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankCellCancellation
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeIISavings

/-! The full-strip Type II test controls each truncated physical cell by
finite Fourier expansion in the integer product. -/
namespace RivatSargos2001
open Finset Filter
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add)
noncomputable section

private theorem hb_product_gate (X k : ℕ) :
    k ∈ Ioc (X/2) X ↔ (X:ℝ)/2 < k ∧ (k:ℝ)≤X := by
  rw [mem_Ioc,div_lt_iff₀ (by norm_num : 0<(2:ℝ))]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by exact_mod_cast (show X<k*2 by omega),by exact_mod_cast h2⟩
  · rintro ⟨h1,h2⟩
    have hh : X<k*2 := by exact_mod_cast h1
    exact ⟨by omega,by exact_mod_cast h2⟩

private theorem hb_pair_transform (U : Finset (ℕ×ℕ)) (K : Finset ℕ) (w : ℕ×ℕ → ℂ) (e : ℕ → ℂ) :
    (∑ k ∈ K,e k*(∑ p ∈ U.filter (fun p => p.1*p.2=k),w p)) =
    ∑ p ∈ U, if p.1*p.2 ∈ K then e (p.1*p.2)*w p else 0 := by
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases h : p.1*p.2 ∈ K
  · rw [ite_eq_left h,sum_eq_single_of_mem _ h]
    · simp
    · intro k _ hk; exact ite_eq_right (Ne.symm hk)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun k hk => ite_eq_right (fun (he : p.1*p.2=k) => h (he ▸ hk))

private theorem hb_eK_circle (t : ℝ) : eK t = circlePhase t := by
  unfold eK circlePhase
  rw [mul_comm _ Complex.I]

theorem hb_typeII_cell_cutoff {X r M H : ℕ} (hr : r≤X) (hM : 1≤M) (g : ℝ) (a b : ℕ → ℂ)
    {T : ℝ} (hT : 0≤T)
    (hb : ∀ θ : ℝ, typeIISum g ((X:ℝ)/2) θ 0 H M
      (Ioc ⌊((X:ℝ)/2)/(2*(M:ℝ))⌋₊ ⌊2*((X:ℝ)/2)/(M:ℝ)⌋₊) a b ≤ T) :
    hbCellNorm g X r H M a b ≤ (2+Real.log ((X:ℝ)+1))*T := by
  let x := (X:ℝ)/2
  let Nset := Ioc ⌊x/(2*(M:ℝ))⌋₊ ⌊2*x/(M:ℝ)⌋₊
  let I := Ioc M (2*M)
  let J := Icc 1 X
  let U := I ×ˢ J
  let S := Ioc (X/2) X
  let w := fun (h : ℕ) (p : ℕ×ℕ) => a p.1*b p.2*circlePhase ((h:ℝ)*((p.1*p.2:ℕ):ℝ)^g)
  let F := fun h k => ∑ p ∈ U.filter (fun p => p.1*p.2=k), w h p
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hx : 0≤x := by dsimp [x]; positivity
  have hxx : 2*x=(X:ℝ) := by dsimp [x]; ring
  have hnset : Nset ⊆ J := by
    intro n hn
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
    apply mem_Icc.mpr
    refine ⟨by omega,?_⟩
    have hh' := (Nat.le_floor_iff (by positivity : 0≤2*x/(M:ℝ))).mp hh
    rw [hxx] at hh'
    exact_mod_cast hh'.trans (div_le_self (Nat.cast_nonneg X) (by exact_mod_cast hM))
  have hphysical (m : ℕ) (hmI : m ∈ I) (n : ℕ) (hk : m*n ∈ S) : n ∈ Nset := by
    have h := (hb_product_gate X (m*n)).mp hk
    rw [Nat.cast_mul] at h
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hmI
    have hmlo : (M:ℝ) ≤ m := by exact_mod_cast hl.le
    have hmhi : (m:ℝ) ≤ 2*M := by exact_mod_cast hh
    apply mem_Ioc.mpr
    constructor
    · apply (Nat.floor_lt (by positivity : 0≤x/(2*(M:ℝ)))).mpr
      apply (div_lt_iff₀ (by positivity)).mpr
      exact h.1.trans_le ((mul_le_mul_of_nonneg_right hmhi (Nat.cast_nonneg n)).trans_eq (by ring))
    · apply (Nat.le_floor_iff (by positivity : 0≤2*x/(M:ℝ))).mpr
      apply (le_div_iff₀ hm).mpr
      rw [hxx]
      exact (show (n:ℝ)*M ≤ (m:ℝ)*n by nlinarith only [mul_le_mul_of_nonneg_right hmlo (Nat.cast_nonneg n)]).trans h.2
  have hmode (θ : ℝ) (h : ℕ) :
      (∑ k ∈ S, eK (θ*(k:ℝ))*F h k) =
      ∑ m ∈ I, ∑ n ∈ Nset, if x < (m:ℝ)*n ∧ (m:ℝ)*n ≤ 2*x then
        a m*b n*eK (θ*(m:ℝ)*n+(h:ℝ)*((m:ℝ)*n+0)^g) else 0 := by
    rw [show (∑ k ∈ S, eK (θ*(k:ℝ))*F h k)=_ from hb_pair_transform U S (w h) (fun k => eK (θ*(k:ℝ)))]
    dsimp only [U]
    rw [sum_product]
    apply sum_congr rfl; intro m hmi
    have hinner : (∑ n ∈ Nset, if m*n ∈ S then eK (θ*((m*n:ℕ):ℝ))*w h (m,n) else 0) =
        ∑ n ∈ J, if m*n ∈ S then eK (θ*((m*n:ℕ):ℝ))*w h (m,n) else 0 := by
      apply sum_subset hnset
      intro n _ hn
      exact ite_eq_right (fun hk => hn (hphysical m hmi n hk))
    rw [←hinner]
    apply sum_congr rfl; intro n _
    have hgate : m*n ∈ S ↔ x < (m:ℝ)*n ∧ (m:ℝ)*n≤2*x := by
      rw [hxx]; simpa only [Nat.cast_mul] using hb_product_gate X (m*n)
    simp only [←hgate]
    split_ifs
    · dsimp only [w]; rw [Nat.cast_mul,add_zero,←hb_eK_circle,eK_add]
      rw [mul_assoc θ]
      ring
    · rfl
  have hh (θ : ℝ) : (∑ h ∈ Ico H (2*H), ‖∑ k ∈ S, eK (θ*(k:ℝ))*F h k‖) ≤ T := by
    simpa only [hmode,I,typeIISum] using (show typeIISum g x θ 0 H M Nset a b ≤ T from hb θ)
  have hQ (n : ℕ) (hn : n ∈ S) : n < X+1 := by have := (mem_Ioc.mp hn).2; omega
  have hcut := PSScratch.FiniteFourierCutoff.indicator_Ioc_fourier_sum (Ico H (2*H))
    (by omega : 1 ≤ X+1) hQ (A := X/2) (B := r) (by omega) F hT hh
  have hK : S.filter (fun k => X/2<k ∧ k≤r)=Ioc (X/2) r := by
    ext n; simp only [S,mem_filter,mem_Ioc]; omega
  rw [hK] at hcut
  have he (h) : (∑ k ∈ Ioc (X/2) r,F h k)=hbCellSum g X r M h a b := by
    have h := hb_pair_transform U (Ioc (X/2) r) (w h) (fun _ => 1)
    simpa only [one_mul,sum_product,hbCellSum,hbOuterInterval,ite_eq_right (show M≠0 by omega),F,w,U,I,J] using h
  simpa only [he,Nat.cast_add,Nat.cast_one,hbCellNorm] using hcut

end
end RivatSargos2001
