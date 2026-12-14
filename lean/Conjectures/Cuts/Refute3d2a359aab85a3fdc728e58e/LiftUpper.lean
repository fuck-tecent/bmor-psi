import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftBase
namespace LiftTail
open Finset

theorem totientBound {t Q : ℕ} {P : Finset ℕ} (hp : Params t Q P) :
    Q ≤ 2 * Nat.totient Q := by
  obtain ⟨ht, hc, eq, prop⟩ := hp
  have hpf : Q.primeFactors = P := by
    rw [eq, Finset.prod_pow, Nat.primeFactors_pow _ (by decide)]
    exact Nat.primeFactors_prod fun p h => (prop p h).1
  have aux (s : Finset ℕ) (hs : s ⊆ P) :
      1 - (s.card:ℚ) / (4*t^4) ≤ ∏ p ∈ s, (1 - (p:ℚ)⁻¹) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hat := (prop a (hs (mem_insert_self _ _))).2.2.1
      have ht' : (0:ℚ) < t := by exact_mod_cast (show 0<t by omega)
      have hat' : (4:ℚ)*t^4 ≤ a := by exact_mod_cast hat
      have h1 : (1:ℚ) ≤ a := by exact_mod_cast (prop a (hs (mem_insert_self _ _))).1.one_le
      have h2 : (a:ℚ)⁻¹ ≤ 1/(4*t^4) := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) hat'
      rw [card_insert_of_notMem ha, prod_insert ha]
      push_cast
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (fun x hx => hs (mem_insert_of_mem hx)))
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)))
      have hv : 0 ≤ (a:ℚ)⁻¹ * ((s.card:ℚ)/(4*t^4)) := by positivity
      rw [add_div]
      linarith
  have h : (1:ℚ)/2 ≤ ∏ p ∈ P, (1 - (p:ℚ)⁻¹) := by
    refine le_trans ?_ (aux P (Subset.refl _))
    rw [hc]
    have ht' : (10:ℚ) ≤ t := by exact_mod_cast ht
    push_cast
    have ht0 : (0:ℚ) < t := by linarith
    field_simp
    linarith
  have hr : (Q:ℚ) ≤ 2 * (Nat.totient Q:ℚ) := by
    rw [Nat.totient_eq_mul_prod_factors, hpf]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) Q)]
  exact_mod_cast hr

theorem upper {X Q A : ℕ} (hX : 3 ≤ X) (hq : 1 ≤ Q) (lt : Q < X)
    (ap : AP X Q) :
    (∑ N ∈ targets X Q A, ((S N).card:ℝ)) ≤
    2*(20*X/Real.log (X:ℝ))*(20*X/((Nat.totient Q:ℝ)*Real.log X)) := by
  classical
  let block (x : ℕ) := highP X Q (A+Q-((Nat.mod x Q)))
  have blocks (x : ℕ) : ((block x).card:ℝ) ≤ 20*X/((Nat.totient Q:ℝ)*Real.log X) := by
    obtain h|⟨y,hy⟩ := (block x).eq_empty_or_nonempty
    · rw [h, card_empty, Nat.cast_zero]
      have : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
      positivity
    obtain ⟨i,j,k⟩ := mem_filter.mp hy
    have co : Nat.Coprime y Q := j.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt (lt.trans_le (mem_Icc.mp i).1)) (Nat.le_of_dvd hq h)
    have e : block x = highP X Q y := by
      unfold block highP
      rw [k]
    rw [e]
    exact (ap.2 _ co).2
  have pair (x y : ℕ) (hx : Nat.Prime x) (hy : Nat.Prime y) (b : X ≤ y)
      (u : x+y ≤ 4*X) (e : x+y ≡ A [MOD Q]) :
      (⟨x,y⟩ : Σ _ : ℕ, ℕ) ∈ (allP X).sigma block := by
    have x1 := hx.one_le
    have y1 := hy.one_le
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨x1,by dsimp; omega⟩,hx⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨b,by dsimp; omega⟩,hy,?_⟩⟩
    have h : x ≡ (Nat.mod x Q) [MOD Q] := (Nat.mod_mod x Q).symm
    apply h.add_left_cancel
    have hlt : Nat.mod x Q < Q := Nat.mod_lt x hq
    rw [show (Nat.mod x Q)+(A+Q-(Nat.mod x Q)) = A+Q by omega]
    exact e.trans (by simp [Nat.ModEq])
  let F : (Σ _ : ℕ, ℕ) → Bool × (Σ _ : ℕ, ℕ) :=
    fun z => if X ≤ z.1-z.2 then (true,⟨z.2,z.1-z.2⟩) else (false,⟨z.1-z.2,z.2⟩)
  let back : Bool × (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) :=
    fun z => ⟨z.2.1+z.2.2,if z.1 then z.2.1 else z.2.2⟩
  have inv (z : Σ _ : ℕ, ℕ) (hz : z ∈ (targets X Q A).sigma S) : back (F z) = z := by
    obtain ⟨N,x⟩ := z
    have i := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hz).2).1).2
    change x ≤ N-1 at i
    dsimp [F,back]
    split <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      congr 1 <;> omega
  have count : ((targets X Q A).sigma S).card ≤
      ((univ : Finset Bool) ×ˢ (allP X).sigma block).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨N,x⟩ hz
      obtain ⟨hN,hx⟩ := mem_sigma.mp hz
      obtain ⟨i,_,e⟩ := mem_filter.mp hN
      obtain ⟨j,hp,hr⟩ := mem_filter.mp hx
      have ii : 2*X ≤ N ∧ N ≤ 4*X := mem_Icc.mp i
      have jj : 1 ≤ x ∧ x ≤ N-1 := mem_Icc.mp j
      dsimp [F]
      split
      · exact mem_product.mpr ⟨mem_univ _,pair _ _ hp hr (by omega) (by omega)
          (by rw [show x+(N-x)=N by omega];exact e)⟩
      · exact mem_product.mpr ⟨mem_univ _,pair _ _ hr hp (by omega) (by omega)
          (by rw [show N-x+x=N by omega];exact e)⟩
    · intro a ha b hb he
      exact (inv a ha).symm.trans ((congrArg back he).trans (inv b hb))
  rw [card_sigma,card_product,card_sigma,card_univ,Fintype.card_bool] at count
  have cs := Nat.cast_le (α := ℝ) |>.mpr count
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at cs
  apply cs.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  refine (sum_le_sum (fun x _ => blocks x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ap.1 (by positivity)
end LiftTail
