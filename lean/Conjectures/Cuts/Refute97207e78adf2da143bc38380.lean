import Mathlib

open Finset

namespace IwaniecPrimorial

private theorem product_all (L : ℕ) (hL : 2 ≤ L) :
    ∏ n ∈ Icc 3 L, (1 - 1 / ((n:ℝ)-1)^2) = (L:ℝ)/(2*((L:ℝ)-1)) := by
  induction L,hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    have h : (2:ℝ) ≤ L := by exact_mod_cast hL
    push_cast
    have hm : (L:ℝ)-1 ≠ 0 := by linarith
    have hp : (L:ℝ) ≠ 0 := by linarith
    simp only [add_sub_cancel_right]
    field_simp [hm,hp]
    ring

theorem twin_half (L : ℕ) (hL : 2 ≤ L) :
    1/2 ≤ ∏ n ∈ (Icc 3 L).filter Nat.Prime, (1 - 1 / ((n:ℝ)-1)^2) := by
  classical
  let A := (Icc 3 L).filter Nat.Prime
  have sub : A ⊆ Icc 3 L := filter_subset _ _
  have nonneg (n : ℕ) (hn : n ∈ Icc 3 L) : 0 ≤ 1-1/((n:ℝ)-1)^2 := by
    have h : (3:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hp : 0 < (n:ℝ)-1 := by linarith
    rw [sub_nonneg,div_le_one (by positivity : 0<((n:ℝ)-1)^2)]
    nlinarith
  have h0 := prod_nonneg (s:=A) (fun n hn => nonneg n (sub hn))
  have h1 : (∏ n ∈ Icc 3 L \ A,(1 - 1 / ((n:ℝ)-1)^2)) ≤ 1 :=
    prod_le_one₀ (fun n hn => nonneg n (sdiff_subset hn)) (fun n _ => sub_le_self _ (by positivity))
  have all := product_all L hL
  rw [←prod_sdiff sub] at all
  have h : (2:ℝ) ≤ L := by exact_mod_cast hL
  calc (1:ℝ)/2 ≤ (L:ℝ)/(2*((L:ℝ)-1)) := by
         rw [div_le_div_iff₀ (by norm_num) (by nlinarith : 0<2*((L:ℝ)-1))]; linarith
       _ = _ := all.symm
       _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 h0

private theorem prime_sum_large (B : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, 3≤p ∧ p.Prime) ∧ B < ∑ p ∈ s, (1:ℝ)/p := by
  classical
  by_contra! contra
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c:=B+1) (fun n => Set.indicator_nonneg (fun p _ => by positivity) n) ?_
  intro u
  let P := u.filter (fun p => 3≤p ∧ p.Prime)
  have hP (p : ℕ) (hp : p∈P) : 3≤p ∧ p.Prime := (mem_filter.mp hp).2
  have main := contra P hP
  have rem : ∑ p ∈ u \ P, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) p ≤ 1 := by
    apply le_trans (sum_le_sum (g:=fun n : ℕ => if n=2 then (1:ℝ) else 0) ?_)
    · simp only [sum_ite_eq']; split <;> norm_num
    · intro n hn
      by_cases h2 : n=2
      · subst n; norm_num [Set.indicator]
      · have hn' := mem_sdiff.mp hn
        have np : ¬n.Prime := by
          intro prime
          have := prime.two_le
          exact hn'.2 (mem_filter.mpr ⟨hn'.1,by omega,prime⟩)
        simp [Set.indicator,np,h2]
  rw [←sum_sdiff (show P⊆u from filter_subset _ _)]
  have eq : (∑ p ∈ P, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) p) =
      ∑ p ∈ P,(1:ℝ)/p := sum_congr rfl fun n hn => Set.indicator_of_mem (hP n hn).2 _
  rw [eq]
  linarith

private theorem sum_le_factor (s : Finset ℕ) (hs : ∀ p ∈ s, 3≤p) :
    1 + ∑ p ∈ s, (1:ℝ)/p ≤ ∏ p ∈ s, (((p:ℝ)-1)/((p:ℝ)-2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hr : (3:ℝ)≤a := by exact_mod_cast hs a (mem_insert_self _ _)
    have hb : 0 < (a:ℝ)-2 := by linarith
    have h₁ : (1:ℝ)/a ≤ 1/((a:ℝ)-2) := by gcongr; linarith
    have h₂ : ((a:ℝ)-1)/((a:ℝ)-2) = 1+1/((a:ℝ)-2) := by field_simp; ring
    have limb := ih (fun p hp => hs p (mem_insert_of_mem hp))
    have pos : 0 ≤ ∑ p ∈ s,(1:ℝ)/p := sum_nonneg fun _ _ => by positivity
    rw [sum_insert ha, prod_insert ha,h₂]
    calc 1 + (1/(a:ℝ) + ∑ p ∈ s,(1:ℝ)/p) ≤ (1+1/((a:ℝ)-2))*(1+∑p∈s,(1:ℝ)/p) := by
           nlinarith only [h₁,mul_nonneg (by positivity : 0≤1/((a:ℝ)-2)) pos]
         _ ≤ _ := mul_le_mul_of_nonneg_left limb (by positivity)

theorem growth (D : ℕ) (B : ℝ) :
    ∃ Y : ℕ, D ≤ Y ∧ 2 ≤ Y ∧
      B < 2 * (∏ p ∈ (Icc 3 (2*Y.factorial)).filter Nat.Prime, (1-1/((p:ℝ)-1)^2)) *
        (∏ p ∈ (Icc 3 (2*Y.factorial)).filter (fun p => p.Prime ∧ p ∣ Y.factorial),
          ((p:ℝ)-1)/((p:ℝ)-2)) := by
  classical
  obtain ⟨s,hs,hB⟩ := prime_sum_large B
  let Y := max (max D 2) (s.sup id)
  have hY : 2≤Y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hF := Nat.self_le_factorial Y
  have sub : s ⊆ (Icc 3 (2*Y.factorial)).filter (fun p => p.Prime ∧ p ∣ Y.factorial) := by
    intro p hp
    have hpY : p ≤ Y := (le_sup (f:=id) hp).trans (le_max_right _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p hp).1,by omega⟩,(hs p hp).2,
      Nat.dvd_factorial (by have := (hs p hp).1; omega) hpY⟩
  let T := (Icc 3 (2*Y.factorial)).filter (fun p => p.Prime ∧ p ∣ Y.factorial)
  have hfac (p : ℕ) (hp : p∈T) : 1≤((p:ℝ)-1)/((p:ℝ)-2) := by
    have h : (3:ℝ)≤p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [le_div_iff₀ (by linarith)]; linarith
  have part := prod_le_prod_of_subset_of_one_le₀ sub
    (fun p hp => zero_le_one.trans (hfac p (sub hp))) (fun p hp _ => hfac p hp)
  have full := (sum_le_factor s (fun p hp => (hs p hp).1)).trans part
  have pos := prod_nonneg (s:=T) fun p hp => zero_le_one.trans (hfac p hp)
  have half := twin_half (2*Y.factorial) (by omega)
  refine ⟨Y,(le_max_left _ _).trans (le_max_left _ _),hY,?_⟩
  dsimp only [T] at pos
  nlinarith only [hB,full,mul_nonneg (by linarith only [half] : 0≤2*(∏ p ∈ (Icc 3 (2*Y.factorial)).filter Nat.Prime, (1-1/((p:ℝ)-1)^2))-1) pos]

end IwaniecPrimorial

open Finset

private theorem iwaniec_coprime_small {Y d:ℕ} (hd:0<d) (hy:d≤Y)
    (hc:d.Coprime (2*Y.factorial)) : d=1 :=
  Nat.eq_one_of_dvd_coprimes hc (dvd_refl _) ((Nat.dvd_factorial hd hy).trans (dvd_mul_left _ _))

private theorem iwaniec_rem_zero {Y D₀ J:ℕ} (hD:D₀≤Y) (lam:Fin J→ℕ→ℝ) :
    let N:=Y.factorial
    let A_pool:=(Finset.Icc 2 (2*N-1)).filter (fun p:ℕ=>Nat.Prime p ∧ Nat.Coprime p (2*N))
    let rem:=fun d:ℕ=>
      (((A_pool.filter (fun p:ℕ=>d∣(2*N-p))).card:ℝ)-(1/(Nat.totient d:ℝ))*(A_pool.card:ℝ))
    ∑ j:Fin J,∑d∈(Finset.Icc 1 D₀).filter (fun d=>Nat.Coprime d (2*N)), lam j d*rem d = 0 := by
  classical
  intro N A_pool rem
  apply sum_eq_zero; intro j _
  apply sum_eq_zero; intro d hd
  obtain ⟨hd,hc⟩:=mem_filter.mp hd
  obtain ⟨hpos,htop⟩:=mem_Icc.mp hd
  have he:=iwaniec_coprime_small hpos (htop.trans hD) hc
  subst d;simp [rem]

private theorem iwaniec_pool_pos {N:ℕ} (hn:2≤N) :
    0<((Finset.Icc 2 (2*N-1)).filter (fun p:ℕ=>Nat.Prime p ∧ Nat.Coprime p (2*N))).card := by
  let a:=2*N-1
  have ha:1<a := by dsimp [a]; omega
  have hp:=Nat.minFac_prime (show a≠1 by omega)
  have hc:Nat.Coprime a (2*N):=(Nat.coprime_self_sub_left (show 1≤2*N by omega)).mpr (Nat.coprime_one_left _)
  apply card_pos.mpr
  exact ⟨a.minFac,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,Nat.minFac_le (by omega)⟩,
    hp,hc.of_dvd_left (Nat.minFac_dvd a)⟩⟩

theorem Conjectures.Cuts.Refute97207e78adf2da143bc38380 : ¬ (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (J D₀ : ℕ), 1 ≤ J ∧ 16 ≤ D₀ ∧
    ∀ (N : ℕ) (D : ℝ),
      (D₀ : ℝ) ≤ D → D ≤ (2 * (N : ℝ)) →
      ∃ (lam_up lam_lo : Fin J → ℕ → ℝ),
        (∀ (j : Fin J) (Q₁ Q₂ : ℝ), 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = D →
          (∃ (γ₁ γ₂ : ℕ → ℝ),
            (∀ d : ℕ, |γ₁ d| ≤ 1 ∧ ((d = 0 ∨ Q₁ < (d : ℝ)) → γ₁ d = 0)) ∧
            (∀ d : ℕ, |γ₂ d| ≤ 1 ∧ ((d = 0 ∨ Q₂ < (d : ℝ)) → γ₂ d = 0)) ∧
            (∀ q : ℕ, 1 ≤ q → lam_up j q = ∑ d ∈ q.divisors, γ₁ d * γ₂ (q / d))) ∧
          (∃ (η₁ η₂ : ℕ → ℝ),
            (∀ d : ℕ, |η₁ d| ≤ 1 ∧ ((d = 0 ∨ Q₁ < (d : ℝ)) → η₁ d = 0)) ∧
            (∀ d : ℕ, |η₂ d| ≤ 1 ∧ ((d = 0 ∨ Q₂ < (d : ℝ)) → η₂ d = 0)) ∧
            (∀ q : ℕ, 1 ≤ q → lam_lo j q = ∑ d ∈ q.divisors, η₁ d * η₂ (q / d)))) ∧
        (let A_pool := (Finset.Icc 2 (2 * N - 1)).filter
           (fun p : ℕ => Nat.Prime p ∧ Nat.Coprime p (2 * N));
         let S_z := fun z : ℝ =>
           ((A_pool.filter (fun p : ℕ =>
             ∀ q : ℕ, Nat.Prime q → (q : ℝ) < z → ¬ (q ∣ (2 * N - p)))).card : ℝ);
         let rem := fun d : ℕ =>
           (((A_pool.filter (fun p : ℕ => d ∣ (2 * N - p))).card : ℝ) -
            (1 / (Nat.totient d : ℝ)) * (A_pool.card : ℝ));
         let S_hl : ℝ := 2 *
           (∏ p ∈ (Finset.Icc 3 (2 * N)).filter Nat.Prime,
             (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
           (∏ p ∈ (Finset.Icc 3 (2 * N)).filter (fun p : ℕ => Nat.Prime p ∧ (p ∣ N)),
             (((p : ℝ) - 1) / ((p : ℝ) - 2)));
         (S_z (Real.sqrt D) ≤
            ((2 : ℝ) + ε) * S_hl * ((A_pool.card : ℝ) / Real.log D) +
              ∑ j : Fin J, ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d => Nat.Coprime d (2 * N)),
                lam_up j d * rem d) ∧
         (((2 * Real.log 2 - ε) * S_hl * ((A_pool.card : ℝ) / Real.log D) -
              ∑ j : Fin J, ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d => Nat.Coprime d (2 * N)),
                lam_lo j d * rem d) ≤
            S_z (D ^ ((1 : ℝ) / 3))))) := by
  classical
  intro claim
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨J,D₀,_,hD,all⟩ := claim (Real.log 2) hl
  have hlog : 0 < Real.log (D₀:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D₀ by omega))
  obtain ⟨Y,hY,hy₂,hbig⟩ := IwaniecPrimorial.growth D₀ (Real.log D₀ / Real.log 2)
  let N := Y.factorial
  have hN : Y ≤ N := Nat.self_le_factorial Y
  have hbound : (D₀:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show D₀ ≤ 2*N by omega)
  obtain ⟨_,lo,_,claims⟩ := all N (D₀:ℝ) le_rfl hbound
  let A := (Finset.Icc 2 (2*N-1)).filter (fun p : ℕ => p.Prime ∧ p.Coprime (2*N))
  let S := 2 * (∏ p ∈ (Finset.Icc 3 (2*N)).filter Nat.Prime, (1-1/((p:ℝ)-1)^2)) *
    (∏ p ∈ (Finset.Icc 3 (2*N)).filter (fun p : ℕ => p.Prime ∧ p∣N), ((p:ℝ)-1)/((p:ℝ)-2))
  let rm (d:ℕ) := (((A.filter (fun p => d ∣ (2*N-p))).card:ℝ)-(1/(Nat.totient d:ℝ))*(A.card:ℝ))
  let Q := (Finset.Icc 1 D₀).filter (fun d : ℕ => d.Coprime (2*N))
  have hz : ∑ j : Fin J, ∑ d ∈ Q, lo j d * rm d = 0 := iwaniec_rem_zero hY lo
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast (iwaniec_pool_pos (N:=N) (by omega))
  let P (p:ℕ) := ∀ q:ℕ, Nat.Prime q → (q:ℝ) < (D₀:ℝ)^(1/3:ℝ) → ¬ q ∣ (2*N-p)
  have low : (2*Real.log 2-Real.log 2)*S*((A.card:ℝ)/Real.log D₀) -
    (∑ j : Fin J, ∑ d ∈ (Finset.Icc 1 ⌊(D₀:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime (2*N)), lo j d * rm d) ≤ ((A.filter P).card:ℝ) := by
    dsimp only [S,A,rm,P]
    convert! claims.2 using 1 <;> congr! 15
  rw [Nat.floor_natCast] at low
  change _ - (∑ j : Fin J, ∑ d ∈ Q, lo j d * rm d) ≤ _ at low
  rw [hz,sub_zero,show 2*Real.log 2-Real.log 2 = Real.log 2 by ring] at low
  have hc : ((A.filter P).card:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast Finset.card_filter_le A P
  have hle := low.trans hc
  change Real.log D₀ / Real.log 2 < S at hbig
  have hstrict : Real.log D₀ < Real.log 2 * S := by simpa [mul_comm] using (div_lt_iff₀ hl).mp hbig
  have hc' := mul_lt_mul_of_pos_right hstrict (div_pos ha hlog)
  have he : Real.log D₀ * ((A.card:ℝ) / Real.log D₀) = (A.card:ℝ) := by field_simp
  linarith only [hle,hc',he]

