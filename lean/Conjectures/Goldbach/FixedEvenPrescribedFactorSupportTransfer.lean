import Mathlib
open Finset
open scoped Classical
namespace PrescribedSupport

def Well (L : ℝ) (a : ℕ → ℂ) :=
  ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → U * V = L →
    ∃ f g : ℕ → ℂ,
      (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 ∧ ‖g n‖ ≤ 1 ∧
        (U < (n : ℝ) → f n = 0) ∧ (V < (n : ℝ) → g n = 0)) ∧
      (∀ n : ℕ, 0 < n → a n = ∑ e ∈ n.divisors, f e * g (n/e))

variable {L U Y T : ℝ} {a : ℕ → ℂ} {n : ℕ}

lemma evaluate (ha : Well L a) (hn : 0<n) (hu : 1≤U) (hl : U≤L)
    (hs : ∀ e∈n.divisors, 2≤e → U<(e:ℝ)) :
    ‖a n‖ ≤ 1 ∧ (a n ≠ 0 → (n:ℝ) ≤ L/U) := by
  have hp : 0<U := one_pos.trans_le hu
  obtain ⟨f,g,h,he⟩ := ha U (L/U) hu ((one_le_div hp).mpr hl)
    (mul_div_cancel₀ _ hp.ne')
  have hx : a n = f 1 * g n := by
    rw [he n hn,sum_eq_single 1,Nat.div_one]
    · intro e hm hne
      have hpos := Nat.pos_of_mem_divisors hm
      rw [(h e hpos).2.2.1 (hs e hm (by omega)),zero_mul]
    · exact fun h' => False.elim (h' (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩))
  rw [hx,norm_mul]
  refine ⟨(mul_le_mul (h 1 Nat.zero_lt_one).1 (h n hn).2.1 (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _),?_⟩
  intro hne
  exact le_of_not_gt fun hlt => hne (by rw [(h n hn).2.2.2 hlt,mul_zero])

lemma strict {r : ℕ} (hr : 0<r) (hy : 1≤Y) (hn : 1<n) (hl : (n:ℝ)≤L)
    (hc : (r:ℝ)*L ≤ T*Y) (ha : Well L a) (hz : a n≠0)
    (hs : ∀ e∈n.divisors, 2≤e → Y<(e:ℝ)) :
    ((r*n:ℕ):ℝ) < T := by
  have hn' : 0<n := by omega
  have hmin := hs n.minFac (Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,hn'.ne'⟩)
    (Nat.minFac_prime (by omega)).two_le
  let V := (Y+n.minFac)/2
  have h1 : Y<V := by unfold V;linarith
  have h2 : V<n.minFac := by unfold V;linarith
  have h3 : (n.minFac:ℝ)≤n := by exact_mod_cast Nat.minFac_le hn'
  have hv := hy.trans h1.le
  have hlow (e : ℕ) (he : e∈n.divisors) (he' : 2≤e) : V<(e:ℝ) :=
    h2.trans_le (by exact_mod_cast Nat.minFac_le_of_dvd he' (Nat.dvd_of_mem_divisors he))
  have h4 := (evaluate ha hn' hv (h2.le.trans (h3.trans hl)) hlow).2 hz
  have h6 := (le_div_iff₀ (one_pos.trans_le hv)).mp h4
  rw [Nat.cast_mul]
  apply (mul_lt_mul_iff_left₀ (one_pos.trans_le hy)).mp
  exact (mul_lt_mul_of_pos_left h1 (by positivity : 0<(r:ℝ)*n)).trans_le
    ((mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg r)).trans hc))

lemma fibres {P : Finset (ℕ × ℕ)} (h : ∀ z∈P,0<z.1) {d : ℕ} (hd : 0<d) :
    (P.filter (fun z => z.1*z.2=d)).card ≤ d.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨_,he⟩ := mem_filter.mp hz
    exact Nat.mem_divisors.mpr ⟨⟨z.2,he.symm⟩,hd.ne'⟩
  · intro x hx y hy he
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨_,hq⟩ := mem_filter.mp hy
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (h x hx) (by rw [hp,he,hq]))
end PrescribedSupport
open PrescribedSupport

theorem Conjectures.Goldbach.FixedEvenPrescribedFactorSupportTransfer : (by
  classical
  exact let WF := fun (L : ℝ) (a : ℕ → ℂ) =>
      ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → U * V = L →
      ∃ f g : ℕ → ℂ,
        (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 ∧ ‖g n‖ ≤ 1 ∧
          (U < (n : ℝ) → f n = 0) ∧ (V < (n : ℝ) → g n = 0)) ∧
        (∀ n : ℕ, 0 < n → a n = ∑ e ∈ n.divisors, f e * g (n/e))
    ∀ (Y T : ℝ) (D : ℕ → ℝ) (a : ℕ → ℕ → ℂ)
    (P : Finset (ℕ × ℕ)) (X : Finset ℕ) (I : ℕ × ℕ → Finset ℕ) (w E : ℕ → ℝ),
    1 ≤ Y → 1 ≤ T →
    (∀ z ∈ P, 0 < z.1 ∧ 0 < z.2 ∧ (z.1 : ℝ) ≤ T ∧
      1 ≤ D z.1 ∧ (z.2 : ℝ) ≤ D z.1 ∧ (z.1 : ℝ) * D z.1 ≤ T * Y ∧
      WF (D z.1) (a z.1) ∧ I z ⊆ X) →
    (∀ n ∈ X, ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Y → m ∣ n → w n = 0) →
    let J := Finset.Icc 1 (Nat.floor T)
    let F := fun (S : Finset ℕ) (h : ℕ) => ∑ n ∈ S.filter (fun n => h ∣ n), w n
    (∀ h ∈ J, 0 ≤ E h ∧ F X h = 0 ∧ (∀ z ∈ P, |F (I z) h| ≤ E h)) →
    (∀ z ∈ P, 1 < z.2 → a z.1 z.2 ≠ 0 →
      (∀ m ∈ z.2.divisors, 2 ≤ m → Y < (m : ℝ)) →
      ((z.1*z.2 : ℕ) : ℝ) < T) ∧
    (∀ z ∈ P, a z.1 z.2 * (F X (z.1*z.2) : ℂ) = 0) ∧
    (∑ z ∈ P, ‖a z.1 z.2‖ * |F (I z) (z.1*z.2)|) ≤
      ∑ h ∈ J, (h.divisors.card : ℝ) * E h) := by
  intro WF Y T D a P X I w E hy ht hp hw J F he
  have aux (z : ℕ × ℕ) (hz : z∈P) (h1 : 1<z.2) (h2 : a z.1 z.2 ≠ 0)
      (hs : ∀ m∈z.2.divisors,2 ≤ m → Y<(m:ℝ)) : ((z.1*z.2:ℕ):ℝ)<T := by
    obtain ⟨hr,_,_,_,hd,hc,ha,_⟩ := hp z hz
    exact strict hr hy h1 hd hc ha h2 hs
  have outside (z : ℕ × ℕ) (hz : z∈P) (hs : a z.1 z.2 ≠ 0) (hn : z.1*z.2∉J)
      (S : Finset ℕ) (hS : S⊆X) : F S (z.1*z.2) = 0 := by
    obtain ⟨hr,hp',ht',_⟩ := hp z hz
    apply sum_eq_zero
    intro n hn'
    obtain ⟨hns,hdiv⟩ := mem_filter.mp hn'
    by_contra hw'
    apply hn
    refine mem_Icc.mpr ⟨Nat.mul_pos hr hp',Nat.le_floor ?_⟩
    by_cases h1 : 1<z.2
    · apply (aux z hz h1 hs _).le
      intro m hm hm'
      exact lt_of_not_ge fun hle => hw' (hw n (hS hns) m hm' hle
        ((Nat.dvd_of_mem_divisors hm).trans ((dvd_mul_left _ _).trans hdiv)))
    · rw [show z.2=1 by omega,mul_one]
      exact ht'
  refine ⟨aux,?_,?_⟩
  · intro z hz
    by_cases h : a z.1 z.2 = 0
    · rw [h,zero_mul]
    by_cases hn : z.1*z.2∈J
    · rw [(he _ hn).2.1,Complex.ofReal_zero,mul_zero]
    rw [outside z hz h hn X (Subset.refl _),Complex.ofReal_zero,mul_zero]
  · calc
      _ ≤ ∑ z∈P,∑ d∈J,if z.1*z.2=d then E d else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨_,hn,_,hd,_,_,ha,hi⟩ := hp z hz
        have hnorm := (evaluate (U:=1) (a:=a z.1) (L:=D z.1) ha hn le_rfl hd
          (fun e _ h => by exact_mod_cast (show 1<e by omega))).1
        by_cases h : z.1*z.2∈J
        · rw [sum_ite_eq,ite_eq_left h]
          exact (mul_le_of_le_one_left (abs_nonneg _) hnorm).trans ((he _ h).2.2 z hz)
        · have hnz : ‖a z.1 z.2‖ * |F (I z) (z.1*z.2)| = 0 := by
            by_cases ha' : a z.1 z.2 = 0
            · simp [ha']
            simp [outside z hz ha' h (I z) hi]
          rw [hnz]
          exact sum_nonneg fun d hd => by split; exact (he d hd).1; exact le_rfl
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun d hd => ?_
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (fibres (P:=P) (fun z hz => (hp z hz).1) (mem_Icc.mp hd).1)) (he d hd).1
