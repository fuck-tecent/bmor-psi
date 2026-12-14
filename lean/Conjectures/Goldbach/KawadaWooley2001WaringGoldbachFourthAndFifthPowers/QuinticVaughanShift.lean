import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticVaughanMinor

section
noncomputable section
namespace KawadaWooley.QuinticVaughanMinor
open Finset AnalyticNumberTheory.ExponentialSums

private theorem three_zero_card (N : ℕ) :
    ((threeBox N).filter (fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 2 = 0)).card ≤ 3*(2*N+1)^2 := by
  let A := Icc (-(N:ℤ)) N
  have hc : A.card = 2*N+1 := by simp [A,Int.card_Icc];omega
  have single (i : Fin 3) : ((threeBox N).filter (fun u => u i=0)).card ≤ (2*N+1)^2 := by
    let B := Fintype.piFinset (fun _ : Fin 2 => A)
    have hb : B.card = (2*N+1)^2 := by simp [B,Fintype.card_piFinset,hc]
    rw [←hb]
    apply card_le_card_of_injOn (fun (u : Fin 3→ℤ) (j : Fin 2) => u (i.succAbove j))
    · intro u hu
      exact Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp (mem_filter.mp hu).1 _
    · intro u hu v hv huv
      funext j
      by_cases he : j=i
      · subst j;exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
        exact congrFun huv l
  rw [filter_or,filter_or]
  exact (card_union_le _ _).trans ((Nat.add_le_add (single 0)
    ((card_union_le _ _).trans (Nat.add_le_add (single 1) (single 2)))).trans_eq (by omega))

/-- Vaughan (1986), the k=5 case of Lemma 1 before taking an eighth root.
Each of the last three shifts spans a box of length N. The first spans H. -/
theorem shifted_kernel_eighth {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (a : ℤ) (q N H : ℕ) (S : Finset ℤ) (M n : ℤ→ℕ),
      (∀ h ∈ S,n h ≤ N) → (∀ {h},h ∈ S → h.natAbs ≤ H ∧ h ≠ 0) →
      1 ≤ q → a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      let R := H*N^3
      ‖∑ h ∈ S, ∑ x ∈ Ioc (M h) (M h+n h),e (shiftPhase α h (x:ℝ))‖^8 ≤
        (S.card:ℝ)^7*(2*N)^4*((S.card:ℝ)*(3*(2*N+1)^2)*N +
          (16*(C*(R:ℝ)^δ)^3)*9*((((120*R:ℕ):ℝ)+q)*Real.log (2*q)+((120*R:ℕ):ℝ)*N/q)) := by
  obtain ⟨C,hC,hfreq⟩ := nonzero_frequency_bound hδ
  refine ⟨C,hC,?_⟩
  intro α a q N H S M n hn hs hq hcop hα
  let Z := S ×ˢ threeBox N
  let F := fun z : ℤ × (Fin 3 → ℤ) => linearExpBound N (α*120*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ)*(z.2 2:ℝ))
  let R := H*N^3
  have hu {u : Fin 3 → ℤ} (hh : u ∈ threeBox N) (i : Fin 3) : (u i).natAbs ≤ N := by
    obtain ⟨hl,hv⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hh i)
    omega
  have hzcard : (Z.filter fun z => quad z = 0).card ≤ S.card * (3*(2*N+1)^2) := by
    have hincl : Z.filter (fun z => quad z = 0) ⊆
        S ×ˢ ((threeBox N).filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 2 = 0) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hh,hh'⟩ := mem_product.mp hz
      refine mem_product.mpr ⟨hh,mem_filter.mpr ⟨hh',?_⟩⟩
      simpa [quad, mul_eq_zero, (hs hh).2, or_assoc] using he
    exact (card_le_card hincl).trans (by rw [card_product]; exact Nat.mul_le_mul_left _ (three_zero_card N))
  have hzsum : (∑ z ∈ Z.filter (fun z => quad z = 0), F z) ≤ (S.card:ℝ)*(3*(2*N+1)^2)*N := by
    calc _ ≤ ∑ _z ∈ Z.filter (fun z => quad z = 0), (N:ℝ) :=
           sum_le_sum fun z _ => linearExpBound_le_left _ _
         _ = ((Z.filter (fun z => quad z = 0)).card:ℝ)*N := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hzcard) (Nat.cast_nonneg _)
  let T := Z.filter (fun z => ¬ quad z = 0)
  have hT {z} (hz : z ∈ T) := mem_product.mp (mem_filter.mp hz).1
  have hbox : ∀ z ∈ T, ∀ i, packed z i ∈ Icc (-((H+N:ℕ):ℤ)) (H+N:ℕ) := by
    intro z hz i
    obtain ⟨hh,hv⟩ := hT hz
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (hs hh).1
      simp only [packed,Fin.cons_zero,mem_Icc,Nat.cast_add]
      omega
    · have h := hu hv j
      simp only [packed,Fin.cons_succ,mem_Icc,Nat.cast_add]
      omega
  have hR : ∀ z ∈ T, quad z ∈ Icc 1 R := by
    intro z hz
    obtain ⟨hh,hv⟩ := hT hz
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mem_filter.mp hz).2,?_⟩
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hs hh).1 (hu hv 0)) (hu hv 1)) (hu hv 2)
    simpa only [quad,R,pow_succ,pow_zero,one_mul,mul_assoc] using h
  have hsum := hfreq N (H+N) R q a α T hq hcop hα hbox hR
  apply (aggregate_slices α S M n N hn).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ h ∈ S, ∑ u ∈ threeBox N, F (h,u)) ≤ _
  rw [← sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun z => quad z = 0) F]
  change (∑ z ∈ Z.filter (fun z => quad z = 0), F z) + (∑ z ∈ T, F z) ≤ _
  apply (add_le_add hzsum hsum).trans_eq
  dsimp only [R]
  ring

end KawadaWooley.QuinticVaughanMinor
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanMinor
open Finset AnalyticNumberTheory.ExponentialSums

private theorem bound_eighth_rhs {S H N R A B q C D V Y : ℝ} (hS : 0 ≤ S) (hs : S ≤ 3*H)
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hR : R=H*N^3) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hq : N ≤ q) (hq' : q ≤ A*R) (hC : 0 < C) (hD : 0 < D)
    (hV0 : 0 ≤ V) (hV : V ≤ B) (hY0 : 0 ≤ Y) (hY : Y ≤ D*B) :
    S^7*(2*N)^4*(S*(3*(2*N+1)^2)*N + 16*(C*V)^3*9*((120*R+q)*Y+120*R*N/q)) ≤
    (3^7*16)*(81+144*C^3*((120+A)*D+120))*H^8*N^7*B^8 := by
  have hH0 : 0 ≤ H := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hq0 : 0 < q := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hAR : 120*R+q ≤ (120+A)*R := by linarith
  have hadd : (120*R+q)*Y + 120*R*N/q ≤ ((120+A)*D+120)*R*B := by
    have h1 := mul_le_mul hAR hY hY0 (by positivity : 0 ≤ (120+A)*R)
    have h2 : 120*R*N/q ≤ 120*R := (div_le_iff₀ hq0).mpr (by gcongr)
    have h3 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 120*R)
    linarith only [h1,h2,h3]
  have hdiag : S*(3*(2*N+1)^2)*N ≤ 81*R := by
    rw [hR]
    calc
      _ ≤ (3*H)*(3*(3*N)^2)*N := by gcongr <;> linarith
      _ = _ := by ring
  have hB4 : B^4 ≤ B^8 := pow_le_pow_right₀ hB (by decide)
  have hB8 : 1 ≤ B^8 := one_le_pow₀ hB
  have ho : 16*(C*V)^3*9*((120*R+q)*Y+120*R*N/q) ≤
      (144*C^3*((120+A)*D+120))*R*B^8 := by
    calc _ ≤ 16*(C*B)^3*9*(((120+A)*D+120)*R*B) := by gcongr
         _ = (144*C^3*((120+A)*D+120))*R*B^4 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hB4 (by positivity)
  have hd' : S*(3*(2*N+1)^2)*N ≤ 81*R*B^8 := by
    exact hdiag.trans (le_mul_of_one_le_right (by positivity) hB8)
  calc _ ≤ (3*H)^7*(2*N)^4*((81+144*C^3*((120+A)*D+120))*R*B^8) := by
          apply mul_le_mul
          · gcongr
          · linarith only [hd',ho]
          · positivity
          · positivity
       _ = _ := by rw [hR]; ring

/-- Vaughan's full eighth-power saving for the shifted quintic sum on the
minor arcs. Each positive or negative shift may have its own interval. -/
theorem shifted_minor_arc {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℝ) (a : ℤ) (q N H : ℕ) (S : Finset ℤ) (M n : ℤ→ℕ),
      1 ≤ H → H ≤ N → (∀ h ∈ S,n h ≤ N) → (∀ {h},h ∈ S → h.natAbs ≤ H ∧ h ≠ 0) →
      N ≤ q → (q:ℝ) ≤ A*(H*N^3:ℕ) → a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖∑ h ∈ S, ∑ x ∈ Ioc (M h) (M h+n h),e (shiftPhase α h (x:ℝ))‖ ≤
        K*(H:ℝ)*(N:ℝ)^(7/8+ε) := by
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,h⟩ := shifted_kernel_eighth hδ
  let D := (2*A)^δ/δ
  have hD : 0 < D := by dsimp [D]; positivity
  let K₀ := (3^7*16)*(81+144*C^3*((120+A)*D+120))
  let K := max K₀ 1
  have hK : 1 ≤ K := le_max_right _ _
  refine ⟨K,by linarith,?_⟩
  intro α a q N H S M n hH hHN hn hs hq hq' hc hα
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast le_trans hH hHN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hq0 : 1 ≤ q := by omega
  let R := H*N^3
  have hR : (R:ℝ) = (H:ℝ)*(N:ℝ)^3 := by simp [R]
  let B := (N:ℝ)^ε
  have hB : 1 ≤ B := Real.one_le_rpow hN hε.le
  have hV : (R:ℝ)^δ ≤ B := by
    have hr : (R:ℝ) ≤ (N:ℝ)^4 := by
      have hh : (H:ℝ) ≤ (N:ℝ) := by exact_mod_cast hHN
      rw [hR,show (N:ℝ)^4=(N:ℝ)*(N:ℝ)^3 by ring]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    have he : ((N:ℝ)^4)^δ = B := by
      rw [← Real.rpow_natCast_mul hN0.le 4]
      congr 1
      dsimp [δ]
      ring
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hr hδ.le).trans_eq he
  have hLog : Real.log (2*q) ≤ D*B := by
    have hi : (2*(q:ℝ))^δ ≤ (2*A)^δ * (R:ℝ)^δ := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 2*A) (Nat.cast_nonneg R)]
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      change 2*(q:ℝ) ≤ (2*A)*(R:ℝ)
      linarith
    calc _ ≤ (2*(q:ℝ))^δ/δ := Real.log_le_rpow_div (by positivity) hδ
         _ ≤ ((2*A)^δ*B)/δ := by gcongr; exact hi.trans (mul_le_mul_of_nonneg_left hV (by positivity))
         _ = _ := by unfold D; ring
  have hsize : (S.card:ℝ) ≤ 3*H := by
    have ht : S ⊆ Icc (-(H:ℤ)) H := by
      intro v hv
      have h := (hs hv).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hh := card_le_card ht
    rw [Int.card_Icc] at hh
    exact_mod_cast (show S.card ≤ 3*H by omega)
  have hraw := h α a q N H S M n hn hs hq0 hc hα
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq0
  have hy : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hbound := bound_eighth_rhs (Nat.cast_nonneg _) hsize hH' hN hR hA hB
    (show (N:ℝ) ≤ q by exact_mod_cast hq) hq' hC hD (Real.rpow_nonneg (Nat.cast_nonneg _) _) hV
    hy hLog
  have h4 : ‖∑ h ∈ S, ∑ x ∈ Ioc (M h) (M h+n h),e (shiftPhase α h (x:ℝ))‖^8 ≤ K₀*(H:ℝ)^8*(N:ℝ)^7*B^8 := by
    apply hraw.trans
    push_cast at hbound ⊢
    simpa only [hR,K₀] using hbound
  have hK4 : K₀ ≤ K^8 := (le_max_left _ _).trans (le_self_pow₀ hK (by decide))
  have hpow : ((N:ℝ)^(7/8+ε))^8 = (N:ℝ)^7*B^8 := by
    rw [Real.rpow_add hN0,mul_pow]
    congr 1
    rw [← Real.rpow_mul_natCast hN0.le (7/8:ℝ) 8]
    norm_num
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 8 ≠ 0)).mp
  rw [mul_pow,mul_pow,hpow]
  calc _ ≤ K₀*(H:ℝ)^8*(N:ℝ)^7*B^8 := h4
       _ ≤ K^8*(H:ℝ)^8*((N:ℝ)^7*B^8) := by
         have hg := mul_le_mul_of_nonneg_right hK4 (by positivity : 0 ≤ (H:ℝ)^8*(N:ℝ)^7*B^8)
         linarith only [hg]

end KawadaWooley.QuinticVaughanMinor
end
end

section
noncomputable section
open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open KawadaWooley.QuarticRanges

namespace KawadaWooley.QuinticVaughanShift

private def atom (d : ℤ) (α : ℝ) : ℂ := e (α * (d:ℝ))

private theorem continuous_atom (d : ℤ) : Continuous (atom d) :=
  continuous_e.comp (continuous_id.mul continuous_const)

private theorem atom_sub (m n : ℤ) (α : ℝ) : atom (m-n) α = atom m α * star (atom n α) := by
  simp [atom, mul_sub, e_sub_eq_mul_neg]

private theorem weighted_normSq {ι : Type*} (B : Finset ι) (w : ι → ℂ) (φ : ι → ℤ) (α : ℝ) :
    ((‖genExpSum w φ B α‖^2 : ℝ) : ℂ) =
      ∑ b ∈ B ×ˢ B, (w b.1 * star (w b.2)) * atom (φ b.1 - φ b.2) α := by
  rw [AnalyticNumberTheory.ExponentialSums.hlWaring_vmv_norm_sq_eq_mul_star]
  simp only [genExpSum, star_sum, Finset.sum_mul_sum, Finset.sum_product, atom_sub, star_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold atom
  ring

private theorem dyadic_mem {P : ℝ} (hP : 0 ≤ P) {x : ℕ} (hx : x ∈ dyadic P) :
    P < (x:ℝ) ∧ (x:ℝ) ≤ 2*P := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
  exact ⟨Nat.lt_of_floor_lt hl, (Nat.le_floor_iff (by linarith : 0 ≤ 2*P)).mp hr⟩

private theorem spacing_pos {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : x ≤ y) :
    5*X^4*(y-x) ≤ y^5-x^5 := by
  have hx0 := hX.trans hx
  have hy0 := hx0.trans hy
  have h1 : X^4 ≤ x^4 := by gcongr
  have h2 : X^4 ≤ y*x^3 := by
    calc X^4 = X*X^3 := by ring
         _ ≤ _ := by gcongr; linarith
  have h3 : X^4 ≤ y^2*x^2 := by
    calc X^4 = X^2*X^2 := by ring
         _ ≤ _ := by gcongr; linarith
  have h4 : X^4 ≤ y^3*x := by
    calc X^4 = X^3*X := by ring
         _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hX (hx.trans hy) 3) hx hX (pow_nonneg hy0 _)
  have h5 : X^4 ≤ y^4 := by gcongr; linarith
  have h := mul_le_mul_of_nonneg_right (show 5*X^4 ≤ y^4+y^3*x+y^2*x^2+y*x^3+x^4 by linarith) (sub_nonneg.mpr hy)
  linarith only [show (y^4+y^3*x+y^2*x^2+y*x^3+x^4)*(y-x) = y^5-x^5 by ring,h]

private theorem spacing {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : X ≤ y) :
    5*X^4*|x-y| ≤ |x^5-y^5| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_sub_comm (x^5), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hx) h 5))]
    exact spacing_pos hX hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hy) h 5))]
    exact spacing_pos hX hy h

/-- Vaughan's (2.2) cutoff for the outer fifth-power range with tail frequency span W. -/
def cutoff (P W : ℝ) : ℝ := min P (W/(5*P^4))

private def gap (p : ℕ × ℕ) : ℝ := |(p.1:ℝ) - (p.2:ℝ)|
private def diff (p : ℕ × ℕ) : ℤ := (p.1:ℤ)^5 - (p.2:ℤ)^5

theorem large_shift {P W : ℝ} (hP : 0 < P) {p : ℕ × ℕ}
    (hp : p ∈ dyadic P ×ˢ dyadic P) (hgap : cutoff P W < gap p) : W < |(diff p : ℝ)| := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨ha,ha'⟩ := dyadic_mem hP.le ha
  obtain ⟨hb,hb'⟩ := dyadic_mem hP.le hb
  have hs := spacing hP.le ha.le hb.le
  by_contra! h
  apply (not_le_of_gt hgap)
  apply le_min
  · apply abs_le.mpr
    constructor <;> linarith
  · apply (le_div_iff₀ (by positivity : 0 < 5*P^4)).mpr
    unfold diff at h
    push_cast at h
    unfold gap
    linarith

/-- Symmetrized short-shift version of Vaughan's G from (2.6). -/
def shortKernel (P W : ℝ) (α : ℝ) : ℂ :=
  ∑ p ∈ (dyadic P ×ˢ dyadic P).filter (fun p => p.1 ≠ p.2 ∧ gap p ≤ cutoff P W),
      atom (diff p) α

/-- The same signed shifts as in the symmetrized kernel, indexed by starting point and shift. -/
def shifts (P W : ℝ) : Finset (ℕ × ℤ) :=
  (dyadic P ×ˢ Finset.Icc (-⌊cutoff P W⌋) ⌊cutoff P W⌋).filter
    (fun z => z.2 ≠ 0 ∧ (z.1:ℤ) + z.2 ∈ (dyadic P).image (fun x : ℕ => (x:ℤ)))

/-- The degree-four polynomial in the starting point after one Weyl difference. -/
def differencePhase (x h : ℤ) : ℤ := (x+h)^5-x^5

private theorem mem_signed_range {H : ℝ} {h : ℤ} :
    h ∈ Finset.Icc (-⌊H⌋) ⌊H⌋ ↔ |(h:ℝ)| ≤ H := by
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    have ha := Int.le_floor.mp (show -h ≤ ⌊H⌋ by omega)
    have hb := Int.le_floor.mp hu
    push_cast at ha
    exact ⟨by linarith,hb⟩
  · rintro ⟨hl,hu⟩
    have ha : -h ≤ ⌊H⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega,Int.le_floor.mpr hu⟩

theorem kernel_eq_difference (P W α : ℝ) :
    shortKernel P W α = ∑ z ∈ shifts P W, e (α * (differencePhase (z.1:ℤ) z.2:ℝ)) := by
  classical
  unfold shortKernel shifts
  refine Finset.sum_nbij' (fun p : ℕ × ℕ => (p.2,(p.1:ℤ)-p.2))
    (fun z : ℕ × ℤ => (((z.1:ℤ)+z.2).toNat,z.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,hn,hH⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_signed_range.mpr ?_⟩,?_,?_⟩
    · simpa [gap] using hH
    · change (a:ℤ)-b ≠ 0
      change a ≠ b at hn
      omega
    · apply mem_image.mpr
      exact ⟨a,ha,by dsimp; ring⟩
  · rintro ⟨b,h⟩ hz
    obtain ⟨hz,hn,ht⟩ := mem_filter.mp hz
    obtain ⟨hb,hH⟩ := mem_product.mp hz
    obtain ⟨a,ha,he⟩ := mem_image.mp ht
    change (a:ℤ) = (b:ℤ)+h at he
    have hz' : ((b:ℤ)+h).toNat=a := by rw [← he]; simp
    change ((((b:ℤ)+h).toNat,b) : ℕ × ℕ) ∈ _
    rw [hz']
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_,?_⟩
    · intro hEq
      change a = b at hEq
      subst a
      exact hn (by dsimp; omega)
    · have hr := mem_signed_range.mp hH
      have he' : (a:ℝ)-(b:ℝ) = (h:ℝ) := by exact_mod_cast (show (a:ℤ)-b=h by omega)
      simpa [gap, he'] using hr
  · rintro ⟨a,b⟩ _
    simp
  · rintro ⟨b,h⟩ hz
    obtain ⟨a,_,he⟩ := mem_image.mp (mem_filter.mp hz).2.2
    change (a:ℤ) = (b:ℤ)+h at he
    change (b, (Int.ofNat (((b:ℤ)+h).toNat) - (b:ℤ))) = (b,h)
    rw [← he]
    simp only [Int.toNat_natCast, Prod.mk.injEq, true_and]
    change (a:ℤ)-b=h
    omega
  · rintro ⟨a,b⟩ _
    have hpoly : diff (a,b) = differencePhase (b:ℤ) ((a:ℤ)-b) := by
      unfold diff differencePhase
      dsimp
      ring
    exact congrArg (fun z : ℤ => e (α*(z:ℝ))) hpoly

/-- Vaughan's decomposition (2.1), (2.2), (2.8), with both orientations of the shift.
The diagonal is exact and the off-diagonal integral contains only short shifts. -/
theorem fifth_short_shift {ι : Type*} (B : Finset ι) (w : ι → ℂ) (φ : ι → ℤ) {P W : ℝ}
    (hP : 0 < P) (hs : ∀ u ∈ B, ∀ v ∈ B, |((φ u - φ v : ℤ) : ℝ)| ≤ W) :
    (∫ α in (0:ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) (dyadic P) α *
      genExpSum w φ B α‖^2) =
    cardinality P * (∫ α in (0:ℝ)..1, ‖genExpSum w φ B α‖^2) +
    (∫ α in (0:ℝ)..1, shortKernel P W α * ((‖genExpSum w φ B α‖^2 : ℝ):ℂ)).re := by
  classical
  let A := dyadic P
  let S := A ×ˢ A
  let t := genExpSum w φ B
  let T := fun α : ℝ => ((‖t α‖^2 : ℝ) : ℂ)
  let c := fun p : ℕ × ℕ => ∫ α in (0:ℝ)..1, atom (diff p) α * T α
  have it (p : ℕ × ℕ) : IntervalIntegrable (fun α => atom (diff p) α * T α) volume 0 1 :=
    ((continuous_atom _).mul (Complex.continuous_ofReal.comp ((continuous_genExpSum _ _ _).norm.pow 2))).intervalIntegrable _ _
  have hpoint (α : ℝ) :
      ((‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) A α * t α‖^2:ℝ):ℂ) =
      ∑ p ∈ S, atom (diff p) α * T α := by
    rw [norm_mul, mul_pow, Complex.ofReal_mul, weighted_normSq]
    simp only [star_one, mul_one, one_mul, Finset.sum_mul]
    rfl
  have he : ((∫ α in (0:ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) A α * t α‖^2 : ℝ):ℂ)
      = ∑ p ∈ S, c p := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    exact intervalIntegral.integral_finsetSum fun p _ => it p
  let Q := fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ gap p ≤ cutoff P W
  have hker : (∫ α in (0:ℝ)..1, shortKernel P W α * T α) = ∑ p ∈ S.filter Q, c p := by
    simp only [shortKernel, Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun p _ => it p
  have hd : (∑ p ∈ S, if p.1 = p.2 then (∫ α in (0:ℝ)..1, T α) else 0) =
      (A.card:ℂ) * ∫ α in (0:ℝ)..1, T α := by
    unfold S
    rw [Finset.sum_product]
    simp
  have hc : (∑ p ∈ S, c p) = (A.card:ℂ) * (∫ α in (0:ℝ)..1, T α) +
      ∫ α in (0:ℝ)..1, shortKernel P W α * T α := by
    rw [← hd, hker, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases heq : p.1 = p.2
    · simp [heq, c, diff, atom]
    · by_cases hcut : gap p ≤ cutoff P W
      · simp [heq,hcut]
      · have hzero : c p = 0 := by
          unfold c T t atom
          exact KawadaWooley.QuarticDifference.correlation_zero B w φ hs (large_shift hP hp (lt_of_not_ge hcut))
        simp [heq, hcut, hzero]
  have hInt : (∫ α in (0:ℝ)..1, T α) = ((∫ α in (0:ℝ)..1, ‖t α‖^2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hInt] at hc
  have hf := congrArg Complex.re (he.trans hc)
  simpa [T, t, A, intervalIntegral.integral_ofReal, cardinality] using hf

def allowedShifts (P W : ℝ) := (Icc (-⌊cutoff P W⌋) ⌊cutoff P W⌋).erase 0

def sliceStart (P : ℝ) (h : ℤ) := ⌊P⌋₊ + (-h).toNat
def sliceLength (P : ℝ) (h : ℤ) := ⌊2*P⌋₊ - h.toNat - sliceStart P h

private theorem shift_slices (P W : ℝ) (z : ℕ × ℤ) :
    z ∈ shifts P W ↔ z.2 ∈ allowedShifts P W ∧
    z.1 ∈ Ioc (sliceStart P z.2) (sliceStart P z.2 + sliceLength P z.2) := by
  classical
  rw [shifts, Finset.mem_filter, Finset.mem_product]
  rcases z with ⟨x,h⟩
  simp only [allowedShifts, KawadaWooley.QuarticRanges.dyadic,
    mem_Ioc, mem_image, mem_erase, sliceStart, sliceLength]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hh⟩,hn,⟨y,⟨hc,hd⟩,he⟩⟩
    exact ⟨⟨hn,hh⟩,by omega,by omega⟩
  · rintro ⟨⟨hn,hh⟩,hl,hr⟩
    refine ⟨⟨⟨by omega,by omega⟩,hh⟩,hn,((x:ℤ)+h).toNat, ⟨by omega,by omega⟩,by omega⟩

theorem kernel_as_slices (P W α : ℝ) :
    shortKernel P W α = ∑ h ∈ allowedShifts P W, ∑ x ∈ Ioc (sliceStart P h)
      (sliceStart P h + sliceLength P h), AnalyticNumberTheory.ExponentialSums.e (QuinticVaughanMinor.shiftPhase α h (x:ℝ)) := by
  rw [kernel_eq_difference]
  refine (sum_finset_product_right (shifts P W) (allowedShifts P W)
    (fun h => Ioc (sliceStart P h) (sliceStart P h + sliceLength P h)) (shift_slices P W)).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro x _
  unfold QuinticVaughanMinor.shiftPhase differencePhase
  push_cast
  rfl

private theorem continuous_kernel (P W : ℝ) : Continuous (shortKernel P W) :=
  continuous_finsetSum _ fun _ _ => continuous_atom _

/-- Splitting the short-shift mean value at an arbitrary system of major arcs,
as in Vaughan (2.15)–(2.16). The minor-arc input is only the displayed
pointwise estimate on the quartic kernel. -/
theorem kernel_arc_bound (P W : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (M : Set ℝ)
    (hM : MeasurableSet M) (hi : M ⊆ Set.Ioc 0 1) {L : ℝ} (hL : 0 ≤ L)
    (hminor : ∀ α ∈ Set.Ioc 0 1 \ M, ‖shortKernel P W α‖ ≤ L) :
    (∫ α in (0:ℝ)..1, shortKernel P W α * ((‖f α‖^2 : ℝ):ℂ)).re ≤
    L * (∫ α in (0:ℝ)..1, ‖f α‖^2) + ∫ α in M, ‖shortKernel P W α‖ * ‖f α‖^2 := by
  let T := fun α => ‖f α‖^2
  let F := fun α => ‖shortKernel P W α‖ * T α
  let m := Set.Ioc (0:ℝ) 1 \ M
  have ht : Continuous T := hf.norm.pow 2
  have hc : Continuous F := (continuous_kernel P W).norm.mul ht
  have hmi : m ⊆ Set.Ioc 0 1 := Set.sdiff_subset
  have hm : MeasurableSet m := measurableSet_Ioc.diff hM
  have iF : IntegrableOn F (Set.Ioc 0 1) := (hc.intervalIntegrable 0 1).1
  have iT : IntegrableOn T (Set.Ioc 0 1) := (ht.intervalIntegrable 0 1).1
  have hdecomp : (∫ α in Set.Ioc (0:ℝ) 1, F α) = (∫ α in M, F α) + ∫ α in m, F α := by
    have hu : M ∪ m = Set.Ioc 0 1 := by
      ext x
      change x ∈ M ∨ (x ∈ Set.Ioc 0 1 ∧ x ∉ M) ↔ x ∈ Set.Ioc 0 1
      constructor
      · rintro (h | ⟨h,_⟩)
        · exact hi h
        · exact h
      · intro h
        by_cases hx : x ∈ M
        · exact Or.inl hx
        · exact Or.inr ⟨h,hx⟩
    rw [← setIntegral_union disjoint_sdiff_self_right hm (iF.mono_set hi) (iF.mono_set hmi),hu]
  have hsmall : (∫ α in m, F α) ≤ L * ∫ α in Set.Ioc (0:ℝ) 1, T α := by
    calc
      _ ≤ ∫ α in m, L * T α := setIntegral_mono_on (iF.mono_set hmi)
        ((iT.mono_set hmi).const_mul L) hm (fun α hα => mul_le_mul_of_nonneg_right
          (hminor _ hα) (sq_nonneg _))
      _ = L * ∫ α in m, T α := integral_const_mul L T
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set iT
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hmi)) hL
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun α =>
    shortKernel P W α * ((‖f α‖^2:ℝ):ℂ)) (by norm_num : (0:ℝ) ≤ 1)
  have hn : (∫ α in (0:ℝ)..1, shortKernel P W α * ((‖f α‖^2:ℝ):ℂ)).re ≤
      ∫ α in Set.Ioc (0:ℝ) 1, F α := by
    apply (Complex.re_le_norm _).trans
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm, F, T,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hnorm
  rw [hdecomp] at hn
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at hn ⊢
  change _ ≤ L * (∫ α in Set.Ioc (0:ℝ) 1, T α) + ∫ α in M, F α
  linarith

end KawadaWooley.QuinticVaughanShift
end
end
