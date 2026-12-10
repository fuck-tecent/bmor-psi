import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RationalRows
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DualRows

namespace RivatSargos2001

open Finset
open scoped Classical

def rowPoint (a b : ℕ) (p : ℕ × ℕ) (v : ℕ) : ℕ × ℕ :=
  (p.1+b*v, p.2+a*v)

theorem rowPoint_injective {a b : ℕ} (hb : 0 < b) (p : ℕ × ℕ) :
    Function.Injective (rowPoint a b p) := by
  intro v w he
  have h := congrArg Prod.fst he
  change p.1+b*v=p.1+b*w at h
  exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)

/-- Two lattice points on the same reduced rational line differ by an
    integral multiple of the primitive direction (b,a). -/
theorem rowPoint_of_index_eq {a b : ℕ} (hab : a.Coprime b) (hb : 0 < b)
    {p q : ℕ × ℕ} (hr : rowIndex a b p = rowIndex a b q) (h : p.1 ≤ q.1) :
    ∃ v : ℕ, rowPoint a b p v = q := by
  have hi : (0:ℤ) < b := by exact_mod_cast hb
  have hd : (a:ℤ)*((q.1:ℤ)-p.1)=(b:ℤ)*((q.2:ℤ)-p.2) := by
    unfold rowIndex at hr
    linear_combination -hr
  obtain ⟨v,hv⟩ := hab.symm.isCoprime.dvd_of_dvd_mul_left
    (show (b:ℤ) ∣ (a:ℤ)*((q.1:ℤ)-p.1) from ⟨(q.2:ℤ)-p.2,hd⟩)
  have hv0 : 0 ≤ v := by
    by_contra! hn
    have hq : (p.1:ℤ) ≤ q.1 := by exact_mod_cast h
    linarith only [hv, hq, mul_neg_of_pos_of_neg hi hn]
  have hdy : (q.2:ℤ)-p.2 = a*v := by
    apply mul_left_cancel₀ hi.ne'
    rw [← hd, hv]
    ring
  lift v to ℕ using hv0
  refine ⟨v,Prod.ext ?_ ?_⟩
  · change p.1+b*v=q.1
    exact_mod_cast (show (p.1:ℤ)+b*v=q.1 by linarith only [hv])
  · change p.2+a*v=q.2
    exact_mod_cast (show (p.2:ℤ)+a*v=q.2 by linarith only [hdy])

/-- Reindex every finite nonempty part of one dyadic rational line. Its
    parameter runs through at most floor(N/b)+1 consecutive candidates when
    the first lattice coordinate lies in [N,2N]. -/
theorem sum_row_lattice {a b N : ℕ} (hab : a.Coprime b) (hb : 0 < b)
    (s : Finset (ℕ × ℕ)) (hs : s.Nonempty)
    (hr : ∀ p ∈ s, ∀ q ∈ s, rowIndex a b p = rowIndex a b q)
    (hbox : ∀ p ∈ s, N ≤ p.1 ∧ p.1 ≤ 2*N) :
    ∃ p ∈ s, ∀ z : (ℕ × ℕ) → ℂ,
      (∑ q ∈ s, z q) =
        ∑ v ∈ (Icc 0 (N/b)).filter (fun v => rowPoint a b p v ∈ s), z (rowPoint a b p v) := by
  classical
  obtain ⟨p,hp,hmin⟩ := s.exists_min_image Prod.fst hs
  let f := rowPoint a b p
  let V := (Icc 0 (N/b)).filter (fun v => f v ∈ s)
  have hinj := rowPoint_injective (a := a) hb p
  have him : V.image f = s := by
    ext q
    constructor
    · rintro hq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hv).2
    · intro hq
      obtain ⟨v,hv⟩ := rowPoint_of_index_eq hab hb (hr p hp q hq) (hmin q hq)
      have hx := congrArg Prod.fst hv
      change p.1+b*v=q.1 at hx
      have hlo := (hbox p hp).1
      have hhi := (hbox q hq).2
      have hvN : v ≤ N/b := (Nat.le_div_iff_mul_le hb).mpr (by
        rw [Nat.mul_comm]
        omega)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hvN⟩,by change rowPoint a b p v ∈ s; rw [hv]; exact hq⟩,hv⟩
  refine ⟨p,hp,fun z => ?_⟩
  calc
    _ = ∑ q ∈ V.image f, z q := congrArg (fun t : Finset (ℕ × ℕ) => ∑ q ∈ t, z q) him.symm
    _ = _ := sum_image (fun _ _ _ _ h => hinj h)

/-- An order-connected subset of a finite integer interval contributes at most
    one of its contiguous subsums, with its actual endpoints. -/
private theorem ordered_slice_bound (V : Finset ℕ) (z : ℕ → ℂ) {T : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ v ∈ V, v ≤ T)
    (hV : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ Icc i j, k ∈ V)
    (hz : ∀ i j : ℕ, i ≤ j → j ≤ T → Icc i j ⊆ V → ‖∑ v ∈ Icc i j, z v‖ ≤ C) :
    ‖∑ v ∈ V, z v‖ ≤ C := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simpa only [sum_empty, norm_zero] using hC
  have hlo := min'_mem V hne
  have hhi := max'_mem V hne
  have he : Icc (V.min' hne) (V.max' hne) = V := by
    ext v
    exact ⟨hV _ hlo _ hhi v, fun hv => mem_Icc.mpr ⟨min'_le _ _ hv, le_max' _ _ hv⟩⟩
  rw [← he]
  exact hz _ _ (min'_le _ _ hhi) (hT _ hhi) he.subset

/-- The two real intervals cut by a difference level on a line yield a
    uniform bound by three contiguous integer subsums. Their intersection,
    including a single common endpoint, is counted exactly. -/
theorem two_intervals_lattice_bound {S T : Set ℝ} (hS : Set.OrdConnected S) (hT : Set.OrdConnected T)
    (n : ℕ) (x : ℕ → ℝ) (hx : Monotone x) (z : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l r : ℕ, l ≤ r → r ≤ n → (∀ v ∈ Icc l r, x v ∈ S ∪ T) →
      ‖∑ v ∈ Icc l r, z v‖ ≤ C) :
    ‖∑ v ∈ (Icc 0 n).filter (fun v => x v ∈ S ∪ T), z v‖ ≤ 3*C := by
  classical
  let V (A : Set ℝ) := (Icc 0 n).filter (fun v => x v ∈ A)
  have bnd (A : Set ℝ) (ha : Set.OrdConnected A) (hsub : A ⊆ S ∪ T) :
      ‖∑ v ∈ V A, z v‖ ≤ C := by
    apply ordered_slice_bound (T := n) (V A) z hC
    · intro i hi
      exact (mem_Icc.mp (mem_filter.mp hi).1).2
    · intro i hi j hj k hk
      obtain ⟨hi',hiA⟩ := mem_filter.mp hi
      obtain ⟨hj',hjA⟩ := mem_filter.mp hj
      obtain ⟨hik,hkj⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hkj.trans (mem_Icc.mp hj').2⟩,
        ha.out hiA hjA ⟨hx hik,hx hkj⟩⟩
    · intro i j hij hj hs
      exact h i j hij hj (fun v hv => hsub (mem_filter.mp (hs hv)).2)
  have h₁ := bnd S hS Set.subset_union_left
  have h₂ := bnd T hT Set.subset_union_right
  have h₃ := bnd (S ∩ T) (hS.inter hT) (fun _ hp => Or.inl hp.1)
  have hU : (V S) ∪ (V T) = V (S ∪ T) := by
    ext v
    simp only [V,mem_union,mem_filter,Set.mem_union]
    tauto
  have hI : (V S) ∩ (V T) = V (S ∩ T) := by
    ext v
    simp only [V,mem_inter,mem_filter,Set.mem_inter_iff]
    tauto
  have he : (∑ v ∈ (V S) ∪ (V T), z v) + (∑ v ∈ (V S) ∩ (V T), z v) =
      (∑ v ∈ V S, z v) + (∑ v ∈ V T, z v) := sum_union_inter
  rw [hU,hI] at he
  apply le_trans (b := ‖∑ v ∈ V (S ∪ T), z v‖)
  · apply le_of_eq
    congr 2
    ext v
    simp [V]
  rw [eq_sub_of_add_eq he]
  exact (norm_sub_le _ _).trans (by linarith only [norm_add_le (∑ v ∈ V S,z v) (∑ v ∈ V T,z v),h₁,h₂,h₃])


end RivatSargos2001

namespace RivatSargos2001

open Finset
open scoped Classical

noncomputable section

/-- One fibre of an upper cut of the actual planar strip at a fixed dual frequency. -/
def modeRow (N h k a b : ℕ) (d ν : ℤ) (γ lo hi cut : ℝ) (V : Set ℝ) :
    Finset (ℕ × ℕ) :=
  let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
  (modePairs (bandPairs (Ioc N (2*N)) γ h k (fun v => v ∈ V)) u γ lo hi ν).filter
    (fun p => cut ≤ u p ∧ rowIndex a b p = d)

private theorem mem_modeRow {N h k a b : ℕ} {d ν : ℤ} {γ lo hi cut : ℝ}
    {V : Set ℝ} {p : ℕ × ℕ} :
    p ∈ modeRow N h k a b d ν γ lo hi cut V ↔
      (p.1 ∈ Ioc N (2*N) ∧ p.2 ∈ Ioc N (2*N)) ∧
      ((frequencyGap γ ((h,k),p) ∈ V ∧ cut ≤ frequencyGap γ ((h,k),p)) ∧
        ν ∈ stationaryModes γ (frequencyGap γ ((h,k),p)) lo hi) ∧ rowIndex a b p = d := by
  simp only [modeRow,modePairs,bandPairs,mem_filter,mem_product]
  tauto

/-- Reduce the exact planar mode on one primitive rational line to ordinary
    contiguous sums of length at most floor(N/b)+1. Every tested integer
    interval lies entirely in the original stationary strip. -/
theorem modeRow_interval_bound {N h k a b : ℕ} {d ν : ℤ} {γ lo hi cut C : ℝ} {V : Set ℝ}
    (hh : 0 < h) (hk : 0 < k) (hab : a.Coprime b) (hb : 0 < b)
    (hg : 0 < γ) (hg' : γ < 1) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hV : Set.OrdConnected V) (hC : 0 ≤ C) (z : ℕ × ℕ → ℂ) :
    let s := modeRow N h k a b d ν γ lo hi cut V
    (∀ p ∈ s, ∀ l r : ℕ, l ≤ r → r ≤ N/b → (∀ v ∈ Icc l r, rowPoint a b p v ∈ s) →
      ‖∑ v ∈ Icc l r, z (rowPoint a b p v)‖ ≤ C) →
    ‖∑ p ∈ s, z p‖ ≤ 3*C := by
  classical
  intro s hsum
  rcases s.eq_empty_or_nonempty with hem | hs
  · rw [hem,sum_empty,norm_zero]; positivity
  have info {p : ℕ × ℕ} (hp : p ∈ s) := mem_modeRow.mp hp
  obtain ⟨p,hp,he⟩ := sum_row_lattice hab hb s hs
    (fun p hp q hq => (info hp).2.2.trans (info hq).2.2.symm)
    (fun p hp => ⟨(mem_Ioc.mp (info hp).1.1).1.le,(mem_Ioc.mp (info hp).1.1).2⟩)
  let m := (a:ℝ)/b
  let c := (p.2:ℝ)-m*p.1
  let X (v : ℕ) : ℝ := (rowPoint a b p v).1
  let D := Set.Ioc (N:ℝ) (2*N) ∩ (fun t : ℝ => m*t+c) ⁻¹' Set.Ioc (N:ℝ) (2*N)
  have hm : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD : Set.OrdConnected D := (inferInstance : Set.OrdConnected (Set.Ioc (N:ℝ) (2*N))).inter
    ((inferInstance : Set.OrdConnected (Set.Ioc (N:ℝ) (2*N))).preimage_mono
      (fun _ _ hle => add_le_add_left (mul_le_mul_of_nonneg_left hle hm) c))
  have hR (v : ℕ) : m*X v+c = ((rowPoint a b p v).2:ℝ) := by
    dsimp [m,X,c,rowPoint]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hb.ne']
    ring
  have hmono : Monotone X := by
    intro i j hij
    change ((p.1+b*i:ℕ):ℝ) ≤ ((p.1+b*j:ℕ):ℝ)
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left b hij) p.1
  have hconst (v : ℕ) : rowIndex a b (rowPoint a b p v) = d := by
    rw [← (info hp).2.2]
    unfold rowIndex rowPoint
    push_cast
    ring
  have hphase (v : ℕ) :
      linePhase h k γ m c (X v) = frequencyGap γ ((h,k),rowPoint a b p v) := by
    unfold linePhase
    rw [hR]
    rfl
  obtain ⟨S,T,hS,hT,hcover⟩ := mode_line_sections (a := lo) (b := hi) (cut := cut) ν
    (show (0:ℝ) < h by exact_mod_cast hh) (show (0:ℝ) < k by exact_mod_cast hk)
    hg hg' hlo hhi hD hV (fun t ht => ⟨(Nat.cast_nonneg N).trans_lt ht.1.1,
      (Nat.cast_nonneg N).trans_lt ht.2.1⟩)
  have hmem (v : ℕ) : rowPoint a b p v ∈ s ↔ X v ∈ S ∪ T := by
    rw [← hcover]
    change rowPoint a b p v ∈ modeRow N h k a b d ν γ lo hi cut V ↔ _
    rw [mem_modeRow]
    simp only [D, Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioc,Set.mem_Ici,
      Set.mem_ofPred_eq,hphase,hR,hconst,and_true,mem_Ioc]
    have h1 : (N:ℝ) < X v ↔ N < (rowPoint a b p v).1 := Nat.cast_lt
    have h2 : X v ≤ 2*N ↔ (rowPoint a b p v).1 ≤ 2*N := by
      dsimp only [X]; norm_cast
    have h3 : (N:ℝ) < ((rowPoint a b p v).2:ℝ) ↔ N < (rowPoint a b p v).2 := Nat.cast_lt
    have h4 : ((rowPoint a b p v).2:ℝ) ≤ 2*N ↔ (rowPoint a b p v).2 ≤ 2*N := by norm_cast
    rw [h1,h2,h3,h4]
  rw [he z]
  have hf : (Icc 0 (N/b)).filter (fun v => rowPoint a b p v ∈ s) =
      (Icc 0 (N/b)).filter (fun v => X v ∈ S ∪ T) := by
    ext v; simp only [mem_filter,hmem]
  rw [hf]
  exact two_intervals_lattice_bound hS hT (N/b) X hmono _ hC
    (fun l r hl hr hvr => hsum _ hp l r hl hr (fun v hv => (hmem v).mpr (hvr v hv)))

/-- Combine all rational lines of one planar upper cut using the explicit
    spacing bound for the number of lines. -/
theorem modeCut_lattice_bound {H N h k a b : ℕ} {ν : ℤ} {γ lo hi cut δ C : ℝ}
    {V : Set ℝ} (hN : 0 < N) (hH : 0 < H) (hab : a.Coprime b) (hb : 0 < b)
    (hg : 1/2 ≤ γ) (hg' : γ < 1) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hV : Set.OrdConnected V) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hh : h ∈ Ico H (2*H)) (hk : k ∈ Ico H (2*H))
    (hslope : |(a:ℝ)/b-((h:ℝ)/k)^(1/γ)| ≤ δ/8)
    (hband : ∀ v ∈ V, δ*H*(N:ℝ)^γ ≤ v ∧ v ≤ 2*δ*H*(N:ℝ)^γ)
    (z : ℕ × ℕ → ℂ)
    (hline : ∀ d : ℤ, ∀ p ∈ modeRow N h k a b d ν γ lo hi cut V, ∀ l r : ℕ,
      l ≤ r → r ≤ N/b → (∀ j ∈ Icc l r, rowPoint a b p j ∈ modeRow N h k a b d ν γ lo hi cut V) →
        ‖∑ j ∈ Icc l r, z (rowPoint a b p j)‖ ≤ C) :
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    let s := modePairs (bandPairs (Ioc N (2*N)) γ h k (fun v => v ∈ V)) u γ lo hi ν
    ‖∑ p ∈ s.filter (fun p => cut ≤ u p), z p‖ ≤ 99 * (b:ℝ) * δ * N * C := by
  classical
  intro u s
  let t := s.filter (fun p => cut ≤ u p)
  let I := t.image (rowIndex a b)
  have hrow (d : ℤ) : t.filter (fun p => rowIndex a b p = d) = modeRow N h k a b d ν γ lo hi cut V := by
    ext p; simp only [t,s,u,modeRow,mem_filter]; tauto
  have hcount : (I.card:ℝ) ≤ 33 * (b:ℝ) * δ * N := by
    apply rational_row_count_dyadic (H := (H:ℝ)) t hb (by exact_mod_cast hN) (by exact_mod_cast hH)
      hδ hg hg'.le (by exact_mod_cast (mem_Ico.mp hh).1)
      (by exact_mod_cast (mem_Ico.mp hh).2.le) (by exact_mod_cast (mem_Ico.mp hk).1)
      (by exact_mod_cast (mem_Ico.mp hk).2.le) hslope
    intro p hp
    have hpair := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1)
    have hj := mem_product.mp hpair.1
    obtain ⟨h₁,h₂⟩ := hband (u p) hpair.2
    exact ⟨by exact_mod_cast (mem_Ioc.mp hj.1).2, by exact_mod_cast (mem_Ioc.mp hj.2).1.le, h₁,h₂⟩
  have he : (∑ p ∈ t, z p) = ∑ d ∈ I, ∑ p ∈ t.filter (fun p => rowIndex a b p = d), z p :=
    (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem (rowIndex a b) hp) z).symm
  change ‖∑ p ∈ t, z p‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ d ∈ I, ‖∑ p ∈ t.filter (fun p => rowIndex a b p = d), z p‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ I, (3*C) := by
      apply sum_le_sum
      intro d _
      rw [hrow]
      exact modeRow_interval_bound (hH.trans_le (mem_Ico.mp hh).1) (hH.trans_le (mem_Ico.mp hk).1)
        hab hb (by linarith) hg' hlo hhi hV hC z (hline d)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hcount hC]


end
end RivatSargos2001
