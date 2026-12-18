import Mathlib

namespace ThirdArc
open Finset

theorem powers (m : ℕ) : (∑ i ∈ range m, (2:ℕ)^i) + 1 = 2^m := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem edge (H h d : ℕ) (hh : h ≤ H) :
    ((range H).filter fun x =>
      decide (x ∈ range h) != decide ((x+d) % H ∈ range h)).card ≤ 2*d := by
  have sub : ((range H).filter fun x =>
      decide (x ∈ range h) != decide ((x+d) % H ∈ range h)) ⊆
      Ico (h-d) h ∪ Ico (H-d) H := by
    intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    have hx' := mem_range.mp hx
    by_cases he : H ≤ x+d
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hx'⟩)
    rw [Nat.mod_eq_of_lt (by omega : x+d < H)] at hne
    by_cases h1 : x < h
    · have h2 : h ≤ x+d := by
        by_contra! h2
        simp [mem_range,h1,h2] at hne
      exact mem_union_left _ (mem_Ico.mpr ⟨by omega,h1⟩)
    · have h2 : ¬ x+d < h := by omega
      simp [mem_range,h1,h2] at hne
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

theorem moment {r M : ℕ} (j : Fin r) :
    M * (∑ v : Fin r → Fin M, (2:ℕ)^(v j).val) ≤
    Fintype.card (Fin r → Fin M) * 2^M := by
  let T := {k : Fin r // k ≠ j} → Fin M
  let e : (Fin r → Fin M) ≃ Fin M × T := Equiv.piSplitAt j (fun _ => Fin M)
  have he : (∑ v : Fin r → Fin M, (2:ℕ)^(v j).val) =
      ∑ z : Fin M × T, (2:ℕ)^z.1.val := e.sum_comp (fun z => (2:ℕ)^z.1.val)
  rw [he, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum]
  have hp : (∑ i : Fin M, (2:ℕ)^i.val) ≤ 2^M := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℕ)^i)]
    have := powers M
    omega
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ hp

theorem walk (H h r M : ℕ) (hh : h ≤ H) :
    let paths := (univ : Finset (Fin r → Fin M))
    let good := (range h ×ˢ paths).filter fun z =>
      (z.1 + ∑ j, 2^(z.2 j).val) % H ∈ range h
    M * (h*paths.card) ≤ M*good.card + r*(paths.card*2^M) := by
  intro paths good
  let D := fun v : Fin r → Fin M => ∑ j, (2:ℕ)^(v j).val
  have cnt : h*paths.card ≤ good.card + ∑ v ∈ paths, D v := by
    unfold good
    rw [card_filter, sum_product_right, ← sum_add_distrib]
    have hconst : h * paths.card = ∑ _v ∈ paths, h := by simp [mul_comm]
    rw [hconst]
    apply sum_le_sum
    intro v _
    rw [← card_filter]
    have sub : range (h-D v) ⊆ (range h).filter fun x => (x+D v) % H ∈ range h := by
      intro x hx
      have hx' := mem_range.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by
        rw [Nat.mod_eq_of_lt (by omega : x + D v < H)]
        omega)⟩
    have hc := card_le_card sub
    rw [card_range] at hc
    exact (Nat.sub_le_iff_le_add).mp hc
  have est : M * (∑ v ∈ paths, D v) ≤ r*(paths.card*2^M) := by
    unfold D paths
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ _j : Fin r, Fintype.card (Fin r → Fin M) * 2^M :=
        sum_le_sum fun j _ => moment j
      _ = _ := by simp
  have a := Nat.mul_le_mul_left M cnt
  rw [mul_add] at a
  exact a.trans (Nat.add_le_add_left est _)

end ThirdArc

open ThirdArc Finset


theorem Conjectures.TriangleLogSaving.Wmj2 : (open scoped Classical in
∃ V : ℕ → Finset ℕ, ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, 1 ≤ r →
∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let G := Finset.range H
let W := V M
let hit := fun (v : Fin r → Fin M) (x : ℕ) => (x + ∑ j, 2^(v j).val) % H ∈ W
let paths := (Finset.univ : Finset (Fin r → Fin M))
let good := (W ×ˢ paths).filter fun z => hit z.2 z.1
let K := W.filter fun x => ∀ i < M, (x+2^i) % H ∈ W
W ⊆ G ∧ 0 < W.card ∧ |(W.card:ℝ)/H-1/3| < ε ∧
 (∑ i ∈ Finset.range M, (((G.filter fun x =>
  decide (x ∈ W) != decide ((x+2^i) % H ∈ W)).card):ℝ)) ≤ B*H ∧
 (1-ε)*W.card*paths.card < (good.card:ℝ) ∧ (K.card:ℝ) < ε*H) := by
  classical
  refine ⟨fun M => range (2^M / 3), 2, by norm_num, ?_⟩
  intro r hr ε he
  obtain ⟨m,hm⟩ := exists_nat_gt ((6*(r:ℝ)+2)/ε)
  refine ⟨m+12,by omega,?_⟩
  intro M hM H G W hit paths good K
  have hm' : 6*(r:ℝ)+2 < M*ε :=
    (div_lt_iff₀ he).mp (hm.trans_le (by exact_mod_cast (show m ≤ M by omega)))
  have hm0 : 0 < M := by omega
  have hbig : M < H := M.lt_two_pow_self
  have hH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hW : W = range (H / 3) := rfl
  have hw : W.card = H / 3 := by rw [hW, card_range]
  have hwh : H / 3 ≤ H := by omega
  have hwe : 0 < (W.card:ℝ) := by exact_mod_cast (show 0 < W.card by omega)
  haveI : NeZero M := ⟨by omega⟩
  have hpp : 0 < paths.card := by unfold paths; rw [card_univ]; exact Fintype.card_pos
  have hp : 0 < (paths.card:ℝ) := by exact_mod_cast hpp
  refine ⟨?_,by omega,?_,?_,?_,?_⟩
  · rw [hW]
    exact range_mono hwh
  · have hsl : 3 * (W.card:ℝ) ≤ H := by exact_mod_cast (show 3 * W.card ≤ H by omega)
    have hsu : (H:ℝ) ≤ 3 * W.card + 2 := by exact_mod_cast (show H ≤ 3 * W.card + 2 by omega)
    have ht : 2 < (H:ℝ)*ε := by
      have hle := mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ H by exact_mod_cast hbig.le) he.le
      linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ hH]; linarith
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ hH]; linarith
  · rw [hW]
    change (∑ i ∈ range M, (((range H).filter fun x =>
        decide (x ∈ range (H/3)) != decide ((x+2^i) % H ∈ range (H/3))).card : ℝ)) ≤ 2*H
    have aux : (∑ i ∈ range M, ((range H).filter fun x =>
        decide (x ∈ range (H/3)) != decide ((x+2^i) % H ∈ range (H/3))).card) ≤ 2*H := by
      calc
        _ ≤ ∑ i ∈ range M, 2*2^i := sum_le_sum fun i _ => edge H (H/3) (2^i) hwh
        _ ≤ _ := by rw [← mul_sum]; have hh := powers M; unfold H; omega
    exact_mod_cast aux
  · have est : M*(W.card*paths.card) ≤ M*good.card + r*(paths.card*H) := by
      rw [hw]
      exact walk H (H/3) r M hwh
    have est' : (M:ℝ)*(W.card*(paths.card:ℝ)) ≤ M*(good.card:ℝ) + r*((paths.card:ℝ)*H) :=
      by exact_mod_cast est
    have hsz : (H:ℝ) ≤ 6*W.card := by exact_mod_cast (show H ≤ 6*W.card by omega)
    have he1 : 6*(r:ℝ) < M*ε := by linarith
    have he2 := mul_lt_mul_of_pos_right he1 (mul_pos hwe hp)
    have he3 := mul_le_mul_of_nonneg_left hsz
      (by positivity : 0 ≤ (r:ℝ)*paths.card)
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ M by positivity)
    linarith only [est',he2,he3]
  · have hke : K = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      have hh : H = 2^(M-1)*2 := by
        unfold H
        rw [← pow_succ, Nat.sub_add_cancel hm0]
      have hh' := hx2 (M-1) (by omega)
      rw [hW,mem_range] at hx1 hh'
      rw [Nat.mod_eq_of_lt (by omega : x+2^(M-1) < H)] at hh'
      omega
    rw [hke,card_empty,Nat.cast_zero]
    exact mul_pos he hH


