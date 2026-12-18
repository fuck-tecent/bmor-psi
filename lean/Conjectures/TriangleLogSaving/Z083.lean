import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Z083 : (∀ (C1 C2 : ℝ), 0 < C1 → 0 < C2 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ), 8 ≤ N →
      (∀ H : ℕ, 1 ≤ H → H ≤ N / 2 →
        (∑ k ∈ Finset.Ioc (N - H) N,
          ∑ a ∈ Finset.Icc 1 (k - 1),
            ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (k - a))
          ≤ C1 * (N : ℝ) * ((H : ℝ) + Real.log (N : ℝ))) →
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) ≤ C2 * (N : ℝ) →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let Rz : ℕ → ℝ := fun k => ∑ a ∈ Finset.Icc 1 (k - 1), z a * z (k - a)
      let gh : ℕ → ℕ → ℝ := fun h k =>
        (((Finset.range h ×ˢ Finset.range h).filter (fun p => p.1 + p.2 + k = N)).card : ℝ) / (2 * (h : ℝ))
      let Lh : ℕ → ℝ := fun h => ∑ k ∈ Finset.Icc 1 N, gh h k * Rz k
      (∀ h : ℕ, 1 ≤ h → h ≤ N / 4 →
        |Lh h| ≤ C * (N : ℝ) * ((h : ℝ) + Real.log (N : ℝ))) ∧
      (∑ i ∈ (Finset.range N).filter (fun i => 2 * (2 ^ i) ≤ N ∧ ((2 ^ i : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ 2),
        |Lh (2 ^ i)|)
        ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro A B a b
  let D := 2*A+4*B^2+4*B+2
  have dp : 0 < D := by unfold D;positivity
  refine ⟨4*D,by positivity,?_⟩
  intro N n hv ht z R g L
  let l := Real.log N
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lp : 0 < l := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let V (k : ℕ) := ∑ i ∈ Icc 1 (k-1), vonMangoldt i * vonMangoldt (k-i)
  have vp (k) : 0 ≤ V k := by unfold V;positivity
  have bound (k) (kn : k ≤ N) : |R k| ≤ V k + (2*B+1)*N := by
    let I := Icc 1 (k-1)
    have x : (∑ i ∈ I, vonMangoldt i) ≤ B*N := by
      apply le_trans _ ht
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro i hi
      simp only [I,mem_Icc] at hi ⊢
      omega
    have y : (∑ i ∈ I, vonMangoldt (k-i)) ≤ B*N := by
      have inj : Set.InjOn (fun i => k-i) I := by
        intro i hi j hj e
        simp only [I,mem_coe,mem_Icc] at hi hj
        dsimp at e
        omega
      rw [← sum_image (f := vonMangoldt) inj]
      apply le_trans _ ht
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simp only [I,mem_Icc] at hj ⊢
      omega
    have u : (∑ _i ∈ I, (1:ℝ)) ≤ N := by
      simp only [sum_const,nsmul_eq_mul,mul_one,I,Nat.card_Icc]
      exact_mod_cast (show k - 1 + 1 - 1 ≤ N by omega)
    have e : R k = V k - (∑ i ∈ I, vonMangoldt i) - (∑ i ∈ I, vonMangoldt (k-i)) + ∑ _i ∈ I, (1:ℝ) := by
      unfold R V I z
      rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    have s1 : 0 ≤ ∑ i ∈ I, vonMangoldt i := by positivity
    have s2 : 0 ≤ ∑ i ∈ I, vonMangoldt (k-i) := by positivity
    have s3 : 0 ≤ ∑ _i ∈ I, (1:ℝ) := by positivity
    rw [e,abs_le]
    constructor <;> linarith [vp k]
  have total : (∑ k ∈ Icc 1 N, V k) ≤ (B*N)^2 := by
    let T : Finset (Σ _k : ℕ, ℕ) := (Icc 1 N).sigma (fun k => Icc 1 (k-1))
    let F : (Σ _k : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2,x.1-x.2)
    let P : ℕ × ℕ → ℝ := fun p => vonMangoldt p.1 * vonMangoldt p.2
    have inj : Set.InjOn F T := by
      rintro ⟨k,i⟩ hk ⟨j,m⟩ hj e
      simp only [mem_coe,T,mem_sigma,mem_Icc] at hk hj
      simp only [F,Prod.mk.injEq] at e
      have : i=m := e.1
      have : k=j := by omega
      subst k i
      rfl
    have ss : T.image F ⊆ Icc 1 N ×ˢ Icc 1 N := by
      intro x hx
      obtain ⟨⟨k,i⟩,h,rfl⟩ := mem_image.mp hx
      simp only [T,mem_sigma,mem_Icc,F,mem_product] at h ⊢
      omega
    calc
      _ = ∑ p ∈ T.image F, P p := by
        rw [sum_image inj]
        unfold T
        rw [sum_sigma]
      _ ≤ ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, P p :=
        sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => by unfold P;positivity)
      _ = (∑ n ∈ Icc 1 N, vonMangoldt n)^2 := by
        rw [sum_product,pow_two,sum_mul]
        simp only [P,mul_sum]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ht 2
  have main (h : ℕ) (hp : 1 ≤ h) (hn : 2*h ≤ N) : |L h| ≤ D*N*(h+l) := by
    have h0 : 0 < (h:ℝ) := by exact_mod_cast hp
    let I := Ioc (N-2*h) N
    have gi (k : ℕ) : 0 ≤ g h k ∧ g h k ≤ 1 := by
      let U := (range h ×ˢ range h).filter (fun p => p.1+p.2+k=N)
      have cc : U.card ≤ (range h).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro x hx
          exact (mem_product.mp (mem_filter.mp hx).1).1
        · rintro ⟨i,j⟩ hij ⟨s,t⟩ hst e
          simp only [U,mem_coe,mem_filter] at hij hst
          dsimp at e
          have eq : j=t := by omega
          subst i j
          rfl
      rw [card_range] at cc
      have u : (U.card:ℝ) ≤ h := by exact_mod_cast cc
      exact ⟨by unfold g;positivity,(div_le_one (by positivity : 0 < (2:ℝ)*h)).mpr
        (show (U.card:ℝ) ≤ 2*h by linarith)⟩
    have eq : L h = ∑ k ∈ I, g h k * R k := by
      symm
      apply sum_subset
      · intro k hk
        simp only [I,mem_Ioc,mem_Icc] at hk ⊢
        omega
      · intro k hk hki
        simp only [I,mem_Ioc,mem_Icc] at hk hki
        have em : (range h ×ˢ range h).filter (fun p => p.1+p.2+k=N) = ∅ := by
          ext x
          simp only [mem_filter,mem_product,mem_range,notMem_empty,iff_false]
          omega
        simp [g,em]
    have vv : (∑ k ∈ I, V k) ≤ 2*A*N*(h+l) + 4*B^2*N*h := by
      by_cases s : 2*h ≤ N/2
      · have w := hv (2*h) (by omega) s
        push_cast at w
        change (∑ k ∈ I, V k) ≤ A*N*(2*h+l) at w
        linarith only [w, show 0 ≤ A*N*l by positivity,show 0 ≤ B^2*N*h by positivity]
      · have w : (∑ k ∈ I, V k) ≤ (B*N)^2 := by
          apply le_trans _ total
          apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => vp k)
          intro k hk
          simp only [I,mem_Ioc,mem_Icc] at hk ⊢
          omega
        have u : (N:ℝ) ≤ 4*h := by exact_mod_cast (show N ≤ 4*h by omega)
        linarith only [w,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ B^2*N),
          show 0 ≤ A*N*(h+l) by positivity]
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ I, (V k+(2*B+1)*N) := by
        apply sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg (gi k).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (gi k).2).trans (bound k (mem_Ioc.mp hk).2)
      _ ≤ _ := by
        have ic : I.card = 2*h := by unfold I;rw [Nat.card_Ioc];omega
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,ic]
        push_cast
        unfold D
        linarith only [vv,show 0 ≤ (4*B^2+4*B+2)*N*l by positivity]
  constructor
  · intro h hp hn
    apply (main h hp (by omega)).trans
    change _ ≤ 4*D*N*(h+l)
    linarith only [show 0 ≤ D*N*(h+l) by positivity]
  let S := (range N).filter (fun i => 2*2^i ≤ N ∧ ((2^i:ℕ):ℝ) ≤ l^2)
  change (∑ i ∈ S, |L (2^i)|) ≤ 4*D*N*l^2
  by_cases ne : S.Nonempty
  · let j := S.max' ne
    have hi : (2:ℝ)^j ≤ l^2 := by
      have t := (mem_filter.mp (max'_mem S ne)).2.2
      push_cast at t
      exact t
    have ss : S ⊆ range (j+1) := fun i h => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ i h))
    have aux (i : ℕ) : ((i:ℝ)+1)^2 ≤ 4*(2:ℝ)^i := by
      induction i with
      | zero => norm_num
      | succ i ih =>
        rcases i with _|i
        · norm_num
        rcases i with _|i
        · norm_num
        push_cast at ih ⊢
        rw [pow_succ (2:ℝ) (i+1+1)]
        nlinarith [sq_nonneg (i:ℝ),Nat.cast_nonneg (α:=ℝ) i]
    have jh : (j:ℝ)+1 ≤ 2*l := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith [aux j]
    calc
      _ ≤ ∑ i ∈ S, D*N*((2:ℝ)^i+l) := by
        apply sum_le_sum
        intro i h
        have w := main (2^i) (by exact Nat.succ_le_of_lt (by positivity)) (mem_filter.mp h).2.1
        push_cast at w
        exact w
      _ ≤ ∑ i ∈ range (j+1), D*N*((2:ℝ)^i+l) :=
        sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
        push_cast
        have ga := geom_sum_mul (2:ℝ) (j+1)
        rw [pow_succ] at ga
        have w : (∑ i ∈ range (j+1), (2:ℝ)^i) + (j+1:ℝ)*l ≤ 4*l^2 := by
          linarith [mul_le_mul_of_nonneg_right jh lp.le]
        exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ D*N)).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity
