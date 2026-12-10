import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.UniformModes
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BoxHeight

open Finset Filter KcThm26
noncomputable section
namespace GoldbachPowers113

def primeLog (q : ℕ) : ℂ := if q.Prime then (Real.log (q:ℝ):ℂ) else 0

theorem primeLog_bound (q : ℕ) : ‖primeLog q‖ ≤ ArithmeticFunction.vonMangoldt q := by
  by_cases hp : q.Prime
  · rw [primeLog,if_pos hp,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeLog,hp,ArithmeticFunction.vonMangoldt_nonneg]

theorem divisor_count_bound {N j : ℕ} {L : ℝ} (hL : 0 < L)
    (hA : ∀ a, 1≤a → a≤N → InA N 7 (markLam N) a → (a:ℝ) ≤ L^(6300000000:ℝ)) :
    ((divisorMarks N 7 (markLam N) j).card:ℝ) ≤ L^(6300000000:ℝ) := by
  classical
  let X := L^(6300000000:ℝ)
  have hs : divisorMarks N 7 (markLam N) j ⊆ Icc 1 ⌊X⌋₊ := by
    intro a ha
    obtain ⟨ht,hm,_⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨h1,Nat.le_floor (hA a h1 h2 hm)⟩
  have hc := card_le_card hs
  have hcn : (divisorMarks N 7 (markLam N) j).card ≤ ⌊X⌋₊ := by simpa [Nat.card_Icc] using hc
  exact (by exact_mod_cast hcn : ((divisorMarks N 7 (markLam N) j).card:ℝ)≤⌊X⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hL.le _))

theorem term_sup {N a b u v : ℕ} (hL : 0<Real.log (N:ℝ))
    (hA : ∀ A, 1≤A → A≤N → InA N 7 (markLam N) A → (A:ℝ) ≤ (Real.log N)^(6300000000:ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖≤Real.log N) {m n : ℕ} (hn : n∈Ioc u v) :
    ‖boxTerm N a b u v g primeLog m n‖ ≤ (Real.log (N:ℝ))^(6300000002:ℝ) := by
  classical
  let L := Real.log (N:ℝ)
  have hm' : ‖clipped N a b muC m‖ ≤ 1 := by
    by_cases hh : supported N a b m
    · simpa only [clipped,if_pos hh] using muC_norm m
    · simp [clipped,hh]
  have hn' : ‖clipped N u v g n‖ ≤ L := by
    by_cases hh : supported N u v n
    · simpa only [clipped,if_pos hh] using hg n hn
    · simp [clipped,hh,L,Real.log_natCast_nonneg]
  let S := divisorMarks N 7 (markLam N) (N-m*n)
  have hq (A : ℕ) : ‖primeLog ((N-m*n)/A)‖ ≤ L := by
    let q := (N-m*n)/A
    have hqN : q ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
    by_cases hp : q.Prime
    · change ‖primeLog q‖ ≤ _
      rw [primeLog,if_pos hp,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg q)]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hqN)
    · change ‖primeLog q‖ ≤ _
      rw [primeLog,if_neg hp,norm_zero]; exact hL.le
  have hs := (norm_sum_le S (fun A => primeLog ((N-m*n)/A))).trans (sum_le_sum (fun A (_ : A∈S) => hq A))
  simp only [sum_const,nsmul_eq_mul] at hs
  have hcount := divisor_count_bound (j:=N-m*n) hL hA
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcount hL.le)
  rw [boxTerm,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul hm' hn' (norm_nonneg _) zero_le_one) hs' (norm_nonneg _) (by dsimp [L]; positivity)).trans
  change 1*L*(L^(6300000000:ℝ)*L) ≤ L^(6300000002:ℝ)
  have he : L^(1:ℝ)*(L^(6300000000:ℝ)*L^(1:ℝ))=L^(6300000002:ℝ) := by
    have hp : 0 < L := hL
    rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
  simpa using he.le

theorem central_boxes (hmo : sevenMoment) : ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1≤A → A≤N → InA N 7 (markLam N) A →
      2≤A ∧ (A:ℝ) ≤ (Real.log N)^(6300000000:ℝ)) →
    ∀ a b u v : ℕ, Ranges N (3/100) (1/32) a u a b u v →
    ∀ g : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖≤Real.log N) →
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, (if N≤4*(m*n) ∧ 4*(m*n)≤3*N then
      boxTerm N a b u v g primeLog m n else 0)‖ ≤ K*N*(Real.log (N:ℝ))^(-(109/100):ℝ) := by
  let d : ℝ := 6300000002
  obtain ⟨K,hK,hm⟩ := uniform_modes hmo (G:=3*d+28) (by norm_num [d])
  refine ⟨K+32,by linarith,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hm,PerronBoundary.box_with_height (d:=d) (by norm_num [d]),hl.eventually_ge_atTop 1] with N hmode hbox hL
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  intro hA a b u v hr g hg
  have hms := hmode (fun A h1 h2 hh => ⟨(hA A h1 h2 hh).1,mark_scales_cover N hp (hA A h1 h2 hh).2⟩)
    a b u v hr g primeLog hg primeLog_bound
  obtain ⟨_,_,_,hmax,_,hb,_,hv,hprod⟩ := hr
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m*n≤N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans (by nlinarith only [Nat.cast_nonneg N (α:=ℝ)] : (1-(1/32:ℝ))*N ≤ N))
  have hc : (((Ioc a b).card:ℕ):ℝ)*((Ioc u v).card:ℕ) ≤ 4*N := by
    simp only [Nat.card_Ioc]
    have h₁ : ((b-a:ℕ):ℝ) ≤ 2*a := by exact_mod_cast (Nat.sub_le b a).trans hb
    have h₂ : ((v-u:ℕ):ℝ) ≤ 2*u := by exact_mod_cast (Nat.sub_le v u).trans hv
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
  have h := hbox (Ioc a b) (Ioc u v) _ (K*N*L^(-(11/10):ℝ)) (by positivity)
    (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1) (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
    hmn hc (fun m _ n hn => term_sup hp (fun A h1 h2 h3 => (hA A h1 h2 h3).2) g hg hn) hms
  apply h.trans
  have he : L^(1/100:ℝ)*L^(-(11/10):ℝ)=L^(-(109/100):ℝ) := by rw [←Real.rpow_add hp]; norm_num
  have he' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-7:ℝ)≤ -(109/100))
  change L^(1/100:ℝ)*(K*N*L^(-(11/10):ℝ))+32*N*L^(-7:ℝ) ≤ (K+32)*N*L^(-(109/100):ℝ)
  calc _ = K*N*(L^(1/100:ℝ)*L^(-(11/10):ℝ))+32*N*L^(-7:ℝ) := by ring
       _ ≤ _ := by rw [he]; nlinarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 32*(N:ℝ) by positivity)]

end GoldbachPowers113
