import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JDamp
open Real Finset RootPrime JHarmonic
open scoped Classical
noncomputable section
namespace JT
variable {x k l n : ℕ} {s : ℝ} {p : Fin k → ℕ}

def singular (x : ℕ) := (JordanPeel.N x).primeFactors.filter (fun l => 2<l)
def bonus (x l : ℕ) := if l∈singular x then ((l:ℝ)-1)/(l-2) else 1
def extra (n l : ℕ) := if l∈fac n then 1+5/(l:ℝ) else 1
def plain (x : ℕ) (s : ℝ) (k l : ℕ) := base l ^ k * damp x s l

lemma bon (x l : ℕ) : 1 ≤ bonus x l := by
  unfold bonus
  split
  · rename_i h
    have hh : (2:ℝ)<l := by exact_mod_cast (mem_filter.mp h).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  exact le_rfl
lemma ex (n l : ℕ) : 1 ≤ extra n l := by unfold extra; split <;> simp; positivity

lemma singular_price (x : ℕ) (T : Finset ℕ) : (∏ l∈T,bonus x l) ≤ JordanPeel.S x := by
  have h0 : 1 ≤ 2*∏' p, JordanPeel.rho p := by linarith only [JordanPeel.twin]
  have he : (∏ l∈T,bonus x l) ≤ ∏ l∈singular x,bonus x l := by
    apply le_trans (prod_le_prod_of_subset_of_one_le₀ (subset_union_left (s₂:=singular x))
      (fun i _ => zero_le_one.trans (bon x i)) (fun i _ _ => bon x i))
    apply prod_le_prod_of_subset_of_le_one₀ subset_union_right (fun i _ => zero_le_one.trans (bon x i))
    intro l _ hl
    simp [bonus,hl]
  have hh := le_mul_of_one_le_left (prod_nonneg (s:=singular x)
    (fun i _ => zero_le_one.trans (bon x i))) h0
  have hu : (∏ l∈singular x,bonus x l) = ∏ l∈singular x,((l:ℝ)-1)/(l-2) :=
    prod_congr rfl fun i hi => by simp [bonus,hi]
  apply le_trans he
  apply le_trans hh
  rw [hu]
  exact le_rfl

lemma extra_price (n : ℕ) (T : Finset ℕ) : (∏ l∈T,extra n l) ≤ H n := by
  unfold extra H
  rw [←prod_filter,filter_mem_eq_inter]
  exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right (fun _ _ => by positivity) fun l _ _ => le_add_of_nonneg_right (by positivity)

lemma normal (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk : 1≤k) (hk' : k≤2) (hl : l.Prime) :
    1-((k:ℝ)+alpha x s l)/l ≤ plain x s k l := by
  have h0 : (0:ℝ)<l := Nat.cast_pos.mpr hl.pos
  have h2 : (2:ℝ)≤l := by exact_mod_cast hl.two_le
  obtain ⟨ha,hb⟩ := alpha_ok hx hs l
  unfold plain base damp
  interval_cases k <;> norm_num <;> field_simp <;> nlinarith [mul_nonneg ha h0.le]

lemma bon_gain (hl : 5≤l) (hd : l∈singular x) : 1 ≤ base l * bonus x l := by
  have h : (5:ℝ)≤l := by exact_mod_cast hl
  have h1 : (0:ℝ)<l := by linarith
  have h2 : (0:ℝ)<l-2 := by linarith
  rw [bonus,ite_eq_left hd,base]
  field_simp
  nlinarith

lemma ex_gain (hl : 5≤l) (hd : l∈fac n) (hk' : k≤2) : 1 ≤ base l ^ k * extra n l := by
  have h : (5:ℝ)≤l := by exact_mod_cast hl
  have h1 : (0:ℝ)<l := by linarith
  have hg : (0:ℝ)≤1+5/(l:ℝ) := by positivity
  rw [extra,ite_eq_left hd,base]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by rw [sub_nonneg,div_le_iff₀ h1];linarith)
    (sub_le_self (1:ℝ) (by positivity)) hk') hg)
  field_simp
  nlinarith

lemma basic (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk' : k≤2) (hl : l.Prime) :
    1/8 ≤ plain x s k l := by
  have hb := lower hl
  have hd := hb.trans (damp_lb hx hs l)
  have hp : (1/4:ℝ) ≤ base l ^ k := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hb k)
    interval_cases k <;> norm_num
  exact le_trans (by norm_num : (1:ℝ)/8 ≤ (1/4)*(1/2)) (mul_le_mul hp hd (by norm_num) (by linarith))

def diffs (p : Fin k → ℕ) (n : ℕ) :=
  ∀ i j, i≠j → 0<n ∧ Nat.dist (p i) (p j)=n

lemma bound (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk : 1≤k) (hk' : k≤2) (hn : diffs p n)
    (hl : l.Prime) (hu : 5≤l) :
    1-rate (JordanPeel.N x) p (alpha x s) l ≤ plain x s k l * bonus x l ^ k * extra n l := by
  have hd := damp_lb hx hs l
  have hb := lower hl
  have he := ex n l
  have hv : 1 ≤ bonus x l^k := one_le_pow₀ (bon x l)
  have hp : 0 ≤ plain x s k l := (by norm_num : (0:ℝ)≤1/8).trans (basic hx hs hk' hl)
  have hp' : 0≤base l := by linarith
  unfold rate
  split
  · rename_i h
    have hm : l∈singular x := by
      have x0 : 0<x := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,h,by unfold JordanPeel.N; positivity⟩,by omega⟩
    apply le_trans _ (le_mul_of_one_le_right (mul_nonneg hp (zero_le_one.trans hv)) he)
    rw [plain,mul_right_comm,←mul_pow]
    exact hd.trans (le_mul_of_one_le_left (hp'.trans hd) (one_le_pow₀ (bon_gain hu hm)))
  split
  · rename_i h
    obtain ⟨i,j,hij,hij'⟩ := h
    obtain ⟨hn0,heq⟩ := hn i j hij
    have hm : l∈fac n := by
      have h1 : l∣n := by
        rw [←heq]
        rcases le_total (p i) (p j) with h|h
        · rw [Nat.dist_eq_sub_of_le h]
          exact (Nat.modEq_iff_dvd' h).mp hij'
        rw [Nat.dist_eq_sub_of_le_right h]
        exact (Nat.modEq_iff_dvd' h).mp hij'.symm
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,h1,hn0.ne'⟩,hu⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp hv) (zero_le_one.trans he))
    rw [plain,mul_right_comm]
    apply le_trans _ (le_mul_of_one_le_left (hp'.trans hd) (ex_gain hu hm hk'))
    apply le_trans _ hd
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (alpha_ok hx hs _).1) (by positivity)) _
  exact (normal hx hs hk hk' hl).trans ((le_mul_of_one_le_right hp hv).trans
    (le_mul_of_one_le_right (mul_nonneg hp (zero_le_one.trans hv)) he))

end JT
