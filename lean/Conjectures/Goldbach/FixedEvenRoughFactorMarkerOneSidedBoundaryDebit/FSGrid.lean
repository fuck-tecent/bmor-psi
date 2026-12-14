import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSRectangle
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {k m x d l r L M : ℕ} {η δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

def stretch (x : ℕ) := 1 + 1/(log x)^3
def index (x n : ℕ) := ⌊log n / log (stretch x)⌋₊
def tags (x : ℕ) := range (index x x + 1) ×ˢ range (index x x + 1)

lemma growth (hx : 1 ≤ log x) : 1 < stretch x ∧ stretch x ≤ 2 := by
  have h : 1 ≤ (log x)^3 := one_le_pow₀ hx
  unfold stretch
  exact ⟨lt_add_of_pos_right _ (div_pos one_pos (by linarith : 0 < (log x)^3)),
    by linarith [one_div_le_one_div_of_le zero_lt_one h]⟩

lemma tags_bound (hx : 1 ≤ log x) : ((tags x).card:ℝ) ≤ 9*(log x)^8 := by
  have hl : 0 < log x := by linarith
  obtain ⟨hh,h₂⟩ := growth hx
  have h₀ := zero_lt_one.trans hh
  have hlog := log_pos hh
  have h := log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [log_inv] at h
  have hlb : 1/(log x)^3 ≤ 2*log (stretch x) := by
    have h₃ := mul_le_mul_of_nonneg_right h h₀.le
    rw [sub_mul,inv_mul_cancel₀ h₀.ne',one_mul] at h₃
    have he : stretch x = 1 + 1/(log x)^3 := rfl
    nlinarith only [he,h₃,mul_le_mul_of_nonneg_left h₂ hlog.le]
  have hb : (index x x:ℝ) ≤ 2*(log x)^4 := by
    apply (Nat.floor_le (div_nonneg hl.le hlog.le)).trans
    rw [div_le_iff₀ hlog]
    field_simp at hlb
    nlinarith only [mul_le_mul_of_nonneg_left hlb hl.le]
  rw [tags,card_product,card_range,Nat.cast_mul,Nat.cast_add_one]
  have h₁ : (index x x:ℝ) + 1 ≤ 3*(log x)^4 := by linarith [one_le_pow₀ (n:=4) hx]
  apply (mul_self_le_mul_self (by positivity) h₁).trans_eq
  ring

lemma same_tag (hx : 1 ≤ log x) (hl : 1 ≤ l) (hr : 1 ≤ r) (he : index x l = index x r) :
    (r:ℝ) ≤ stretch x * l := by
  have h₀ := zero_lt_one.trans (growth hx).1
  have h₁ := log_pos (growth hx).1
  have ha : log r < ((index x r:ℝ)+1)*log (stretch x) :=
    (div_lt_iff₀ h₁).mp (Nat.lt_floor_add_one _)
  have hb : (index x l:ℝ)*log (stretch x) ≤ log l :=
    (le_div_iff₀ h₁).mp (Nat.floor_le (div_nonneg (log_natCast_nonneg _) h₁.le))
  rw [he] at hb
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul h₀.ne' (by positivity)]
  linarith

lemma bin_mem (hx : 1 ≤ log x) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ x) :
    (index x l,index x r) ∈ tags x := by
  have h (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ x) : index x t ∈ range (index x x + 1) := by
    rw [mem_range,Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (Nat.cast_le.mpr ht')) (log_pos (growth hx).1).le)
  exact mem_product.mpr ⟨h _ hl (hlr.trans hr),h _ (hl.trans hlr) hr⟩

structure Row (x : ℕ) (η : ℝ) (d l r : ℕ) : Prop where
  pos : 0 < d
  first : 1 ≤ l
  order : l ≤ r
  area : d*r ≤ x
  lower : (x:ℝ)^η ≤ l
  large : (x:ℝ)^η ≤ d
  top : (r:ℝ) ≤ (x:ℝ)^(1-η)
  height : (d:ℝ) ≤ (x:ℝ)^(1-η)
  rough : ∀ p : ℕ, p.Prime → p ∣ d → (x:ℝ)^η ≤ p

lemma Row.right (h : Row x η d l r) : r ≤ x :=
  (Nat.le_mul_of_pos_left _ h.pos).trans h.area

theorem rows_good (hk : 1 ≤ k) (hd : 0 < δ) :
    let P := S δ A c
    ∀ᶠ x : ℕ in atTop, ∀ d ∈ labels P x, Row x (δ/4) d (lo P x d) (hi P x d) := by
  intro P
  filter_upwards [eventually_ge_atTop 4, ((tendsto_rpow_atTop (by positivity : 0<δ/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2] with x hx hx'
  intro d h
  obtain ⟨hl,hr,h₁,h₂,h₃,h₄,_,h₅⟩ := windows hk hd hx h
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have he : (x:ℝ)^(δ/2) = ((x:ℝ)^(δ/4))^2 := by
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤x)]
    congr 1
    push_cast
    ring
  change 2 ≤ (x:ℝ)^(δ/4) at hx'
  have h₆ : (x:ℝ)^(δ/4) ≤ (x:ℝ)^(δ/2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h₇ : (x:ℝ)^(1-δ/2) ≤ (x:ℝ)^(1-δ/4) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  obtain ⟨hp,hnum⟩ := pick_spec h
  have hpr := (mem_filter.mp hp).2.1
  refine ⟨hnum ▸ num_pos hpr,hl,hr.le,h₅,?_,h₆.trans h₁.le,h₄.trans h₇,h₃.trans h₇,?_⟩
  · rw [he] at h₂
    nlinarith only [hx',h₂]
  intro t ht hv
  rw [←hnum] at hv
  have hm := (Nat.mem_primeFactorsList_iff_dvd (num_pos hpr).ne' ht).mpr hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ((ofFn hpr).mem_iff.mpr hm)
  exact h₆.trans (active_size hd hx hp i).le

end Upper
end PrimeSimplex
end
