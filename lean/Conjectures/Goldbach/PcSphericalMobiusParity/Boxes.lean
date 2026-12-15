import Conjectures.Goldbach.PcSphericalMobiusParity.Config
import Conjectures.Goldbach.PcPointwiseSieveP4

open Finset Real PCDist
noncomputable section
namespace SpherePC

variable {h b : ℕ}

def Regular (b : ℕ) (t : Fin h → Finset ℕ) :=
  ∀ i, (∃ l u, t i = Icc l u ∧ u < b) ∧ Allowed b (t i).card ∧ 24*b ≤ 25*(t i).card

theorem Regular.lt {t : Fin h → Finset ℕ} (ht : Regular b t)
    {x} (hx : x ∈ grid t) (i) : x i < b := by
  obtain ⟨l,u,e,hu⟩ := (ht i).1
  have h := mem.mp hx i
  rw [e,mem_Icc] at h
  exact h.2.trans_lt hu

theorem Regular.le {t : Fin h → Finset ℕ} (ht : Regular b t) (i) : (t i).card ≤ b := by
  obtain ⟨l,u,e,hu⟩ := (ht i).1
  rw [e,Nat.card_Icc]
  omega

theorem val_mod (hp : 0 < h) (x : Fin h → ℕ) (hx : ∀ i, x i < b) :
    value b x % b = x ⟨0,hp⟩ := by
  cases h with
  | zero => omega
  | succ h =>
    rw [value_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx _)]
    rfl

theorem val_inj (hb : 0 < b) {x y : Fin h → ℕ} (hx : ∀ i, x i < b)
    (hy : ∀ i, y i < b) (he : value b x = value b y) : x = y := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ h ih =>
    have e : x 0 = y 0 := (val_mod (Nat.succ_pos h) x hx).symm.trans
      ((congrArg (· % b) he).trans (val_mod (Nat.succ_pos h) y hy))
    rw [value_step,value_step,e] at he
    have ht := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx _) (fun i => hy _) (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he))
    exact funext fun j => Fin.cases e (fun i => congrFun ht i) j

/- Adapted from the length comparison in Pc4, for arbitrary translated intervals. -/
theorem length_power {m : ℕ} (hb : 100 ≤ b) (hm : 24*b ≤ 25*m) :
    (b:ℝ)^(99/100:ℝ) ≤ (m:ℝ) := by
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (24:ℝ) * b ≤ 25*m := by exact_mod_cast hm
  refine le_trans ?_ (show (24:ℝ)/25 * b ≤ m by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (99/100:ℝ)*↑(100:ℕ) = ↑(99:ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have ha : (1:ℝ) ≤ (24/25:ℝ)^100 * b :=
    (show (1:ℝ) ≤ (24/25:ℝ)^100 * 100 by norm_num).trans
      (mul_le_mul_of_nonneg_left hb' (by positivity))
  simpa only [one_mul,mul_assoc,← pow_succ'] using
    mul_le_mul_of_nonneg_right ha (show 0 ≤ (b:ℝ)^99 by positivity)

theorem Regular.size {t : Fin h → Finset ℕ} (ht : Regular b t) (hb : 100 ≤ b) :
    ((b^h:ℕ):ℝ)^(99/100:ℝ) ≤ ((grid t).card:ℝ) ∧ (grid t).card ≤ b^h := by
  rw [grid,Fintype.card_piFinset,Nat.cast_prod]
  constructor
  · calc
      _ = ∏ _j : Fin h, (b:ℝ)^(99/100:ℝ) := by
        simp only [prod_const,card_univ,Fintype.card_fin,Real.rpow_pow_comm (Nat.cast_nonneg _),
          Nat.cast_pow]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => length_power hb (ht i).2.2)
  · exact (prod_le_prod (fun i _ => ht.le i)).trans_eq (by simp)

def slice (t : Fin h → Finset ℕ) (j : Fin h) (u : ℕ) :=
  grid (fun i => if i = j then {u} else t i)

theorem slice_eq (t : Fin h → Finset ℕ) (j : Fin h) {u : ℕ} (hu : u ∈ t j) :
    slice t j u = (grid t).filter fun x => x j = u := by
  ext x
  rw [slice,mem,mem_filter,mem]
  constructor
  · intro h
    have he : x j = u := by simpa using h j
    refine ⟨fun i => ?_,he⟩
    by_cases hi : i = j
    · rw [hi,he]; exact hu
    · simpa [hi] using h i
  · rintro ⟨h,e⟩ i
    by_cases hi : i = j
    · simp [hi,e]
    · simpa [hi] using h i

def AP (b h : ℕ) (A c : ℝ) :=
  ∀ (t : Fin h → Finset ℕ) (hp : 0 < h) (u : ℕ) (a : ℤ),
    Regular b t → u ∈ t ⟨0,hp⟩ → u.Coprime b →
    let B := slice t ⟨0,hp⟩ u
    let X := b^h
    ∑ d ∈ Pc4.mods X (a.natAbs*b), |discrepancy B (value b) b a d| ≤
      A * B.card * exp (-c * sqrt (log X))

theorem distribution (grh : SingleN2sSelberg.GRHProp) (hb : 100 ≤ b) :
    ∃ A c : ℝ, ∃ H : ℕ, 0 < A ∧ 0 < c ∧ 2 ≤ H ∧ ∀ h ≥ H, AP b h A c := by
  obtain ⟨A,c,H,ha,hc,hH,hap⟩ := PCDist.uniform grh hb
  refine ⟨A,c,H,ha,hc,hH,?_⟩
  intro h hh t hp u a ht hu huc
  cases h with
  | zero => omega
  | succ n =>
    choose l v hv using (fun i => (ht i).1)
    have he : t = (fun i => Icc (l i) (v i)) := funext (fun i => (hv i).1)
    have hf (i) := (ht i).2.1
    rw [he] at hu hf ⊢
    exact hap n l v u a hh (fun i => (hv i).2) (mem_Icc.mp hu).2 huc hf

theorem prime_nn (n) : 0 ≤ Pc4.primeW n := by
  unfold Pc4.primeW
  split
  · next hn => exact log_nonneg (Nat.one_le_cast.mpr hn.one_le)
  · exact le_rfl

theorem prime_ub {n X : ℕ} (hn : n < X) : Pc4.primeW n ≤ log X := by
  unfold Pc4.primeW
  split
  · next hp => exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hn.le)
  · exact log_nonneg (Nat.one_le_cast.mpr (by omega))

end SpherePC
