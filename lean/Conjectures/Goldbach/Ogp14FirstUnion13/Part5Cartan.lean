import Mathlib

open Finset Matrix
open scoped Classical
noncomputable section
namespace FirstUnion.Geometry.Dickson

variable {q : ℕ} [Fact q.Prime]
abbrev M (q : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod q)
abbrev L (q : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod q)

def disc (x : M q) := x.trace ^ 2 - 4 * x.det
def central (x : M q) := ∃ t : ZMod q, x = t • (1 : M q)

lemma scalar_comm (x y : M q) (h : central x) : Commute x y := by
  obtain ⟨t,rfl⟩ := h
  exact show _ * _ = _ * _ by rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

set_option maxHeartbeats 800000 in
lemma span_comm {x y : M q} (hx : ¬ central x) (h : Commute x y) :
    ∃ a b : ZMod q, y = a • x + b • (1 : M q) := by
  have h₁ := congrArg (fun t : M q => t 0 0) h.eq
  have h₂ := congrArg (fun t : M q => t 0 1) h.eq
  have h₃ := congrArg (fun t : M q => t 1 0) h.eq
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃
  by_cases hb : x 0 1 = 0
  · by_cases hc : x 1 0 = 0
    · have hd : x 0 0 - x 1 1 ≠ 0 := by
        intro e
        apply hx
        refine ⟨x 0 0,?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb,hc,sub_eq_zero.mp e]
      have he : y 0 1 = 0 := by
        apply (mul_eq_zero.mp (show (x 0 0 - x 1 1) * y 0 1 = 0 by
          rw [hb] at h₂; linear_combination h₂)).resolve_left hd
      have hf : y 1 0 = 0 := by
        apply (mul_eq_zero.mp (show (x 0 0 - x 1 1) * y 1 0 = 0 by
          rw [hc] at h₃; linear_combination -h₃)).resolve_left hd
      let a := (y 0 0 - y 1 1)/(x 0 0 - x 1 1)
      refine ⟨a,y 0 0 - a * x 0 0,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb,hc,he,hf,a]; field_simp; ring
    · refine ⟨y 1 0 / x 1 0,y 0 0 - y 1 0 / x 1 0 * x 0 0,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
        first | linear_combination h₁ | linear_combination -h₁ |
          linear_combination h₃ | linear_combination -h₃
  · refine ⟨y 0 1 / x 0 1,y 0 0 - y 0 1 / x 0 1 * x 0 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
      first | linear_combination h₁ | linear_combination -h₁ |
        linear_combination h₂

lemma disc_span (x : M q) (a b : ZMod q) :
    disc (a • x + b • (1 : M q)) = a^2 * disc x := by
  simp [disc,Matrix.trace_fin_two,Matrix.det_fin_two]
  ring

lemma comm_disc {x y : M q} (hx : ¬ central x) (h : Commute x y)
    (hs : IsSquare (disc x)) : IsSquare (disc y) := by
  obtain ⟨a,b,rfl⟩ := span_comm hx h
  rw [disc_span]
  exact (show IsSquare (a^2) from ⟨a,sq a⟩).mul hs

lemma two_choices {x y : M q} (ht : (2:ZMod q) ≠ 0)
    (hd : disc x ≠ 0) (hx : ¬ central x) (h : Commute x y)
    (he : disc y = disc x) (hf : y.trace = x.trace) :
    y = x ∨ y = x.trace • (1 : M q) - x := by
  obtain ⟨a,b,rfl⟩ := span_comm hx h
  rw [disc_span] at he
  have ha : a^2 = 1 := mul_right_cancel₀ hd (he.trans (one_mul _).symm)
  simp [Matrix.trace_fin_two] at hf
  rcases sq_eq_one_iff.mp ha with rfl|rfl
  · have hb : b = 0 := (mul_eq_zero.mp (show 2 * b = 0 by linear_combination hf)).resolve_left ht
    left
    simp [hb]
  · have hb : b = x.trace := sub_eq_zero.mp
      ((mul_eq_zero.mp (show 2 * (b - x.trace) = 0 by
        rw [Matrix.trace_fin_two]; linear_combination hf)).resolve_left ht)
    right
    rw [hb,neg_smul,one_smul,sub_eq_add_neg,add_comm]

variable {G : Subgroup (L q)}

def mat (G : Subgroup (L q)) : G →* M q :=
  (Units.coeHom (M q)).comp G.subtype

lemma mat_inj : Function.Injective (mat G) := fun _ _ h => Subtype.ext (Units.ext h)

-- A nonscalar matrix of repeated eigenvalue becomes scalar on raising
-- to the characteristic. This cannot occur in a group of coprime order.
lemma regular_disc (hq : 11 < q) (hn : ¬ q ∣ Nat.card G) {x : G}
    (hx : ¬ central (mat G x)) : disc (mat G x) ≠ 0 := by
  intro he
  have ht : (2:ZMod q) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod q) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q)
        ((CharP.cast_eq_zero_iff _ q 2).mp e))
  let a := mat G x
  let t := a.trace / 2
  let b := t • (1 : M q)
  have hs : (a-b)^2 = 0 := by
    change disc a = 0 at he
    simp only [disc,Matrix.trace_fin_two,Matrix.det_fin_two] at he
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq,Matrix.mul_apply,Fin.sum_univ_two,b,t,Matrix.trace_fin_two] <;>
      field_simp <;> first | ring1 | linear_combination he
  have hp : central (mat G (x ^ q)) := by
    have hcomm : Commute (a-b) b := (scalar_comm b _ ⟨t,rfl⟩).symm
    have hz := pow_eq_zero_of_le (show 2 ≤ q by omega) hs
    refine ⟨t^q,?_⟩
    rw [map_pow]
    change a ^ q = _
    calc
      _ = (a-b+b)^q := by rw [sub_add_cancel]
      _ = _ := by rw [add_pow_char_of_commute q hcomm,hz,zero_add]; simp [b,smul_pow]
  have hcop := (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr hn
  have eq : (x^q)^(q^(Nat.card G).totient.pred) = x := by
    rw [← pow_mul, ← pow_succ',show (Nat.card G).totient.pred + 1 = (Nat.card G).totient from Nat.succ_pred_eq_of_pos (Nat.totient_pos.mpr Nat.card_pos)]
    have h1 := one_le_pow₀ (n := (Nat.card G).totient) (show 1 ≤ q by omega)
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' h1).mp (Nat.ModEq.pow_totient hcop).symm
    rw [show q^(Nat.card G).totient = 1 + Nat.card G * k by omega, pow_add,pow_one,pow_mul,
      pow_card_eq_one',one_pow,mul_one]
  apply hx
  obtain ⟨c,hc⟩ := hp
  rw [← eq,map_pow,hc]
  exact ⟨_,by rw [smul_pow,one_pow]⟩

lemma comm_trans {x y z : G} (hy : ¬ central (mat G y))
    (h : Commute x y) (k : Commute y z) : Commute x z := by
  apply show Commute (mat G x) (mat G z) → Commute x z from
    fun e => mat_inj (by rw [map_mul,map_mul];exact e.eq)
  obtain ⟨a,b,he⟩ := span_comm hy (k.map (mat G))
  rw [he]
  apply Commute.add_right
  · change _ * _ = _ * _
    rw [Matrix.mul_smul,Matrix.smul_mul,(h.map (mat G)).eq]
  · exact (scalar_comm _ _ ⟨b,rfl⟩).symm

abbrev act (h x : G) := MulAut.conj h x

lemma trace_act (h x : G) : (mat G (act h x)).trace = (mat G x).trace := by
  simp only [act,MulAut.conj_apply,map_mul]
  rw [Matrix.trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma disc_act (h x : G) : disc (mat G (act h x)) = disc (mat G x) := by
  rw [disc,trace_act,disc]
  simp only [act,MulAut.conj_apply,map_mul,Matrix.det_mul]
  have he : (mat G h).det * (mat G h⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel,map_one,Matrix.det_one]
  rw [mul_right_comm (mat G h).det,he,one_mul]

lemma central_act (h x : G) : central (mat G (act h x)) ↔ central (mat G x) := by
  have aux (g y : G) (hc : central (mat G y)) : act g y = y := by
    apply mat_inj
    rw [act,MulAut.conj_apply,map_mul,map_mul,(scalar_comm _ _ hc).symm.eq,
      mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  constructor
  · intro he
    have eq : x = act h x := (show x = act h⁻¹ (act h x) by simp only [act,MulAut.conj_apply]; group).trans (aux h⁻¹ _ he)
    rw [eq]; exact he
  · intro he; rw [aux h x he]; exact he

def scal (G : Subgroup (L q)) : Finset G := univ.filter (fun x => central (mat G x))
def cent (x : G) : Finset G := univ.filter (Commute x)
def tube (x : G) : Finset G := univ.filter fun y =>
  ¬ central (mat G y) ∧ ∃ g : G, Commute x (act g y)

lemma scal_mem {x : G} : x ∈ scal G ↔ central (mat G x) := by simp [scal]
lemma cent_mem {x y : G} : y ∈ cent x ↔ Commute x y := by simp [cent]
lemma tube_mem {x y : G} :
    y ∈ tube x ↔ ¬ central (mat G y) ∧ ∃ g : G, Commute x (act g y) := by simp [tube]

lemma scal_sub (x : G) : scal G ⊆ cent x := by
  intro y hy
  apply cent_mem.mpr
  exact mat_inj (by rw [map_mul,map_mul]; exact (scalar_comm _ _ (scal_mem.mp hy)).symm.eq)

lemma tube_disj {x y : G} (hy : ¬ central (mat G y)) (h : y ∉ tube x) :
    Disjoint (tube x) (tube y) := by
  apply Finset.disjoint_left.mpr
  intro z hz hk
  obtain ⟨hzc,a,ha⟩ := tube_mem.mp hz
  obtain ⟨_,b,hb⟩ := tube_mem.mp hk
  have hc := hb.symm.map (MulAut.conj (a*b⁻¹))
  change Commute (act (a*b⁻¹) (act b z)) (act (a*b⁻¹) y) at hc
  have eq : act (a*b⁻¹) (act b z) = act a z := by simp only [act,MulAut.conj_apply]; group
  rw [eq] at hc
  exact h (tube_mem.mpr ⟨hy,_,comm_trans (mt (central_act a z).mp hzc) ha hc⟩)

end FirstUnion.Geometry.Dickson
end
