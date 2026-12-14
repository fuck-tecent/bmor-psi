import Conjectures.Erdos.P838.TreeUpdate

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

namespace Random

variable {I : Finset ℕ} {p : ℝ}

lemma expect_le (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset ℕ → ℝ}
    (h : ∀ B ⊆ I, f B ≤ g B) : expect p I f ≤ expect p I g :=
  sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (h B (mem_powerset.mp hB))
    (bernoulli_nonneg hp hp' I B)

lemma expect_scale (p : ℝ) (I : Finset ℕ) (f : Finset ℕ → ℝ) (c : ℝ) :
    expect p I (fun B => c * f B) = c * expect p I f := by
  simp_rw [mul_comm c,expect_mul_const]

lemma expect_cond (p : ℝ) (I : Finset ℕ) (E : Finset ℕ → Prop) (c : ℝ) :
    expect p I (fun B => if E B then c else 0) = mass p I E * c := by
  simp only [expect,mass,sum_filter,mul_ite,mul_zero,sum_mul,ite_mul,zero_mul]

lemma expect_sensor {X : Tree.State} (Z : Tree.Sensor X) (p : ℝ) (I : Finset ℕ)
    (f : Finset ℕ → Tree.Event → ℝ) :
    Z.E (fun o => expect p I (fun B => f B o)) = expect p I (fun B => Z.E (f B)) := by
  simp only [Tree.Sensor.E,expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  exact sum_congr rfl fun o _ => mul_left_comm _ _ _

end Random

namespace Tree
variable {C : Setup} {X : State} {a : Trace} {B : Finset ℕ}
    {Z : Sensor X} {r : ℕ} {A : Plan X} {F J : Finset CutBit}

def reserve (X : State) (J : Finset CutBit) := ∑ b ∈ J, (1 - (X.avg b.2)^2)

lemma reserve_nonneg (hs : X.s ⊆ C.S) (hb : ∀ b ∈ J, C.d.isBit b) : 0 ≤ reserve X J := by
  apply sum_nonneg
  intro b h
  obtain ⟨h0,h1⟩ := X.avg_bounds (fun i hi => (hb b h).2.1 i (hs hi))
  nlinarith

lemma reserve_le (X : State) (J : Finset CutBit) : reserve X J ≤ J.card := by
  calc
    _ ≤ ∑ _ ∈ J, (1:ℝ) := sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)
    _ = _ := by simp

lemma reserve_union (hs : X.s ⊆ C.S) (hb : ∀ b ∈ F, C.d.isBit b) :
    reserve X (J ∪ F) ≤ reserve X J + (F.card : ℝ) := by
  have hn := reserve_nonneg (J := J ∩ F) hs (fun b h => hb b (mem_inter.mp h).2)
  have he : reserve X (J ∪ F) + reserve X (J ∩ F) = reserve X J + reserve X F :=
    sum_union_inter
  linarith only [he,hn,reserve_le X F]

lemma reserve_eq (Z : Sensor X) (J : Finset CutBit) :
    Z.E (fun o => reserve (Z.step o) J) + (∑ b ∈ J, Z.delta b.2) = reserve X J := by
  unfold reserve
  rw [Z.E_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [Z.E_sub,Z.E_const,Sensor.delta]
  ring

lemma reserve_drop (h : Ready C X a) (t : Trial C Z r A F) :
    Z.E (fun o => reserve (Z.step o) (a.J ∪ F)) + (∑ b ∈ a.J, Z.delta b.2) ≤
      reserve X a.J + 2*C.m := by
  have hs (o : Event) (ho : o ∈ Z.obs) :
      reserve (Z.step o) (a.J ∪ F) ≤ reserve (Z.step o) a.J + (F.card : ℝ) :=
    reserve_union ((Z.smaller o ho).trans h.sub) (fun b hb => (t.bit b hb).1)
  have hh := Z.E_mon hs
  rw [Z.E_add,Z.E_const] at hh
  have hF : (F.card : ℝ) ≤ 2*C.m := by exact_mod_cast t.small
  linarith only [hh,hF,reserve_eq Z a.J]

def both (r : ℕ) (B : Finset ℕ) (b : CutBit) := r ∈ B ∧ b.1 ∈ B ∧ r ≠ b.1

def pairLoss (Z : Sensor X) (u : ℝ) (J : Finset CutBit) (r : ℕ) (B : Finset ℕ) :=
  2 * ∑ b ∈ J.filter (both r B), (u + Z.delta b.2 / u)

lemma pairLoss_nonneg (Z : Sensor X) (J : Finset CutBit) (r : ℕ) (B : Finset ℕ)
    {u : ℝ} (hu : 0 < u) : 0 ≤ pairLoss Z u J r B :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => add_nonneg hu.le
    (div_nonneg (Z.delta_nonneg _) hu.le))

lemma pairLoss_avg (h : Ready C X a) (hr : r ∈ C.I) (ht : a.t ≤ C.T) :
    Random.expect C.p C.I (pairLoss Z C.u a.J r) ≤
      2*C.p^2 * (2*C.m*C.T*C.u + (∑ b ∈ a.J, Z.delta b.2) / C.u) := by
  have h1 (b : CutBit) (hb : b ∈ a.J) :
      Random.expect C.p C.I (fun B => if both r B b then C.u + Z.delta b.2 / C.u else 0) ≤
      C.p^2 * (C.u + Z.delta b.2 / C.u) := by
    rw [Random.expect_cond]
    have h0 := C.sm.young.le
    have hs := Z.delta_nonneg b.2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases he : r = b.1
    · simp [Random.mass,both,he,sq_nonneg]
    · have hb' : b.1 ∈ C.I := mem_range.mpr (h.bits b hb).1
      exact (Random.mass_mono C.sm.pos.le C.sm.prob (fun _ _ h => ⟨h.1,h.2.1⟩)).trans_eq
        (Random.mass_pair hr hb' he)
  have hsize : (a.J.card : ℝ) ≤ 2*C.m*C.T := by
    exact_mod_cast h.size.trans (Nat.mul_le_mul_left (2*C.m) ht)
  unfold pairLoss
  simp_rw [sum_filter]
  rw [Random.expect_scale,Random.expect_finset_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum h1).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right hsize C.sm.young.le) _) (sq_nonneg _)

lemma covered (h : Ready C X a) (t : Trial C Z r A F) (hB : B ⊆ C.I) (hr : r ∈ B) :
    A.Covers (a.W B) (a.J.filter (both r B)) Prod.snd := by
  intro i hi j hj hl hn
  obtain ⟨b,hb,hbB,he⟩ := h.distinguish _ hB i hi j hj hn
  have hrel : C.rel r i j := hl.imp (t.lift i hi j hj) (t.lift j hj i hi)
  have hne : r ≠ b.1 := fun h' => he (h.rigid b hb i hi j hj (h' ▸ hrel))
  have hmem : b ∈ a.J.filter (both r B) := mem_filter.mpr ⟨hb,hr,hbB,hne⟩
  refine le_trans ?_ (single_le_sum (f := fun b : CutBit => |b.2 i - b.2 j|)
    (fun _ _ => abs_nonneg _) hmem)
  rcases (h.bits b hb).2.1 i (h.sub hi) with hi'|hi' <;>
    rcases (h.bits b hb).2.1 j (h.sub hj) with hj'|hj' <;> simp [hi',hj'] at he ⊢

end Tree
end Erdos838
