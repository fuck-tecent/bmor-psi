import Mathlib
import Conjectures.Erdos.P52.Part000
import Conjectures.Erdos.P52.Part001
import Conjectures.Erdos.P52.Part002
import Conjectures.Erdos.P52.Part003
import Conjectures.Erdos.P52.Part010

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}

set_option maxHeartbeats 4000000 in
lemma Prepared.restore {a : ℕ} (hd : Valid D A) (he : 0 < ε)
    (q : Batches D B (ε/2) (a+1)) : Prepared D B ε a := by
  obtain ⟨m,hm,E,hE,b,hq⟩ := q
  obtain ⟨G,hG,k,hg⟩ := hd.spare B
  let F := E ∪ G
  have hF : Valid F B := hE.union hG
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨C,hC⟩ := hd.bound
  obtain ⟨K,hK⟩ := rate_bound ε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hq
  obtain ⟨L,hL⟩ := Word.chunks D m hm
  refine ⟨F,hF,a+K+l+b+2,?_⟩
  filter_upwards [eventually_ge_atTop (m*N+(a+C)*L+L+2),rate_tail he k L]
    with n hn ht
  apply run_of_packs (Real.one_le_exp (by positivity))
  intro U hu
  obtain ⟨i,j,y,z,en,ex,p,q,hj⟩ := hL hu
  have hi : N ≤ i := by
    by_contra! ht
    have := Nat.mul_lt_mul_of_pos_left ht hm
    omega
  have r := hN i hi p (y^m).read (Tile.make_read _)
  have w : Combo F j z.read.B z.read.x (box (k*j)) := by
    have zq := (outputs_pack (U:=z.read)).mpr (by simpa using q : Word D j (Tile.make z.read))
    exact (hg zq).weaken Finset.subset_union_right le_rfl
  have hx : Tile.make U = Tile.make ((y^m).read.pair z.read) := by simp [ex]
  have hy : a*n+1+C*j ≤ (a+1)*(m*i) := by
    have h := Nat.mul_le_mul_left (a+C) hj
    rw [Nat.add_mul] at h
    rw [Nat.succ_mul,en,Nat.mul_add]
    omega
  have hr := r.weaken (Finset.Subset.refl E) hy le_rfl le_rfl
  have hz := ht (m*i) j (by omega) hj
  have hp := approx_tail hr (E:=F) Finset.subset_union_left w (hC q)
    (pos _).le (hz.trans (hK n)) (l:=l*n) (fun v hv => hl (P:=(y^m).read.B.prod z.read.B) (f:=v) (n:=n) (by rw [en];exact hv))
  rw [← en] at hp
  refine (hp.weaken (Finset.Subset.refl F) le_rfl ?_ hz).same hx
  have hl : i ≤ m*i := Nat.le_mul_of_pos_left i hm
  have hbi := Nat.mul_le_mul_left b (show i ≤ n by omega)
  simp only [Nat.add_mul]
  omega

set_option maxHeartbeats 4000000 in
lemma Affordable.prepared (h : Affordable D C) (he : 0 < ε) (a : ℕ) :
    Prepared D C ε a := by
  obtain ⟨U,hU⟩ := h.funded
  obtain ⟨m,hm,V,hV,t⟩ := h.level
  refine Prepared.restore hU he (Prepared.finish (L:=C^m) ?_ hm ?_)
  · exact t _ hV _ (by positivity) _
  exact (Pieces.id _).bigger (Real.one_le_exp (by positivity))

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}
variable {H K : Graded S} {i j : ℤ} {u : Tariff S → ℝ}

set_option maxHeartbeats 4000000 in
lemma finite_balanced {T : Type*} [PartialOrder T] [WellQuasiOrderedLE T]
    (P : T → Prop) : ∃ b : Finset T, (∀ v ∈ b, P v) ∧ ∀ v, P v → ∃ w ∈ b, w ≤ v := by
  let s := {v | Minimal P v}
  have f : s.Finite := by
    by_contra hf
    let a := Set.Infinite.natEmbedding s hf
    obtain ⟨m,n,hmn,h⟩ := WellQuasiOrderedLE.wqo (fun k => (a k).val)
    have k : (a n).val ≤ (a m).val := (a n).property.2 (a m).property.1 h
    exact hmn.ne (a.injective (Subtype.ext (le_antisymm h k)))
  refine ⟨f.toFinset,fun v hv => (f.mem_toFinset.mp hv).1,fun v hv => ?_⟩
  obtain ⟨w,hw,e⟩ := (Set.isPWO_of_wellQuasiOrderedLE {x | P x}).exists_le_minimal
    (show v ∈ {x | P x} from hv)
  exact ⟨w,f.mem_toFinset.mpr e,hw⟩

open Counts

set_option maxHeartbeats 4000000 in
theorem Rated.group (h : Rated H C u) (hu : ∀ q, 0 ≤ u q) :
    ∃ D, Affordable D C ∧ ∀ {n j x}, GWord H n j x → 0 ≤ j → Word D n x := by
  obtain ⟨b,hb,hmin⟩ := finite_balanced (kept (H:=H))
  let f (v : (↥H → ℕ) × ℕ) := (len v.1, out v.1)
  let D := b.image f
  refine ⟨D,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hb v hv).1, fun q => (price h v.1 q).trans (sub_le_self _ ?_)⟩
    rw [(hb v hv).2]
    exact mul_nonneg (hu q) (by positivity)
  have aux (k : ℕ) (v : ↥H → ℕ) (hl : len v = k) (hg : 0 ≤ grade v) :
      Word D k (out v) := by
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl|hp
      · rw [empty h hl]; exact .nil
      obtain ⟨⟨w,i⟩,hw,hle⟩ := hmin (v,(grade v).toNat) ⟨hl.symm ▸ hp,(Int.toNat_of_nonneg hg).symm⟩
      obtain ⟨t,ht⟩ := exists_add_of_le (show w ≤ v from hle.1)
      have hwg : grade w = i := (hb _ hw).2
      have hwl : 0 < len w := (hb _ hw).1
      have hi : i ≤ (grade v).toNat := hle.2
      rw [ht,len_add] at hl
      rw [ht,grade_add] at hg hi
      have a : Word D (len w) (out w) := Word.atom (f (w,i)) (Finset.mem_image_of_mem _ hw)
      have l := ih (len t) (by omega) t rfl (by omega)
      rw [ht,out_add,← hl]
      exact a.join l
  intro n j x hx hj
  obtain ⟨v,rfl,rfl,rfl⟩ := vector hx
  exact aux _ v rfl hj

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S X Y I J : Type} {P : Board S X} {Q : Board S Y} {H K : Graded S}
    {n m d w : ℕ} {i j : ℤ} {a b c r s t γ : ℝ}
    {x : X → ℝ} {y : Y → ℝ}

variable [Finite X] [Finite Y] {f : X → ℤ} {g : Y → ℤ}

def Eligible (H : Graded S) (n : ℕ) (i : ℤ) (P : Board S X) (f : X → ℤ) : Prop :=
  ∀ h : f ≠ 0, GWord H n i (Tile.make ⟨X,P,f,h⟩)

set_option maxHeartbeats 4000000 in
lemma Eligible.mono (e : Eligible H n i P f) (h : H ⊆ K) :
    Eligible K n i P f := fun l => (e l).mono h

set_option maxHeartbeats 4000000 in
lemma Eligible.join (e : Eligible H n i P f) (u : Eligible H m j Q g) :
    Eligible H (n+m) (i+j) (P.prod Q) (tmul f g) := by
  intro l
  have a : f ≠ 0 := by rintro rfl; exact l (by ext; simp)
  have b : g ≠ 0 := by rintro rfl; exact l (by ext; simp)
  exact .join (e a) (u b)

def Terms (I : Type) [Fintype I] (r : ℝ) := (Fintype.card I:ℝ) ≤ exp r

set_option maxHeartbeats 4000000 in
lemma Terms.mono [Fintype I] (h : Terms I r) (e : r ≤ s) : Terms I s :=
  h.trans (Real.exp_le_exp.mpr e)

set_option maxHeartbeats 4000000 in
lemma Terms.join [Fintype I] [Fintype J] (h : Terms I r) (k : Terms J s) :
    Terms (I × J) (r+s) := by
  rw [Terms,Fintype.card_prod,Nat.cast_mul,Real.exp_add]
  exact mul_le_mul h k (Nat.cast_nonneg _) (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma Terms.unit (h : 0 ≤ r) : Terms Unit r := by
  simpa [Terms] using Real.one_le_exp h

set_option maxHeartbeats 4000000 in
lemma abs_times {x y : ℝ} (h : |x| ≤ exp a) (g : |y| ≤ exp b) : |x*y| ≤ exp (a+b) := by
  rw [abs_mul,Real.exp_add]
  exact mul_le_mul h g (abs_nonneg _) (Real.exp_pos _).le

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S X Y I J : Type} {P : Board S X} {Q : Board S Y} {H K : Graded S}
    {n m d w : ℕ} {i j : ℤ} {a b c r s t γ : ℝ}
    {x : X → ℝ} {y : Y → ℝ}
variable [Finite X] [Finite Y]

def Span (H : Graded S) (n : ℕ) (z : ℤ) (P : Board S X) (x : X → ℝ) (b r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → X → ℤ),
    Terms I r ∧ (∀ i, |c i| ≤ exp b) ∧ (∀ i, Eligible H n z P (f i)) ∧
    ∀ y, x y = ∑ i, c i * (f i y:ℝ)

set_option maxHeartbeats 4000000 in
lemma Span.enlarge (h : Span H n i P x b r) (hk : H ⊆ K) (hb : b ≤ c) (hr : r ≤ s) :
    Span K n i P x c s := by
  obtain ⟨I,F,u,f,t,e,g,w⟩ := h
  exact ⟨I,F,u,f,t.mono hr,fun i => (e i).trans (Real.exp_le_exp.mpr hb),
    fun i => (g i).mono hk,w⟩

set_option maxHeartbeats 4000000 in
lemma Span.join (h : Span H n i P x b r) (k : Span H m j Q y c s) :
    Span H (n+m) (i+j) (P.prod Q) (tmul x y) (b+c) (r+s) := by
  obtain ⟨I,F,u,f,t,e,g,w⟩ := h
  obtain ⟨J,G,v,l,hj,p,q,o⟩ := k
  refine ⟨I × J,inferInstance,fun a => u a.1 * v a.2,fun a => tmul (f a.1) (l a.2),
    t.join hj,fun a => abs_times (e _) (p _),fun a => (g _).join (q _),fun a => ?_⟩
  rw [tmul_apply,w,o,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [tmul_apply,Int.cast_mul]
  ring

set_option maxHeartbeats 4000000 in
lemma Span.one (H : Graded S) : Span H 0 0 (Pack.idle S).B 1 0 0 := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => (Pack.idle S).x,
    Terms.unit le_rfl,fun _ => by simp,fun _ _ => GWord.nil,fun j => ?_⟩
  simp [Pack.idle]
  exact Int.cast_one.symm

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S X Y I J : Type} {P : Board S X} {Q : Board S Y} {H K : Graded S}
    {n m d w : ℕ} {i j : ℤ} {a b c r s t γ : ℝ}
    {x : X → ℝ} {y : Y → ℝ}
variable [Finite X] [Finite Y]

def Spectrum (H : Graded S) (n : ℕ) (P : Board S X) (x : X → ℝ) (γ b r a : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (z : I → ℤ) (f : I → X → ℝ),
    Terms I r ∧ (∀ i, Span H n (z i) P (f i) b r) ∧
    (∀ i y, |f i y| ≤ (Nat.card X:ℝ) * exp (a+γ*z i)) ∧
    ∀ y, x y = ∑ i, f i y

set_option maxHeartbeats 4000000 in
lemma Spectrum.enlarge {e : ℝ} (h : Spectrum H n P x γ b r a)
    (hk : H ⊆ K) (hb : b ≤ c) (hr : r ≤ s) (ha : a ≤ e) :
    Spectrum K n P x γ c s e := by
  obtain ⟨I,F,z,f,t,g,u,w⟩ := h
  refine ⟨I,F,z,f,t.mono hr,fun i => (g i).enlarge hk hb hr,fun i y => (u i y).trans ?_,w⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ha le_rfl)) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma Spectrum.join (h : Spectrum H n P x γ b r a) (k : Spectrum H m Q y γ c s t) :
    Spectrum H (n+m) (P.prod Q) (tmul x y) γ (b+c) (r+s) (a+t) := by
  obtain ⟨I,F,z,f,hi,e,g,w⟩ := h
  obtain ⟨J,G,v,l,hj,p,q,o⟩ := k
  refine ⟨I × J,inferInstance,fun u => z u.1 + v u.2,fun u => tmul (f u.1) (l u.2),
    hi.join hj,fun u => (e _).join (p _),fun u y => ?_,fun y => ?_⟩
  · simp only [tmul_apply,abs_mul]
    refine (mul_le_mul (g u.1 y.1) (q u.2 y.2) (abs_nonneg _) (by positivity)).trans ?_
    rw [Nat.card_prod,Nat.cast_mul,mul_mul_mul_comm,← Real.exp_add,Int.cast_add]
    exact le_of_eq (by ring_nf)
  rw [tmul_apply,w,o,Finset.sum_mul_sum,Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma Spectrum.one (H : Graded S) (γ : ℝ) : Spectrum H 0 (Pack.idle S).B 1 γ 0 0 0 := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 1,Terms.unit le_rfl,fun _ => Span.one H,
    fun i y => ?_,fun y => by simp⟩
  simp [Pack.idle]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

def tax (g : Stretch i) (q : Tariff S) := g.μ q / g.s q

set_option maxHeartbeats 4000000 in
lemma tax_nonneg (g : Stretch i) (q : Tariff S) : 0 ≤ tax g q := div_nonneg (g.nn q) (g.pos q).le

variable [Finite X] [Finite Y] {f : X → ℤ} {t : Y → ℤ}

def Below (g : Stretch i) (C : Menu S) (n : ℕ) (z : ℤ) (P : Board R X) (f : X → ℤ) :=
  ∀ q : Tariff S, (g.z q).val P f ≤ ↑(g.s q * (n * q C) - g.μ q * z)

set_option maxHeartbeats 4000000 in
lemma Below.price (h : Below g C n z P f) (e : P.Res f (Q.map i) t) (ht : t ≠ 0)
    (q : Tariff S) : q.tile (Tile.make ⟨Y,Q,t,ht⟩) ≤ (n:ℝ) * q C - tax g q * z := by
  have u := ((g.z q).contract e).trans (h q)
  rw [← Tariff.val_pull,g.scale,Tariff.live _ _ ht,Tariff.scale_cost] at u
  apply (mul_le_mul_iff_right₀ (g.pos q)).mp
  rw [tax,mul_sub,← mul_assoc (g.s q) (_ / _),mul_div_cancel₀ _ (g.pos q).ne']
  exact WithBot.coe_le_coe.mp u

set_option maxHeartbeats 4000000 in
lemma Below.record (h : Below g C n z P f) (e : P.Res f (Q.map i) t) (hn : 0 < n) :
    ∃ H, Rated H C (tax g) ∧ Eligible H n z Q t := by
  by_cases ht : t = 0
  · exact ⟨∅,by simp [Rated],fun k => (k ht).elim⟩
  let y := Tile.make (Pack.letter Q ht)
  refine ⟨{(n,z,y)},?_,fun _ => GWord.atom (Finset.mem_singleton_self _)⟩
  intro u hu
  rw [Finset.mem_singleton.mp hu]
  exact ⟨hn,h.price e ht⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

structure Slice (g : Stretch i) (C : Menu S) (w n : ℕ)
    (P : Board R X) [Finite X] (f : X → ℤ) where
  J : Type
  [finite : Fintype J]
  den : ℕ
  pos : 0 < den
  term : J → X → ℤ
  grade : J → ℤ
  total : (den:ℤ) • f = ∑ j, term j
  price : ∀ j, Below g C n (grade j) P (term j)
  norm : ∀ j, Arch (term j) (log den - 32*w*n + g.γ*grade j)

instance instP52Slicefinite : (fun {α : Sort _} (_ : α) => α) (@Slice.finite) := @Slice.finite

def slice {U : Pack R}
    (u : Layer g.z g.μ g.γ U (fun q => g.s q * q (C^n)) (n*(-32*(w:ℝ))) k l) :
    Slice g C w (l*n) (U.B.pow l) (tpow U.x l) where
  J := u.J
  den := u.d
  pos := u.pos
  term := u.term
  grade := u.grade
  total := u.total
  price := by
    intro j q
    refine (u.cost j q).trans (WithBot.coe_le_coe.mpr ?_)
    rw [q.power,Nat.cast_mul]
    exact le_of_eq (by ring)
  norm := by
    intro j
    refine (u.size j).mono ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma slice_count {U : Pack R}
    (u : Layer g.z g.μ g.γ U (fun q => g.s q * q (C^n)) (n*(-32*(w:ℝ))) k l) :
    Fintype.card (slice (g:=g) (C:=C) (n:=n) (w:=w) u).J ≤ (l+1)^k := u.small

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

set_option maxHeartbeats 4000000 in
lemma assemble {I : Type*} [Finite I] (H : I → Graded S)
    (h : ∀ j, Rated (H j) C (tax g)) : ∃ K, Rated K C (tax g) ∧ ∀ j, H j ⊆ K := by
  let _ := Fintype.ofFinite I
  refine ⟨Finset.univ.biUnion H,fun a ha => ?_,fun j a ha => ?_⟩
  · obtain ⟨j,_,e⟩ := Finset.mem_biUnion.mp ha
    exact h j a e
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩

set_option maxHeartbeats 4000000 in
lemma uniform {I : Type*} [Finite I] (f : I → ℝ) : ∃ b : ℝ, ∀ j, f j ≤ b := by
  obtain ⟨b,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨b,fun j => h (Set.mem_range_self j)⟩

set_option maxHeartbeats 4000000 in
lemma exp_bound {I : Type*} [Finite I] (f : I → ℝ) : ∃ b : ℝ, ∀ j, |f j| ≤ exp b := by
  obtain ⟨b,h⟩ := uniform (fun i => |f i|)
  exact ⟨b,fun i => (h i).trans (by linarith [Real.add_one_le_exp b])⟩

set_option maxHeartbeats 4000000 in
lemma gather {I : Type*} [Finite I] (u : I → Graded S → ℝ → Prop)
    (h : ∀ j, ∃ H, Rated H C (tax g) ∧ ∃ b, u j H b)
    (he : ∀ j H b H' b', u j H b → H ⊆ H' → b ≤ b' → u j H' b') :
    ∃ H, Rated H C (tax g) ∧ ∃ b, ∀ j, u j H b := by
  choose H p b t using h
  obtain ⟨K,e,v⟩ := assemble H p
  obtain ⟨a,ha⟩ := uniform b
  exact ⟨K,e,a,fun i => he i _ _ _ _ (t i) (v i) (ha i)⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

variable {u v : X → ℝ} {k r : ℕ}

def Kernels (P : Board S X) (u : X → ℝ) (k : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → X → ℤ),
    Fintype.card I ≤ k ∧ (∀ i, P.Pure (f i)) ∧ ∀ x, u x = ∑ i, c i * (f i x:ℝ)

set_option maxHeartbeats 4000000 in
lemma Kernels.orig {f : S → X → ℤ} (h : ∀ s, P.At s (f s)) (D : Finset S) :
    Kernels P (fun x => (intMap f D x:ℝ)) 1 :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => intMap f D, by simp,
   fun _ => Board.Pure.prod (f:=f) (fun i _ => (h i).pure),by simp⟩

set_option maxHeartbeats 4000000 in
lemma Kernels.sub (h : Kernels P u k) (g : Kernels P v r) : Kernels P (u-v) (k+r) := by
  obtain ⟨I,F,c,f,a,b,e⟩ := h
  obtain ⟨J,G,d,l,p,q,w⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim c (-d),Sum.elim f l,?_,?_,fun x => ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add a p
  · rintro (i|j)
    · exact b _
    exact q _
  simp only [Pi.sub_apply,e,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
lemma Kernels.lifted {a : S → X → Coef d} (h : ∀ s, P.At s (a s)) (m : ℕ) (D : Finset S)
    (i : Fin (d+1)) : Kernels P (realMap a m D i) ((d+1)^D.card) := by
  let T := ↥D → Fin (d+1)
  let v (t : T) (s : ↥D) (x : X) := a s x (t s)
  refine ⟨T,inferInstance,fun t => ∏ s : ↥D, basis m (t s) i,
    fun t x => ∏ s : ↥D, v t s x,?_,fun t => ?_,fun x => ?_⟩
  · simp [T]
  · refine Board.Pure.prod (f:=v t) (fun s _ => Board.At.pure (s:=s.val) ?_)
    intro x y e
    exact congrFun (h _ x y e) _
  rw [realMap,← Finset.prod_attach D]
  simp only [Finset.attach_eq_univ,evalZ,Int.cast_prod,← Finset.prod_mul_distrib,v]
  exact Fintype.prod_sum (κ:=fun _ : ↥D => Fin (d+1))
    (fun s j => basis m j i * (a s x j:ℝ))

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

variable [Fintype X] [Finite Y] {u : X × Y → ℝ} {f : X → ℤ}

set_option maxHeartbeats 4000000 in
lemma Below.expand (h : Below g C n z P f) (hn : 0 < n) (e : Kernels (P.prod (Q.map i)) u k)
    (hk : (k:ℝ) ≤ exp r) (c : ℝ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Span H n z Q (fun y => c * act f u y) b r := by
  obtain ⟨I,F,a,v,hi,ha,hv⟩ := e
  let L (j : I) (y : Y) := ∑ x, f x * v j (x,y)
  have t (j : I) : P.Res f (Q.map i) (L j) :=
    (Board.res_iff ..).mpr ⟨v j,ha j,fun _ => rfl⟩
  choose H he hj using fun j => h.record (t j) hn
  obtain ⟨D,hD,hd⟩ := assemble H he
  obtain ⟨b,hb⟩ := exp_bound (fun j => c*a j)
  refine ⟨D,hD,b,I,F,fun j => c*a j,L,(Nat.cast_le.mpr hi).trans hk,hb,
    fun j => (hj j).mono (hd j),fun y => ?_⟩
  simp only [act,hv,L,Finset.mul_sum,Int.cast_sum,Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {u : X × Y → ℝ}

omit [Fintype Y] in
set_option maxHeartbeats 4000000 in
lemma Slice.equal (L : Slice g C w n P f) (u : X × Y → ℝ) (y : Y) :
    act f u y = ∑ j, (L.den:ℝ)⁻¹ * act (L.term j) u y := by
  have v : (L.den:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast L.pos)
  have e (x : X) : (L.den:ℝ) * (f x:ℝ) = ∑ j, (L.term j x:ℝ) := by
    have h := congrArg (fun z : X → ℤ => (z x:ℝ)) L.total
    simpa only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
      Finset.sum_apply,Int.cast_sum] using h
  rw [← Finset.mul_sum,← inv_mul_cancel_left₀ v (act f u y)]
  congr 1
  simp only [act,Finset.mul_sum,← mul_assoc,e,Finset.sum_mul]
  rw [Finset.sum_comm]

def Slice.Est (L : Slice g C w n P f) (u : X × Y → ℝ) (a : ℝ) :=
  ∀ j y, |act (L.term j) u y| ≤
    (Fintype.card Y:ℝ) * exp (log L.den + a + g.γ*L.grade j)

set_option maxHeartbeats 4000000 in
lemma Slice.expand (L : Slice g C w n P f) (hn : 0 < n)
    (e : Kernels (P.prod (Q.map i)) u k) (hk : (k:ℝ) ≤ exp r)
    (hj : Terms L.J r) (h : L.Est u a) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Spectrum H n Q (act f u) g.γ b r a := by
  let v (j : L.J) (y : Y) := (L.den:ℝ)⁻¹ * act (L.term j) u y
  obtain ⟨H,p,b,t⟩ := gather (fun j H b => Span H n (L.grade j) Q (v j) b r)
    (fun j => (L.price j).expand hn e hk (L.den:ℝ)⁻¹)
    (fun _ _ _ _ _ w h k => w.enlarge h k le_rfl)
  refine ⟨H,p,b,L.J,inferInstance,L.grade,v,hj,t,fun j y => ?_,L.equal u⟩
  have k : 0 < (L.den:ℝ) := by exact_mod_cast L.pos
  dsimp only [v]
  rw [Nat.card_eq_fintype_card,abs_mul,abs_inv,abs_of_pos k,inv_mul_le_iff₀ k]
  refine (h j y).trans (le_of_eq ?_)
  rw [add_assoc,Real.exp_add (log _),Real.exp_log k]
  ring

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {u : X × Y → ℝ}

def saving (w n : ℕ) : ℝ := -30*w*n

set_option maxHeartbeats 4000000 in
lemma saving_add (w n m : ℕ) : saving w (n+m) = saving w n + saving w m := by
  simp [saving,mul_add]

variable {L : Slice g C w n P f}

set_option maxHeartbeats 4000000 in
lemma Slice.Est.raise (h : L.Est u a) (e : a ≤ b) : L.Est u b :=
  fun j y => (h j y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (Nat.cast_nonneg _))

set_option maxHeartbeats 4000000 in
lemma Slice.crude (L : Slice g C w n P f) (hw : 0 < w) (hn : 0 < n)
    (hx : (Fintype.card X:ℝ) ≤ exp r) (hu : ∀ z, |u z| ≤ exp b) (hk : r+b ≤ a) :
    L.Est u (saving w n + a - 1) := by
  intro j y
  have hc : 1 ≤ (Fintype.card Y:ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨y⟩)
  refine (act_bound (L.norm j) hx hu y).trans
    ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le hc))
  have h : (1:ℝ) ≤ (w:ℝ)*n := by exact_mod_cast (show 1 ≤ w*n from mul_pos hw hn)
  unfold saving
  linarith

set_option maxHeartbeats 4000000 in
lemma Slice.Est.sub {v : X × Y → ℝ} (h : L.Est u (a-1)) (k : L.Est v (a-1)) :
    L.Est (u-v) a := by
  intro j y
  rw [act_sub]
  refine (abs_sub ..).trans ((add_le_add (h j y) (k j y)).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show log L.den+a+g.γ*L.grade j = (log L.den+(a-1)+g.γ*L.grade j)+1 by ring,Real.exp_add _ 1]
  have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (log L.den+(a-1)+g.γ*L.grade j)).le
  linarith only [v]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {u : X × Y → ℝ}

set_option maxHeartbeats 4000000 in
lemma Slice.round {D : Finset R} {m : ℕ} {B δ : ℝ} (L : Slice g C w n P f)
    (h : Errors d l m B δ) (hw : 0 < w) (hl : l ≤ n)
    (hs : δ*D.card ≤ 1) (hj : (d:ℝ)*Fintype.card L.J ≤ exp l)
    (p : Covers P D) (z : X × Y)
    {v : R → X × Y → ℤ} (t : ∀ s, (P.prod (Q.map i)).At s (v s)) :
    ∃ a : R → X × Y → Coef d, (∀ s, (P.prod (Q.map i)).At s (a s)) ∧
      (∀ s x, Good m l B δ (v s x) (a s x)) ∧
      ∀ j : Fin d, L.Est (realMap a m D j.succ) (saving w n) := by
  have hv (s) : (P.prod (Q.map i)).At s (fun x => (v s x:ℝ)) :=
    fun x y e => congrArg (Int.cast : ℤ → ℝ) (t s x y e)
  obtain ⟨a,ha,e,mk⟩ := h.localMap p z hv L.term _ L.norm
  refine ⟨a,ha,e,fun j t y => (mk j t y).trans ?_⟩
  have q : exp (δ*l)^D.card ≤ exp l := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) l)]
  rw [← mul_assoc (d:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul q
    (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)) (by positivity) (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_right_comm _ (Fintype.card Y:ℝ),mul_comm _ (Fintype.card Y:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ww : (l:ℝ) ≤ (w:ℝ)*n := by exact_mod_cast hl.trans (Nat.le_mul_of_pos_left _ hw)
  unfold saving
  linarith only [ww]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Dyad
variable {n m : ℕ} {u v : Row d}

def Multiple (n : ℕ) (u : Row d) := ∃ x ∈ alg d, ∀ i, u i = box n * x i

set_option maxHeartbeats 4000000 in
lemma Multiple.zero (d n : ℕ) : Multiple n (0 : Row d) :=
  ⟨0,(alg d).zero_mem,by simp⟩

set_option maxHeartbeats 4000000 in
lemma Multiple.bare (h : u ∈ alg d) : Multiple 0 u :=
  ⟨u,h,by simp⟩

set_option maxHeartbeats 4000000 in
lemma Multiple.add (h : Multiple n u) (k : Multiple n v) : Multiple n (u+v) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := k
  exact ⟨x+y,(alg d).add_mem hx hy,fun i => by simp [e,f,mul_add]⟩

set_option maxHeartbeats 4000000 in
lemma Multiple.mul (h : Multiple n u) (k : Multiple m v) : Multiple (n+m) (u*v) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := k
  exact ⟨x*y,(alg d).mul_mem hx hy,fun i => by simp [e,f,Dyad.add]; ring⟩

set_option maxHeartbeats 4000000 in
lemma Multiple.scale (h : Multiple n u) (k : v ∈ alg d) : Multiple n (u*v) := by
  simpa using h.mul (Multiple.bare k)

set_option maxHeartbeats 4000000 in
lemma Multiple.int {z : ℤ} (h : (2:ℤ)^n ∣ z) : Multiple n (fun _ : Fin (d+1) => (z:ℝ)) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨(t:Row d),by simp,fun i => by simp [box]⟩

set_option maxHeartbeats 4000000 in
lemma Multiple.sum {I : Type} [Fintype I] (v : I → Row d) (h : ∀ i, Multiple n (v i)) :
    Multiple n (fun j => ∑ i, v i j) := by
  unfold Multiple at h
  choose x hx he using h
  refine ⟨∑ i, x i, (alg d).sum_mem (fun i _ => hx i), fun j => ?_⟩
  simp only [he,Finset.sum_apply,Finset.mul_sum]

set_option maxHeartbeats 4000000 in
lemma Multiple.trace (h : Multiple n u) : ∃ z : ℤ, ∑ i, u i = box n * z := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨z,hz⟩ := integral hx
  exact ⟨z,by simp only [e,← Finset.mul_sum,hz]⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

variable {S X Y : Type} {m n : ℕ} {D : Finset S}

def RingMap (u : Fin (d+1) → X → ℝ) := ∀ x, (fun i => u i x) ∈ alg d

set_option maxHeartbeats 4000000 in
lemma RingMap.const (d : ℕ) (f : X → ℤ) : RingMap (fun _ : Fin (d+1) => fun x => (f x:ℝ)) := by
  intro x
  change (f x:Row d) ∈ alg d
  simp

set_option maxHeartbeats 4000000 in
lemma RingMap.lifted (a : S → X → Coef d) (m : ℕ) (D : Finset S) :
    RingMap (realMap a m D) := by
  intro x
  have e : (fun i => realMap a m D i x) = ∏ s ∈ D, evalZ m (a s x) := by
    ext; simp only [realMap,Finset.prod_apply]
  rw [e]
  exact (alg d).prod_mem (fun s _ => evalZ_mem m (a s x))

set_option maxHeartbeats 4000000 in
lemma RingMap.sub {u v : Fin (d+1) → X → ℝ} (h : RingMap u) (k : RingMap v) :
    RingMap (u-v) := fun x => (alg d).sub_mem (h x) (k x)

set_option maxHeartbeats 4000000 in
lemma RingMap.action [Fintype X] {u : Fin (d+1) → X × Y → ℝ} (h : RingMap u)
    {f : X → ℤ} (hf : ∀ x, (2:ℤ)^n ∣ f x) (y : Y) :
    Multiple n (fun i => act f (u i) y) := by
  exact Multiple.sum (fun x i => (f x:ℝ) * u i (x,y))
    (fun x => (Multiple.int (d:=d) (hf x)).scale (h _))

set_option maxHeartbeats 4000000 in
lemma divisible_pow {f : X → ℤ} (hf : ∀ x, (2:ℤ)^n ∣ f x)
    (m : ℕ) (x : Fin m → X) : (2:ℤ)^(m*n) ∣ tpow f m x := by
  rw [Nat.mul_comm,pow_mul,show ((2:ℤ)^n)^m = ∏ _ : Fin m, (2:ℤ)^n by simp]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hf (x i)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

variable {S X Y : Type} {P : Board S X} {Q : Board S Y} {H H' : Graded S}
    {d w n m p q : ℕ} {γ K B b r t b' r' t' : ℝ}
    {F : Fin (d+1) → X → ℝ} {G : Fin (d+1) → Y → ℝ}
    {x y : Tile S} [Finite X] [Finite Y]

def Branch (H : Graded S) (w : ℕ) (γ K B : ℝ) (n : ℕ) (P : Board S X) (p : ℕ)
    (F : Fin (d+1) → X → ℝ) (b r t : ℝ) :=
  (∀ y, Multiple (w*n) (fun i => F i y)) ∧
  (∀ y, |F 0 y| ≤ exp (K*n - B*p)) ∧
  ∀ i : Fin d, Spectrum H n P (F i.succ) γ b r (saving w n + K*p+t)

set_option maxHeartbeats 4000000 in
lemma Branch.enlarge (h : Branch H w γ K B n P p F b r t) (u : H ⊆ H')
    (hb : b ≤ b') (hr : r ≤ r') (ht : t ≤ t') :
    Branch H' w γ K B n P p F b' r' t' :=
  ⟨h.1,h.2.1,fun i => (h.2.2 i).enlarge u hb hr (add_le_add le_rfl ht)⟩

set_option maxHeartbeats 4000000 in
lemma Branch.join (h : Branch H w γ K B n P p F b r t)
    (k : Branch H w γ K B m Q q G b' r' t') :
    Branch H w γ K B (n+m) (P.prod Q) (p+q) (fun i => tmul (F i) (G i))
      (b+b') (r+r') (t+t') := by
  refine ⟨fun y => ?_,fun y => ?_,fun i => ?_⟩
  · rw [Nat.mul_add]
    exact (h.1 y.1).mul (k.1 y.2)
  · refine (abs_times (h.2.1 y.1) (k.2.1 y.2)).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    exact le_of_eq (by ring)
  refine ((h.2.2 i).join (k.2.2 i)).enlarge (Finset.Subset.refl _) le_rfl le_rfl ?_
  rw [saving_add,Nat.cast_add]
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma Branch.idle (H : Graded S) (w d : ℕ) (γ K B : ℝ) :
    Branch H w γ K B 0 (Pack.idle S).B 0 (fun _ : Fin (d+1) => 1) 0 0 0 := by
  refine ⟨fun y => ?_,fun y => by simp,fun i => ?_⟩
  · rw [Nat.mul_zero]
    exact Multiple.bare (alg d).one_mem
  simpa [saving] using Spectrum.one H γ

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {K B δ t : ℝ} {p m : ℕ} {D : Finset R}
    {v : R → X × Y → ℤ} {V : Pack S}

set_option maxHeartbeats 4000000 in
lemma Slice.branch (L : Slice g C w n P f) (hn : 0 < n)
    (he : ∀ x, (2:ℤ)^(w*n) ∣ f x) (hj : Terms L.J r)
    {u : Fin (d+1) → X × Y → ℝ} (h : RingMap u)
    (h0 : ∀ y, |act f (u 0) y| ≤ exp (K*n - B*p))
    (hs : ∀ j : Fin d, L.Est (u j.succ) (saving w n + K*p+t))
    (hk : ∀ j : Fin d, ∃ k : ℕ, (k:ℝ) ≤ exp r ∧ Kernels (P.prod (Q.map i)) (u j.succ) k) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Branch H w g.γ K B n Q p (fun i => act f (u i)) b r t := by
  let A := saving w n + K*p+t
  have e (j : Fin d) : ∃ H, Rated H C (tax g) ∧ ∃ b,
      Spectrum H n Q (act f (u j.succ)) g.γ b r A := by
    obtain ⟨k,hk,t⟩ := hk j
    exact L.expand hn t hk hj (hs j)
  obtain ⟨H,hH,b,y⟩ := gather
    (fun (j : Fin d) H b => Spectrum H n Q (act f (u j.succ)) g.γ b r A) e
    (fun _ _ _ _ _ q l k => q.enlarge l k le_rfl le_rfl)
  exact ⟨H,hH,b,h.action he,h0,y⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

variable {S X Y : Type} {P : Board S X} {Q : Board S Y} {H H' : Graded S}
    {d w n m p q : ℕ} {γ K B b r t b' r' t' : ℝ}
    {F : Fin (d+1) → X → ℝ} {G : Fin (d+1) → Y → ℝ}
    {x y : Tile S} [Finite X] [Finite Y]

def Model (H : Graded S) (d w : ℕ) (γ K B : ℝ) (n : ℕ) (x : Tile S) (b r t : ℝ) :=
  ∃ U : Pack S, Tile.make U = x ∧ ∃ c : ℝ, |c| ≤ exp (K*n) ∧
    ∃ (I : Type) (_ : Fintype I) (p : I → ℕ) (f : I → Fin (d+1) → U.X → ℝ),
      Terms I r ∧ (∀ j, Branch H w γ K B n U.B (p j) (f j) b r t) ∧
      ∀ y, (U.x y:ℝ) = c * ∑ j, f j 0 y

set_option maxHeartbeats 4000000 in
lemma Model.enlarge (h : Model H d w γ K B n x b r t) (u : H ⊆ H')
    (hb : b ≤ b') (hr : r ≤ r') (ht : t ≤ t') :
    Model H' d w γ K B n x b' r' t' := by
  obtain ⟨U,e,c,hc,I,A,l,f,hi,k,o⟩ := h
  exact ⟨U,e,c,hc,I,A,l,f,hi.mono hr,fun j => (k j).enlarge u hb hr ht,o⟩

set_option maxHeartbeats 4000000 in
lemma Model.join (h : Model H d w γ K B n x b r t)
    (k : Model H d w γ K B m y b' r' t') :
    Model H d w γ K B (n+m) (x*y) (b+b') (r+r') (t+t') := by
  obtain ⟨U,rfl,c,hc,I,A,l,f,hi,s,o⟩ := h
  obtain ⟨V,rfl,v,hv,J,D,j,g,hj,a,u⟩ := k
  refine ⟨U.pair V,rfl,c*v,?_,I × J,inferInstance,fun e => l e.1 + j e.2,
    fun e i => tmul (f e.1 i) (g e.2 i),hi.join hj,fun e => (s _).join (a _),fun y => ?_⟩
  · rw [Nat.cast_add,mul_add]; exact abs_times hc hv
  change ((U.x y.1 * V.x y.2:ℤ):ℝ) = _
  rw [Int.cast_mul,o,u,mul_mul_mul_comm,Finset.sum_mul_sum,Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma Model.idle (H : Graded S) (d w : ℕ) (γ K B : ℝ) :
    Model H d w γ K B 0 1 0 0 0 :=
  ⟨Pack.idle S,rfl,1,by simp,Unit,inferInstance,fun _ => 0,fun _ _ => 1,Terms.unit le_rfl,
    fun _ => Branch.idle H w d γ K B,fun y => by
      change ((1:ℤ):ℝ) = _
      simp⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

structure Block (g : Stretch i) (C : Menu S) (w n l : ℕ) (K : ℝ) (P : Board R X)
    (f : X → ℤ) (V : Pack S) where
  L : Slice g C w n P f
  D : Finset R
  v : R → X × V.X → ℤ
  c : ℝ
  A : ℝ
  cover : Covers P D
  loc : ∀ s, (P.prod (V.B.map i)).At s (v s)
  pos : 0 < l
  len : l ≤ n
  even : ∀ x, (2:ℤ)^(w*n) ∣ f x
  cBound : |c| ≤ exp (K*n)
  eq : ∀ y, (V.x y:ℝ) = c * act f (fun z => (intMap v D z:ℝ)) y
  nn : 0 ≤ A
  loss : A*l + A*l + rate D A*l ≤ K*n
  dim : (Fintype.card X:ℝ) ≤ exp (A*l)
  norm : Arch f (A*l)
  kernel : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp (A*l)

namespace Block

variable (M : Block g C w n l K P f V)

def raw (M : Block g C w n l K P f V) (z : X × V.X) : ℝ := (intMap M.v M.D z:ℝ)

include M in
set_option maxHeartbeats 4000000 in
lemma positive : 0 < n := M.pos.trans_le M.len
set_option maxHeartbeats 4000000 in
lemma raw_size (z) : |M.raw z| ≤ exp (rate M.D M.A*l) := map_bound M.kernel z

set_option maxHeartbeats 4000000 in
lemma exact_size (y) : |act f M.raw y| ≤ exp (K*n) :=
  (act_bound M.norm M.dim M.raw_size y).trans (Real.exp_le_exp.mpr M.loss)

set_option maxHeartbeats 4000000 in
lemma crude [Fintype V.X] (hw : 0 < w) :
    M.L.Est M.raw (saving w n + K*n - 1) :=
  M.L.crude hw M.positive M.dim M.raw_size
    (by linarith only [M.loss,mul_nonneg M.nn (Nat.cast_nonneg (α:=ℝ) l)])

end Block

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

def repeatMap (v : R → X × Y → ℤ) (l : ℕ) (s : R) (z : (Fin l → X) × (Fin l → Y)) :=
  ∏ j, v s (z.1 j,z.2 j)

variable {D : Finset R} {v : R → X × Y → ℤ}

set_option maxHeartbeats 4000000 in
lemma repeat_local (h : ∀ s, (P.prod (Q.map i)).At s (v s)) (l : ℕ) (s : R) :
    ((P.pow l).prod ((Q.pow l).map i)).At s (repeatMap v l s) := by
  rw [← Board.send_power]
  intro x y e
  exact Finset.prod_congr rfl fun j _ => h s _ _ ⟨e.1 j,e.2 j⟩

set_option maxHeartbeats 4000000 in
lemma repeat_size (h : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp a) (l : ℕ) :
    ∀ s ∈ D, ∀ x, |(repeatMap v l s x:ℝ)| ≤ exp (a*l) := by
  intro s hs x
  rw [repeatMap,Int.cast_prod,mul_comm,Real.exp_nat_mul]
  have z := bound_prod (D:=Finset.univ) (u:=fun j : Fin l => (v s (x.1 j,x.2 j):ℝ))
    (fun j _ => h s hs _)
  simpa only [Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul] using z

set_option maxHeartbeats 4000000 in
lemma repeat_eq [Fintype X] {f : X → ℤ} {z : Y → ℤ} {c : ℝ}
    (h : ∀ y, (z y:ℝ) = c * act f (fun x => (intMap v D x:ℝ)) y)
    (l : ℕ) (y : Fin l → Y) :
    ((tpow z l y:ℤ):ℝ) = c^l * act (tpow f l) (fun x => (intMap (repeatMap v l) D x:ℝ)) y := by
  simp only [tpow_apply,Int.cast_prod,h,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  congr 1
  simp only [act]
  rw [Fintype.prod_sum (κ:=fun _ : Fin l => X)
    (fun j x => (f x:ℝ) * (intMap v D (x,y j):ℝ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.prod_mul_distrib,Int.cast_prod,tpow_apply,intMap,repeatMap]
  rw [Finset.prod_comm (s:=Finset.univ) (t:=D)]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

set_option maxHeartbeats 4000000 in
lemma fixed_costs [Fintype X] [Finite Y] (f : X → ℤ) (v : R → X × Y → ℤ) (D : Finset R) (c : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ |c| ≤ exp A ∧ (Fintype.card X:ℝ) ≤ exp A ∧ Arch f A ∧
      ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp A := by
  obtain ⟨a,ha⟩ := exp_bound (fun p : ↥D × (X × Y) => (v p.1 p.2:ℝ))
  obtain ⟨b,hb,t⟩ := Arch.exists_rate f
  let A := |a| + b + |c| + (Fintype.card X:ℝ)
  have u : 0 ≤ A := by unfold A; positivity
  have d : A ≤ exp A := by linarith [Real.add_one_le_exp A]
  have h : |a| + b ≤ A := by unfold A; linarith [abs_nonneg c,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]
  refine ⟨A,u,le_trans ?_ d,le_trans ?_ d,t.mono ?_,fun s hs x => ?_⟩
  · unfold A; linarith [abs_nonneg a,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]
  · unfold A; linarith [abs_nonneg a,abs_nonneg c]
  · linarith [abs_nonneg a]
  exact (ha (⟨s,hs⟩,x)).trans (Real.exp_le_exp.mpr (by linarith [le_abs_self a]))

set_option maxHeartbeats 4000000 in
lemma cost_pow {u : ℝ} (h : |u| ≤ exp a) (l : ℕ) : |u^l| ≤ exp (a*l) := by
  rw [mul_comm,Real.exp_nat_mul,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

set_option maxHeartbeats 4000000 in
lemma count_pow [Fintype X] (h : (Fintype.card X:ℝ) ≤ exp a) (l : ℕ) :
    (Fintype.card (Fin l → X):ℝ) ≤ exp (a*l) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

def Available (i : S → R) (W : Menu R) (e : ℕ × Tile S) :=
  0 < e.1 ∧ Menu.Gives (W^e.1) (Tile.send i e.2)

def Plenty (g : Stretch i) (C : Menu S) (w : ℕ) (e : ℕ × Tile S)
    (A : ℝ) (s k : ℕ) :=
  0 < e.1 ∧ ∀ (l : ℕ), 0 < l → ∀ K ≥ A,
    ∃ (X : Type) (_ : Fintype X) (P : Board R X) (f : X → ℤ) (V : Pack S),
      Tile.make V = e.2^l ∧ ∃ M : Block g C w (l*e.1) l K P f V,
        M.D.card = s ∧ Fintype.card M.L.J ≤ (l+1)^k

set_option maxHeartbeats 4000000 in
lemma extend_cost {D : Finset R} {A K : ℝ} (h : 0 ≤ A) (hn : 0 < n)
    (hc : 2*A + rate D A ≤ K) :
    A*l + A*l + rate D A*l ≤ K*↑(l*n) ∧ A*l ≤ K*↑(l*n) := by
  have v : 0 ≤ rate D A := by unfold rate; positivity
  have u : 0 ≤ K := by linarith
  have a := mul_le_mul_of_nonneg_left
    (show (l:ℝ) ≤ ↑(l*n) by exact_mod_cast Nat.le_mul_of_pos_right l hn) u
  have b := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) l)
  constructor
  · linarith
  linarith [mul_nonneg h (Nat.cast_nonneg (α:=ℝ) l),mul_nonneg v (Nat.cast_nonneg (α:=ℝ) l)]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

set_option maxHeartbeats 4000000 in
lemma available_plenty {W : Menu R} {e : ℕ × Tile S}
    (h : Backed g W C (-32*w) w) (q : Available i W e) :
    ∃ A s k, Plenty g C w e A s k := by
  obtain ⟨hn,y,hy,le⟩ := q
  obtain ⟨U,hu,he,k,t⟩ := h.power e.1 y hy
  let V := e.2.read
  have hr : Tile.make V = e.2 := Tile.make_read _
  have z : (V.send i).Takes U := by
    rw [← Tile.make_le,← Tile.send_make,hr,hu]
    exact le
  let _ := Fintype.ofFinite U.X
  obtain ⟨D,v,c,p,hv,o⟩ := visible_map U V z
  obtain ⟨A,ha,hc,hd,hf,hk⟩ := fixed_costs U.x v D c
  refine ⟨2*A+rate D A,D.card,k,hn,fun l hl K hK => ?_⟩
  obtain ⟨L⟩ := t l
  have cost := extend_cost (l:=l) ha hn hK
  let W' := Pack.block V.B V.live l
  have hw : Tile.make W' = e.2^l := (Tile.block V.B V.live l).trans (congrArg (· ^ l) hr)
  refine ⟨Fin l → U.X,inferInstance,U.B.pow l,tpow U.x l,W',hw,
    ⟨slice (g:=g) (C:=C) (w:=w) (n:=e.1) L,D,repeatMap v l,c^l,A,p.pow l,
      repeat_local hv l,hl,Nat.le_mul_of_pos_right l hn,?_,
      (cost_pow hc l).trans (Real.exp_le_exp.mpr cost.2),?_,ha,cost.1,
      count_pow hd l,?_,repeat_size hk l⟩,rfl,L.small⟩
  · intro x
    rw [show w*(l*e.1) = l*(e.1*w) by ring]
    exact divisible_pow he l x
  · exact repeat_eq o l
  simpa only [mul_comm (l:ℝ)] using hf.tpow l

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

set_option maxHeartbeats 4000000 in
lemma fixed_count {r : ℝ} (h : 0 < r) (c : ℝ) :
    ∀ᶠ l : ℕ in atTop, c ≤ exp (r*l) := by
  filter_upwards [fixed_loss h c] with l hl
  exact hl.trans (by linarith [Real.add_one_le_exp (r*l)])

set_option maxHeartbeats 4000000 in
lemma linear_count {r : ℝ} (h : 0 < r) :
    ∀ᶠ l : ℕ in atTop, (l:ℝ)+1 ≤ exp (r*l) := by
  filter_upwards [fixed_loss (by positivity : 0 < (r/2)^2) 1] with l hl
  have t := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) l)
  have u := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (r/2*l)) 2
  rw [show r*l = r/2*l+r/2*l by ring,Real.exp_add]
  linarith only [u,t,show 0 ≤ r*l by positivity]

set_option maxHeartbeats 4000000 in
lemma polynomial_count {r : ℝ} (h : 0 < r) (c : ℝ) (k : ℕ) :
    ∀ᶠ l : ℕ in atTop, c*((l:ℝ)+1)^k ≤ exp (r*l) := by
  let s := r/((k:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  filter_upwards [fixed_count hs c,linear_count hs] with l hc hl
  refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hl k) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  have t : s*(k+1) = r := div_mul_cancel₀ _ (by positivity)
  exact le_of_eq (congrArg exp (by linarith only [congrArg (· * (l:ℝ)) t]))

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Block.short (M : Block g C w n l K P f V) (hw : 0 < w) (d : ℕ) (B : ℝ)
    (hr : 0 ≤ r) (hj : Terms M.L.J r) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B n (Tile.make V) b r (K*n) := by
  let _ := Fintype.ofFinite V.X
  have h0 (y) : |act f M.raw y| ≤ exp (K*n - B*(0:ℕ)) := by
    simpa using M.exact_size y
  have hs : M.L.Est M.raw (saving w n + K*(0:ℕ) + K*n) :=
    (M.crude hw).raise (by push_cast;linarith)
  obtain ⟨H,hH,b,q⟩ := M.L.branch (Q:=V.B) (p:=0) (K:=K) (B:=B) (t:=K*n)
    M.positive M.even hj (RingMap.const d (intMap M.v M.D)) h0
    (fun _ => hs) (fun _ => ⟨1,by simpa using Real.one_le_exp hr,Kernels.orig M.loc M.D⟩)
  refine ⟨H,hH,b,V,rfl,M.c,M.cBound,Unit,inferInstance,fun _ => 0,
    fun _ _ => act f M.raw,Terms.unit hr,fun _ => q,fun y => ?_⟩
  rw [Fintype.sum_unique]
  exact M.eq y

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Block.primary (M : Block g C w n l K P f V) {a : R → X × V.X → Coef d}
    {E : ℝ} (h : ∀ s z, Good m l E δ (M.v s z) (a s z)) (he : 0 ≤ E)
    (hl : B*n ≤ E*l) :
    (∀ y, |act f (realMap a m M.D 0) y| ≤ exp (K*n - B*(0:ℕ))) ∧
    ∀ y, |act f (M.raw - realMap a m M.D 0) y| ≤ exp (K*n - B*n) := by
  have t := map_close h M.kernel M.nn he M.pos
  constructor
  · intro y
    rw [Nat.cast_zero,mul_zero,sub_zero]
    exact (act_bound M.norm M.dim (fun z => (t z).2) y).trans (Real.exp_le_exp.mpr M.loss)
  intro y
  rw [act_sub]
  refine (act_signed M.norm M.dim (fun z => (t z).1) y).trans (Real.exp_le_exp.mpr ?_)
  linarith only [hl,M.loss]

set_option maxHeartbeats 4000000 in
lemma Block.rounded (M : Block g C w n l K P f V) [Fintype V.X] {E : ℝ}
    (h : Errors d l m E δ) (hw : 0 < w) (hs : δ*M.D.card ≤ 1)
    (hj : (d:ℝ)*Fintype.card M.L.J ≤ exp l) :
    ∃ a : R → X × V.X → Coef d, (∀ s, (P.prod (V.B.map i)).At s (a s)) ∧
      (∀ s z, Good m l E δ (M.v s z) (a s z)) ∧
      ∀ j : Fin d, M.L.Est (realMap a m M.D j.succ) (saving w n) := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp V.live
  have hx : f ≠ 0 := by
    intro e
    subst f
    apply hy
    rw [Pi.zero_apply,← Int.cast_inj (α:=ℝ),M.eq]
    simp [act]
  obtain ⟨x,_⟩ := Function.ne_iff.mp hx
  exact M.L.round h hw M.len hs hj M.cover (x,y) M.loc

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Block.pair (M : Block g C w n l K P f V)
    (hr : 2 ≤ exp r) (F G : Fin (d+1) → V.X → ℝ)
    (e : ∀ y, act f M.raw y = F 0 y + G 0 y)
    (h : ∃ H, Rated H C (tax g) ∧ ∃ b, Branch H w g.γ K B n V.B 0 F b r 0)
    (k : ∃ H, Rated H C (tax g) ∧ ∃ b, Branch H w g.γ K B n V.B n G b r 0) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B n (Tile.make V) b r 0 := by
  obtain ⟨H,p,b,t⟩ := h
  obtain ⟨I,q,c,u⟩ := k
  have v : Rated (H ∪ I) C (tax g) :=
    fun j hj => (Finset.mem_union.mp hj).elim (p j) (q j)
  refine ⟨H ∪ I,v,max b c,V,rfl,M.c,M.cBound,Bool,inferInstance,
    fun j => if j then 0 else n,fun j => if j then F else G,
    ?_,?_,fun y => ?_⟩
  · simpa [Terms] using hr
  · rintro (_|_)
    · exact u.enlarge Finset.subset_union_right (le_max_right ..) le_rfl le_rfl
    exact t.enlarge Finset.subset_union_left (le_max_left ..) le_rfl le_rfl
  rw [M.eq]
  change M.c * act f M.raw y = _
  rw [e]
  simp

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Block.long (M : Block g C w n l K P f V) {E : ℝ}
    (hw : 0 < w) (hk : 1 ≤ K) (he : 0 ≤ E) (hl : B*n ≤ E*l)
    (h : Errors d l m E δ) (hs : δ*M.D.card ≤ 1)
    (hj : (d:ℝ)*Fintype.card M.L.J ≤ exp l) (ht : Terms M.L.J r)
    (hr : 2 ≤ exp r) (hc : ((1+(d+1)^M.D.card:ℕ):ℝ) ≤ exp r) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B n (Tile.make V) b r 0 := by
  let _ := Fintype.ofFinite V.X
  obtain ⟨a,t,v,k⟩ := M.rounded h hw hs hj
  obtain ⟨u,z⟩ := M.primary v he hl
  let U := realMap a m M.D
  let T : Fin (d+1) → X × V.X → ℝ := fun _ => M.raw
  have gT : RingMap T := RingMap.const d (intMap M.v M.D)
  have gU : RingMap U := RingMap.lifted a m M.D
  refine M.pair hr (fun j => act f (U j)) (fun j => act f ((T-U) j)) ?_ ?_ ?_
  · intro y
    rw [Pi.sub_apply,act_sub]
    dsimp only [T]; ring
  · refine M.L.branch M.positive M.even ht gU u ?_ ?_
    · intro j
      rw [Nat.cast_zero,mul_zero,add_zero,add_zero]
      exact k j
    intro j
    exact ⟨_,(Nat.cast_le.mpr (Nat.le_add_left ..)).trans hc,Kernels.lifted t m M.D j.succ⟩
  refine M.L.branch M.positive M.even ht (gT.sub gU) z ?_ ?_
  · intro j
    rw [add_zero]
    refine (M.crude hw).sub ((k j).raise ?_)
    have e : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast M.positive
    nlinarith
  exact fun j => ⟨_,hc,(Kernels.orig M.loc M.D).sub (Kernels.lifted t m M.D j.succ)⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

set_option maxHeartbeats 4000000 in
lemma per_length {b a : ℝ} (ha : 0 ≤ a) (h : b ≤ a) (hn : 0 < n) : b ≤ a*n :=
  h.trans (le_mul_of_one_le_right ha (by exact_mod_cast hn))

set_option maxHeartbeats 4000000 in
lemma Plenty.leftover (h : Plenty g C w e A s k) (hw : 0 < w) (hK : A ≤ K) (d : ℕ) (B : ℝ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Model H d w g.γ K B e.1 e.2 (b*e.1) (b*e.1) (K*e.1) := by
  obtain ⟨X,F,P,f,V,eV,M,_⟩ := h.2 1 one_pos K hK
  let r := (Fintype.card M.L.J:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have t : Terms M.L.J r := by
    change r ≤ exp r
    linarith [Real.add_one_le_exp r]
  obtain ⟨H,hH,b,u⟩ := M.short hw d B hr t
  let c := max r b
  have hc := hr.trans (le_max_left r b)
  refine ⟨H,hH,c,?_⟩
  rw [eV,pow_one,one_mul] at u
  exact u.enlarge (Finset.Subset.refl _)
    (per_length hc (le_max_right ..) h.1) (per_length hc (le_max_left ..) h.1) le_rfl

set_option maxHeartbeats 4000000 in
lemma Plenty.repeated (h : Plenty g C w e A s k) (hw : 0 < w) (hK : A ≤ K) (hk : 1 ≤ K)
    (he : 0 ≤ E) (hB : B*e.1 ≤ E) (hs : δ*s ≤ 1) (ht : 0 < τ)
    (q : ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m E δ) :
    ∀ᶠ l : ℕ in atTop, ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B (l*e.1) (e.2^l) (b*↑(l*e.1)) (τ*↑(l*e.1)) 0 := by
  filter_upwards [q,eventually_gt_atTop 0,polynomial_count (by norm_num : (0:ℝ)<1) d k,
    polynomial_count ht 1 k,fixed_count ht 2,fixed_count ht ((1+(d+1)^s:ℕ):ℝ)]
    with l qm hl c j a r
  obtain ⟨m,hm⟩ := qm
  obtain ⟨X,F,P,f,V,eV,M,hd,hh⟩ := h.2 l hl K hK
  have z : (Fintype.card M.L.J:ℝ) ≤ (l+1:ℝ)^k := by exact_mod_cast hh
  have m0 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show (l:ℝ) ≤ ↑(l*e.1) by exact_mod_cast Nat.le_mul_of_pos_right l h.1) ht.le)
  rw [one_mul] at c j
  rw [← hd] at r hs
  obtain ⟨H,hH,b,u⟩ := M.long (B:=B) hw hk he
    (by rw [Nat.cast_mul];linarith only [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) l)])
    hm hs ((mul_le_mul_of_nonneg_left z (Nat.cast_nonneg d)).trans c) (z.trans (j.trans m0))
    (a.trans m0) (r.trans m0)
  rw [eV] at u
  exact ⟨H,hH,max 0 b,u.enlarge (Finset.Subset.refl _)
    (per_length (le_max_left ..) (le_max_right ..) (mul_pos hl h.1)) le_rfl le_rfl⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

def Ready (D : Finset (ℕ × Tile S)) (g : Stretch i) (C : Menu S) (w : ℕ) (K : ℝ) :=
  1 ≤ K ∧ ∀ e ∈ D, ∃ A s k, Plenty g C w e A s k ∧ A ≤ K

set_option maxHeartbeats 4000000 in
lemma ready {W : Menu R} (h : Backed g W C (-32*w) w)
    (q : ∀ e ∈ D, Available i W e) : ∃ K, Ready D g C w K := by
  choose A s k t using fun e : ↥D => available_plenty h (q _ e.property)
  obtain ⟨K,u⟩ := uniform A
  refine ⟨max 1 K,le_max_left ..,fun e he => ?_⟩
  exact ⟨_,_,_,t ⟨e,he⟩,(u _).trans (le_max_right ..)⟩

def Uniform (D : Finset (ℕ × Tile S)) (g : Stretch i) (C : Menu S) (w : ℕ)
    (K B E δ : ℝ) :=
  1 ≤ K ∧ B ≤ E ∧ 0 ≤ E ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ e ∈ D,
    ∃ A s k, Plenty g C w e A s k ∧ A ≤ K ∧ B*e.1 ≤ E ∧ δ*s ≤ 1

set_option maxHeartbeats 4000000 in
lemma Ready.uniform (h : Ready D g C w K) (B : ℝ) :
    ∃ E δ, Uniform D g C w K B E δ := by
  choose A s k u v using fun e : ↥D => h.2 e e.property
  obtain ⟨a,ha⟩ := Ledger.Lift.uniform (fun e : ↥D => (s e:ℝ))
  obtain ⟨b,hb⟩ := Ledger.Lift.uniform (fun e : ↥D => B*e.val.1)
  let E := max B (max 0 b)
  let δ := (max 1 a)⁻¹
  have z : 1 ≤ max 1 a := le_max_left ..
  have p : 0 < max 1 a := lt_of_lt_of_le zero_lt_one z
  refine ⟨E,δ,h.1,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    inv_pos.mpr p,inv_le_one_of_one_le₀ z,fun e he => ?_⟩
  let j : ↥D := ⟨e,he⟩
  refine ⟨_,_,_,u j,v j,(hb j).trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  unfold δ
  rw [inv_mul_le_iff₀ p,mul_one]
  exact (ha j).trans (le_max_right ..)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

def ListModel (D : Finset (ℕ × Tile S)) (l : ℕ) (H : Graded S)
    (d w : ℕ) (γ K B b r t : ℝ) :=
  ∀ e ∈ D, Model H d w γ K B (l*e.1) (e.2^l) (b*↑(l*e.1)) (r*↑(l*e.1)) (t*↑(l*e.1))

set_option maxHeartbeats 4000000 in
lemma Uniform.short (h : Uniform D g C w K B E δ) (hw : 0 < w) (d : ℕ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, ListModel D 1 H d w g.γ K B b b K := by
  let U (e : ↥D) (H : Graded S) (b : ℝ) := Model H d w g.γ K B e.val.1 e.val.2
    (b*e.val.1) (b*e.val.1) (K*e.val.1)
  have z (e : ↥D) : ∃ H, Rated H C (tax g) ∧ ∃ b, U e H b := by
    obtain ⟨A,s,k,p,a,_⟩ := h.2.2.2.2.2 e e.property
    exact p.leftover hw a d B
  obtain ⟨H,p,b,q⟩ := gather U z (by
    intro e H b H' b' hv i k
    have a := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) e.val.1)
    exact Model.enlarge hv i a a le_rfl)
  refine ⟨H,p,b,fun e he => ?_⟩
  rw [one_mul,pow_one]
  exact q ⟨e,he⟩

set_option maxHeartbeats 4000000 in
lemma Uniform.long (h : Uniform D g C w K B E δ) (hw : 0 < w) (ht : 0 < τ)
    (q : ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m E δ) :
    ∀ᶠ l : ℕ in atTop, ∃ H, Rated H C (tax g) ∧ ∃ b, ListModel D l H d w g.γ K B b τ 0 := by
  let U (e : ↥D) (l : ℕ) (H : Graded S) (b : ℝ) :=
    Model H d w g.γ K B (l*e.val.1) (e.val.2^l) (b*↑(l*e.val.1)) (τ*↑(l*e.val.1)) 0
  have z (e : ↥D) : ∀ᶠ l : ℕ in atTop, ∃ H, Rated H C (tax g) ∧ ∃ b, U e l H b := by
    obtain ⟨A,s,k,p,a,e,v⟩ := h.2.2.2.2.2 e e.property
    exact p.repeated hw a h.1 h.2.2.1 e v ht q
  filter_upwards [eventually_all.mpr z] with l hl
  obtain ⟨H,p,b,y⟩ := gather (fun e => U e l) hl (by
    intro e H b H' b' u i k
    exact Model.enlarge u i (mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)) le_rfl le_rfl)
  refine ⟨H,p,b,fun e he => ?_⟩
  rw [zero_mul]
  exact y ⟨e,he⟩

end Ledger.Lift

end
end
