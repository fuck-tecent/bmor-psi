import Conjectures.MathEncyclopedia.SumnerTournament.Part031

section
open Finset
namespace SumnerCut

variable {V : Type*}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def arcs (R : V → V → Prop) [DecidableRel R] (A B : Finset V) : ℤ :=
  ∑ x ∈ A, ((wins R B x).card : ℤ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def high (R : V → V → Prop) [DecidableRel R] (U : Finset V) (N : ℤ) :=
  U.filter fun x => N ≤ ((wins R U x).card : ℤ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def good (R : V → V → Prop) [DecidableRel R] (U : Finset V) (x : V) (b t : ℤ) :=
  (wins R U x).filter fun y =>
    b-1 ≤ ((wins R U y).card : ℤ) ∧ t ≤ ((wins R (wins (flip R) U x) y).card : ℤ)

variable {R : V → V → Prop} [DecidableRel R] {U A B : Finset V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem arcs_flip : arcs (flip R) A B = arcs R B A := by
  have expand (D : V → V → Prop) [DecidableRel D] (P Q : Finset V) :
      arcs D P Q = ∑ i ∈ P, ∑ j ∈ Q, if D i j then (1 : ℤ) else 0 := by
    simp [arcs,wins]
  rw [expand,expand,sum_comm]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.internal (tour : Tournament R U) :
    2*arcs R U U = (U.card : ℤ)*((U.card : ℤ)-1) := by
  have h : ∀ i ∈ U, ((wins R U i).card : ℤ) + ((wins (flip R) U i).card : ℤ) =
      (U.card : ℤ)-1 := by
    intro i hi
    have := tour.degrees hi
    omega
  have total := sum_congr (s₁:=U) (s₂:=U) rfl h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at total
  change arcs R U U + arcs (flip R) U U = _ at total
  rw [arcs_flip] at total
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem win_disjoint_add {D : Finset V} (hB : B ⊆ U) (hD : D ⊆ U)
    (sep : Disjoint B D) (x : V) :
    ((wins R B x).card : ℤ) + ((wins R D x).card : ℤ) ≤ ((wins R U x).card : ℤ) := by
  classical
  have ds : Disjoint (wins R B x) (wins R D x) :=
    sep.mono (filter_subset _ _) (filter_subset _ _)
  have incl : wins R B x ∪ wins R D x ⊆ wins R U x := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_filter.mpr ⟨hB (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨hD (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have n := card_le_card incl
  rw [card_union_of_disjoint ds] at n
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.allowance (tour : Tournament R U) (ha : A ⊆ U) (hb : B ⊆ U)
    (sep : Disjoint A B) (allow : V → ℤ) (d : ℤ)
    (cap : ∀ y ∈ A, allow y < ((wins R B y).card : ℤ) →
      ((wins R U y).card : ℤ) ≤ allow y + d-1) :
    2*arcs R A B ≤ 2*(∑ y ∈ A, allow y) + d^2 := by
  classical
  let D := A.filter fun y => allow y < ((wins R B y).card : ℤ)
  have hd : D ⊆ A := filter_subset _ _
  have hu := hd.trans ha
  have each : ∀ y ∈ A, ((wins R B y).card : ℤ) ≤
      allow y + (if y ∈ D then d-1-((wins R D y).card : ℤ) else 0) := by
    intro y hy
    split
    · rename_i h
      have c := cap y hy (mem_filter.mp h).2
      have := win_disjoint_add (R:=R) hb hu (sep.symm.mono_right hd) y
      omega
    · rename_i h
      have bad : ¬allow y < ((wins R B y).card : ℤ) :=
        fun e => h (mem_filter.mpr ⟨hy,e⟩)
      omega
  have h := sum_le_sum each
  have filt : A.filter (fun y => y ∈ D) = D := by
    ext y
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun e => hd e
  rw [sum_add_distrib,←sum_filter,filt,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  change arcs R A B ≤ (∑ y ∈ A, allow y) + ((D.card : ℤ)*(d-1)-arcs R D D) at h
  have e := (tour.restrict hu).internal
  have q := sq_nonneg (d-(D.card : ℤ))
  have l : (0 : ℤ) ≤ D.card := by omega
  linarith only [h,e,q,l]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.split_wins (tour : Tournament R U) {x : V} (hx : x ∈ U) :
    Disjoint (wins R U x) (wins (flip R) U x) ∧
    (∀ y ∈ wins (flip R) U x, ((wins (flip R) U y).card : ℤ) =
      ((wins (flip R) (wins R U x) y).card : ℤ) +
      ((wins (flip R) (wins (flip R) U x) y).card : ℤ)) := by
  classical
  have sep : Disjoint (wins R U x) (wins (flip R) U x) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have ne : x ≠ y := by rintro rfl; exact tour.irrefl hx b
    exact (tour.arc hx a ne).mp b (mem_filter.mp h).2
  refine ⟨sep, ?_⟩
  intro y hy
  have hds : Disjoint (wins (flip R) (wins R U x) y)
      (wins (flip R) (wins (flip R) U x) y) :=
    sep.mono (filter_subset _ _) (filter_subset _ _)
  have whole : wins (flip R) U y = wins (flip R) (wins R U x) y ∪
      wins (flip R) (wins (flip R) U x) y := by
    ext z
    simp only [wins,mem_filter,mem_union,flip]
    by_cases hz : z ∈ U
    · by_cases e : x=z
      · subst z
        have hn : ¬ R x y := by
          intro h
          exact disjoint_left.mp sep (mem_filter.mpr ⟨(mem_filter.mp hy).1,h⟩) hy
        simp [hn]
      · rw [tour.arc hx hz e]
        tauto
    · simp [hz]
  rw [whole, card_union_of_disjoint hds]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sum_on_subset [DecidableEq V] (h : B ⊆ A) (d : ℤ) :
    (∑ y ∈ A, if y ∈ B then d else 0) = (B.card : ℤ)*d := by
  have eq : A.filter (fun y => y ∈ B) = B := by
    ext y
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun e => h e
  rw [←sum_filter,eq,sum_const,nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.count_lower (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N u H : ℤ} (size : (U.card : ℤ) = 2*N)
    (top : ((wins R U x).card : ℤ) = N+u) (pos : 0 ≤ u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u)
    (num : ((high R U N).card : ℤ) ≤ H) :
    (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤
      2 * arcs R (wins R U x) (wins (flip R) U x) := by
  classical
  let A := wins R U x
  let B := wins (flip R) U x
  let T := B ∩ high R U N
  have sub : B ⊆ U := filter_subset _ _
  have r : (B.card : ℤ) = N-1-u := by
    have := tour.degrees hx
    dsimp [B]
    omega
  have hd := (tour.split_wins hx).2
  have each : ∀ y ∈ B, N - (if y ∈ T then u+1 else 0) ≤
      ((wins (flip R) A y).card : ℤ) + ((wins (flip R) B y).card : ℤ) := by
    intro y hy
    have := tour.degrees (sub hy)
    have hm := mx y (sub hy)
    change _ ≤ ((wins (flip R) (wins R U x) y).card : ℤ) +
        ((wins (flip R) (wins (flip R) U x) y).card : ℤ)
    rw [←hd y hy]
    split
    · omega
    · rename_i e
      have hi : ¬N ≤ ((wins R U y).card : ℤ) :=
        fun n => e (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨sub hy,n⟩⟩)
      omega
  have tot := sum_le_sum each
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_on_subset (show T ⊆ B from inter_subset_left),
    sum_add_distrib] at tot
  change (B.card : ℤ)*N - (T.card : ℤ)*(u+1) ≤ arcs (flip R) B A + arcs (flip R) B B at tot
  have inn := (tour.restrict sub).internal
  rw [arcs_flip,arcs_flip,r] at tot
  rw [r] at inn
  have hnum : (T.card : ℤ) ≤ H := by
    have := card_le_card (show T ⊆ high R U N from inter_subset_right)
    omega
  have mul := mul_le_mul_of_nonneg_right hnum (by omega : 0 ≤ u+1)
  change _ ≤ 2*arcs R A B
  linarith only [tot,inn,mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.count_upper (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {z b t f g : ℤ} (top : ((wins R U x).card : ℤ) = z)
    (small : f ≤ b) (pos : 0 ≤ b)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+t)
    (num : ((good R U x b t).card : ℤ) ≤ g) :
    2 * arcs R (wins R U x) (wins (flip R) U x) ≤ 2*z*t + 2*g*b + (b-t)^2 := by
  classical
  let A := wins R U x
  let B := wins (flip R) U x
  let G := good R U x b t
  have sub : G ⊆ A := filter_subset _ _
  let allow := fun y => t + if y ∈ G then b else 0
  have cap : ∀ y ∈ A, allow y < ((wins R B y).card : ℤ) →
      ((wins R U y).card : ℤ) ≤ allow y + (b-t)-1 := by
    intro y hy e
    by_cases h : y ∈ G
    · simp only [allow,if_pos h] at *
      have d := direct y hy
      dsimp [B] at e
      omega
    · simp only [allow,if_neg h] at *
      have weak : ¬(b-1 ≤ ((wins R U y).card : ℤ) ∧ t ≤ ((wins R B y).card : ℤ)) :=
        fun n => h (mem_filter.mpr ⟨hy,n⟩)
      omega
  have result := tour.allowance (filter_subset _ _) (filter_subset _ _)
    (tour.split_wins hx).1 allow (b-t) cap
  have eq : (∑ y ∈ A, allow y) = z*t+(G.card : ℤ)*b := by
    dsimp [allow]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub]
    dsimp [A]
    rw [top]
  change 2 * arcs R A B ≤ 2*(∑ y ∈ A, allow y)+(b-t)^2 at result
  rw [eq] at result
  change 2 * arcs R A B ≤ _
  have mul := mul_le_mul_of_nonneg_right num pos
  dsimp [G] at result
  linarith only [result,mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.counts (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N u H b t f g : ℤ} (size : (U.card : ℤ) = 2*N)
    (top : ((wins R U x).card : ℤ) = N+u) (pos : 0 ≤ u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u)
    (num : ((high R U N).card : ℤ) ≤ H)
    (small : f ≤ b) (nn : 0 ≤ b)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+t)
    (bound : ((good R U x b t).card : ℤ) ≤ g) :
    let E := arcs R (wins R U x) (wins (flip R) U x)
    (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤ 2*E ∧
      2*E ≤ 2*(N+u)*t+2*g*b+(b-t)^2 :=
  ⟨tour.count_lower hx size top pos mx num, tour.count_upper hx top small nn direct bound⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Tournament.endgame (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N M b s i f u P Q J h a d pa pd : ℤ}
    (host : (U.card : ℤ) = 2*N) (maxAt : ((wins R U x).card : ℤ) = N+u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (num : 0 ≤ h) (inc : b+s+1+h=a) (tot : d+a=N)
    (inq : pa ≤ max (Q-h) h) (out : pd ≤ d)
    (sweep : N+1 < b+s+1+pa+pd) (leaves : Q+1 ≤ J)
    (noShort : ((high R U N).card : ℤ) < 2*(a-J))
    (descent : Q < M → 2*a < ((high R U N).card : ℤ))
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+(M-s-2-u))
    (bound : ((good R U x b (M-s-2-u)).card : ℤ) ≤ 2*(b-P)-3) :
    False := by
  have hgood := tour.counts hx host maxAt top mx (le_refl _) (by omega : f ≤ b)
    (by omega : 0 ≤ b) direct (le_refl _)
  exact SumnerEnd.all N M b s i f u P Q J _ h a d pa pd _ _
    size order small side dir nonneg quota num inc tot inq out sweep leaves noShort
    descent count top fail bound hgood.1 hgood.2

end SumnerCut
end
