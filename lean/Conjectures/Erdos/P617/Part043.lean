import Mathlib
import Conjectures.Erdos.P617.Part042
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Sun
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def wave0LRRLRRLRPage2 : Page :=
  ⟨⟨0x13e27,0,0xa75,0xe6d,0,0x6bbb,0x94f⟩,Move.read,
  (Bits.readTree 6 0x4348c350000000c3500000005898618e800000618e80000024a00000019de186a000000186a00000000086013d62501130155cc59c4000000878861a800000061a80000002d20000002f90186a000000186a0000000008600f424501380124f85ce40000013c685eb0461a805eb04000003a20000007d0515e0a186a015e0a0029e0f94000002807c534fc61a80534fc059400021801e849404e00249f164a00000056e90a8428c3500a8428134984dc000000c338149d2186a0149d203698000870055735ada000001991429e0430d4029e040870616c400000360f43df541b1b83df5409a2c0021c010c8d7128000006e828514080c5a851408000006a0000000e372092940155b0929400000000870036ee5013a003d09502a000493e5e44000001d872104000300610400000001f68000003cd901c51005dd41c510000000021c00aae56324000003ebb01b8140507018c900000027f40000040ef42c13800824196580000000220007a11404f000927d6eb800000438482354403f8014274000003ac00000045aa819004068700e468000000022000493d613a00000248000827c04f460449a0000010a90000012c9f027260289f00ac6000000008900061a5013e000c35502a600186a505740030d4509a60061a850bbc00c3505)⟩

def wave0LRRLRRLRList : ℕ → Page :=
  Bits.lookupD (wave0LRRLRRLRPage2)
    [wave0LRRLRRLRPage0,
     wave0LRRLRRLRPage1]

def wave0LRRLRRLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0048446000100d07f4)

theorem wave0LRRLRRLR : Covers ![(0xde2,0x1047),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] :=
  cover wave0LRRLRRLRList wave0LRRLRRLRTree _ (by decide +kernel)

theorem wave0LRRLRRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] 0 0xde2 = ![(0xb7d,0xde2),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] 0 0xde2 = ![(0xde2,0x1047),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLRRLR


def wave0LRRLRRRPage0 : Page :=
  ⟨⟨0x1395d,0,0x2189,0x60d,0,0xb83d,0x98f⟩,Move.read,
  (Bits.readTree 6 0x6300000013500c350000000c3500000006e4000001043861a800000061a8000000002140493e162c0000005f52186a000000186a0000000ff80000051538b2e78c3500b2e780b970004280493e2c44000001936e2bdaa284062bdaa0779010c8000007358864f280000064f28000007d8000003d8ac298d800000298d8000000021400f425404dc0124f97c0000002088c104c800000104c8000001c1000001124105da90000005da9000000008500249f5a200000129a1081850000004d00000000b200000255780975a00000057bc0000012d6d0275d0000000e8b000000006500061a50114000c35501c400186a503260030d45053b0061a85069e00c3505)⟩

def wave0LRRLRRRList : ℕ → Page := fun _ => wave0LRRLRRRPage0

def wave0LRRLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRRLRRR : Covers ![(0xb7d,0x1047),(0x27c47,0x300a7),(0x2134,0x2710),(0xb2b6,0xee48)] :=
  cover wave0LRRLRRRList wave0LRRLRRRTree _ (by decide +kernel)

theorem wave0LRRLRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x2134,0x2710),(0xb2b6,0xee48)] := by
  refine Covers.join 1 0x27c47 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x2134,0x2710),(0xb2b6,0xee48)] 1 0x27c47 = ![(0xb7d,0x1047),(0x1f7e8,0x27c47),(0x2134,0x2710),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x2134,0x2710),(0xb2b6,0xee48)] 1 0x27c47 = ![(0xb7d,0x1047),(0x27c47,0x300a7),(0x2134,0x2710),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLRRR

theorem wave0LRRLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0xb2b6,0xee48)] := by
  refine Covers.join 2 0x2134 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0xb2b6,0xee48)] 2 0x2134 = ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2134),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0xb2b6,0xee48)] 2 0x2134 = ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x2134,0x2710),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLRR

theorem wave0LRRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0x7724,0xee48)] := by
  refine Covers.join 3 0xb2b6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0x7724,0xee48)] 3 0xb2b6 = ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0x7724,0xb2b6)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0x7724,0xee48)] 3 0xb2b6 = ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0xb2b6,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLR


def wave0LRRRPage0 : Page :=
  ⟨⟨0x13f62,0,0,292,0x329d,0xf55b,0x770⟩,Move.read,
  (Bits.readTree 5 0x876461a800000061a80000002b4000000901030d400000030d40000000010a0249f0b730000009660165f6186a0165f6000000f900000066f00821e800000821e8000007d00000039388385a800000385a8049e0002140124f9614fc11f0a0000011f0a000001c6000001137f070330000007033000000008500249f5cb00000092e7820fd0000001fdc8000007e0000013b4a04cff0000001fd40000000083000c355013400186a502760030d4503d80061a85048900c3505)⟩

def wave0LRRRList : ℕ → Page := fun _ => wave0LRRRPage0

def wave0LRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRRR : Covers ![(0xb7d,0x1047),(0x300a7,0x40966),(0x1b58,0x2710),(0x7724,0xee48)] :=
  cover wave0LRRRList wave0LRRRTree _ (by decide +kernel)

theorem wave0LRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0x1b58,0x2710),(0x7724,0xee48)] := by
  refine Covers.join 1 0x300a7 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0x1b58,0x2710),(0x7724,0xee48)] 1 0x300a7 = ![(0xb7d,0x1047),(0x1f7e8,0x300a7),(0x1b58,0x2710),(0x7724,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0x1b58,0x2710),(0x7724,0xee48)] 1 0x300a7 = ![(0xb7d,0x1047),(0x300a7,0x40966),(0x1b58,0x2710),(0x7724,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRR

theorem wave0LR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0x7724,0xee48)] := by
  refine Covers.join 2 0x1b58 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0x7724,0xee48)] 2 0x1b58 = ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x1b58),(0x7724,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0x7724,0xee48)] 2 0x1b58 = ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0x1b58,0x2710),(0x7724,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRR

theorem wave0L : Covers ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0,0xee48)] := by
  refine Covers.join 3 0x7724 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0,0xee48)] 3 0x7724 = ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0,0x7724)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0,0xee48)] 3 0x7724 = ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0x7724,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RPage0 : Page :=
  ⟨⟨0x135ed,25,0,0x12aa,0x5085,0xb428,0xed0⟩,Move.read,
  (Bits.readTree 6 0x10d2000ca0307dc00994307dc0000012e0c350012aa8c350000000c350000000004300927c2c002836210d3a2b818002622b798000001918c35006f41079ed00000079ed013df86c430d40238a613edc0000013edc0b2fc122061a804c9f00dfd4000000dfd4000003198c35009e32012df0000001013800000522186a015011014f90000000a0b000000008700061a5013a000c35501ed00186a5029f0030d4503510061a85040300c3505)⟩

def wave0RList : ℕ → Page := fun _ => wave0RPage0

def wave0RTree : Tree 4 :=
  (.leaf 0)

theorem wave0R : Covers ![(0xb7d,0x1047),(0x40966,0x61ae4),(0xfa0,0x2710),(0,0xee48)] :=
  cover wave0RList wave0RTree _ (by decide +kernel)

theorem wave0 : Covers ![(0xb7d,0x1047),(0x1f7e8,0x61ae4),(0xfa0,0x2710),(0,0xee48)] := by
  refine Covers.join 1 0x40966 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x61ae4),(0xfa0,0x2710),(0,0xee48)] 1 0x40966 = ![(0xb7d,0x1047),(0x1f7e8,0x40966),(0xfa0,0x2710),(0,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x61ae4),(0xfa0,0x2710),(0,0xee48)] 1 0x40966 = ![(0xb7d,0x1047),(0x40966,0x61ae4),(0xfa0,0x2710),(0,0xee48)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R



lemma reach {d a z T : ℝ} (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) (la : 1.29 ≤ a) (ua : a ≤ 4.001)
    (lz : 0.04 ≤ z) (uz : z ≤ 0.1) (nt : 0 ≤ T) (ut : T ≤ 0.61) : Ready d a z T := by
  apply wave0 ![d,a,z,T]
  intro i
  fin_cases i <;> norm_num <;> constructor <;> linarith

end Bay.Sun
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Bay.Slate
open Strong Sample Infer Boost Coast Soft Track Arcs
open Fold (ask)

variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}


def spend (δ z T : ℝ) := 0.34*z*z+1.15*δ*z-1.1*δ*δ*(14*z-49*z*z)+0.41*δ*T*T+
   (0.41-0.475*T-0.32*z)*ask δ z T*T
def ceilingCost (b : ℕ) (δ z T Q : ℝ) := if b=2 then z*spend δ z T else levy b δ z Q

namespace Board
variable (s : Board δ H m T z Q b)
include s

lemma sf : 0 ≤ spend δ z T := by
  have a : 0 ≤ 1.15-1.1*14*δ := by linarith only [s.ud]
  have g : 0 ≤ 0.41-0.475*T-0.32*z := by linarith only [s.bound,s.ut]
  unfold spend
  have d := s.pd
  have p := s.pz
  have h := s.nt
  linarith only [mul_nonneg (mul_nonneg d.le p.le) a, mul_nonneg (mul_nonneg g s.pos.le) h,
    mul_nonneg d.le (sq_nonneg T),sq_nonneg (δ*z),sq_nonneg z]

lemma major : Rose.loss δ z T (ask δ z T) ≤ z*spend δ z T := by
  unfold Rose.loss Bits.Lotus.base Bits.Lotus.rent spend
  apply mul_le_mul_of_nonneg_left _ s.pz.le
  linarith only [mul_nonneg (sq_nonneg δ) (sq_nonneg (1-7*z))]

lemma over_nn : 0 ≤ ceilingCost b δ z T Q := by
  unfold ceilingCost
  split
  · exact mul_nonneg s.pz.le s.sf
  · exact s.nl

lemma low_spend :
    Meadow.expense δ z T ≤ z*spend δ z T := by
  refine le_trans ?_ s.major
  unfold Meadow.expense Rose.loss Bits.Lotus.base Bits.Lotus.rent
  apply mul_le_mul_of_nonneg_left _ s.pz.le
  have g : 0 ≤ 0.41-0.475*T-0.32*z := by linarith only [s.bound,s.ut]
  have k : Meadow.fee δ z T ≤ ask δ z T := s.below
  linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg g s.nt)]

end Board

def Last (δ z T : ℝ) :=
  ∀ a, 1.1 ≤ a → a ≤ 4.001 → 0.04 < z →
    ∃ s b m M Y w v, Table δ z (z*a) 0 T (Bog.fee δ z T) 0
      (δ*((2.09+T)*(2.09+T)-2.09)) (δ*((2.09+T)*(2.09+T)-2.09)-2*z)
        (Meadow.expense δ z T) s b m M Y w v

def Route (δ z T Q H : ℝ) :=
  ∀ a, 1.38 ≤ a → a ≤ 4.001 → 0.04 < z →
    ∃ H₀, H ≤ H₀ ∧ ∃ s b m M Y w v, Table δ z (z*a) (Haven.reach δ z) T
      (Haven.fee δ T Q) (Haven.rate δ z T) Q H₀ (loss δ z Q) s b m M Y w v

lemma ask_for (s : Board δ H m T z Q b) (h : b ≠ 2 → Route δ z T Q H)
    (last : b = 2 → Last δ z T) (base : Iris.Bound G X w l δ)
    (cp : Cap G X b)
    (r : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T E P J H D)
    (var : variance Y w t ≤ δ) (eq : γ = fare b δ z T Q (k/z)) (fn : ν = factor b δ z T) :
    (k ≤ 1.35*z ∧ z ≤ D.total+ask δ z T*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+z*spend δ z T) ∨
    z ≤ D.total+ceiling b δ z T Q*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+ceilingCost b δ z T Q := by
  obtain ⟨eg,_,at0,at1⟩ := s.prices (k/z)
  rw [← eq] at eg at0 at1
  have pk := r.powerful (s.strong.trans
    (mul_le_mul_of_nonneg_left eg (sub_nonneg.mpr s.sd.le))) s.sd
  have nk := mul_nonneg r.nν r.nJ
  have ek := div_mul_cancel₀ k s.pz.ne'
  have deal : 1-δ+variance Y w t ≤ 1 := by linarith only [var]
  have bud : ask δ z T*E+0.24999*k < z := by
    linarith only [r.budget,r.nP,nk,mul_le_mul_of_nonneg_right eg r.nE]
  rcases le_total (k/z) 1.1 with lo|hi
  · rw [at0 (.inl (by linarith))] at r
    have w₀ := r.survey.pos.mono r.survey.sub
    have u := base.lower r.survey.sub r.survey.cl (part_sub ..)
      (main_pos w₀ t).nn (fun j hj => main_le r.survey.cut w₀.nn (part_sub _ _ hj))
    rw [r.survey.mass,r.len] at u
    have extra : δ+(1-k/z)*z ≤ E := by linarith only [r.edge,u,ek]
    have f : Rose.Frame δ z (ask δ z T) c k (k/z) T E (P+ν*J) (variance Y w t) :=
      ⟨s.ld,s.ud,s.pz,s.bound,r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,add_nonneg r.nP nk,s.room,lo,s.cone,by linarith only [s.cap,s.base],
        s.trend,extra,by
          by_cases two : b = 2
          · exact .inr (s.last_slope two)
          · exact .inl (by linarith only [s.many two,s.cap]),
        s.price_cap,deal,bud⟩
    obtain ⟨_,_,x⟩ := f.low (step b δ z) J
    have j := Shell.apply_claim r pk x
    rw [paid_eq] at j
    exact Or.inl ⟨by linarith only [(div_le_iff₀ s.pz).mp lo,s.pz],
      le_trans (by simpa only [add_assoc,zero_mul,zero_add] using j) (add_le_add_right s.major _)⟩
  rcases le_or_gt z 0.04 with small|big
  · rw [at0 (.inr (.inr small))] at r
    have f : Fold.Poppy.Frame δ z (ask δ z T) c k (k/z) T E P (variance Y w t) :=
      ⟨s.ld,s.ud,s.pz,by linarith only [small],r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,r.nP,s.sprout small,deal,bud⟩
    obtain ⟨_,x⟩ := f.near (H:=H) (e:=step b δ z) hi small r.nν (le_refl 0) r.nJ
    exfalso
    linarith only [r.bad,r.apply_claim pk x]
  have uc : c ≤ 1 := by linarith only [r.edge,(le_div_iff₀ s.pz).mp hi,s.pz]
  have ua : k/z ≤ 4.001 := (div_le_iff₀ s.pz).mpr (by
    linarith only [r.budget,r.nP,nk,mul_nonneg r.nγ r.nE,s.pz])
  have uk : k ≤ 1 := by linarith only [(div_le_iff₀ s.pz).mp ua,s.bound]
  have zz : z*(k/z)=k := mul_div_cancel₀ _ s.pz.ne'
  have cheap (R H₀ L : ℝ) (bnd : H+m*z ≤ R) (low : H ≤ H₀)
      (tr : ∃ s b₀ m₀ M Y w v, Table δ z (z*(k/z)) (step b δ z) T
        (Bog.fee δ z T) ν R H₀ L s b₀ m₀ M Y w v) :
      z ≤ D.total+γ*D.defect Y w l+ν*D.margin Y w (surplus G X w z)+L := by
    obtain ⟨_,_,_,_,_,_,_,tab⟩ := tr
    rw [zz] at tab
    have le := s.below.trans eg
    have st : Stage δ z k (step b δ z) T (Bog.fee δ z T) ν R H₀
        c E J (P+(γ-Bog.fee δ z T)*E) (variance Y w t) H m :=
      ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,by
        have d := s.pd
        have n := s.nt
        have a := s.pz
        unfold Bog.fee
        positivity,
        r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,add_nonneg r.nP (mul_nonneg (sub_nonneg.mpr le) r.nE),
        by linarith only [r.budget],deal,bnd,low⟩
    have y := raise_cost le r.nE pk.le (st.deliver tab)
    have u := Boost.apply_charge r cp s.bm pk y
    rw [paid_eq] at u
    simpa only [add_assoc,zero_mul,zero_add] using u
  by_cases t₂ : b = 2
  · have l := s.last t₂
    right
    rw [ceilingCost,ite_eq_left t₂,ceiling,ite_eq_left (Or.inl t₂),← at0 (.inr (.inl t₂))]
    apply le_trans _ (add_le_add_right s.low_spend _)
    apply cheap (δ*((2.09+T)*(2.09+T)-2.09)) (δ*((2.09+T)*(2.09+T)-2.09)-2*z)
    · linarith only [s.eq,l]
    · linarith only [s.eq,l,mul_le_mul_of_nonneg_right s.hm s.pz.le]
    rw [fn,factor,step,ite_eq_left t₂,ite_eq_left t₂]
    exact last t₂ _ hi ua big
  rcases le_total (k/z) 1.29 with mid|m₁
  · left
    refine ⟨by linarith only [(div_le_iff₀ s.pz).mp mid,s.pz],?_⟩
    rw [← at0 (.inl mid)]
    apply le_trans _ (add_le_add_right s.low_spend _)
    apply cheap (Meadow.height T) (Meadow.short z T)
    · unfold Meadow.height
      exact s.eq.le.trans s.cap
    · exact s.mid t₂
    rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
    exact Meadow.reach s.ld s.ud hi mid (by linarith only [big]) s.bound s.nt s.ut
  rcases le_total (k/z) 1.38 with mid|high
  · exfalso
    have j : z ≤ D.total+γ*D.defect Y w l+ν*D.margin Y w (surplus G X w z)+0 := by
      apply cheap (Wheel.height T) (Wheel.short δ z T)
      · unfold Wheel.height
        exact s.eq.le.trans s.cap
      · exact s.turn t₂ big.le
      rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
      exact Wheel.reach s.ld s.ud m₁ mid big.le s.bound s.nt (s.half_top t₂ big.le)
    have bad := r.bad
    rw [paid_eq] at bad
    linarith only [bad,j]
  obtain ⟨H₀,low,_,_,_,_,_,_,_,tab⟩ := h t₂ _ high ua big
  have f : γ = Haven.fee δ T Q := at1 high t₂ big
  have no : ¬ (b = 2 ∨ z ≤ 0.04) := by simp [t₂,not_le.mpr big]
  have st : Stage δ z k (step b δ z) T γ ν Q H₀ c E J P (variance Y w t) H m :=
    ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,s.pos.trans_le eg,r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,r.nP,
      r.budget.le,deal,s.eq.le,low⟩
  have u : step b δ z = Haven.reach δ z := ite_eq_right t₂
  have p : ν = Haven.rate δ z T := fn.trans (ite_eq_right t₂)
  rw [zz,← u,← f,← p] at tab
  have x := Boost.apply_charge r cp s.bm pk (st.deliver tab)
  rw [paid_eq] at x
  right
  rw [ceilingCost,ite_eq_right t₂,ceiling,levy,ite_eq_right no,ite_eq_right no,← f]
  simpa [add_assoc] using x

def schedule (G : Web V) (X Y : Finset V) (w l : V → ℝ) (b : ℕ) (δ z T Q : ℝ) (t : V → ℝ) :=
  Track.price G X Y w l z (fare b δ z T Q (active Y w t/z)) (factor b δ z T) 0 t

lemma schedule_cont (G : Web V) (X Y : Finset V) (w l : V → ℝ) (b : ℕ) (δ z T Q : ℝ) :
    Continuous (schedule G X Y w l b δ z T Q) := by
  unfold schedule Track.price
  simp only [zero_mul,add_zero,fare,dial,active,rem]
  fun_prop


def limit (b : ℕ) (δ z T Q d : ℝ) :=
  if d = 1 then ask δ z T else ceiling b δ z T Q

structure Deal (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (b : ℕ) (δ z T Q d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+limit b δ z T Q d*D.defect Y w l+
    factor b δ z T*D.margin Y w (surplus G X w z)+(if d = 1 then z*spend δ z T else ceilingCost b δ z T Q)

lemma free [Fintype V] (nl : 0 ≤ ceilingCost b δ z T Q) (r : D.Pattern G Y C w δ) (sm : D.total ≤ z)
    (cost : z ≤ D.total+ceiling b δ z T Q*D.defect Y w l+
      factor b δ z T*D.margin Y w (surplus G X w z)) :
    Deal D G X Y w l b δ z T Q 0 := by
  refine ⟨r.toValid,Or.inl rfl,sm,?_,by simpa [limit] using cost.trans (le_add_of_nonneg_right nl)⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.residual)
  unfold speed
  linarith only [a,Savings.half r]

lemma offer [Fintype V] {b : ℕ} (h : WeightSys G X w l δ b) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+step b δ z))
    (s : Board δ (∑ i ∈ X,w i*surplus G X w z i) m T z Q b)
    (ht : b ≠ 2 → Route δ z T Q (∑ i ∈ X,w i*surplus G X w z i))
    (last : b = 2 → Last δ z T) (base : Iris.Bound G X w l δ)
    (r : Chart G Y w (schedule G X Y w l b δ z T Q t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Deal D' G X Y w l b δ z T Q d := by
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  let γ := fare b δ z T Q (k/z)
  let ν := factor b δ z T
  have ng : 0 ≤ γ := (s.pos).le.trans (s.prices _).1
  have ug : γ ≤ ceiling b δ z T Q := (s.prices _).2.1
  have nv : 0 ≤ ν := s.nv
  have pw := h.pos.mono sub
  have nn : Nonneg Y (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  unfold schedule at r
  rw [active_eq r.cut] at r
  rcases le_total z D.total with u|u
  · obtain ⟨E,p,q,_⟩ := r.pat.thin s.sd.le s.pz u
    exact ⟨E,0,free s.over_nn p q.le (by
      linarith only [q,mul_nonneg (ng.trans ug) (p.defect_nn fun i hi => h.len _ (sub hi)),
        mul_nonneg nv (p.margin_nn nn)])⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ ν 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,free s.over_nn r.pat u (by
      linarith only [ok,mul_le_mul_of_nonneg_right ug (r.pat.defect_nn fun i hi => h.len _ (sub hi))])⟩
  have y : Survey G X Y w l t δ c k (1+step b δ z) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,s.pd.le,s.sd.le⟩
  have pr : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,j,s.pz.le,ng,nv,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  rcases ask_for s ht last base h.cap pr var rfl rfl with ⟨sm,paid⟩|paid
  case inr =>
    refine ⟨D,0,r.pat.toValid,Or.inl rfl,u,?_,by simpa [limit] using paid⟩
    have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.pat.residual)
    unfold speed
    linarith only [a,Savings.half r.pat]
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,u,?_,by simpa [limit] using paid⟩
  have e := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat j (by linarith only [s.ud] : δ ≤ 0.06) u
    (by linarith only [s.bound] : z ≤ 0.224) (by linarith only [e,s.pz])
  have en := tight sav (by linarith only [e])
  unfold speed
  linarith only [en,sq_nonneg D.total]


section
open Multiply

variable [Fintype V] {n : ℕ} [NeZero n]

lemma obtain_offer (hs : WeightSys (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+step b δ z))
    (s : Board δ (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z Q b)
    (ht : b ≠ 2 → Route δ z T Q (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i)) (big : 200 ≤ n)
    (last : b = 2 → Last δ z T)
    (base : Iris.Bound (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) b δ z T Q d := by
  have sd : δ < 1 := by linarith only [s.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let L := schedule (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) b δ z T Q
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    have c := sub_nonneg.mpr (hs.len _ (sub' hi))
    have u := sub_nonneg.mpr (mi _ (sub' hi))
    unfold L schedule Track.price
    rw [zero_mul,add_zero]
    exact add_nonneg (mul_nonneg ((s.pos).le.trans (s.prices _).1) c)
      (mul_nonneg (s.nv) u)
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L (schedule_cont ..) pl
    (fun t => uniform_price w l z _ _ 0 t) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide s ht last base r j
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,s.ld,s.bound,mul_le_mul_of_nonneg_left u s.pd.le]))

end



theorem arrange [Fintype W] (h : WeightSys G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z)  
    (v : Deal D G X Y w l b δ z T Q d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d z D.total + 2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  refine ⟨R,e,?_⟩
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,v.gain]


end Bay.Slate
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Bay.Ridge
open Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)





def rich0 (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 262
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const 52
  let a31 := IntWord.const 676
  let a32 := a31.times a27
  let a33 := a30.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 240
  let a35 := a34.minus a32
  let a36 := a35.times a15
  let a37 := a0.times (IntWord.const 0x2540be400)
  let a38 := a37.bump b 240
  let a39 := a38.bump b 12
  let a40 := a36.plus a39
  let a41 := IntWord.const 111
  let a42 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a43 := a41.times a42
  let a44 := a40.bump b 4
  let a45 := a43.times (IntWord.const 0x7d0)
  let a46 := a45.bump b 240
  let a47 := a46.bump b 12
  let a48 := a44.minus a47
  let a49 := a15.times a48
  let a50 := a29.times a49
  let a51 := a15.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 60
  let a53 := a17.minus a52
  let a54 := a6.bump b 240
  let a55 := a54.minus a27
  let a56 := IntWord.const gS
  let a57 := a56.times a3
  let a58 := a6.bump b 12
  let a59 := a58.plus a15
  let a60 := a59.times (IntWord.const 0x186a0)
  let a61 := a60.bump b 60
  let a62 := a61.minus a17
  let a63 := a57.times a62
  let a64 := IntWord.const gB
  let a65 := a64.times a3
  let a66 := a65.times (IntWord.const 0x2540be400)
  let a67 := a66.bump b 60
  let a68 := a67.bump b 12
  let a69 := a63.plus a68
  let a70 := a55.times a69
  let a71 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a72 := a71.bump b 240
  let a73 := a72.bump b 60
  let a74 := a73.bump b 12
  let a75 := a74.minus a70
  let a76 := a53.times a75
  let a77 := a50.times (IntWord.const 1000)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 60
  let a80 := a76.bump b 240
  let a81 := a80.bump b 12
  let a82 := a81.bump b 4
  let a83 := a79.plus a82
  let a84 := a5.plus a9
  let a85 := IntWord.const 0x61a7
  let a86 := a85.times a17
  let a87 := a15.times (IntWord.const 0x2540be400)
  let a88 := a87.bump b 60
  let a89 := a88.minus a86
  let a90 := a84.times a89
  let a91 := a90.times (IntWord.const 0x2540be400)
  let a92 := a91.bump b 240
  let a93 := a92.bump b 240
  let a94 := a93.bump b 60
  let a95 := a94.bump b 12
  let a96 := a95.bump b 12
  let a97 := a96.bump b 4
  let a98 := a83.minus a97
  let a99 := IntWord.const 1
  let a100 := a65.times a99
  let a101 := a57.times (IntWord.const 2)
  let a102 := a101.plus a100
  let a103 := IntWord.const gW
  let a104 := a103.times a3
  let a105 := a104.times a15
  let a106 := a1.times a105
  let a107 := IntWord.const gV
  let a108 := a107.times a3
  let a109 := a106.times a108
  let a110 := a108.times a108
  let a111 := a37.bump b 60
  let a112 := a111.bump b 12
  let a113 := a112.minus a17
  let a114 := a27.times a15
  let a115 := IntWord.const 26
  let a116 := IntWord.const 37
  let a117 := a116.times a15
  let a118 := a115.times (IntWord.const 0x13880)
  let a119 := a118.bump b 12
  let a120 := a119.plus a117
  let a121 := a114.times a120
  let a122 := a113.times (IntWord.const 0x1e8480)
  let a123 := a122.bump b 240
  let a124 := a123.bump b 12
  let a125 := a121.bump b 60
  let a126 := a124.plus a125
  let a127 := a110.times a126
  let a128 := a109.times (IntWord.const 0x2e90edd000)
  let a129 := a128.bump b 240
  let a130 := a129.bump b 60
  let a131 := a130.bump b 12
  let a132 := a131.plus a127
  let a133 := a132.times a62
  let a134 := a104.times a104
  let a135 := a134.times a15
  let a136 := a135.times a49
  let a137 := a133.bump b 4
  let a138 := a136.times (IntWord.const 0x1e8480)
  let a139 := a138.bump b 60
  let a140 := a139.bump b 60
  let a141 := a137.plus a140
  let a142 := a102.times a141
  let a143 := a98.times (IntWord.const 0x5d21dba000)
  let a144 := a142.bump b 240
  let a145 := a143.minus a144
  let a146 := IntWord.const gM
  let a147 := a146.times a3
  let a148 := IntWord.const 41
  let a149 := a148.times (IntWord.const 0x1388)
  let a150 := a149.bump b 4
  let a151 := a150.plus a42
  let a152 := IntWord.const 19
  let a153 := a152.times a49
  let a154 := a151.times (IntWord.const 0x174876e800)
  let a155 := a154.bump b 240
  let a156 := a155.bump b 12
  let a157 := a156.bump b 12
  let a158 := a157.plus a153
  let a159 := a27.times a158
  let a160 := a147.times a159
  let a161 := a160.times a42
  let a162 := a145.bump b 4
  let a163 := a161.times (IntWord.const 0x9502f9000)
  let a164 := a163.bump b 60
  let a165 := a164.bump b 60
  let a166 := a165.bump b 12
  let a167 := a162.minus a166
  let a168 := IntWord.const rX
  let a169 := a168.times a3
  let a170 := a57.times a169
  let a171 := a55.times a62
  let a172 := a171.bump b 1
  let a173 := a11.times (IntWord.const 0x2540be400)
  let a174 := a173.bump b 240
  let a175 := a174.bump b 60
  let a176 := a175.bump b 12
  let a177 := a172.minus a176
  let a178 := a1.times a177
  let a179 := a27.times a17
  let a180 := a55.times (IntWord.const 0x2540be400)
  let a181 := a180.bump b 60
  let a182 := a181.bump b 12
  let a183 := a182.plus a179
  let a184 := a183.times a169
  let a185 := a178.times (IntWord.const 0x186a0)
  let a186 := a184.bump b 1
  let a187 := a185.minus a186
  let a188 := a170.times a187
  let a189 := IntWord.const rY
  let a190 := a189.times a3
  let a191 := a65.times a190
  let a192 := a17.times a99
  let a193 := a55.times (IntWord.const 0x30d40)
  let a194 := a193.bump b 60
  let a195 := a194.bump b 12
  let a196 := a192.bump b 240
  let a197 := a195.minus a196
  let a198 := a197.bump b 1
  let a199 := a11.times (IntWord.const 0x30d40)
  let a200 := a199.bump b 240
  let a201 := a200.bump b 60
  let a202 := a201.bump b 12
  let a203 := a198.minus a202
  let a204 := a191.times a203
  let a205 := a204.times (IntWord.const 0x12a05f200)
  let a206 := a188.plus a205
  let a207 := a1.times a57
  let a208 := a207.times a169
  let a209 := a208.plus a191
  let a210 := a126.bump b 1
  let a211 := a11.times (IntWord.const 0x2e90edd000)
  let a212 := a211.bump b 240
  let a213 := a212.bump b 60
  let a214 := a213.bump b 12
  let a215 := a214.bump b 12
  let a216 := a210.minus a215
  let a217 := a108.times a216
  let a218 := a105.times (IntWord.const 0x2e90edd000)
  let a219 := a218.bump b 240
  let a220 := a219.bump b 60
  let a221 := a220.bump b 12
  let a222 := a221.bump b 1
  let a223 := a222.plus a217
  let a224 := a209.times a223
  let a225 := a206.times (IntWord.const 20)
  let a226 := a225.bump b 12
  let a227 := a226.plus a224
  let a228 := a17.times a227
  let a229 := IntWord.const rI
  let a230 := a229.times a3
  let a231 := a230.times a11
  let a232 := a113.minus a52
  let a233 := a1.times a121
  let a234 := a232.times (IntWord.const 0x1e8480)
  let a235 := a234.bump b 240
  let a236 := a235.bump b 12
  let a237 := a233.bump b 60
  let a238 := a236.plus a237
  let a239 := a238.bump b 1
  let a240 := a239.minus a215
  let a241 := a231.times a240
  let a242 := a228.bump b 1
  let a243 := a241.times (IntWord.const 0x38d7ea4c68000)
  let a244 := a243.bump b 60
  let a245 := a244.bump b 12
  let a246 := a242.plus a245
  let a247 := a167.bump b 1
  let a248 := a247.bump b 1
  let a249 := a246.times (IntWord.const 2)
  let a250 := a249.bump b 240
  let a251 := a250.bump b 4
  let a252 := a251.bump b 4
  let a253 := a248.plus a252
  let a254 := a25.times a253
  let a255 := IntWord.const rP
  let a256 := a255.times a3
  let a257 := a6.minus a256
  let a258 := IntWord.const 0x124f9
  let a259 := IntWord.const rO
  let a260 := a259.times a3
  let a261 := a85.times a260
  let a262 := a258.times (IntWord.const 0x186a0)
  let a263 := a262.plus a261
  let a264 := a257.times a263
  let a265 := a264.times a25
  let a266 := a256.times a21
  let a267 := a266.times (IntWord.const 0x2540be400)
  let a268 := a265.plus a267
  let a269 := a17.times a268
  let a270 := a269.times (IntWord.const 0x8e1bc9bf040000)
  let a271 := a270.bump b 240
  let a272 := a271.bump b 240
  let a273 := a272.bump b 60
  let a274 := a273.bump b 12
  let a275 := a274.bump b 12
  let a276 := a275.bump b 4
  let a277 := a276.bump b 4
  let a278 := a277.bump b 1
  let a279 := a278.bump b 1
  let a280 := a254.minus a279
  IntWord.pass b 720 a280

lemma rich0_ok (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich0 gY rJ rT gS gB gW gV gM rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*((52-676*u 0)*u 2+1-2.22*u 3)))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))))*u 3+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 262
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
  have p32 := p31.mul p27
  have p33 := p30.scale 0x186a0
  have p34 := p33.lift 0
  have p35 := p34.sub p32 (by decide +kernel)
  have p36 := p35.mul p15
  have p37 := p0.scale 0x2540be400
  have p38 := p37.lift 0
  have p39 := p38.lift 2
  have p40 := p36.add p39 (by decide +kernel)
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p42 := hr 3
  have p43 := p41.mul p42
  have p44 := p40.lift 3
  have p45 := p43.scale 0x7d0
  have p46 := p45.lift 0
  have p47 := p46.lift 2
  have p48 := p44.sub p47 (by decide +kernel)
  have p49 := p15.mul p48
  have p50 := p29.mul p49
  have p51 := p15.scale 0x186a0
  have p52 := p51.lift 1
  have p53 := p17.sub p52 (by decide +kernel)
  have p54 := p6.lift 0
  have p55 := p54.sub p27 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p57 := p56.mul p3
  have p58 := p6.lift 2
  have p59 := p58.add p15 (by decide +kernel)
  have p60 := p59.scale 0x186a0
  have p61 := p60.lift 1
  have p62 := p61.sub p17 (by decide +kernel)
  have p63 := p57.mul p62
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p65 := p64.mul p3
  have p66 := p65.scale 0x2540be400
  have p67 := p66.lift 1
  have p68 := p67.lift 2
  have p69 := p63.add p68 (by decide +kernel)
  have p70 := p55.mul p69
  have p71 := p0.scale 0x56bc75e2d63100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.sub p70 (by decide +kernel)
  have p76 := p53.mul p75
  have p77 := p50.scale 1000
  have p78 := p77.lift 1
  have p79 := p78.lift 1
  have p80 := p76.lift 0
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p79.add p82 (by decide +kernel)
  have p84 := p5.add p9 (by decide +kernel)
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p86 := p85.mul p17
  have p87 := p15.scale 0x2540be400
  have p88 := p87.lift 1
  have p89 := p88.sub p86 (by decide +kernel)
  have p90 := p84.mul p89
  have p91 := p90.scale 0x2540be400
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p83.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p100 := p65.mul p99
  have p101 := p57.scale 2
  have p102 := p101.add p100 (by decide +kernel)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p104 := p103.mul p3
  have p105 := p104.mul p15
  have p106 := p1.mul p105
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p108 := p107.mul p3
  have p109 := p106.mul p108
  have p110 := p108.mul p108
  have p111 := p37.lift 1
  have p112 := p111.lift 2
  have p113 := p112.sub p17 (by decide +kernel)
  have p114 := p27.mul p15
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p117 := p116.mul p15
  have p118 := p115.scale 0x13880
  have p119 := p118.lift 2
  have p120 := p119.add p117 (by decide +kernel)
  have p121 := p114.mul p120
  have p122 := p113.scale 0x1e8480
  have p123 := p122.lift 0
  have p124 := p123.lift 2
  have p125 := p121.lift 1
  have p126 := p124.add p125 (by decide +kernel)
  have p127 := p110.mul p126
  have p128 := p109.scale 0x2e90edd000
  have p129 := p128.lift 0
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.add p127 (by decide +kernel)
  have p133 := p132.mul p62
  have p134 := p104.mul p104
  have p135 := p134.mul p15
  have p136 := p135.mul p49
  have p137 := p133.lift 3
  have p138 := p136.scale 0x1e8480
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p137.add p140 (by decide +kernel)
  have p142 := p102.mul p141
  have p143 := p98.scale 0x5d21dba000
  have p144 := p142.lift 0
  have p145 := p143.sub p144 (by decide +kernel)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p147 := p146.mul p3
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p149 := p148.scale 0x1388
  have p150 := p149.lift 3
  have p151 := p150.add p42 (by decide +kernel)
  have p152 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p153 := p152.mul p49
  have p154 := p151.scale 0x174876e800
  have p155 := p154.lift 0
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p157.add p153 (by decide +kernel)
  have p159 := p27.mul p158
  have p160 := p147.mul p159
  have p161 := p160.mul p42
  have p162 := p145.lift 3
  have p163 := p161.scale 0x9502f9000
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p162.sub p166 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p169 := p168.mul p3
  have p170 := p57.mul p169
  have p171 := p55.mul p62
  have p172 := p171.lift 4
  have p173 := p11.scale 0x2540be400
  have p174 := p173.lift 0
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p172.sub p176 (by decide +kernel)
  have p178 := p1.mul p177
  have p179 := p27.mul p17
  have p180 := p55.scale 0x2540be400
  have p181 := p180.lift 1
  have p182 := p181.lift 2
  have p183 := p182.add p179 (by decide +kernel)
  have p184 := p183.mul p169
  have p185 := p178.scale 0x186a0
  have p186 := p184.lift 4
  have p187 := p185.sub p186 (by decide +kernel)
  have p188 := p170.mul p187
  have p189 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p190 := p189.mul p3
  have p191 := p65.mul p190
  have p192 := p17.mul p99
  have p193 := p55.scale 0x30d40
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p192.lift 0
  have p197 := p195.sub p196 (by decide +kernel)
  have p198 := p197.lift 4
  have p199 := p11.scale 0x30d40
  have p200 := p199.lift 0
  have p201 := p200.lift 1
  have p202 := p201.lift 2
  have p203 := p198.sub p202 (by decide +kernel)
  have p204 := p191.mul p203
  have p205 := p204.scale 0x12a05f200
  have p206 := p188.add p205 (by decide +kernel)
  have p207 := p1.mul p57
  have p208 := p207.mul p169
  have p209 := p208.add p191 (by decide +kernel)
  have p210 := p126.lift 4
  have p211 := p11.scale 0x2e90edd000
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p210.sub p215 (by decide +kernel)
  have p217 := p108.mul p216
  have p218 := p105.scale 0x2e90edd000
  have p219 := p218.lift 0
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.lift 4
  have p223 := p222.add p217 (by decide +kernel)
  have p224 := p209.mul p223
  have p225 := p206.scale 20
  have p226 := p225.lift 2
  have p227 := p226.add p224 (by decide +kernel)
  have p228 := p17.mul p227
  have p229 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p230 := p229.mul p3
  have p231 := p230.mul p11
  have p232 := p113.sub p52 (by decide +kernel)
  have p233 := p1.mul p121
  have p234 := p232.scale 0x1e8480
  have p235 := p234.lift 0
  have p236 := p235.lift 2
  have p237 := p233.lift 1
  have p238 := p236.add p237 (by decide +kernel)
  have p239 := p238.lift 4
  have p240 := p239.sub p215 (by decide +kernel)
  have p241 := p231.mul p240
  have p242 := p228.lift 4
  have p243 := p241.scale 0x38d7ea4c68000
  have p244 := p243.lift 1
  have p245 := p244.lift 2
  have p246 := p242.add p245 (by decide +kernel)
  have p247 := p167.lift 4
  have p248 := p247.lift 4
  have p249 := p246.scale 2
  have p250 := p249.lift 0
  have p251 := p250.lift 3
  have p252 := p251.lift 3
  have p253 := p248.add p252 (by decide +kernel)
  have p254 := p25.mul p253
  have p255 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p256 := p255.mul p3
  have p257 := p6.sub p256 (by decide +kernel)
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p259 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p260 := p259.mul p3
  have p261 := p85.mul p260
  have p262 := p258.scale 0x186a0
  have p263 := p262.add p261 (by decide +kernel)
  have p264 := p257.mul p263
  have p265 := p264.mul p25
  have p266 := p256.mul p21
  have p267 := p266.scale 0x2540be400
  have p268 := p265.add p267 (by decide +kernel)
  have p269 := p17.mul p268
  have p270 := p269.scale 0x8e1bc9bf040000
  have p271 := p270.lift 0
  have p272 := p271.lift 0
  have p273 := p272.lift 1
  have p274 := p273.lift 2
  have p275 := p274.lift 2
  have p276 := p275.lift 3
  have p277 := p276.lift 3
  have p278 := p277.lift 4
  have p279 := p278.lift 4
  have p280 := p254.sub p279 (by decide +kernel)
  refine p280.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich1 (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 262
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const 52
  let a31 := IntWord.const 676
  let a32 := a31.times a27
  let a33 := a30.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 240
  let a35 := a34.minus a32
  let a36 := a35.times a15
  let a37 := a0.times (IntWord.const 0x2540be400)
  let a38 := a37.bump b 240
  let a39 := a38.bump b 12
  let a40 := a36.plus a39
  let a41 := IntWord.const 111
  let a42 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a43 := a41.times a42
  let a44 := a40.bump b 4
  let a45 := a43.times (IntWord.const 0x7d0)
  let a46 := a45.bump b 240
  let a47 := a46.bump b 12
  let a48 := a44.minus a47
  let a49 := a15.times a48
  let a50 := a29.times a49
  let a51 := a15.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 60
  let a53 := a17.minus a52
  let a54 := a6.bump b 240
  let a55 := a54.minus a27
  let a56 := IntWord.const gS
  let a57 := a56.times a3
  let a58 := a6.bump b 12
  let a59 := a58.plus a15
  let a60 := a59.times (IntWord.const 0x186a0)
  let a61 := a60.bump b 60
  let a62 := a61.minus a17
  let a63 := a57.times a62
  let a64 := IntWord.const gB
  let a65 := a64.times a3
  let a66 := a65.times (IntWord.const 0x2540be400)
  let a67 := a66.bump b 60
  let a68 := a67.bump b 12
  let a69 := a63.plus a68
  let a70 := a55.times a69
  let a71 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a72 := a71.bump b 240
  let a73 := a72.bump b 60
  let a74 := a73.bump b 12
  let a75 := a74.minus a70
  let a76 := a53.times a75
  let a77 := a50.times (IntWord.const 1000)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 60
  let a80 := a76.bump b 240
  let a81 := a80.bump b 12
  let a82 := a81.bump b 4
  let a83 := a79.plus a82
  let a84 := a5.plus a9
  let a85 := IntWord.const 0x61a7
  let a86 := a85.times a17
  let a87 := a15.times (IntWord.const 0x2540be400)
  let a88 := a87.bump b 60
  let a89 := a88.minus a86
  let a90 := a84.times a89
  let a91 := a90.times (IntWord.const 0x2540be400)
  let a92 := a91.bump b 240
  let a93 := a92.bump b 240
  let a94 := a93.bump b 60
  let a95 := a94.bump b 12
  let a96 := a95.bump b 12
  let a97 := a96.bump b 4
  let a98 := a83.minus a97
  let a99 := IntWord.const 1
  let a100 := a65.times a99
  let a101 := a57.times (IntWord.const 2)
  let a102 := a101.plus a100
  let a103 := IntWord.const gW
  let a104 := a103.times a3
  let a105 := a104.times a15
  let a106 := a1.times a105
  let a107 := IntWord.const gV
  let a108 := a107.times a3
  let a109 := a106.times a108
  let a110 := a108.times a108
  let a111 := a37.bump b 60
  let a112 := a111.bump b 12
  let a113 := a112.minus a17
  let a114 := a27.times a15
  let a115 := IntWord.const 26
  let a116 := IntWord.const 37
  let a117 := a116.times a15
  let a118 := a115.times (IntWord.const 0x13880)
  let a119 := a118.bump b 12
  let a120 := a119.plus a117
  let a121 := a114.times a120
  let a122 := a113.times (IntWord.const 0x1e8480)
  let a123 := a122.bump b 240
  let a124 := a123.bump b 12
  let a125 := a121.bump b 60
  let a126 := a124.plus a125
  let a127 := a110.times a126
  let a128 := a109.times (IntWord.const 0x2e90edd000)
  let a129 := a128.bump b 240
  let a130 := a129.bump b 60
  let a131 := a130.bump b 12
  let a132 := a131.plus a127
  let a133 := a132.times a62
  let a134 := a104.times a104
  let a135 := a134.times a15
  let a136 := a135.times a49
  let a137 := a133.bump b 4
  let a138 := a136.times (IntWord.const 0x1e8480)
  let a139 := a138.bump b 60
  let a140 := a139.bump b 60
  let a141 := a137.plus a140
  let a142 := a102.times a141
  let a143 := a98.times (IntWord.const 0x5d21dba000)
  let a144 := a142.bump b 240
  let a145 := a143.minus a144
  let a146 := IntWord.const gM
  let a147 := a146.times a3
  let a148 := IntWord.const 41
  let a149 := a148.times (IntWord.const 0x1388)
  let a150 := a149.bump b 4
  let a151 := a150.plus a42
  let a152 := IntWord.const 19
  let a153 := a152.times a49
  let a154 := a151.times (IntWord.const 0x174876e800)
  let a155 := a154.bump b 240
  let a156 := a155.bump b 12
  let a157 := a156.bump b 12
  let a158 := a157.plus a153
  let a159 := a27.times a158
  let a160 := a147.times a159
  let a161 := a160.times a42
  let a162 := a145.bump b 4
  let a163 := a161.times (IntWord.const 0x9502f9000)
  let a164 := a163.bump b 60
  let a165 := a164.bump b 60
  let a166 := a165.bump b 12
  let a167 := a162.minus a166
  let a168 := IntWord.const rX
  let a169 := a168.times a3
  let a170 := a57.times a169
  let a171 := a55.times a62
  let a172 := a171.bump b 1
  let a173 := a11.times (IntWord.const 0x2540be400)
  let a174 := a173.bump b 240
  let a175 := a174.bump b 60
  let a176 := a175.bump b 12
  let a177 := a172.minus a176
  let a178 := a1.times a177
  let a179 := a27.times a17
  let a180 := a55.times (IntWord.const 0x2540be400)
  let a181 := a180.bump b 60
  let a182 := a181.bump b 12
  let a183 := a182.plus a179
  let a184 := a183.times a169
  let a185 := a178.times (IntWord.const 0x186a0)
  let a186 := a184.bump b 1
  let a187 := a185.minus a186
  let a188 := a170.times a187
  let a189 := IntWord.const rY
  let a190 := a189.times a3
  let a191 := a65.times a190
  let a192 := a17.times a99
  let a193 := a55.times (IntWord.const 0x30d40)
  let a194 := a193.bump b 60
  let a195 := a194.bump b 12
  let a196 := a192.bump b 240
  let a197 := a195.minus a196
  let a198 := a197.bump b 1
  let a199 := a11.times (IntWord.const 0x30d40)
  let a200 := a199.bump b 240
  let a201 := a200.bump b 60
  let a202 := a201.bump b 12
  let a203 := a198.minus a202
  let a204 := a191.times a203
  let a205 := a204.times (IntWord.const 0x12a05f200)
  let a206 := a188.plus a205
  let a207 := a1.times a57
  let a208 := a207.times a169
  let a209 := a208.plus a191
  let a210 := a126.bump b 1
  let a211 := a11.times (IntWord.const 0x2e90edd000)
  let a212 := a211.bump b 240
  let a213 := a212.bump b 60
  let a214 := a213.bump b 12
  let a215 := a214.bump b 12
  let a216 := a210.minus a215
  let a217 := a108.times a216
  let a218 := a105.times (IntWord.const 0x2e90edd000)
  let a219 := a218.bump b 240
  let a220 := a219.bump b 60
  let a221 := a220.bump b 12
  let a222 := a221.bump b 1
  let a223 := a222.plus a217
  let a224 := a209.times a223
  let a225 := a206.times (IntWord.const 20)
  let a226 := a225.bump b 12
  let a227 := a226.plus a224
  let a228 := a17.times a227
  let a229 := IntWord.const rI
  let a230 := a229.times a3
  let a231 := a230.times a11
  let a232 := a113.minus a52
  let a233 := a1.times a121
  let a234 := a232.times (IntWord.const 0x1e8480)
  let a235 := a234.bump b 240
  let a236 := a235.bump b 12
  let a237 := a233.bump b 60
  let a238 := a236.plus a237
  let a239 := a238.bump b 1
  let a240 := a239.minus a215
  let a241 := a231.times a240
  let a242 := a228.bump b 1
  let a243 := a241.times (IntWord.const 0x38d7ea4c68000)
  let a244 := a243.bump b 60
  let a245 := a244.bump b 12
  let a246 := a242.plus a245
  let a247 := a167.bump b 1
  let a248 := a247.bump b 1
  let a249 := a246.times (IntWord.const 2)
  let a250 := a249.bump b 240
  let a251 := a250.bump b 4
  let a252 := a251.bump b 4
  let a253 := a248.plus a252
  let a254 := a10.plus a147
  let a255 := a254.times a159
  let a256 := a57.times a27
  let a257 := a1.times a62
  let a258 := a257.bump b 4
  let a259 := a42.times (IntWord.const 0x186a0)
  let a260 := a259.bump b 60
  let a261 := a260.bump b 12
  let a262 := a258.plus a261
  let a263 := a1.times a17
  let a264 := a263.times a169
  let a265 := a262.times (IntWord.const 0x186a0)
  let a266 := a264.bump b 4
  let a267 := a265.plus a266
  let a268 := a256.times a267
  let a269 := a255.bump b 60
  let a270 := a268.times (IntWord.const 10)
  let a271 := a270.bump b 240
  let a272 := a271.bump b 12
  let a273 := a269.minus a272
  let a274 := a62.bump b 240
  let a275 := a55.times (IntWord.const 0x186a0)
  let a276 := a275.bump b 60
  let a277 := a276.bump b 12
  let a278 := a274.minus a277
  let a279 := a42.times a99
  let a280 := a278.bump b 4
  let a281 := a279.times (IntWord.const 0xc350)
  let a282 := a281.bump b 240
  let a283 := a282.bump b 60
  let a284 := a283.bump b 12
  let a285 := a280.plus a284
  let a286 := a17.times a190
  let a287 := a285.times (IntWord.const 0x186a0)
  let a288 := a286.bump b 240
  let a289 := a288.bump b 4
  let a290 := a287.plus a289
  let a291 := a65.times a290
  let a292 := a291.times (IntWord.const 0xf4240)
  let a293 := a292.bump b 240
  let a294 := a293.bump b 12
  let a295 := a273.minus a294
  let a296 := a295.times a42
  let a297 := a296.times (IntWord.const 0x9502f9000)
  let a298 := a297.bump b 60
  let a299 := a298.bump b 12
  let a300 := a299.bump b 1
  let a301 := a300.bump b 1
  let a302 := a253.plus a301
  let a303 := a25.times a302
  let a304 := IntWord.const rP
  let a305 := a304.times a3
  let a306 := a6.minus a305
  let a307 := IntWord.const 0x124f9
  let a308 := IntWord.const rO
  let a309 := a308.times a3
  let a310 := a85.times a309
  let a311 := a307.times (IntWord.const 0x186a0)
  let a312 := a311.plus a310
  let a313 := a306.times a312
  let a314 := a313.times a25
  let a315 := a305.times a21
  let a316 := a315.times (IntWord.const 0x2540be400)
  let a317 := a314.plus a316
  let a318 := a17.times a317
  let a319 := a305.times a10
  let a320 := a319.times a17
  let a321 := a320.times a159
  let a322 := a321.times a42
  let a323 := a318.times (IntWord.const 10)
  let a324 := a323.bump b 240
  let a325 := a324.bump b 240
  let a326 := a325.bump b 12
  let a327 := a326.bump b 4
  let a328 := a327.bump b 4
  let a329 := a322.bump b 60
  let a330 := a329.bump b 1
  let a331 := a328.plus a330
  let a332 := a331.times (IntWord.const 0xe35fa931a0000)
  let a333 := a332.bump b 60
  let a334 := a333.bump b 12
  let a335 := a334.bump b 1
  let a336 := a335.bump b 1
  let a337 := a303.minus a336
  IntWord.pass b 720 a337

lemma rich1_ok (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich1 gY rJ rT gS gB gW gV gM rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*((52-676*u 0)*u 2+1-2.22*u 3)))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))))*u 3+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 262
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
  have p32 := p31.mul p27
  have p33 := p30.scale 0x186a0
  have p34 := p33.lift 0
  have p35 := p34.sub p32 (by decide +kernel)
  have p36 := p35.mul p15
  have p37 := p0.scale 0x2540be400
  have p38 := p37.lift 0
  have p39 := p38.lift 2
  have p40 := p36.add p39 (by decide +kernel)
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p42 := hr 3
  have p43 := p41.mul p42
  have p44 := p40.lift 3
  have p45 := p43.scale 0x7d0
  have p46 := p45.lift 0
  have p47 := p46.lift 2
  have p48 := p44.sub p47 (by decide +kernel)
  have p49 := p15.mul p48
  have p50 := p29.mul p49
  have p51 := p15.scale 0x186a0
  have p52 := p51.lift 1
  have p53 := p17.sub p52 (by decide +kernel)
  have p54 := p6.lift 0
  have p55 := p54.sub p27 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p57 := p56.mul p3
  have p58 := p6.lift 2
  have p59 := p58.add p15 (by decide +kernel)
  have p60 := p59.scale 0x186a0
  have p61 := p60.lift 1
  have p62 := p61.sub p17 (by decide +kernel)
  have p63 := p57.mul p62
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p65 := p64.mul p3
  have p66 := p65.scale 0x2540be400
  have p67 := p66.lift 1
  have p68 := p67.lift 2
  have p69 := p63.add p68 (by decide +kernel)
  have p70 := p55.mul p69
  have p71 := p0.scale 0x56bc75e2d63100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.sub p70 (by decide +kernel)
  have p76 := p53.mul p75
  have p77 := p50.scale 1000
  have p78 := p77.lift 1
  have p79 := p78.lift 1
  have p80 := p76.lift 0
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p79.add p82 (by decide +kernel)
  have p84 := p5.add p9 (by decide +kernel)
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p86 := p85.mul p17
  have p87 := p15.scale 0x2540be400
  have p88 := p87.lift 1
  have p89 := p88.sub p86 (by decide +kernel)
  have p90 := p84.mul p89
  have p91 := p90.scale 0x2540be400
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p83.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p100 := p65.mul p99
  have p101 := p57.scale 2
  have p102 := p101.add p100 (by decide +kernel)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p104 := p103.mul p3
  have p105 := p104.mul p15
  have p106 := p1.mul p105
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p108 := p107.mul p3
  have p109 := p106.mul p108
  have p110 := p108.mul p108
  have p111 := p37.lift 1
  have p112 := p111.lift 2
  have p113 := p112.sub p17 (by decide +kernel)
  have p114 := p27.mul p15
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p117 := p116.mul p15
  have p118 := p115.scale 0x13880
  have p119 := p118.lift 2
  have p120 := p119.add p117 (by decide +kernel)
  have p121 := p114.mul p120
  have p122 := p113.scale 0x1e8480
  have p123 := p122.lift 0
  have p124 := p123.lift 2
  have p125 := p121.lift 1
  have p126 := p124.add p125 (by decide +kernel)
  have p127 := p110.mul p126
  have p128 := p109.scale 0x2e90edd000
  have p129 := p128.lift 0
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.add p127 (by decide +kernel)
  have p133 := p132.mul p62
  have p134 := p104.mul p104
  have p135 := p134.mul p15
  have p136 := p135.mul p49
  have p137 := p133.lift 3
  have p138 := p136.scale 0x1e8480
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p137.add p140 (by decide +kernel)
  have p142 := p102.mul p141
  have p143 := p98.scale 0x5d21dba000
  have p144 := p142.lift 0
  have p145 := p143.sub p144 (by decide +kernel)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p147 := p146.mul p3
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p149 := p148.scale 0x1388
  have p150 := p149.lift 3
  have p151 := p150.add p42 (by decide +kernel)
  have p152 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p153 := p152.mul p49
  have p154 := p151.scale 0x174876e800
  have p155 := p154.lift 0
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p157.add p153 (by decide +kernel)
  have p159 := p27.mul p158
  have p160 := p147.mul p159
  have p161 := p160.mul p42
  have p162 := p145.lift 3
  have p163 := p161.scale 0x9502f9000
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p162.sub p166 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p169 := p168.mul p3
  have p170 := p57.mul p169
  have p171 := p55.mul p62
  have p172 := p171.lift 4
  have p173 := p11.scale 0x2540be400
  have p174 := p173.lift 0
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p172.sub p176 (by decide +kernel)
  have p178 := p1.mul p177
  have p179 := p27.mul p17
  have p180 := p55.scale 0x2540be400
  have p181 := p180.lift 1
  have p182 := p181.lift 2
  have p183 := p182.add p179 (by decide +kernel)
  have p184 := p183.mul p169
  have p185 := p178.scale 0x186a0
  have p186 := p184.lift 4
  have p187 := p185.sub p186 (by decide +kernel)
  have p188 := p170.mul p187
  have p189 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p190 := p189.mul p3
  have p191 := p65.mul p190
  have p192 := p17.mul p99
  have p193 := p55.scale 0x30d40
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p192.lift 0
  have p197 := p195.sub p196 (by decide +kernel)
  have p198 := p197.lift 4
  have p199 := p11.scale 0x30d40
  have p200 := p199.lift 0
  have p201 := p200.lift 1
  have p202 := p201.lift 2
  have p203 := p198.sub p202 (by decide +kernel)
  have p204 := p191.mul p203
  have p205 := p204.scale 0x12a05f200
  have p206 := p188.add p205 (by decide +kernel)
  have p207 := p1.mul p57
  have p208 := p207.mul p169
  have p209 := p208.add p191 (by decide +kernel)
  have p210 := p126.lift 4
  have p211 := p11.scale 0x2e90edd000
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p210.sub p215 (by decide +kernel)
  have p217 := p108.mul p216
  have p218 := p105.scale 0x2e90edd000
  have p219 := p218.lift 0
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.lift 4
  have p223 := p222.add p217 (by decide +kernel)
  have p224 := p209.mul p223
  have p225 := p206.scale 20
  have p226 := p225.lift 2
  have p227 := p226.add p224 (by decide +kernel)
  have p228 := p17.mul p227
  have p229 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p230 := p229.mul p3
  have p231 := p230.mul p11
  have p232 := p113.sub p52 (by decide +kernel)
  have p233 := p1.mul p121
  have p234 := p232.scale 0x1e8480
  have p235 := p234.lift 0
  have p236 := p235.lift 2
  have p237 := p233.lift 1
  have p238 := p236.add p237 (by decide +kernel)
  have p239 := p238.lift 4
  have p240 := p239.sub p215 (by decide +kernel)
  have p241 := p231.mul p240
  have p242 := p228.lift 4
  have p243 := p241.scale 0x38d7ea4c68000
  have p244 := p243.lift 1
  have p245 := p244.lift 2
  have p246 := p242.add p245 (by decide +kernel)
  have p247 := p167.lift 4
  have p248 := p247.lift 4
  have p249 := p246.scale 2
  have p250 := p249.lift 0
  have p251 := p250.lift 3
  have p252 := p251.lift 3
  have p253 := p248.add p252 (by decide +kernel)
  have p254 := p10.add p147 (by decide +kernel)
  have p255 := p254.mul p159
  have p256 := p57.mul p27
  have p257 := p1.mul p62
  have p258 := p257.lift 3
  have p259 := p42.scale 0x186a0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p258.add p261 (by decide +kernel)
  have p263 := p1.mul p17
  have p264 := p263.mul p169
  have p265 := p262.scale 0x186a0
  have p266 := p264.lift 3
  have p267 := p265.add p266 (by decide +kernel)
  have p268 := p256.mul p267
  have p269 := p255.lift 1
  have p270 := p268.scale 10
  have p271 := p270.lift 0
  have p272 := p271.lift 2
  have p273 := p269.sub p272 (by decide +kernel)
  have p274 := p62.lift 0
  have p275 := p55.scale 0x186a0
  have p276 := p275.lift 1
  have p277 := p276.lift 2
  have p278 := p274.sub p277 (by decide +kernel)
  have p279 := p42.mul p99
  have p280 := p278.lift 3
  have p281 := p279.scale 0xc350
  have p282 := p281.lift 0
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p280.add p284 (by decide +kernel)
  have p286 := p17.mul p190
  have p287 := p285.scale 0x186a0
  have p288 := p286.lift 0
  have p289 := p288.lift 3
  have p290 := p287.add p289 (by decide +kernel)
  have p291 := p65.mul p290
  have p292 := p291.scale 0xf4240
  have p293 := p292.lift 0
  have p294 := p293.lift 2
  have p295 := p273.sub p294 (by decide +kernel)
  have p296 := p295.mul p42
  have p297 := p296.scale 0x9502f9000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p253.add p301 (by decide +kernel)
  have p303 := p25.mul p302
  have p304 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p305 := p304.mul p3
  have p306 := p6.sub p305 (by decide +kernel)
  have p307 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p308 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p309 := p308.mul p3
  have p310 := p85.mul p309
  have p311 := p307.scale 0x186a0
  have p312 := p311.add p310 (by decide +kernel)
  have p313 := p306.mul p312
  have p314 := p313.mul p25
  have p315 := p305.mul p21
  have p316 := p315.scale 0x2540be400
  have p317 := p314.add p316 (by decide +kernel)
  have p318 := p17.mul p317
  have p319 := p305.mul p10
  have p320 := p319.mul p17
  have p321 := p320.mul p159
  have p322 := p321.mul p42
  have p323 := p318.scale 10
  have p324 := p323.lift 0
  have p325 := p324.lift 0
  have p326 := p325.lift 2
  have p327 := p326.lift 3
  have p328 := p327.lift 3
  have p329 := p322.lift 1
  have p330 := p329.lift 4
  have p331 := p328.add p330 (by decide +kernel)
  have p332 := p331.scale 0xe35fa931a0000
  have p333 := p332.lift 1
  have p334 := p333.lift 2
  have p335 := p334.lift 4
  have p336 := p335.lift 4
  have p337 := p303.sub p336 (by decide +kernel)
  refine p337.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 219
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 16
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a30 := IntWord.const 41
  let a31 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a32 := a30.times (IntWord.const 0x1388)
  let a33 := a32.bump b 2
  let a34 := a33.plus a31
  let a35 := IntWord.const 19
  let a36 := IntWord.const 52
  let a37 := IntWord.const 676
  let a38 := a37.times a29
  let a39 := a36.times (IntWord.const 0x186a0)
  let a40 := a39.bump b 32
  let a41 := a40.minus a38
  let a42 := a41.times a15
  let a43 := a0.times (IntWord.const 0x2540be400)
  let a44 := a43.bump b 32
  let a45 := a44.bump b 4
  let a46 := a42.plus a45
  let a47 := IntWord.const 111
  let a48 := a47.times a31
  let a49 := a46.bump b 2
  let a50 := a48.times (IntWord.const 0x7d0)
  let a51 := a50.bump b 32
  let a52 := a51.bump b 4
  let a53 := a49.minus a52
  let a54 := a15.times a53
  let a55 := a35.times a54
  let a56 := a34.times (IntWord.const 0x174876e800)
  let a57 := a56.bump b 32
  let a58 := a57.bump b 4
  let a59 := a58.bump b 4
  let a60 := a59.plus a55
  let a61 := a29.times a60
  let a62 := a28.times a61
  let a63 := IntWord.const gS
  let a64 := a63.times a3
  let a65 := IntWord.const rX
  let a66 := a65.times a3
  let a67 := a64.times a66
  let a68 := a67.times a29
  let a69 := a6.bump b 4
  let a70 := a69.plus a15
  let a71 := a1.times a70
  let a72 := a71.bump b 2
  let a73 := a31.bump b 4
  let a74 := a72.plus a73
  let a75 := a68.times a74
  let a76 := a75.times (IntWord.const 0xf4240)
  let a77 := a76.bump b 32
  let a78 := a77.bump b 4
  let a79 := a62.minus a78
  let a80 := IntWord.const gB
  let a81 := a80.times a3
  let a82 := IntWord.const rY
  let a83 := a82.times a3
  let a84 := a81.times a83
  let a85 := a15.bump b 32
  let a86 := a29.bump b 4
  let a87 := a85.plus a86
  let a88 := IntWord.const 1
  let a89 := a31.times a88
  let a90 := a87.times (IntWord.const 2)
  let a91 := a90.bump b 2
  let a92 := a89.bump b 32
  let a93 := a92.bump b 4
  let a94 := a91.plus a93
  let a95 := a84.times a94
  let a96 := a95.times (IntWord.const 0xba43b7400)
  let a97 := a96.bump b 32
  let a98 := a97.bump b 4
  let a99 := a79.minus a98
  let a100 := a25.times a99
  let a101 := IntWord.const rP
  let a102 := a101.times a3
  let a103 := a6.minus a102
  let a104 := IntWord.const rO
  let a105 := a104.times a3
  let a106 := a88.times a105
  let a107 := a88.times (IntWord.const 0x186a0)
  let a108 := a107.plus a106
  let a109 := a103.times a108
  let a110 := a109.times a25
  let a111 := a102.times a21
  let a112 := a111.times (IntWord.const 0x30d40)
  let a113 := a110.plus a112
  let a114 := a113.times a61
  let a115 := a100.times (IntWord.const 0x30d40)
  let a116 := a115.plus a114
  IntWord.pass b 96 a116

lemma rich2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (rich2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*((52-676*u 0)*u 2+1-2.22*u 3))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,16,4,2,1]
  let b := 219
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
  have p38 := p37.mul p29
  have p39 := p36.scale 0x186a0
  have p40 := p39.lift 0
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p41.mul p15
  have p43 := p0.scale 0x2540be400
  have p44 := p43.lift 0
  have p45 := p44.lift 2
  have p46 := p42.add p45 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p48 := p47.mul p31
  have p49 := p46.lift 3
  have p50 := p48.scale 0x7d0
  have p51 := p50.lift 0
  have p52 := p51.lift 2
  have p53 := p49.sub p52 (by decide +kernel)
  have p54 := p15.mul p53
  have p55 := p35.mul p54
  have p56 := p34.scale 0x174876e800
  have p57 := p56.lift 0
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.add p55 (by decide +kernel)
  have p61 := p29.mul p60
  have p62 := p28.mul p61
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p64 := p63.mul p3
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p66 := p65.mul p3
  have p67 := p64.mul p66
  have p68 := p67.mul p29
  have p69 := p6.lift 2
  have p70 := p69.add p15 (by decide +kernel)
  have p71 := p1.mul p70
  have p72 := p71.lift 3
  have p73 := p31.lift 2
  have p74 := p72.add p73 (by decide +kernel)
  have p75 := p68.mul p74
  have p76 := p75.scale 0xf4240
  have p77 := p76.lift 0
  have p78 := p77.lift 2
  have p79 := p62.sub p78 (by decide +kernel)
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p81 := p80.mul p3
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p83 := p82.mul p3
  have p84 := p81.mul p83
  have p85 := p15.lift 0
  have p86 := p29.lift 2
  have p87 := p85.add p86 (by decide +kernel)
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p89 := p31.mul p88
  have p90 := p87.scale 2
  have p91 := p90.lift 3
  have p92 := p89.lift 0
  have p93 := p92.lift 2
  have p94 := p91.add p93 (by decide +kernel)
  have p95 := p84.mul p94
  have p96 := p95.scale 0xba43b7400
  have p97 := p96.lift 0
  have p98 := p97.lift 2
  have p99 := p79.sub p98 (by decide +kernel)
  have p100 := p25.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p102 := p101.mul p3
  have p103 := p6.sub p102 (by decide +kernel)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p105 := p104.mul p3
  have p106 := p88.mul p105
  have p107 := p88.scale 0x186a0
  have p108 := p107.add p106 (by decide +kernel)
  have p109 := p103.mul p108
  have p110 := p109.mul p25
  have p111 := p102.mul p21
  have p112 := p111.scale 0x30d40
  have p113 := p110.add p112 (by decide +kernel)
  have p114 := p113.mul p61
  have p115 := p100.scale 0x30d40
  have p116 := p115.add p114 (by decide +kernel)
  refine p116.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 230
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 6 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 30 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 30
  let a24 := a23.bump b 6
  let a25 := a24.plus a21
  let a26 := IntWord.const gH
  let a27 := a26.times a3
  let a28 := IntWord.const gS
  let a29 := a28.times a3
  let a30 := IntWord.const gB
  let a31 := a30.times a3
  let a32 := IntWord.const 1
  let a33 := a31.times a32
  let a34 := a29.times (IntWord.const 2)
  let a35 := a34.plus a33
  let a36 := IntWord.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (IntWord.const 0x71afd498d0000)
  let a42 := a41.bump b 6
  let a43 := a42.plus a40
  let a44 := IntWord.const 52
  let a45 := IntWord.aff b 90 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := IntWord.const 5
  let a48 := IntWord.const 9
  let a49 := IntWord.aff b 3 (B 3).1 (B 3).2
  let a50 := a48.times a49
  let a51 := a47.times (IntWord.const 0x3d090)
  let a52 := a51.bump b 3
  let a53 := a52.minus a50
  let a54 := a53.times a15
  let a55 := a54.times a15
  let a56 := a46.times (IntWord.const 0x77359400)
  let a57 := a56.bump b 6
  let a58 := a57.bump b 6
  let a59 := a58.bump b 3
  let a60 := a55.bump b 90
  let a61 := a59.plus a60
  let a62 := a61.times a4
  let a63 := a43.times (IntWord.const 5)
  let a64 := a63.bump b 90
  let a65 := a64.bump b 6
  let a66 := a65.bump b 3
  let a67 := a62.times (IntWord.const 2)
  let a68 := a66.plus a67
  let a69 := a1.times a29
  let a70 := IntWord.const rX
  let a71 := a70.times a3
  let a72 := a69.times a71
  let a73 := IntWord.const rY
  let a74 := a73.times a3
  let a75 := a31.times a74
  let a76 := a72.plus a75
  let a77 := IntWord.const gV
  let a78 := a77.times a3
  let a79 := a76.times a78
  let a80 := a79.times (IntWord.const 0xf4240)
  let a81 := a80.bump b 90
  let a82 := a81.bump b 6
  let a83 := a82.bump b 6
  let a84 := a83.bump b 3
  let a85 := a68.minus a84
  let a86 := a17.times a85
  let a87 := IntWord.const rI
  let a88 := a87.times a3
  let a89 := a88.times a11
  let a90 := a86.bump b 1
  let a91 := a89.times (IntWord.const 0x3635c9adc5dea00000)
  let a92 := a91.bump b 90
  let a93 := a92.bump b 30
  let a94 := a93.bump b 6
  let a95 := a94.bump b 6
  let a96 := a95.bump b 6
  let a97 := a96.bump b 3
  let a98 := a90.minus a97
  let a99 := a25.times a98
  let a100 := IntWord.const rP
  let a101 := a100.times a3
  let a102 := a6.minus a101
  let a103 := IntWord.const rO
  let a104 := a103.times a3
  let a105 := a32.times a104
  let a106 := a32.times (IntWord.const 0x186a0)
  let a107 := a106.plus a105
  let a108 := a102.times a107
  let a109 := a108.times a25
  let a110 := a101.times a21
  let a111 := a110.times (IntWord.const 0x30d40)
  let a112 := a109.plus a111
  let a113 := a112.times a61
  let a114 := a113.times a17
  let a115 := a99.times (IntWord.const 0x186a0)
  let a116 := a114.bump b 1
  let a117 := a115.plus a116
  IntWord.pass b 180 a117

lemma rich3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (rich3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![90,30,6,3,1]
  let b := 230
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p49 := hr 3
  have p50 := p48.mul p49
  have p51 := p47.scale 0x3d090
  have p52 := p51.lift 3
  have p53 := p52.sub p50 (by decide +kernel)
  have p54 := p53.mul p15
  have p55 := p54.mul p15
  have p56 := p46.scale 0x77359400
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.lift 3
  have p60 := p55.lift 0
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p61.mul p4
  have p63 := p43.scale 5
  have p64 := p63.lift 0
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.scale 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p1.mul p29
  have p70 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p71 := p70.mul p3
  have p72 := p69.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p74 := p73.mul p3
  have p75 := p31.mul p74
  have p76 := p72.add p75 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p78 := p77.mul p3
  have p79 := p76.mul p78
  have p80 := p79.scale 0xf4240
  have p81 := p80.lift 0
  have p82 := p81.lift 2
  have p83 := p82.lift 2
  have p84 := p83.lift 3
  have p85 := p68.sub p84 (by decide +kernel)
  have p86 := p17.mul p85
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p88 := p87.mul p3
  have p89 := p88.mul p11
  have p90 := p86.lift 4
  have p91 := p89.scale 0x3635c9adc5dea00000
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p90.sub p97 (by decide +kernel)
  have p99 := p25.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p101 := p100.mul p3
  have p102 := p6.sub p101 (by decide +kernel)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p104 := p103.mul p3
  have p105 := p32.mul p104
  have p106 := p32.scale 0x186a0
  have p107 := p106.add p105 (by decide +kernel)
  have p108 := p102.mul p107
  have p109 := p108.mul p25
  have p110 := p101.mul p21
  have p111 := p110.scale 0x30d40
  have p112 := p109.add p111 (by decide +kernel)
  have p113 := p112.mul p61
  have p114 := p113.mul p17
  have p115 := p99.scale 0x186a0
  have p116 := p114.lift 4
  have p117 := p115.add p116 (by decide +kernel)
  refine p117.yes (m:=180) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=90) rfl ?_
  refine Grid.next (n:=30) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
  let b := 171
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 16
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gH
  let a27 := a26.times a3
  let a28 := IntWord.const gS
  let a29 := a28.times a3
  let a30 := IntWord.const gB
  let a31 := a30.times a3
  let a32 := IntWord.const 1
  let a33 := a31.times a32
  let a34 := a29.times (IntWord.const 2)
  let a35 := a34.plus a33
  let a36 := IntWord.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (IntWord.const 0x71afd498d0000)
  let a42 := a41.bump b 4
  let a43 := a42.plus a40
  let a44 := IntWord.const 52
  let a45 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := IntWord.const 5
  let a48 := IntWord.const 9
  let a49 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a50 := a48.times a49
  let a51 := a47.times (IntWord.const 0x3d090)
  let a52 := a51.bump b 2
  let a53 := a52.minus a50
  let a54 := a53.times a15
  let a55 := a54.times a15
  let a56 := a46.times (IntWord.const 0x77359400)
  let a57 := a56.bump b 4
  let a58 := a57.bump b 4
  let a59 := a58.bump b 2
  let a60 := a55.bump b 32
  let a61 := a59.plus a60
  let a62 := a61.times a10
  let a63 := a43.times (IntWord.const 5)
  let a64 := a63.bump b 32
  let a65 := a64.bump b 4
  let a66 := a65.bump b 2
  let a67 := a62.times (IntWord.const 2)
  let a68 := a66.plus a67
  let a69 := IntWord.const rI
  let a70 := a69.times a3
  let a71 := a70.times (IntWord.const 0x2386f26fc10000)
  let a72 := a71.bump b 32
  let a73 := a72.bump b 4
  let a74 := a73.bump b 4
  let a75 := a74.bump b 2
  let a76 := a68.minus a75
  let a77 := a25.times a76
  let a78 := IntWord.const rP
  let a79 := a78.times a3
  let a80 := a79.times a10
  let a81 := a80.times a17
  let a82 := a81.times a61
  let a83 := a82.times (IntWord.const 0x30d40)
  let a84 := a83.bump b 1
  let a85 := a77.minus a84
  IntWord.pass b 64 a85

lemma rich4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 0x186a0 (rich4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,16,4,2,1]
  let b := 171
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p49 := hr 3
  have p50 := p48.mul p49
  have p51 := p47.scale 0x3d090
  have p52 := p51.lift 3
  have p53 := p52.sub p50 (by decide +kernel)
  have p54 := p53.mul p15
  have p55 := p54.mul p15
  have p56 := p46.scale 0x77359400
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.lift 3
  have p60 := p55.lift 0
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p61.mul p10
  have p63 := p43.scale 5
  have p64 := p63.lift 0
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.scale 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.scale 0x2386f26fc10000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p73.lift 2
  have p75 := p74.lift 3
  have p76 := p68.sub p75 (by decide +kernel)
  have p77 := p25.mul p76
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p79 := p78.mul p3
  have p80 := p79.mul p10
  have p81 := p80.mul p17
  have p82 := p81.mul p61
  have p83 := p82.scale 0x30d40
  have p84 := p83.lift 4
  have p85 := p77.sub p84 (by decide +kernel)
  refine p85.yes (m:=64) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich5 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 257
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const 253
  let a31 := IntWord.const 153
  let a32 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a33 := a31.times a32
  let a34 := a30.times (IntWord.const 0x9c40)
  let a35 := a34.bump b 4
  let a36 := a35.minus a33
  let a37 := a29.times a36
  let a38 := a15.times (IntWord.const 0x186a0)
  let a39 := a38.bump b 60
  let a40 := a17.minus a39
  let a41 := a6.bump b 240
  let a42 := a41.minus a27
  let a43 := IntWord.const gS
  let a44 := a43.times a3
  let a45 := a6.bump b 12
  let a46 := a45.plus a15
  let a47 := a46.times (IntWord.const 0x186a0)
  let a48 := a47.bump b 60
  let a49 := a48.minus a17
  let a50 := a44.times a49
  let a51 := IntWord.const gB
  let a52 := a51.times a3
  let a53 := a52.times (IntWord.const 0x2540be400)
  let a54 := a53.bump b 60
  let a55 := a54.bump b 12
  let a56 := a50.plus a55
  let a57 := a42.times a56
  let a58 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a59 := a58.bump b 240
  let a60 := a59.bump b 60
  let a61 := a60.bump b 12
  let a62 := a61.minus a57
  let a63 := a40.times a62
  let a64 := a37.times (IntWord.const 0x174876e800)
  let a65 := a64.bump b 60
  let a66 := a65.bump b 60
  let a67 := a66.bump b 12
  let a68 := a63.bump b 4
  let a69 := a67.plus a68
  let a70 := a5.plus a9
  let a71 := IntWord.const 0x61a7
  let a72 := a71.times a17
  let a73 := a15.times (IntWord.const 0x2540be400)
  let a74 := a73.bump b 60
  let a75 := a74.minus a72
  let a76 := a70.times a75
  let a77 := a76.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 240
  let a79 := a78.bump b 60
  let a80 := a79.bump b 12
  let a81 := a80.bump b 4
  let a82 := a69.minus a81
  let a83 := IntWord.const 1
  let a84 := a52.times a83
  let a85 := a44.times (IntWord.const 2)
  let a86 := a85.plus a84
  let a87 := IntWord.const gW
  let a88 := a87.times a3
  let a89 := a88.times a15
  let a90 := a1.times a89
  let a91 := IntWord.const gV
  let a92 := a91.times a3
  let a93 := a90.times a92
  let a94 := a92.times a92
  let a95 := a0.times (IntWord.const 0x2540be400)
  let a96 := a95.bump b 60
  let a97 := a96.bump b 12
  let a98 := a97.minus a17
  let a99 := a27.times a15
  let a100 := IntWord.const 26
  let a101 := IntWord.const 37
  let a102 := a101.times a15
  let a103 := a100.times (IntWord.const 0x13880)
  let a104 := a103.bump b 12
  let a105 := a104.plus a102
  let a106 := a99.times a105
  let a107 := a98.times (IntWord.const 0x1e8480)
  let a108 := a107.bump b 240
  let a109 := a108.bump b 12
  let a110 := a106.bump b 60
  let a111 := a109.plus a110
  let a112 := a94.times a111
  let a113 := a93.times (IntWord.const 0x2e90edd000)
  let a114 := a113.bump b 240
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.plus a112
  let a118 := a117.times a49
  let a119 := a88.times a88
  let a120 := a119.times a15
  let a121 := a120.times a36
  let a122 := a118.bump b 4
  let a123 := a121.times (IntWord.const 0xb5e620f48000)
  let a124 := a123.bump b 240
  let a125 := a124.bump b 60
  let a126 := a125.bump b 60
  let a127 := a126.bump b 12
  let a128 := a127.bump b 12
  let a129 := a122.plus a128
  let a130 := a86.times a129
  let a131 := a82.times (IntWord.const 0x5d21dba000)
  let a132 := a131.bump b 12
  let a133 := a132.minus a130
  let a134 := IntWord.const gM
  let a135 := a134.times a3
  let a136 := IntWord.const 41
  let a137 := a136.times (IntWord.const 0x1388)
  let a138 := a137.bump b 4
  let a139 := a138.plus a32
  let a140 := IntWord.const 19
  let a141 := a140.times a36
  let a142 := a139.times (IntWord.const 1000)
  let a143 := a142.plus a141
  let a144 := a27.times a143
  let a145 := a135.times a144
  let a146 := a145.times a32
  let a147 := a133.bump b 4
  let a148 := a146.times (IntWord.const 0x3782dace9d900000)
  let a149 := a148.bump b 60
  let a150 := a149.bump b 60
  let a151 := a150.bump b 12
  let a152 := a151.bump b 12
  let a153 := a152.bump b 12
  let a154 := a147.minus a153
  let a155 := IntWord.const gH
  let a156 := a155.times a3
  let a157 := IntWord.const 0xa89
  let a158 := IntWord.const 112
  let a159 := a158.times a32
  let a160 := a157.times (IntWord.const 0x1388)
  let a161 := a160.bump b 4
  let a162 := a161.minus a159
  let a163 := IntWord.const 74
  let a164 := a163.times a32
  let a165 := a164.times a32
  let a166 := a162.times (IntWord.const 0x186a0)
  let a167 := a166.bump b 4
  let a168 := a167.minus a165
  let a169 := IntWord.const 0x1047
  let a170 := a169.bump b 240
  let a171 := a170.minus a27
  let a172 := IntWord.const 66
  let a173 := IntWord.const 74
  let a174 := a173.times a32
  let a175 := a172.times (IntWord.const 0x186a0)
  let a176 := a175.bump b 4
  let a177 := a176.minus a174
  let a178 := a171.times a177
  let a179 := a168.bump b 240
  let a180 := a178.times (IntWord.const 25)
  let a181 := a180.bump b 4
  let a182 := a179.plus a181
  let a183 := a15.times a182
  let a184 := a36.times (IntWord.const 0x9502f900)
  let a185 := a184.bump b 240
  let a186 := a185.bump b 12
  let a187 := a186.bump b 4
  let a188 := a187.minus a183
  let a189 := a156.times a188
  let a190 := a189.times (IntWord.const 0x8ac7230489e800000)
  let a191 := a190.bump b 60
  let a192 := a191.bump b 60
  let a193 := a192.bump b 12
  let a194 := a193.bump b 12
  let a195 := a154.minus a194
  let a196 := IntWord.const rX
  let a197 := a196.times a3
  let a198 := a44.times a197
  let a199 := a42.times a49
  let a200 := a199.bump b 1
  let a201 := a11.times (IntWord.const 0x2540be400)
  let a202 := a201.bump b 240
  let a203 := a202.bump b 60
  let a204 := a203.bump b 12
  let a205 := a200.minus a204
  let a206 := a1.times a205
  let a207 := a27.times a17
  let a208 := a42.times (IntWord.const 0x2540be400)
  let a209 := a208.bump b 60
  let a210 := a209.bump b 12
  let a211 := a210.plus a207
  let a212 := a211.times a197
  let a213 := a206.times (IntWord.const 0x186a0)
  let a214 := a212.bump b 1
  let a215 := a213.minus a214
  let a216 := a198.times a215
  let a217 := IntWord.const rY
  let a218 := a217.times a3
  let a219 := a52.times a218
  let a220 := a17.times a83
  let a221 := a42.times (IntWord.const 0x30d40)
  let a222 := a221.bump b 60
  let a223 := a222.bump b 12
  let a224 := a220.bump b 240
  let a225 := a223.minus a224
  let a226 := a225.bump b 1
  let a227 := a11.times (IntWord.const 0x30d40)
  let a228 := a227.bump b 240
  let a229 := a228.bump b 60
  let a230 := a229.bump b 12
  let a231 := a226.minus a230
  let a232 := a219.times a231
  let a233 := a232.times (IntWord.const 0x12a05f200)
  let a234 := a216.plus a233
  let a235 := a1.times a44
  let a236 := a235.times a197
  let a237 := a236.plus a219
  let a238 := a111.bump b 1
  let a239 := a11.times (IntWord.const 0x2e90edd000)
  let a240 := a239.bump b 240
  let a241 := a240.bump b 60
  let a242 := a241.bump b 12
  let a243 := a242.bump b 12
  let a244 := a238.minus a243
  let a245 := a92.times a244
  let a246 := a89.times (IntWord.const 0x2e90edd000)
  let a247 := a246.bump b 240
  let a248 := a247.bump b 60
  let a249 := a248.bump b 12
  let a250 := a249.bump b 1
  let a251 := a250.plus a245
  let a252 := a237.times a251
  let a253 := a234.times (IntWord.const 20)
  let a254 := a253.bump b 12
  let a255 := a254.plus a252
  let a256 := a17.times a255
  let a257 := IntWord.const rI
  let a258 := a257.times a3
  let a259 := a258.times a11
  let a260 := a98.minus a39
  let a261 := a1.times a106
  let a262 := a260.times (IntWord.const 0x1e8480)
  let a263 := a262.bump b 240
  let a264 := a263.bump b 12
  let a265 := a261.bump b 60
  let a266 := a264.plus a265
  let a267 := a266.bump b 1
  let a268 := a267.minus a243
  let a269 := a259.times a268
  let a270 := a256.bump b 1
  let a271 := a269.times (IntWord.const 0x38d7ea4c68000)
  let a272 := a271.bump b 60
  let a273 := a272.bump b 12
  let a274 := a270.plus a273
  let a275 := a195.bump b 1
  let a276 := a275.bump b 1
  let a277 := a274.times (IntWord.const 2)
  let a278 := a277.bump b 4
  let a279 := a278.bump b 4
  let a280 := a276.plus a279
  let a281 := a25.times a280
  let a282 := IntWord.const rP
  let a283 := a282.times a3
  let a284 := a6.minus a283
  let a285 := IntWord.const 0x124f9
  let a286 := IntWord.const rO
  let a287 := a286.times a3
  let a288 := a71.times a287
  let a289 := a285.times (IntWord.const 0x186a0)
  let a290 := a289.plus a288
  let a291 := a284.times a290
  let a292 := a291.times a25
  let a293 := a283.times a21
  let a294 := a293.times (IntWord.const 0x2540be400)
  let a295 := a292.plus a294
  let a296 := a17.times a295
  let a297 := a296.times (IntWord.const 0x8e1bc9bf040000)
  let a298 := a297.bump b 240
  let a299 := a298.bump b 60
  let a300 := a299.bump b 12
  let a301 := a300.bump b 12
  let a302 := a301.bump b 4
  let a303 := a302.bump b 4
  let a304 := a303.bump b 1
  let a305 := a304.bump b 1
  let a306 := a281.minus a305
  IntWord.pass b 480 a306

lemma rich5_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich5 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(1.012-1.53*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.012-1.53*u 3))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(1.012-1.53*u 3)))*u 3-↑(gH)*0.00001*(1.012-1.53*u 3-u 2*(5.394-4.48*u 3-2.96*u 3*u 3+(0.04167-u 0)*(66-74*u 3)))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 257
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p32 := hr 3
  have p33 := p31.mul p32
  have p34 := p30.scale 0x9c40
  have p35 := p34.lift 3
  have p36 := p35.sub p33 (by decide +kernel)
  have p37 := p29.mul p36
  have p38 := p15.scale 0x186a0
  have p39 := p38.lift 1
  have p40 := p17.sub p39 (by decide +kernel)
  have p41 := p6.lift 0
  have p42 := p41.sub p27 (by decide +kernel)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p44 := p43.mul p3
  have p45 := p6.lift 2
  have p46 := p45.add p15 (by decide +kernel)
  have p47 := p46.scale 0x186a0
  have p48 := p47.lift 1
  have p49 := p48.sub p17 (by decide +kernel)
  have p50 := p44.mul p49
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p52 := p51.mul p3
  have p53 := p52.scale 0x2540be400
  have p54 := p53.lift 1
  have p55 := p54.lift 2
  have p56 := p50.add p55 (by decide +kernel)
  have p57 := p42.mul p56
  have p58 := p0.scale 0x56bc75e2d63100000
  have p59 := p58.lift 0
  have p60 := p59.lift 1
  have p61 := p60.lift 2
  have p62 := p61.sub p57 (by decide +kernel)
  have p63 := p40.mul p62
  have p64 := p37.scale 0x174876e800
  have p65 := p64.lift 1
  have p66 := p65.lift 1
  have p67 := p66.lift 2
  have p68 := p63.lift 3
  have p69 := p67.add p68 (by decide +kernel)
  have p70 := p5.add p9 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p72 := p71.mul p17
  have p73 := p15.scale 0x2540be400
  have p74 := p73.lift 1
  have p75 := p74.sub p72 (by decide +kernel)
  have p76 := p70.mul p75
  have p77 := p76.scale 0x2540be400
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 3
  have p82 := p69.sub p81 (by decide +kernel)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p84 := p52.mul p83
  have p85 := p44.scale 2
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p88 := p87.mul p3
  have p89 := p88.mul p15
  have p90 := p1.mul p89
  have p91 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p92 := p91.mul p3
  have p93 := p90.mul p92
  have p94 := p92.mul p92
  have p95 := p0.scale 0x2540be400
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.sub p17 (by decide +kernel)
  have p99 := p27.mul p15
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p102 := p101.mul p15
  have p103 := p100.scale 0x13880
  have p104 := p103.lift 2
  have p105 := p104.add p102 (by decide +kernel)
  have p106 := p99.mul p105
  have p107 := p98.scale 0x1e8480
  have p108 := p107.lift 0
  have p109 := p108.lift 2
  have p110 := p106.lift 1
  have p111 := p109.add p110 (by decide +kernel)
  have p112 := p94.mul p111
  have p113 := p93.scale 0x2e90edd000
  have p114 := p113.lift 0
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.add p112 (by decide +kernel)
  have p118 := p117.mul p49
  have p119 := p88.mul p88
  have p120 := p119.mul p15
  have p121 := p120.mul p36
  have p122 := p118.lift 3
  have p123 := p121.scale 0xb5e620f48000
  have p124 := p123.lift 0
  have p125 := p124.lift 1
  have p126 := p125.lift 1
  have p127 := p126.lift 2
  have p128 := p127.lift 2
  have p129 := p122.add p128 (by decide +kernel)
  have p130 := p86.mul p129
  have p131 := p82.scale 0x5d21dba000
  have p132 := p131.lift 2
  have p133 := p132.sub p130 (by decide +kernel)
  have p134 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p135 := p134.mul p3
  have p136 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p137 := p136.scale 0x1388
  have p138 := p137.lift 3
  have p139 := p138.add p32 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p141 := p140.mul p36
  have p142 := p139.scale 1000
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := p27.mul p143
  have p145 := p135.mul p144
  have p146 := p145.mul p32
  have p147 := p133.lift 3
  have p148 := p146.scale 0x3782dace9d900000
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p147.sub p153 (by decide +kernel)
  have p155 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p156 := p155.mul p3
  have p157 := QR.atom (x:=t) (s:=s) (b:=b) 0xa89 500 5.394 (by norm_num)
  have p158 := QR.atom (x:=t) (s:=s) (b:=b) 112 25 4.48 (by norm_num)
  have p159 := p158.mul p32
  have p160 := p157.scale 0x1388
  have p161 := p160.lift 3
  have p162 := p161.sub p159 (by decide +kernel)
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 74 25 2.96 (by norm_num)
  have p164 := p163.mul p32
  have p165 := p164.mul p32
  have p166 := p162.scale 0x186a0
  have p167 := p166.lift 3
  have p168 := p167.sub p165 (by decide +kernel)
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) 0x1047 0x186a0 0.04167 (by norm_num)
  have p170 := p169.lift 0
  have p171 := p170.sub p27 (by decide +kernel)
  have p172 := QR.atom (x:=t) (s:=s) (b:=b) 66 1 66 (by norm_num)
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 74 1 74 (by norm_num)
  have p174 := p173.mul p32
  have p175 := p172.scale 0x186a0
  have p176 := p175.lift 3
  have p177 := p176.sub p174 (by decide +kernel)
  have p178 := p171.mul p177
  have p179 := p168.lift 0
  have p180 := p178.scale 25
  have p181 := p180.lift 3
  have p182 := p179.add p181 (by decide +kernel)
  have p183 := p15.mul p182
  have p184 := p36.scale 0x9502f900
  have p185 := p184.lift 0
  have p186 := p185.lift 2
  have p187 := p186.lift 3
  have p188 := p187.sub p183 (by decide +kernel)
  have p189 := p156.mul p188
  have p190 := p189.scale 0x8ac7230489e800000
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 2
  have p194 := p193.lift 2
  have p195 := p154.sub p194 (by decide +kernel)
  have p196 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p197 := p196.mul p3
  have p198 := p44.mul p197
  have p199 := p42.mul p49
  have p200 := p199.lift 4
  have p201 := p11.scale 0x2540be400
  have p202 := p201.lift 0
  have p203 := p202.lift 1
  have p204 := p203.lift 2
  have p205 := p200.sub p204 (by decide +kernel)
  have p206 := p1.mul p205
  have p207 := p27.mul p17
  have p208 := p42.scale 0x2540be400
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p210.add p207 (by decide +kernel)
  have p212 := p211.mul p197
  have p213 := p206.scale 0x186a0
  have p214 := p212.lift 4
  have p215 := p213.sub p214 (by decide +kernel)
  have p216 := p198.mul p215
  have p217 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p218 := p217.mul p3
  have p219 := p52.mul p218
  have p220 := p17.mul p83
  have p221 := p42.scale 0x30d40
  have p222 := p221.lift 1
  have p223 := p222.lift 2
  have p224 := p220.lift 0
  have p225 := p223.sub p224 (by decide +kernel)
  have p226 := p225.lift 4
  have p227 := p11.scale 0x30d40
  have p228 := p227.lift 0
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p226.sub p230 (by decide +kernel)
  have p232 := p219.mul p231
  have p233 := p232.scale 0x12a05f200
  have p234 := p216.add p233 (by decide +kernel)
  have p235 := p1.mul p44
  have p236 := p235.mul p197
  have p237 := p236.add p219 (by decide +kernel)
  have p238 := p111.lift 4
  have p239 := p11.scale 0x2e90edd000
  have p240 := p239.lift 0
  have p241 := p240.lift 1
  have p242 := p241.lift 2
  have p243 := p242.lift 2
  have p244 := p238.sub p243 (by decide +kernel)
  have p245 := p92.mul p244
  have p246 := p89.scale 0x2e90edd000
  have p247 := p246.lift 0
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 4
  have p251 := p250.add p245 (by decide +kernel)
  have p252 := p237.mul p251
  have p253 := p234.scale 20
  have p254 := p253.lift 2
  have p255 := p254.add p252 (by decide +kernel)
  have p256 := p17.mul p255
  have p257 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p258 := p257.mul p3
  have p259 := p258.mul p11
  have p260 := p98.sub p39 (by decide +kernel)
  have p261 := p1.mul p106
  have p262 := p260.scale 0x1e8480
  have p263 := p262.lift 0
  have p264 := p263.lift 2
  have p265 := p261.lift 1
  have p266 := p264.add p265 (by decide +kernel)
  have p267 := p266.lift 4
  have p268 := p267.sub p243 (by decide +kernel)
  have p269 := p259.mul p268
  have p270 := p256.lift 4
  have p271 := p269.scale 0x38d7ea4c68000
  have p272 := p271.lift 1
  have p273 := p272.lift 2
  have p274 := p270.add p273 (by decide +kernel)
  have p275 := p195.lift 4
  have p276 := p275.lift 4
  have p277 := p274.scale 2
  have p278 := p277.lift 3
  have p279 := p278.lift 3
  have p280 := p276.add p279 (by decide +kernel)
  have p281 := p25.mul p280
  have p282 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p283 := p282.mul p3
  have p284 := p6.sub p283 (by decide +kernel)
  have p285 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p286 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p287 := p286.mul p3
  have p288 := p71.mul p287
  have p289 := p285.scale 0x186a0
  have p290 := p289.add p288 (by decide +kernel)
  have p291 := p284.mul p290
  have p292 := p291.mul p25
  have p293 := p283.mul p21
  have p294 := p293.scale 0x2540be400
  have p295 := p292.add p294 (by decide +kernel)
  have p296 := p17.mul p295
  have p297 := p296.scale 0x8e1bc9bf040000
  have p298 := p297.lift 0
  have p299 := p298.lift 1
  have p300 := p299.lift 2
  have p301 := p300.lift 2
  have p302 := p301.lift 3
  have p303 := p302.lift 3
  have p304 := p303.lift 4
  have p305 := p304.lift 4
  have p306 := p281.sub p305 (by decide +kernel)
  refine p306.yes (m:=480) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich6 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 257
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const 253
  let a31 := IntWord.const 153
  let a32 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a33 := a31.times a32
  let a34 := a30.times (IntWord.const 0x9c40)
  let a35 := a34.bump b 4
  let a36 := a35.minus a33
  let a37 := a29.times a36
  let a38 := a15.times (IntWord.const 0x186a0)
  let a39 := a38.bump b 60
  let a40 := a17.minus a39
  let a41 := a6.bump b 240
  let a42 := a41.minus a27
  let a43 := IntWord.const gS
  let a44 := a43.times a3
  let a45 := a6.bump b 12
  let a46 := a45.plus a15
  let a47 := a46.times (IntWord.const 0x186a0)
  let a48 := a47.bump b 60
  let a49 := a48.minus a17
  let a50 := a44.times a49
  let a51 := IntWord.const gB
  let a52 := a51.times a3
  let a53 := a52.times (IntWord.const 0x2540be400)
  let a54 := a53.bump b 60
  let a55 := a54.bump b 12
  let a56 := a50.plus a55
  let a57 := a42.times a56
  let a58 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a59 := a58.bump b 240
  let a60 := a59.bump b 60
  let a61 := a60.bump b 12
  let a62 := a61.minus a57
  let a63 := a40.times a62
  let a64 := a37.times (IntWord.const 0x174876e800)
  let a65 := a64.bump b 60
  let a66 := a65.bump b 60
  let a67 := a66.bump b 12
  let a68 := a63.bump b 4
  let a69 := a67.plus a68
  let a70 := a5.plus a9
  let a71 := IntWord.const 0x61a7
  let a72 := a71.times a17
  let a73 := a15.times (IntWord.const 0x2540be400)
  let a74 := a73.bump b 60
  let a75 := a74.minus a72
  let a76 := a70.times a75
  let a77 := a76.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 240
  let a79 := a78.bump b 60
  let a80 := a79.bump b 12
  let a81 := a80.bump b 4
  let a82 := a69.minus a81
  let a83 := IntWord.const 1
  let a84 := a52.times a83
  let a85 := a44.times (IntWord.const 2)
  let a86 := a85.plus a84
  let a87 := IntWord.const gW
  let a88 := a87.times a3
  let a89 := a88.times a15
  let a90 := a1.times a89
  let a91 := IntWord.const gV
  let a92 := a91.times a3
  let a93 := a90.times a92
  let a94 := a92.times a92
  let a95 := a0.times (IntWord.const 0x2540be400)
  let a96 := a95.bump b 60
  let a97 := a96.bump b 12
  let a98 := a97.minus a17
  let a99 := a27.times a15
  let a100 := IntWord.const 26
  let a101 := IntWord.const 37
  let a102 := a101.times a15
  let a103 := a100.times (IntWord.const 0x13880)
  let a104 := a103.bump b 12
  let a105 := a104.plus a102
  let a106 := a99.times a105
  let a107 := a98.times (IntWord.const 0x1e8480)
  let a108 := a107.bump b 240
  let a109 := a108.bump b 12
  let a110 := a106.bump b 60
  let a111 := a109.plus a110
  let a112 := a94.times a111
  let a113 := a93.times (IntWord.const 0x2e90edd000)
  let a114 := a113.bump b 240
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.plus a112
  let a118 := a117.times a49
  let a119 := a88.times a88
  let a120 := a119.times a15
  let a121 := a120.times a36
  let a122 := a118.bump b 4
  let a123 := a121.times (IntWord.const 0xb5e620f48000)
  let a124 := a123.bump b 240
  let a125 := a124.bump b 60
  let a126 := a125.bump b 60
  let a127 := a126.bump b 12
  let a128 := a127.bump b 12
  let a129 := a122.plus a128
  let a130 := a86.times a129
  let a131 := a82.times (IntWord.const 0x5d21dba000)
  let a132 := a131.bump b 12
  let a133 := a132.minus a130
  let a134 := IntWord.const gM
  let a135 := a134.times a3
  let a136 := IntWord.const 41
  let a137 := a136.times (IntWord.const 0x1388)
  let a138 := a137.bump b 4
  let a139 := a138.plus a32
  let a140 := IntWord.const 19
  let a141 := a140.times a36
  let a142 := a139.times (IntWord.const 1000)
  let a143 := a142.plus a141
  let a144 := a27.times a143
  let a145 := a135.times a144
  let a146 := a145.times a32
  let a147 := a133.bump b 4
  let a148 := a146.times (IntWord.const 0x3782dace9d900000)
  let a149 := a148.bump b 60
  let a150 := a149.bump b 60
  let a151 := a150.bump b 12
  let a152 := a151.bump b 12
  let a153 := a152.bump b 12
  let a154 := a147.minus a153
  let a155 := IntWord.const gH
  let a156 := a155.times a3
  let a157 := IntWord.const 0xa89
  let a158 := IntWord.const 112
  let a159 := a158.times a32
  let a160 := a157.times (IntWord.const 0x1388)
  let a161 := a160.bump b 4
  let a162 := a161.minus a159
  let a163 := IntWord.const 74
  let a164 := a163.times a32
  let a165 := a164.times a32
  let a166 := a162.times (IntWord.const 0x186a0)
  let a167 := a166.bump b 4
  let a168 := a167.minus a165
  let a169 := IntWord.const 0x1047
  let a170 := a169.bump b 240
  let a171 := a170.minus a27
  let a172 := IntWord.const 66
  let a173 := IntWord.const 74
  let a174 := a173.times a32
  let a175 := a172.times (IntWord.const 0x186a0)
  let a176 := a175.bump b 4
  let a177 := a176.minus a174
  let a178 := a171.times a177
  let a179 := a168.bump b 240
  let a180 := a178.times (IntWord.const 25)
  let a181 := a180.bump b 4
  let a182 := a179.plus a181
  let a183 := a15.times a182
  let a184 := a36.times (IntWord.const 0x9502f900)
  let a185 := a184.bump b 240
  let a186 := a185.bump b 12
  let a187 := a186.bump b 4
  let a188 := a187.minus a183
  let a189 := a156.times a188
  let a190 := a189.times (IntWord.const 0x8ac7230489e800000)
  let a191 := a190.bump b 60
  let a192 := a191.bump b 60
  let a193 := a192.bump b 12
  let a194 := a193.bump b 12
  let a195 := a154.minus a194
  let a196 := IntWord.const rX
  let a197 := a196.times a3
  let a198 := a44.times a197
  let a199 := a42.times a49
  let a200 := a199.bump b 1
  let a201 := a11.times (IntWord.const 0x2540be400)
  let a202 := a201.bump b 240
  let a203 := a202.bump b 60
  let a204 := a203.bump b 12
  let a205 := a200.minus a204
  let a206 := a1.times a205
  let a207 := a27.times a17
  let a208 := a42.times (IntWord.const 0x2540be400)
  let a209 := a208.bump b 60
  let a210 := a209.bump b 12
  let a211 := a210.plus a207
  let a212 := a211.times a197
  let a213 := a206.times (IntWord.const 0x186a0)
  let a214 := a212.bump b 1
  let a215 := a213.minus a214
  let a216 := a198.times a215
  let a217 := IntWord.const rY
  let a218 := a217.times a3
  let a219 := a52.times a218
  let a220 := a17.times a83
  let a221 := a42.times (IntWord.const 0x30d40)
  let a222 := a221.bump b 60
  let a223 := a222.bump b 12
  let a224 := a220.bump b 240
  let a225 := a223.minus a224
  let a226 := a225.bump b 1
  let a227 := a11.times (IntWord.const 0x30d40)
  let a228 := a227.bump b 240
  let a229 := a228.bump b 60
  let a230 := a229.bump b 12
  let a231 := a226.minus a230
  let a232 := a219.times a231
  let a233 := a232.times (IntWord.const 0x12a05f200)
  let a234 := a216.plus a233
  let a235 := a1.times a44
  let a236 := a235.times a197
  let a237 := a236.plus a219
  let a238 := a111.bump b 1
  let a239 := a11.times (IntWord.const 0x2e90edd000)
  let a240 := a239.bump b 240
  let a241 := a240.bump b 60
  let a242 := a241.bump b 12
  let a243 := a242.bump b 12
  let a244 := a238.minus a243
  let a245 := a92.times a244
  let a246 := a89.times (IntWord.const 0x2e90edd000)
  let a247 := a246.bump b 240
  let a248 := a247.bump b 60
  let a249 := a248.bump b 12
  let a250 := a249.bump b 1
  let a251 := a250.plus a245
  let a252 := a237.times a251
  let a253 := a234.times (IntWord.const 20)
  let a254 := a253.bump b 12
  let a255 := a254.plus a252
  let a256 := a17.times a255
  let a257 := IntWord.const rI
  let a258 := a257.times a3
  let a259 := a258.times a11
  let a260 := a98.minus a39
  let a261 := a1.times a106
  let a262 := a260.times (IntWord.const 0x1e8480)
  let a263 := a262.bump b 240
  let a264 := a263.bump b 12
  let a265 := a261.bump b 60
  let a266 := a264.plus a265
  let a267 := a266.bump b 1
  let a268 := a267.minus a243
  let a269 := a259.times a268
  let a270 := a256.bump b 1
  let a271 := a269.times (IntWord.const 0x38d7ea4c68000)
  let a272 := a271.bump b 60
  let a273 := a272.bump b 12
  let a274 := a270.plus a273
  let a275 := a195.bump b 1
  let a276 := a275.bump b 1
  let a277 := a274.times (IntWord.const 2)
  let a278 := a277.bump b 4
  let a279 := a278.bump b 4
  let a280 := a276.plus a279
  let a281 := a10.plus a135
  let a282 := a281.times a144
  let a283 := a44.times a27
  let a284 := a1.times a49
  let a285 := a284.bump b 4
  let a286 := a32.times (IntWord.const 0x186a0)
  let a287 := a286.bump b 60
  let a288 := a287.bump b 12
  let a289 := a285.plus a288
  let a290 := a1.times a17
  let a291 := a290.times a197
  let a292 := a289.times (IntWord.const 0x186a0)
  let a293 := a291.bump b 4
  let a294 := a292.plus a293
  let a295 := a283.times a294
  let a296 := a282.times (IntWord.const 0x989680)
  let a297 := a296.bump b 60
  let a298 := a297.bump b 12
  let a299 := a298.minus a295
  let a300 := a49.bump b 240
  let a301 := a42.times (IntWord.const 0x186a0)
  let a302 := a301.bump b 60
  let a303 := a302.bump b 12
  let a304 := a300.minus a303
  let a305 := a32.times a83
  let a306 := a304.bump b 4
  let a307 := a305.times (IntWord.const 0xc350)
  let a308 := a307.bump b 240
  let a309 := a308.bump b 60
  let a310 := a309.bump b 12
  let a311 := a306.plus a310
  let a312 := a17.times a218
  let a313 := a311.times (IntWord.const 0x186a0)
  let a314 := a312.bump b 240
  let a315 := a314.bump b 4
  let a316 := a313.plus a315
  let a317 := a52.times a316
  let a318 := a317.times (IntWord.const 0x186a0)
  let a319 := a299.minus a318
  let a320 := a319.times a32
  let a321 := a320.times (IntWord.const 0x5d21dba000)
  let a322 := a321.bump b 60
  let a323 := a322.bump b 12
  let a324 := a323.bump b 12
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a280.plus a326
  let a328 := a25.times a327
  let a329 := IntWord.const rP
  let a330 := a329.times a3
  let a331 := a6.minus a330
  let a332 := IntWord.const 0x124f9
  let a333 := IntWord.const rO
  let a334 := a333.times a3
  let a335 := a71.times a334
  let a336 := a332.times (IntWord.const 0x186a0)
  let a337 := a336.plus a335
  let a338 := a331.times a337
  let a339 := a338.times a25
  let a340 := a330.times a21
  let a341 := a340.times (IntWord.const 0x2540be400)
  let a342 := a339.plus a341
  let a343 := a17.times a342
  let a344 := a330.times a10
  let a345 := a344.times a17
  let a346 := a345.times a144
  let a347 := a346.times a32
  let a348 := a343.bump b 240
  let a349 := a348.bump b 4
  let a350 := a349.bump b 4
  let a351 := a347.times (IntWord.const 0x989680)
  let a352 := a351.bump b 60
  let a353 := a352.bump b 12
  let a354 := a353.bump b 1
  let a355 := a350.plus a354
  let a356 := a355.times (IntWord.const 0x8e1bc9bf040000)
  let a357 := a356.bump b 60
  let a358 := a357.bump b 12
  let a359 := a358.bump b 12
  let a360 := a359.bump b 1
  let a361 := a360.bump b 1
  let a362 := a328.minus a361
  IntWord.pass b 480 a362

end Bay.Ridge
end
end Packet617
end Bounty
