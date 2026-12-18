import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct010xyxyrll : Tree :=
  (.bis 0 4 (.bis 0 1 (leaf5 .rawAll y58 y58 y1p9 y5b y5c ylj y1ms y1pa ylm yln) (leaf5 .parAll y189 y196 y1oj yhi y9 y1mt y1mu y1pb ylt yls)) (.bis 2 4 (leaf5 .parAll y9 y196 y1oj yhi y1ol yls y1mu y1pb ylt y1pc) (.bis 3 4 (.bis 1 2 (leaf5 .half y18f y18d y1pd yaq ykp y1my y1mw y1pe y1n0 y1mz) (leaf5 .rawAll y5c y1pf y1pg y5b y1ph yln y1pi y1pj ylm y1o9)) (.bis 1 4 (.half (leaf5 .parAll y9 y196 y1ol yac y1dq yn2 y1n3 y1pk yoa y1n5) (leaf5 .parAll yn2 y1n3 y1pk yoa y1n5 yls y1mu y1pc yn5 y1n1)) (leaf5 .parAll y9 y1dq y1ol yac ynd yls y1n1 y1pc yn5 yne)))))

theorem ct010xyxyrllProof : Seen false ((((rootSlice false true false .xyxy).upper).sub 3 0).sub 2 0) := by
  refine ⟨ct010xyxyrll, ?_⟩
  decide +kernel

private def ct010xyxyrlrl : Tree :=
  (leaf5 .parAll y1oj y196 y1pl yhi y1dq y1pb y1mu y1pm ylt y1n1)

theorem ct010xyxyrlrlProof : Seen false (((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 4 1) := by
  refine ⟨ct010xyxyrlrl, ?_⟩
  decide +kernel

private def ct010xyxyrlrrl : Tree :=
  (leaf5 .parAll y1oj y1dq y1pl yhi y1ol y1pb y1n1 y1pm ylt y1pc)

theorem ct010xyxyrlrrlProof : Seen false ((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 4 0) := by
  refine ⟨ct010xyxyrlrrl, ?_⟩
  decide +kernel

private def ct010xyxyrlrrrll : Tree :=
  (.half (.bis 1 3 (leaf5 .lin y1ot y1ed y1p4 y1pn yai y1po y1nn y1pp y1pq yo9) (.bis 3 4 (leaf5 .lin y1ot y1pn y1p4 y1pr y1ps y1po y1pq y1pp y1pt y1pu) (leaf5 .lin y1ot y1pn y1p4 y1ps yai y1po y1pq y1pp y1pu yo9))) (.bis 1 2 (.bis 1 3 (leaf5 .parAll y1pk y1n5 y1pv y1pw yoe y1pc y1n1 y1px y1py yne) (.bis 3 4 (leaf5 .rawAll y1pz y1q0 y1q1 y1q2 y1q3 y1pj y1q4 y1q5 y1q6 y1q7) (leaf5 .parAll y1pk y1pw y1pv y1q8 yoe y1pc y1py y1px y1q9 yne))) (.bis 3 4 (leaf5 .rawAll y1pz y1q1 y1qa y1q2 y1q3 y1pj y1q5 y1qb y1q6 y1q7) (.bis 2 4 (leaf5 .rawAll y1pz y1q1 y1qa y1q3 y1qc y1pj y1q5 y1qb y1q7 y1qd) (leaf5 .parAll y1pk y1pv y1qe y1q8 yoe y1pc y1px y1qf y1q9 yne)))))

theorem ct010xyxyrlrrrllProof : Seen false ((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 3 2).sub 3 2) := by
  refine ⟨ct010xyxyrlrrrll, ?_⟩
  decide +kernel

private def ct010xyxyrlrrrlr : Tree :=
  (.half (.bis 3 4 (leaf5 .lin y1ot y1ed y1pr y1qg y1qh y1po y1nn y1pt y1qi y1qj) (.bis 1 2 (leaf5 .lin y1ot y1ed y1pn y1qh yai y1po y1nn y1pq y1qj yo9) (.bis 2 4 (leaf5 .lin y1ot y1pn y1pr y1qh y1ps y1po y1pq y1pt y1qj y1pu) (leaf5 .lin y1ot y1pn y1ps y1qh yai y1po y1pq y1pu y1qj yo9)))) (.bis 2 3 (.bis 3 4 (leaf5 .parAll y1pk y1n5 y1qk y1ql y1qm y1pc y1n1 y1qn y1qo y1qp) (.bis 1 2 (leaf5 .parAll y1pk y1n5 y1pw y1qm yoe y1pc y1n1 y1py y1qp yne) (.bis 2 4 (leaf5 .rawAll y1pz y1q0 y1q2 y1qq y1q3 y1pj y1q4 y1q6 y1qr y1q7) (leaf5 .parAll y1pk y1pw y1q8 y1qm yoe y1pc y1py y1q9 y1qp yne)))) (.bis 2 3 (.bis 3 4 (leaf5 .parAll y1pk y1n5 y1ql y1qs y1qt y1pc y1n1 y1qo y1qu y1qv) (.bis 2 4 (leaf5 .parAll y1pk y1n5 y1ql y1qt y1qm y1pc y1n1 y1qo y1qv y1qp) (leaf5 .parAll y1pk y1n5 y1qm y1qt yoe y1pc y1n1 y1qp y1qv yne))) (.bis 3 4 (leaf5 .parAll y1pk y1n5 y1qs y1qw y1qx y1pc y1n1 y1qu y1qy y1qz) (.bis 2 4 (leaf5 .parAll y1pk y1n5 y1qs y1qx y1qt y1pc y1n1 y1qu y1qz y1qv) (leaf5 .parAll y1pk y1n5 y1qt y1qx yoe y1pc y1n1 y1qv y1qz yne))))))

theorem ct010xyxyrlrrrlrProof : Seen false ((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 3 2).sub 2 3) := by
  refine ⟨ct010xyxyrlrrrlr, ?_⟩
  decide +kernel

private def ct010xyxyrlrrrrl : Tree :=
  (.half (.bis 2 4 (leaf5 .parAll y1ol y1dq y1r0 y1dn y1r1 y1pk y1n5 y1qw y1r2 y1qx) (.bis 1 3 (leaf5 .parAll y1ol y1dq y1r1 y1jx ynd y1pk y1n5 y1qx y1r3 yoe) (.bis 3 4 (leaf5 .parAll y1ol y1jx y1r1 y1dn y1r4 y1pk y1r3 y1qx y1r2 y1r5) (leaf5 .parAll y1ol y1jx y1r1 y1r4 ynd y1pk y1r3 y1qx y1r5 yoe)))) (.bis 2 4 (leaf5 .parAll y1pk y1n5 y1qw y1r2 y1qx y1pc y1n1 y1qy y1r6 y1qz) (leaf5 .parAll y1pk y1n5 y1qx y1r2 yoe y1pc y1n1 y1qz y1r6 yne)))

theorem ct010xyxyrlrrrrlProof : Seen false ((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3).sub 3 1) := by
  refine ⟨ct010xyxyrlrrrrl, ?_⟩
  decide +kernel

private def ct010xyxyrlrrrrrl : Tree :=
  (.bis 2 3 (.bis 2 3 (.bis 2 3 (.bis 3 4 (leaf5 .lin y1ot y1hz y1qg y1r7 y1r8 y1po y1r9 y1qi y1ra y1rb) (.bis 2 4 (leaf5 .lin y1ot y1hz y1qg y1r8 y1qh y1po y1r9 y1qi y1rb y1qj) (.bis 1 4 (leaf5 .parAll y1ol y1dn y1r1 y1rc y1r4 y1pk y1r2 y1qx y1rd y1r5) (leaf5 .lin y1ot y1re y1qh y1r8 yai y1po y1rf y1qj y1rb yo9)))) (.bis 2 4 (leaf5 .lin y1ot y1hz y1r7 y1rg y1r8 y1po y1r9 y1ra y1rh y1rb) (.bis 3 4 (leaf5 .lin y1ot y1hz y1r8 y1rg y1ri y1po y1r9 y1rb y1rh y1rj) (.bis 1 4 (leaf5 .parAll y1ol y1dn y1rc y1rk y1r4 y1pk y1r2 y1rd y1rl y1r5) (leaf5 .lin y1ot y1re y1r8 y1ri yai y1po y1rf y1rb y1rj yo9))))) (.bis 3 4 (leaf5 .lin y1ot y1hz y1rg y1rm y1rn y1po y1r9 y1rh y1ro y1rp) (.bis 2 4 (leaf5 .lin y1ot y1hz y1rg y1rn y1ri y1po y1r9 y1rh y1rp y1rj) (.bis 1 4 (leaf5 .parAll y1ol y1dn y1rk y1rq y1r4 y1pk y1r2 y1rl y1rr y1r5) (leaf5 .lin y1ot y1re y1ri y1rn yai y1po y1rf y1rj y1rp yo9))))) (.bis 3 4 (leaf5 .lin y1ot y1hz y1rm y5h yah y1po y1r9 y1ro y1rs yo3) (.bis 2 4 (leaf5 .lin y1ot y1hz y1rm yah y1rn y1po y1r9 y1ro yo3 y1rp) (.bis 1 4 (leaf5 .parAll y1ol y1dn y1rq yac y1r4 y1pk y1r2 y1rr yoa y1r5) (leaf5 .lin y1ot y1re y1rn yah yai y1po y1rf y1rp yo3 yo9)))))

theorem ct010xyxyrlrrrrrlProof : Seen false (((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3).sub 1 3).lower) := by
  refine ⟨ct010xyxyrlrrrrrl, ?_⟩
  decide +kernel

private def ct010xyxyrlrrrrrr : Tree :=
  (.bis 3 4 (leaf5 .rawAll y1pz y1rt y1ru y1rv y1o5 y1pj y1rw y1rx ylm y1o9) (.bis 2 4 (leaf5 .rawAll y1pz y1rt y1ru y1o5 y1ry y1pj y1rw y1rx y1o9 y1rz) (leaf5 .parAll y1pk y1r2 y1qx yoa yoe y1pc y1r6 y1qz yn5 yne)))

theorem ct010xyxyrlrrrrrrProof : Seen false (((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3).sub 1 3).upper) := by
  refine ⟨ct010xyxyrlrrrrrr, ?_⟩
  decide +kernel

end Affine013.Cert
