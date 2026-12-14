import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage401

namespace Vizing13Inter

def pack402K0 : List ℕ := [
0x4a1b72a1fff7beabffffffdfff5bffffffffffffff,
0x126001efa73803fffdfb9dff13fffefffadfffff,
0x400006021000063161088f001658b8f802f1ff,
0x145000001552950000702b554a85896b0af,
0x80420000841821170001860cf00033e07,
0x0,
0xffffffffffffffffeffffffffeffdffffff7fbfff6,
0x9ce787de703fc3fff07e03fe7fffe07f0ffffc3ff8,
0x0,
0x0,
0xfffffffe7fffffff807fffffecff007ffee7e02dc4,
0x10c4071f803803dfff8003e07fffff800fffffc000,
0x0,
0x0,
0x0,
0xffe7fffe003ffffe000003ffc8fc00000487000900,
0x98041bffc0031ffffffc007ffffffff000000000,
0x0,
0x0,
0x0,
0x0,
0x1fe007fe000003fc0000000000e000000004000000,
0xe01ff813fffffc1fffffffff800000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0xe0001e0000001000000000008000000000000000,
0xff1fffe3ffffffe000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0xfffffffc0000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0xffe000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0]

def deck402 : Deck := sample 168 (pack402K0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc402K0 : links 4 1 deck401 deck402 0 12 :=
  checked (n := 0) (len := 12) (base := 0) (by decide) (by decide) (by decide +kernel)

theorem cov402 : Covered 4 2 deck402 :=
  cov401.push arc402K0 (by decide)

end Vizing13Inter
