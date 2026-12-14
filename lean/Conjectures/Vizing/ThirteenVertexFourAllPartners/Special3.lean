import Conjectures.Vizing.ThirteenVertexFourAllPartners.Weighted5

section

namespace Vizing13

def special3_rows : List (List ℕ) := [
  [3143, 3115, 645, 394, 112, 5234, 6257, 7308, 5896, 6916, 7587, 7875, 8160],
  [1295, 1683, 549, 2377, 1810, 228, 5480, 6306, 4441, 4630, 7251, 7304, 8128],
  [15, 3155, 1317, 841, 3858, 228, 4202, 5536, 6556, 7704, 5782, 6930, 8128],
  [2119, 139, 917, 1626, 3612, 480, 4201, 4262, 5924, 6940, 7448, 7697, 8128],
  [519, 267, 341, 218, 3100, 992, 7276, 5800, 4390, 6817, 7376, 7760, 8128]
]

private def special3_W (B x : ℕ) : ℕ :=
  match B with
  | 0 => match x with | 0 => 0x23086119024a20 | 1 => 0x2318e0200410c1 | 2 => 0x1086480484e18 | 3 => 0x18001106200007c1d | 4 => 0x4400880000000208876da | 5 => 0x410c6504404f18 | 6 => 0x400000010c6301085e18 | 7 => 0x10c641544c658 | 8 => 0x108e028c40e1d | 9 => 0x4000004108008182763e | 10 => 0x2000040046000826299 | 11 => 0x400800188853db | 12 => 0x20100010c600000679f | _ => 0
  | 1 => match x with | 0 => 0x3f7bdeebfaf7b79fb17de38 | 1 => 0x2f7beee3fef7bfb6394dfd9 | 2 => 0x2fbbcfe398f7bfedefa4e9c | 3 => 0x2fbbffff58f7bfa42517e5d | 4 => 0x2ffdcffb19f7bfcea9bfefa | 5 => 0x2f39ce631ed6f7f577cdf39 | 6 => 0x3f3dce631adff7fc339df3b | 7 => 0x2f39ee635edef7e7f76fede | 8 => 0x2f3dce631adfff8ead57e5d | 9 => 0x2fbdcf639ddef7dcb9a7e3e | 10 => 0x2fbdef671cfeffc429affd9 | 11 => 0x2ffdcf733dfebf85a9ad7db | 12 => 0x2f39ee7719def7e575d77df | _ => 0
  | 2 => match x with | 0 => 0x2f39ce631af6b797b175e38 | 1 => 0x2f39df639effbf9639457d9 | 2 => 0x3f7ddf671ad6bfededb5ebc | 3 => 0x2f39ce7bbad7bfa4250fe5d | 4 => 0x2f7dfeebbadeb7c6a9a76da | 5 => 0x3fffef675df7fff575d5f19 | 6 => 0x2ffdeeffd8f7fff43385f1b | 7 => 0x2ffbff6fddf7f7c7f76eede | 8 => 0x3fb9ee735bffffa6af47e5d | 9 => 0x3f3ddee33efff7fcbbb7e3e | 10 => 0x3f39fe633ddeffec2bafff9 | 11 => 0x2fb9cee37edebf85aba5ffb | 12 => 0x3f39ff733bd6ffe577c7fff | _ => 0
  | 3 => match x with | 0 => 0x3f7bdeebfaf7bfbfb37de38 | 1 => 0x2f7bffebffffbfb6394dfd9 | 2 => 0x3fffdfe79affbfedefb5ebc | 3 => 0x2fbbfffffff7bfac251ff5d | 4 => 0x2ffdfffbbbffffeea9bfefb | 5 => 0x3fffef675ff7fff577dffbf | 6 => 0x3ffdeeffdafffffc33ddf7b | 7 => 0x2ffbff7fdfffffe7ffefede | 8 => 0x3fbdfe735bffffafbf77e5d | 9 => 0x3fbdffe3bffff7febfb7e3e | 10 => 0x3fbdff773dfefffcabafff9 | 11 => 0x3ffdcffbffffffc5abadffb | 12 => 0x3f3dff77bfdfffed77dffff | _ => 0
  | 4 => match x with | 0 => 0x2f39cf671ffebff5fdb5ffd | 1 => 0x2f3bde679af7bf872377edb | 2 => 0x3f3dce63fbd6f7ce25c7e38 | 3 => 0x3f79cf7b5adff7f6f90fe1f | 4 => 0x3f7fdeeb5ad7b7a72b97ede | 5 => 0x2f3dcf63bdd6ffd4e52df18 | 6 => 0x2fbdcffb38fff7b57585e18 | 7 => 0x2fb9ce6b38f7ffc5775df59 | 8 => 0x2ffbde739ffebfc6afc5f9f | 9 => 0x3fbfdee35cfebfac3b77eff | 10 => 0x3fbbee635ff7f7ae3b7febf | 11 => 0x3fbbdee35ef7bfb5f9c7fff | 12 => 0x2fb9ff739ef7ffa42107fbf | _ => 0
  | 5 => match x with | 0 => 0x3f7bffefffffbffffdfdffd | 1 => 0x2f7bfeeffeffffb7bb7ffdb | 2 => 0x3fbfcfe3fbffffffffe7ebe | 3 => 0x3ffbffff5afffffefdffe5f | 4 => 0x3fffdffb5ff7bfffafbfffe | 5 => 0x2f3dcf63bfd6fff7fffdf79 | 6 => 0x3fbdcffb3efff7fd779ffbf | 7 => 0x2ff9ee7bfefffff7f77ffdf | 8 => 0x2fffde739fffffceafd7fdf | 9 => 0x3fbfdfe3ddfffffdbbf7fff | 10 => 0x3fffef775fffffef3ffffff | 11 => 0x3fffdffbffffbfb7fdeffff | 12 => 0x2fbdff779ffffffffdfffff | _ => 0
  | 6 => match x with | 0 => 0x2f39cf671fffbff7fdf5ffd | 1 => 0x2fbbdf679fffffb7bb77fdb | 2 => 0x3ffddf67fbf6fffffff7ebe | 3 => 0x3f79cf7bfbfffff6fdefe5f | 4 => 0x3f7ffeebfedfb7f7afb7fde | 5 => 0x3fffef77fdf7fff7fdfdf59 | 6 => 0x2ffdeffffefffff5779ff9f | 7 => 0x2ffbff6ffff7ffd7f77ffdf | 8 => 0x3ffbfe73dfffffe6afc7fdf | 9 => 0x3fbfdee3fefffffdbbf7fff | 10 => 0x3fbbfe637fffffef3ffffff | 11 => 0x3fbbffe37effbfb7ffe7fff | 12 => 0x3fb9ff73bff7fff7ffeffff | _ => 0
  | 7 => match x with | 0 => 0x3f7bffefffffbffffffdffd | 1 => 0x2ffbffefffffffb7bb7ffdb | 2 => 0x3fffdfe7fbfffffffff7ebe | 3 => 0x3ffbfffffffffffefdfff5f | 4 => 0x3ffffffbffffffffafbffff | 5 => 0x3fffef77fff7fff7fffffff | 6 => 0x3ffdeffffefffffd77dffff | 7 => 0x2ffbff7ffffffff7fffffdf | 8 => 0x3ffffe73dfffffefbff7fdf | 9 => 0x3fbfffe3ffffffffbff7fff | 10 => 0x3fffff777fffffffbffffff | 11 => 0x3ffffffbfffffff7ffeffff | 12 => 0x3fbdff77bffffffffffffff | _ => 0
  | 8 => match x with | 0 => 0x2fbdce631ef7bff5bfa5ffd | 1 => 0x3fb9ce7b1bf7bfaf2167efb | 2 => 0x2fb9ef7b3affffee25cfe18 | 3 => 0x2f3dce7f3bf7fff6bb17e1f | 4 => 0x2f7deeebbaf7bfa72987ede | 5 => 0x2f39dfeb1ffffffce525f18 | 6 => 0x2fbfde73dbffffb5378de18 | 7 => 0x3f39ee63faffffe5755df59 | 8 => 0x2f39ef637ef7bfe6afc5fbf | 9 => 0x2f7def635ef7bfac3967eff | 10 => 0x2f79ef67def7ffa67977e9f | 11 => 0x2ff9ce63fef7bfb5bbdffdf | 12 => 0x2f7bef77fff7ffa42117f9f | _ => 0
  | 9 => match x with | 0 => 0x3fffdeebfeffbffffffdffd | 1 => 0x3ffbeefbfff7ffbffb6fffb | 2 => 0x3fbbeffbbaffffffffefe9e | 3 => 0x3fbfffff7bf7fff6bff7e5f | 4 => 0x2ffdeffbbff7bfffadbfffe | 5 => 0x2f39dfeb1fffffffffedf79 | 6 => 0x3fbffe73fffffffd379ffbf | 7 => 0x3f39ee63fefffff7f77ffdf | 8 => 0x2f3fef637fffffeeafd7fff | 9 => 0x2ffdef67dffffffdb9f7fff | 10 => 0x2fffef77ffffffe77dfffdf | 11 => 0x3ffdcf73ffffbfb7fffffdf | 12 => 0x3f7bef77fffffff7fdf7fdf | _ => 0
  | 10 => match x with | 0 => 0x2fbdce631ff7bfffbff5ffd | 1 => 0x3fbbdf7b9fffffbff967ffb | 2 => 0x3ffffffffaffffffffffebe | 3 => 0x2f3def7ffbf7fff6bfffe5f | 4 => 0x2f7dfeebbeffbff7ada7fde | 5 => 0x3fffffefdffffffffdf5f59 | 6 => 0x2ffffefffffffffd778ff9f | 7 => 0x3ffbff6ffffffff7f77ffdf | 8 => 0x3fbfeff37fffffe6afc7fff | 9 => 0x3f7ffffb7efffffdbbf7fff | 10 => 0x3f7bffefffffffef7ffffff | 11 => 0x2fffcee3feffbfb7bffffff | 12 => 0x3f7bff77fff7fffffffffff | _ => 0
  | 11 => match x with | 0 => 0x3fffdfebffffbffffffdffd | 1 => 0x3ffbfffbffffffbffb6fffb | 2 => 0x3ffffffffaffffffffffebe | 3 => 0x3fbffffffff7fffebffff5f | 4 => 0x2ffdfffbbfffffffadbffff | 5 => 0x3fffffefdffffffffffffff | 6 => 0x3ffffefffffffffd77dffff | 7 => 0x3ffbff7ffffffff7fffffdf | 8 => 0x3fbffff37fffffefbff7fff | 9 => 0x3ffffffffffffffffff7fff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3fffcffbfffffff7fffffff | 12 => 0x3f7fff77fffffffffffffff | _ => 0
  | 12 => match x with | 0 => 0x2fbdef671ffffff5ffb7fff | 1 => 0x3fbbdeff9bf7bfef27f7eff | 2 => 0x3fffff7bffffffee25cff79 | 3 => 0x3f7dcf7f7bfffff7fb1fe9f | 4 => 0x3f7ffeebfaf7bfa73bd7ede | 5 => 0x2f3ddfebbffffffce53df18 | 6 => 0x2ffffffbfbffffb7ffade18 | 7 => 0x3ff9ee6bfaffffe5775df59 | 8 => 0x2ffbfff3ffffbff6efc5fbf | 9 => 0x3ffffffb5effbfac3b77eff | 10 => 0x3ffbefefdff7ffae7b7febf | 11 => 0x3ffbdfe7fef7bfb5fbdffff | 12 => 0x2ffbff77fff7ffac211ffbf | _ => 0
  | 13 => match x with | 0 => 0x3fffffeffffffffffffffff | 1 => 0x3ffbfffffffffffffffffff | 2 => 0x3ffffffbffffffffffeffff | 3 => 0x3fffffff7bffffffffffedf | 4 => 0x3ffffffbfff7bfffbfffffe | 5 => 0x3f3ddfebbffffffffffdf79 | 6 => 0x3ffffffbffffffffffbffbf | 7 => 0x3ff9fe7bfefffff7f77ffdf | 8 => 0x2ffffff3fffffffeefd7fff | 9 => 0x3fffffffdffffffdbbf7fff | 10 => 0x3fffefffffffffef7ffffff | 11 => 0x3fffffffffffbfb7fffffff | 12 => 0x3fffff77fffffffffdfffff | _ => 0
  | 14 => match x with | 0 => 0x2fbdef675ffffffffff7fff | 1 => 0x3fbbdfff9ffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3fffeffffbfffff7ffffedf | 4 => 0x3f7ffeebffffbff7bff7fde | 5 => 0x3ffffffffffffffffdfdf59 | 6 => 0x2fffffffffffffffffbff9f | 7 => 0x3fffff7ffffffff7f77ffff | 8 => 0x3ffffff3fffffff6efcffff | 9 => 0x3ffffffbfefffffdbbf7fff | 10 => 0x3ffbffefffffffef7ffffff | 11 => 0x3ffffff7feffbfbffffffff | 12 => 0x3ffbfffffff7fffffffffff | _ => 0
  | 15 => match x with | 0 => 0x3fffffeffffffffffffffff | 1 => 0x3ffbfffffffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3ffffffffffffffffffffdf | 4 => 0x3ffffffbffffffffbffffff | 5 => 0x3ffffffffffffffffffffff | 6 => 0x3ffffffffffffffffffffff | 7 => 0x3fffff7ffffffff7fffffff | 8 => 0x3ffffff3fffffffffffffff | 9 => 0x3ffffffffffffffffff7fff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3ffffffffffffffffffffff | 12 => 0x3ffffffffffffffffffffff | _ => 0
  | 16 => match x with | 0 => 0x3fffff63fffffff7bff7fff | 1 => 0x3ffbff73ffffffffbff7fff | 2 => 0x3ffbff7bffffffffbffffdf | 3 => 0x3fffff7bfffffff7bff7fdf | 4 => 0x3fffffebfffffff7bff7fdf | 5 => 0x3ffbffebfffffffffffffdf | 6 => 0x3fffff63fffffff7bffffdf | 7 => 0x3ffbff63fffffff7fffffdf | 8 => 0x3ffbff67fffffff7bff7fff | 9 => 0x3fffff63ffffffffbff7fff | 10 => 0x3ffbff63fffffff7fff7fdf | 11 => 0x3ffbff63fffffff7bffffdf | 12 => 0x3ffbff73fffffff7bff7fdf | _ => 0
  | 17 => match x with | 0 => 0x3fffffebffffffffbffffff | 1 => 0x3ffbfffbfffffffffffffff | 2 => 0x3ffbfffffffffffffffffdf | 3 => 0x3ffffffffffffff7bff7fdf | 4 => 0x3fffffffffffffffbffffff | 5 => 0x3ffbffebfffffffffffffff | 6 => 0x3fffff77ffffffffbffffff | 7 => 0x3ffbff63fffffff7fffffdf | 8 => 0x3fffff67ffffffffbff7fff | 9 => 0x3fffff63ffffffffbff7fff | 10 => 0x3fffff77fffffff7fffffdf | 11 => 0x3fffff77fffffff7bffffdf | 12 => 0x3ffbff77fffffff7fff7fdf | _ => 0
  | 18 => match x with | 0 => 0x3fffff63fffffff7bff7fff | 1 => 0x3ffbff7bfffffffffff7fff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3fffff7bfffffff7bffffdf | 4 => 0x3fffffebfffffff7bff7fdf | 5 => 0x3fffffeffffffffffffffdf | 6 => 0x3ffffffffffffff7bffffdf | 7 => 0x3ffbff6ffffffff7fffffdf | 8 => 0x3ffbfff7fffffff7bff7fff | 9 => 0x3ffffffbffffffffbff7fff | 10 => 0x3ffbffebfffffffffffffff | 11 => 0x3ffbffe3fffffff7bffffff | 12 => 0x3ffbff73fffffffffffffff | _ => 0
  | 19 => match x with | 0 => 0x3fffffebffffffffbffffff | 1 => 0x3ffbfffbfffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3fffffffffffffffbffffdf | 4 => 0x3fffffffffffffffbffffff | 5 => 0x3fffffeffffffffffffffff | 6 => 0x3ffffffffffffffffffffff | 7 => 0x3ffbff7ffffffff7fffffdf | 8 => 0x3ffffff7fffffffffff7fff | 9 => 0x3ffffffbfffffffffff7fff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3ffffffffffffff7fffffff | 12 => 0x3fffff77fffffffffffffff | _ => 0
  | 20 => match x with | 0 => 0x3fffff67fffffff7fff7fff | 1 => 0x3ffbff77ffffffffbff7fff | 2 => 0x3ffffffbffffffffbffffff | 3 => 0x3fffff7bfffffff7fffffdf | 4 => 0x3fffffebfffffff7bff7fdf | 5 => 0x3fffffebfffffffffffffdf | 6 => 0x3ffffffbfffffff7fffffdf | 7 => 0x3ffbff6bfffffff7fffffdf | 8 => 0x3ffbfff7fffffff7fff7fff | 9 => 0x3ffffffbffffffffbff7fff | 10 => 0x3ffbffebfffffffffffffff | 11 => 0x3ffbfff3fffffff7fffffff | 12 => 0x3ffbff73ffffffffbffffff | _ => 0
  | 21 => match x with | 0 => 0x3fffffeffffffffffffffff | 1 => 0x3ffbfffffffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3ffffffffffffffffffffdf | 4 => 0x3fffffffffffffffbffffff | 5 => 0x3fffffebfffffffffffffff | 6 => 0x3ffffffffffffffffffffff | 7 => 0x3ffbff7ffffffff7fffffdf | 8 => 0x3ffffff7fffffffffff7fff | 9 => 0x3ffffffbffffffffbff7fff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3ffffffffffffff7fffffff | 12 => 0x3fffff77fffffffffffffff | _ => 0
  | 22 => match x with | 0 => 0x3fffff67fffffffffff7fff | 1 => 0x3ffbfffffffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3fffff7bfffffff7fffffdf | 4 => 0x3fffffebfffffff7bff7fdf | 5 => 0x3ffffffffffffffffffffdf | 6 => 0x3ffffffffffffffffffffdf | 7 => 0x3fffff7ffffffff7fffffff | 8 => 0x3ffbfff7fffffff7fffffff | 9 => 0x3ffffffbffffffffbff7fff | 10 => 0x3ffbffebfffffffffffffff | 11 => 0x3ffbfff3fffffffffffffff | 12 => 0x3ffbfffbfffffffffffffff | _ => 0
  | 23 => match x with | 0 => 0x3fffffeffffffffffffffff | 1 => 0x3ffbfffffffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3ffffffffffffffffffffdf | 4 => 0x3fffffffffffffffbffffff | 5 => 0x3ffffffffffffffffffffff | 6 => 0x3ffffffffffffffffffffff | 7 => 0x3fffff7ffffffff7fffffff | 8 => 0x3ffffff7fffffffffffffff | 9 => 0x3ffffffbfffffffffff7fff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3ffffffffffffffffffffff | 12 => 0x3ffffffffffffffffffffff | _ => 0
  | 24 => match x with | 0 => 0x3fffff73fffffff7bff7fff | 1 => 0x3ffbff7bffffffffbff7fff | 2 => 0x3ffbff7bffffffffbffffdf | 3 => 0x3fffff7ffffffff7bff7fdf | 4 => 0x3fffffeffffffff7bff7fdf | 5 => 0x3ffbffebfffffffffffffdf | 6 => 0x3fffff77fffffff7bffffdf | 7 => 0x3ffbff63fffffff7fffffdf | 8 => 0x3ffbff67fffffff7bff7fff | 9 => 0x3fffff63ffffffffbff7fff | 10 => 0x3ffbff67fffffff7fff7fdf | 11 => 0x3ffbff67fffffff7bffffdf | 12 => 0x3ffbff77fffffff7bff7fdf | _ => 0
  | 25 => match x with | 0 => 0x3ffffffbfffffffffffffff | 1 => 0x3ffbfffbfffffffffffffff | 2 => 0x3ffbfffffffffffffffffdf | 3 => 0x3ffffffffffffff7bff7fdf | 4 => 0x3ffffffffffffffffffffff | 5 => 0x3ffbffebfffffffffffffff | 6 => 0x3fffff77fffffffffffffff | 7 => 0x3ffbff67fffffff7fffffdf | 8 => 0x3fffff67fffffffffff7fff | 9 => 0x3fffff67ffffffffbff7fff | 10 => 0x3fffff77fffffff7fffffdf | 11 => 0x3fffff77fffffff7fffffdf | 12 => 0x3ffbff77fffffff7fffffdf | _ => 0
  | 26 => match x with | 0 => 0x3fffff73fffffffffffffff | 1 => 0x3ffffffbfffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3fffffffffffffffbffffff | 4 => 0x3fffffeffffffffffff7fdf | 5 => 0x3fffffeffffffffffffffdf | 6 => 0x3ffffffffffffffffffffdf | 7 => 0x3ffbffeffffffffffffffdf | 8 => 0x3ffffffffffffff7fff7fff | 9 => 0x3ffffffbffffffffbffffff | 10 => 0x3ffbffeffffffffffffffff | 11 => 0x3ffffff7fffffff7bffffff | 12 => 0x3ffbff77fffffffffffffff | _ => 0
  | 27 => match x with | 0 => 0x3ffffffbfffffffffffffff | 1 => 0x3ffffffbfffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3fffffffffffffffbffffff | 4 => 0x3ffffffffffffffffffffff | 5 => 0x3fffffeffffffffffffffff | 6 => 0x3ffffffffffffffffffffff | 7 => 0x3ffbfffffffffffffffffdf | 8 => 0x3ffffffffffffffffff7fff | 9 => 0x3ffffffffffffffffffffff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3ffffffffffffff7fffffff | 12 => 0x3fffff77fffffffffffffff | _ => 0
  | 28 => match x with | 0 => 0x3fffff77fffffff7fffffff | 1 => 0x3fffffffffffffffbffffff | 2 => 0x3fffffffffffffffbffffff | 3 => 0x3ffffffffffffffffffffff | 4 => 0x3fffffefffffffffbff7fdf | 5 => 0x3fffffebfffffffffffffdf | 6 => 0x3ffffffffffffffffffffdf | 7 => 0x3ffbffeffffffffffffffdf | 8 => 0x3ffbfffffffffff7fff7fff | 9 => 0x3ffffffbffffffffbffffff | 10 => 0x3ffbffeffffffffffffffff | 11 => 0x3ffbfff7fffffff7fffffff | 12 => 0x3ffbff77ffffffffbffffff | _ => 0
  | 29 => match x with | 0 => 0x3ffffffffffffffffffffff | 1 => 0x3ffffffffffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3ffffffffffffffffffffff | 4 => 0x3ffffffffffffffffffffff | 5 => 0x3fffffebfffffffffffffff | 6 => 0x3ffffffffffffffffffffff | 7 => 0x3ffbfffffffffffffffffdf | 8 => 0x3ffffffffffffffffff7fff | 9 => 0x3fffffffffffffffbffffff | 10 => 0x3ffffffffffffffffffffff | 11 => 0x3ffffffffffffff7fffffff | 12 => 0x3fffff77fffffffffffffff | _ => 0
  | 30 => match x with | 0 => 0x3fffff77fffffffffffffff | 1 => 0x3ffffffffffffffffffffff | 2 => 0x3ffffffffffffffffffffff | 3 => 0x3ffffffffffffffffffffff | 4 => 0x3fffffeffffffffffff7fdf | 5 => 0x3ffffffffffffffffffffdf | 6 => 0x3ffffffffffffffffffffdf | 7 => 0x3ffffffffffffffffffffff | 8 => 0x3ffffffffffffff7fffffff | 9 => 0x3ffffffbffffffffbffffff | 10 => 0x3ffbffeffffffffffffffff | 11 => 0x3ffffff7fffffffffffffff | 12 => 0x3ffbfffffffffffffffffff | _ => 0
  | _ => 0

private def special3_k1 : ℕ := 0x2f39ce6318d6b7842104618
private def special3_k2 : ℕ := 0x1800
private def special3_k3 : ℕ := 0x22108200000000
private def special3_k4 : ℕ := 0x10c23100e50840539ef21c7
private def special3_k5 : ℕ := 0x4009c000000084008020

private def special3_swarC : Array ℕ := #[
  0x100000001000000010000000100000001,
  0x100000001000000030000000100000001,
  0x100000001000000040000000100000002,
  0x100000001000000010000000100000001,
  0x100000001000000020000000100000000,
  0x100000001000000010000000100000000,
  0x100000001000000010000000100000000,
  0x100000001000000020000000000000000,
  0x200000001000000020000000000000000,
  0x100000001000000030000000000000000,
  0x100000001000000030000000000000000,
  0x100000001000000010000000000000000,
  0x100000001000000010000000000000000,
  0x1000000010000000000000000,
  0x1000000010000000000000000,
  0x1000000010000000000000000,
  0x1000000010000000000000000,
  0x1000000000000000000000000
]

private def special3_swarM : ℕ := 0xb0000000f0000001a0000000700000004

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private theorem special3_pass :
    weightedBatch5 5 18 special3_rows special3_W special3_k1 special3_k2 special3_k3 special3_k4 special3_k5 special3_swarC special3_swarM = true := rfl

theorem special3_transfer {g : ℕ} {H : SimpleGraph V}
    (hg : g < 5)
    (hH : EncodesRows H (fun i => (special3_rows[g]?.getD [])[i]?.getD 0)) : Transfer H :=
  weightedBatch5_transfer special3_pass hg hH

end Vizing13

end
