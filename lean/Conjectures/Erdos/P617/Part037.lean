import Mathlib
import Conjectures.Erdos.P617.Part036
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Bits
namespace Lotus
def seedRule : Rule := ⟨0x16760,0,0x186a0,0x186a0,0x186a0⟩
def seedMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x11170,0,0,0,0,0x2dce⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0,0x2dce⟩,
    ⟨0x3a98,0x3a98,0x11170,0,0,0,0,0x2a1f⟩,
    ⟨0x3a98,0x3a98,0x11170,0x186a0,0,0,0,0x2a20⟩,
    ⟨0,0x186a0,0xe678,0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x124f8,0x186a0,0,0,0,0x246b⟩,
    ⟨0x3a98,0x3a98,0xd6d8,0,0,0,0,0x3787⟩,
    ⟨0,0x186a0,0xfa00,0,0,0,0,0x7f39⟩,
    ⟨0,0x186a0,0x13c68,0,0,0,0,0x296c⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0,0x339b⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0,0x2768⟩,
    ⟨0x1388,0x1388,0x124f8,0,0,0,0,0x1354⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0,0x28dc⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0x30d40,0x1e48⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0x30d40,0x1f7b⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0,0x18f0⟩,
    ⟨0x2710,0x2710,0x124f8,0,0,0,0,0x2ea1⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0,0,0x206a⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0,0,0xba3⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0x3016e,0x822⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x124f8,0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0x11170,0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0,0,0xe42⟩,
    ⟨0x3a98,0x3a98,0x103c4,0,0,0,0,0x4e6⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0,0x339e⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0,0x2768⟩,
    ⟨0x1388,0x1388,0x124f8,0x186a0,0,0,0,0x1354⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0,0x28dc⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0x30d40,0x1e49⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0x30d40,0x1f7c⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0,0x18f0⟩,
    ⟨0x2710,0x2710,0x124f8,0x186a0,0,0,0,0x2ea3⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0,0,0x206c⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0,0,0xba2⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0x30167,0x823⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0x101d0,0x186a0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0,0,0xe43⟩,
    ⟨0x3a98,0x3a98,0x103c4,0x186a0,0,0,0,0x4e6⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xdcb4,0x186a0,0,0,0,0x2b4c⟩,
    ⟨0,0x186a0,0xfa00,0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0xaaf4,0,0,0⟩,
    ⟨0,0x186a0,0x101d0,0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x103c4,0x186a0,0x9c4a,0,0,0⟩,
    ⟨0,0x186a0,0xfa00,0x186a0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x11170,0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xf80c,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xf80c,0x186a0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0x11170,0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xfa00,0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0x186a0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xfa00,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf424,0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xee48,0,0,0x2488c,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf424,0x186a0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xee48,0x186a0,0,0x24887,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x101d0,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0x101d0,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xfde8,0,0xabcd,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xf230,0x186a0,0xaf07,0,0,0⟩,
    ⟨0x2710,0x2710,0xea60,0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0xf424,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf230,0,0x8068,0,0,0⟩,
    ⟨0x1388,0x1388,0xf80c,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0x84a5,0,0,0⟩,
    ⟨0,0x186a0,0xe09c,0x186a0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0x39b1⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0,0,0xf1b⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0,0,0x1bbe⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0x186a0,0,0,0,0x2215⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0,0,0x220b7,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xe09c,0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xfde8,0,0xdc2a,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xe290,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0,0,0x1e553,0,0⟩,
    ⟨0x88b8,0x88b8,0xd6d8,0,0x66de,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdcb4,0,0,0x1ba2e,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xd6d8,0,0x188ec,0x8781,0,0⟩,
    ⟨0x9c40,0x9c40,0xe09c,0,0,0x1d3bf,0,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0,0x15afd,0x6b3b,0,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0x2fedd,0x157ab,0,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0,0x23703,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0x186a0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xe09c,0x186a0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xe290,0x186a0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0x186a0,0,0x1e532,0,0⟩,
    ⟨0x88b8,0x88b8,0xd6d8,0x186a0,0x676f,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdcb4,0x186a0,0,0x1ba35,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xd6d8,0x186a0,0x188ec,0x8781,0,0⟩,
    ⟨0x9c40,0x9c40,0xe09c,0x186a0,0,0x1d3b0,0,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0x186a0,0x15afd,0x6b3b,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x1fd4f,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x20e81,0,0⟩,
    ⟨0x88b8,0x88b8,0x9c40,0x186a0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0x2419a,0,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0x2863a,0x14826,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xc350,0,0,0,0,0x48cb⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0,0x18944,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0x30d40,0xd501,0,0⟩,
    ⟨0xc350,0xc350,0xf424,0,0x2e47a,0xb34d,0,0⟩,
    ⟨0x88b8,0x88b8,0xfde8,0,0x1a835,0x7e14,0,0⟩,
    ⟨0xafc8,0xafc8,0x101d0,0,0x30d40,0x1ccb7,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xdea8,0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xe290,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0,0,0x215e2,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0,0x2014e,0x93cd,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xdcb4,0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdea8,0,0x294dd,0x100d6,0,0⟩,
    ⟨0x61a8,0x61a8,0xd6d8,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xe290,0,0x16da0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xd6d8,0,0x30d40,0x12912,0,0⟩,
    ⟨0xc350,0xc350,0xdcb4,0,0x21ddd,0xdb17,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0,0,0x20c99,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0x2dba1,0xdfc3,0,0⟩,
    ⟨0x9c40,0x9c40,0xd6d8,0,0x26980,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xee48,0,0x30d40,0x248bc,0,0⟩,
    ⟨0xafc8,0xafc8,0xd6d8,0,0x30d40,0x124b0,0,0⟩,
    ⟨0x186a0,0x186a0,0xf424,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xe678,0,0,0x1c47b,0,0⟩,
    ⟨0x13880,0x13880,0xee48,0,0x23bed,0,0,0⟩,
    ⟨0x13880,0x13880,0xe678,0,0x30d40,0x19999,0,0⟩,
    ⟨0x13880,0x13880,0xdcb4,0,0x30d40,0x26bc2,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xdcb4,0x186a0,0x1a813,0xacf4,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0x1a1f6,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xe678,0x186a0,0,0x24250,0,0⟩,
    ⟨0x88b8,0x88b8,0xdea8,0x186a0,0x23d57,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x20484,0,0⟩,
    ⟨0xafc8,0xafc8,0xd6d8,0x186a0,0x26d7a,0,0,0⟩,
    ⟨0xc350,0xc350,0xdea8,0x186a0,0,0x20947,0,0⟩,
    ⟨0xc350,0xc350,0xe678,0x186a0,0,0x25023,0,0⟩,
    ⟨0x7530,0x7530,0xdcb4,0x186a0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xe678,0x186a0,0x19d49,0,0,0⟩,
    ⟨0x7530,0x7530,0xdea8,0x186a0,0x1e611,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdcb4,0x186a0,0x26a2b,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdea8,0x186a0,0x294dd,0x100d6,0,0⟩,
    ⟨0x61a8,0x61a8,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xdea8,0x186a0,0x16da0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xd6d8,0x186a0,0x30d40,0x12912,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0x186a0,0,0x26629,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x2309c,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xd6d8,0x186a0,0x181a3,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xd6d8,0x186a0,0x2a4ba,0,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x2a5d1,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x30d40,0x18920,0,0⟩,
    ⟨0xafc8,0xafc8,0xc350,0x186a0,0x30d40,0x12c4e,0,0⟩,
    ⟨0x61a8,0x61a8,0xc350,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x9c40,0x186a0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0x30d40,0x1dec1,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x8093,0x238f,0x2df5⟩,
    ⟨0,0,0,0,0,0,0,0x36e4⟩,
    ⟨0,0,0,0,0,0,0x1af9f,0x1f40⟩,
    ⟨0,0,0,0,0,0,0,0x1e7d⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0x1603⟩,
    ⟨0,0,0,0,0,0,0,0x14de⟩,
    ⟨0,0,0,0,0,0,0,0x9ea⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0x1303⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x12e9a,0,0⟩,
    ⟨0,0,0,0,0,0,0,0xf6a⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0⟩,
    ⟨0,0,0,0,0x80ce,0,0,0⟩,
    ⟨0,0,0,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0x496⟩,
    ⟨0,0,1,0,0,0,0,877⟩,
    ⟨0,0,0,0,0x2a7b3,0xd10d,0,0x604⟩,
    ⟨0,0,0,0,0x239e2,0xa8c8,0,0x54a⟩,
    ⟨0,0,0,0,0,0xf940,0,0⟩,
    ⟨0,0,0,0,0x23b38,0,0,0⟩,
    ⟨0,0,1,0,0x11117,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x30d40,0x1b9aa,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x30d40,0x18872,0,0⟩,
    ⟨0,0,0,0,0x2e0ff,0xc0df,0,0⟩,
    ⟨0,0,1,0,0,0,0x142fa,0x1f40⟩,
    ⟨0,0,2,0,0,0,0x1f1bf,0x1f40⟩,
    ⟨0,0,1,0,0,0,0,0x1fd3⟩,
    ⟨0,0,2,0,0,0,0x11843,0x1a00⟩,
    ⟨0,0,2,0,0,0,0x15b62,0x198e⟩,
    ⟨0,0,2,0,0,0,0x1463b,0x18f0⟩,
    ⟨0,0,2,0,0,0,0,0x1e29⟩,
    ⟨0,0,1,0,0,0,0,0x1471⟩,
    ⟨0,0,2,0,0,0,0x1741d,0x1b2c⟩,
    ⟨0,0,2,0,0,0,0,0x215f⟩,
    ⟨0,0,2,0,0,0,0x16bd7,0x18b0⟩,
    ⟨0,0,3,0,0,0,0x195f8,0x1b53⟩,
    ⟨0,0,3,0,0,0,0,0x217e⟩,
    ⟨0,0,3,0,0,0,0x1848f,0x18ee⟩,
    ⟨0,0,2,0,0,0,0,0x1fe4⟩,
    ⟨0,0,3,0,0,0,0x1bf7f,0x1ba0⟩,
    ⟨0,0,3,0,0,0,0,0x21a1⟩,
    ⟨0,0,3,0,0,0,0x1a43d,0x1915⟩,
    ⟨0,0,3,0,0,0x8c0,0x1eeea,0x1bbe⟩,
    ⟨0,0,3,0,0,0,0,0x2256⟩,
    ⟨0,0,3,0,0,0,0,0x278c⟩,
    ⟨0,0,3,0,0,0,0,0x2103⟩,
    ⟨0,0,2,0,0,0,0,0x1a8f⟩,
    ⟨0,0,1,0,0,0,0,0x1b01⟩,
    ⟨0,0,2,0,0,0,0,0x21b3⟩,
    ⟨0,0,2,0,0,0,0xea64,0x16ff⟩,
    ⟨0,0,2,0,0,0,0xae1d,0x16c9⟩,
    ⟨0,0,2,0,0,0,0xed63,0x16d1⟩,
    ⟨0,0,2,0,0,0,0xbb72,0x168a⟩,
    ⟨0,0,2,0,0,0,0,0x1dcd⟩,
    ⟨0,0,2,0,0,0,0,0x17ba⟩,
    ⟨0,0,2,0,0,0,0xf491,0x16c6⟩,
    ⟨0,0,2,0,0,0,0xc8a0,0x1774⟩,
    ⟨0,0,2,0,0,0,0,0x1e07⟩,
    ⟨0,0,3,0,0,0,0xfc1a,0x18a9⟩,
    ⟨0,0,3,0,0,0,0,0x1e66⟩,
    ⟨0,0,3,0,0,0,0xd0f0,0x18c8⟩,
    ⟨0,0,2,0,0,0,0,0x1def⟩,
    ⟨0,0,3,0,0,0,0x1062e,0x18e3⟩,
    ⟨0,0,3,0,0,0,0,0x1e82⟩,
    ⟨0,0,3,0,0,0,0xdad2,0x1907⟩,
    ⟨0,0,3,0,0,0,0x10563,0x1974⟩,
    ⟨0,0,3,0,0,0,0,0x1e9b⟩,
    ⟨0,0,3,0,0,0,0xeefd,0x1956⟩,
    ⟨0,0,3,0,0,0,0,0x1fa6⟩,
    ⟨0,0,2,0,0,0,0,0x19f8⟩,
    ⟨0,0,3,0,0,0,0x11b46,0x19d2⟩,
    ⟨0,0,3,0,0,0,0,0x1f6a⟩,
    ⟨0,0,3,0,0,0,0x11bca,0x1938⟩,
    ⟨0,0,3,0,0,0,0,0x1f52⟩,
    ⟨0,0,3,0,0,0,0x153f3,0x1808⟩,
    ⟨0,0,3,0,0,0,0,0x2089⟩,
    ⟨0,0,3,0,0,0,0x1350f,0x17c0⟩,
    ⟨0,0,3,0,0,0,0,0x20f5⟩,
    ⟨0,0,0,0,0,337,0x167ed,0x1857⟩,
    ⟨0,0,0,0,0,0,0,0x227c⟩,
    ⟨0,0,3,0,0,0,0,0x1d10⟩,
    ⟨0x186a0,0x186a0,0,0,0,0,0,0⟩,
    ⟨0,0,1,0,0,0,0,0x17b0⟩,
    ⟨0,0,1,0,0,0,0,0xe77⟩,
    ⟨0,0,1,0,0,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0x1ba3⟩,
    ⟨0,0,2,0,0x1006,0,0x86de,0x16e6⟩,
    ⟨0,0,2,0,0,0,0xda46,0x1793⟩,
    ⟨0,0,2,0,0,0,0xbba6,0x1281⟩,
    ⟨0,0,2,0,0,0,0,0x1ace⟩,
    ⟨0,0,2,0,0,0,0,0x1ad6⟩,
    ⟨0,0,2,0,0x32d6,0,0x7970,0x1680⟩,
    ⟨0,0,2,0,0x3e72,0,0x8977,0x180d⟩,
    ⟨0,0,2,0,0,0,0xeb63,0x15a1⟩,
    ⟨0,0,2,0,0x33bb,0,0xb1ef,0x13dc⟩,
    ⟨0,0,2,0,0x11da8,0,0x14baa,0x1710⟩,
    ⟨0,0,2,0,0,0,0,0x1730⟩,
    ⟨0,0,2,0,0,0,0,0x1802⟩,
    ⟨0,0,2,0,0,0,0,0x1246⟩,
    ⟨0,0,2,0,0,0,0xfda9,0x15f7⟩,
    ⟨0,0,3,0,0,0,0x11679,0x1636⟩,
    ⟨0,0,2,0,0,0,0,0x1d25⟩,
    ⟨0,0,2,0,0,0,0xe735,0x13de⟩,
    ⟨0,0,2,0,0,0,0,0x1a06⟩,
    ⟨0,0,3,0,0,0,0x105b1,0x1463⟩,
    ⟨0,0,3,0,0,0,0,0x1ce2⟩,
    ⟨0,0,2,0,0,0,0xdbde,0x1168⟩,
    ⟨0,0,2,0,0x1421,0,0x117a9,0xffb⟩,
    ⟨0,0,2,0,0,0,0,0x13e6⟩,
    ⟨0,0,3,0,542,0,0xce32,0x1290⟩,
    ⟨0,0,2,0,0,0,0,0x1751⟩,
    ⟨0,0,3,0,0,0,0xe1e7,0x12b5⟩,
    ⟨0,0,3,0,0,0,0,0x1a53⟩,
    ⟨0,0,2,0,0,0,0,0x173e⟩,
    ⟨0,0,3,0,0,0,0xca96,0x17f2⟩,
    ⟨0,0,3,0,0,0,0,0x1f48⟩,
    ⟨0,0,3,0,0,0,0xf13f,0x16ae⟩,
    ⟨0,0,3,0,0,0,0,0x20dd⟩,
    ⟨0,0,3,0,0,0,0,0x1e72⟩,
    ⟨0,0,2,0,0,0,0xf59f,0x14da⟩,
    ⟨0,0,2,0,0x763c,0,0x12926,0x12d0⟩,
    ⟨0,0,2,0,0,0,0,0x1264⟩,
    ⟨0,0,3,0,0x27e8,0,0xc232,0x143e⟩,
    ⟨0,0,2,0,0,0,0,0x154a⟩,
    ⟨0,0,3,0,0x386e,0,0xa855,0x1860⟩,
    ⟨0,0,3,0,0,0,0,0x1c82⟩,
    ⟨0,0,2,0,0,0,0,0x1808⟩,
    ⟨0,0,3,0,0x37d1,0,0xc42d,0x168e⟩,
    ⟨0,0,3,0,0x2975,0,0xd44b,0x16ba⟩,
    ⟨0,0,3,0,0,0,0,0x1d50⟩,
    ⟨0,0,2,0,0,0,0,0x151b⟩,
    ⟨0,0,3,0,0,0,0xff1a,0x1739⟩,
    ⟨0,0,3,0,0,0,0,0x212a⟩,
    ⟨0,0,3,0,0,0,0,0x27cb⟩,
    ⟨0,0,3,0,0,0,0,0x1cd5⟩,
    ⟨0,0,1,0,0,0,0,0x9d9⟩,
    ⟨0,0,1,0,0,0,0,0x15da⟩,
    ⟨0,0,1,0,0x4d72,0,0x7d0,0xe10⟩,
    ⟨0,0,1,0,0x6917,0,0,0⟩,
    ⟨0,0,1,0,0x175a1,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0x18b4⟩,
    ⟨0,0,2,0,0x2667,0,0x3263,0xd7a⟩,
    ⟨0,0,2,0,0,0,0,0xa98⟩,
    ⟨0,0,2,0,0,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0x1e12⟩,
    ⟨0,0,2,0,0,0,0xe591,0xd28⟩,
    ⟨0,0,2,0,0,0,0xb0ed,0x1028⟩,
    ⟨0,0,2,0,0,0,0,0x1840⟩,
    ⟨0,0,2,0,0x2b28,0,0x8f4e,0x1016⟩,
    ⟨0,0,2,0,0,0,0,0x14cd⟩,
    ⟨0,0,2,0,0x28be,0,0x9383,0x104c⟩,
    ⟨0,0,2,0,0x35d1,0,0xe4f3,0xfc7⟩,
    ⟨0,0,2,0,0x3527,0,0xdfe5,0x1172⟩,
    ⟨0,0,2,0,0,0,0,0x142b⟩,
    ⟨0,0,2,0,0x3c4b,0,0xd9d4,0xf90⟩,
    ⟨0,0,2,0,0x3bc8,0,0xe52c,0x1083⟩,
    ⟨0,0,2,0,0,0,0,0x100e⟩,
    ⟨0,0,2,0,0,0,0,0xeef⟩,
    ⟨0,0,2,0,0,0,0,0x12cd⟩,
    ⟨0,0,2,0,0xfe95,0,0xeb4a,0xbd9⟩,
    ⟨0,0,2,0,0,0,0,0xe48⟩,
    ⟨0,0,2,0,0,0,0,0x1a17⟩,
    ⟨0,0,2,0,0,0,0,0x1ec4⟩,
    ⟨0,0,2,0,0x27c9,0,0xba51,0xb84⟩,
    ⟨0,0,2,0,0,0,0,0x13f8⟩,
    ⟨0,0,2,0,0x58ee,0,0xd1bb,0x6c7⟩,
    ⟨0,0,2,0,0,0,0,0xf2b⟩,
    ⟨0,0,2,0,0x5340,0,0xd06d,0xaa8⟩,
    ⟨0,0,2,0,0,0,0,0xd4c⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0,0⟩,
    ⟨0,0,2,0,0,0,0xe5a3,0x108e⟩,
    ⟨0,0,2,0,0,0,0,0x1afb⟩,
    ⟨0,0,2,0,0,0,0xcc0a,0x1057⟩,
    ⟨0,0,2,0,0,0,0xb2d8,0x118d⟩,
    ⟨0,0,2,0,0,0,0,0x1580⟩,
    ⟨0,0,3,0,0,0,0xc1ca,0x1094⟩,
    ⟨0,0,2,0,0,0,0,0x1796⟩,
    ⟨0,0,3,0,0,0,0xf3d1,0x1106⟩,
    ⟨0,0,3,0,0,0,0,0x1b43⟩,
    ⟨0,0,3,0,0,0,0xc9bb,0x10b4⟩,
    ⟨0,0,3,0,0,0,0xe349,0x10f7⟩,
    ⟨0,0,3,0,0,0,0xcdb3,0x10cd⟩,
    ⟨0,0,3,0,0,0,0xc79b,0x12b2⟩,
    ⟨0,0,3,0,0,0,0,0x17ce⟩,
    ⟨0,0,3,0,0,0,0,0x1a0c⟩,
    ⟨0,0,2,0,0,0,0,0x16cc⟩,
    ⟨0,0,2,0,0,0,0xcc91,0xc3b⟩,
    ⟨0,0,2,0,0,0,0,0x1801⟩,
    ⟨0,0,2,0,0,0,0xb570,0xbfb⟩,
    ⟨0,0,2,0,0x2e88,0,0xd5d9,0xb70⟩,
    ⟨0,0,2,0,0,0,0,0x11d0⟩,
    ⟨0,0,3,0,0x19b7,0,0xc0eb,0xc30⟩,
    ⟨0,0,2,0,0,0,0,0x13b7⟩,
    ⟨0,0,3,0,0,0,0xdb28,0xce8⟩,
    ⟨0,0,3,0,0,0,0,0x18d3⟩,
    ⟨0,0,3,0,0,0,0xc53a,0xc99⟩,
    ⟨0,0,3,0,0x1d08,0,0xe7ee,0xc48⟩,
    ⟨0,0,3,0,0,0,0,0x1577⟩,
    ⟨0,0,3,0,0,0,0xcc76,0xce6⟩,
    ⟨0,0,3,0,0x1d2a,0,0xf903,0xc7d⟩,
    ⟨0,0,3,0,0,0,0,0x15bf⟩,
    ⟨0,0,3,0,0,0,0,0x165d⟩,
    ⟨0,0,3,0,0,0,0xd155,0x118f⟩,
    ⟨0,0,3,0,0,0,0xe5df,0x11ea⟩,
    ⟨0,0,3,0,0,0,0xfd2c,0x119e⟩,
    ⟨0,0,3,0,0,0,0xe32d,0xdc2⟩,
    ⟨0,0,3,0,0,0,0,0x1b96⟩,
    ⟨0,0,3,0,0,0,0xe698,0x1141⟩,
    ⟨0,0,3,0,0xe24,0,0xe167,0xf65⟩,
    ⟨0,0,3,0,0,0,0,0x1610⟩,
    ⟨0,0,3,0,0,0,0xcadb,0x132e⟩,
    ⟨0,0,3,0,0,0,0,0x1801⟩,
    ⟨0,0,3,0,0x1cb1,0,0xff11,0xce0⟩,
    ⟨0,0,3,0,0,0,0,0x1619⟩,
    ⟨0,0,3,0,0,0,0xe86c,0x11bf⟩,
    ⟨0,0,3,0,0x88c,0,0xe764,0xd77⟩,
    ⟨0,0,3,0,0x601,0,0xe904,0xdb5⟩,
    ⟨0,0,3,0,0,0,0,0x16ab⟩,
    ⟨0,0,3,0,0,0,0xde86,0x11ae⟩,
    ⟨0,0,3,0,0,0,0,0x1822⟩,
    ⟨0,0,3,0,0x16a3,0,0xfd0b,0xd4c⟩,
    ⟨0,0,3,0,0,0,0,0x168e⟩,
    ⟨0,0,3,0,0,0,0,0x1a44⟩,
    ⟨0,0,3,0,0,0,0xea07,0x1248⟩,
    ⟨0,0,3,0,0,0,0x1004a,0x11fe⟩,
    ⟨0,0,3,0,0,0,0xe8e0,0xe22⟩,
    ⟨0,0,3,0,0,0,0xe713,0x1261⟩,
    ⟨0,0,3,0,0,0,0,0x1c1d⟩,
    ⟨0,0,3,0,0,0,0xf0b6,0x1218⟩,
    ⟨0,0,3,0,0,0,0xdc53,0xe2f⟩,
    ⟨0,0,3,0,0,0,0xe92e,0x11c5⟩,
    ⟨0,0,3,0,0,0,0xd478,0xdea⟩,
    ⟨0,0,3,0,0,0,0xdadf,0x1277⟩,
    ⟨0,0,3,0,0,0,0,0x18d5⟩,
    ⟨0,0,3,0,0,0,0xf09a,0x1351⟩,
    ⟨0,0,3,0,0,0,0,0x1e02⟩,
    ⟨0,0,3,0,0,0,0xf421,0x128e⟩,
    ⟨0,0,1,0,0,326,0x1209c,0x137c⟩,
    ⟨0,0,3,0,0,0,0,0x2161⟩,
    ⟨0,0,3,0,0,0,0x11073,0x1372⟩,
    ⟨0,0,3,0,0,0,0,0x214b⟩,
    ⟨0,0,3,0,0,0,0,0x1d7b⟩,
    ⟨0,0,0,0,0,0x3ee,0x14187,0x10bd⟩,
    ⟨0,0,0,0,0,0,0,0x2270⟩,
    ⟨0,0,3,0,0,0,0,0⟩,
    ⟨0,0,2,0,0,0,0xf30d,0xf7c⟩,
    ⟨0,0,2,0,0,0,0,0x14d1⟩,
    ⟨0,0,2,0,0x2916,0,0xecde,0x101a⟩,
    ⟨0,0,2,0,0x17ab,0,0xd2af,0x107c⟩,
    ⟨0,0,2,0,0x494a,0,0xe776,0x1082⟩,
    ⟨0,0,2,0,0,0,0,0x11e9⟩,
    ⟨0,0,2,0,0x21d6,0,0xe44a,0xf09⟩,
    ⟨0,0,2,0,0,0,0xcc29,0x105d⟩,
    ⟨0,0,2,0,0xaa8,0,0xd035,0xf9b⟩,
    ⟨0,0,2,0,0,0,0,0x138f⟩,
    ⟨0,0,2,0,0x3946,0,0xe0ea,0xf89⟩,
    ⟨0,0,2,0,0x2e22,0,0xdb65,0x101f⟩,
    ⟨0,0,2,0,0x217a7,0,0x30d40,0xadb⟩,
    ⟨0,0,2,0,0,0,0,0x10cd⟩,
    ⟨0,0,2,0,0,0,0,0x1446⟩,
    ⟨0,0,3,0,0x7f7,0,0xbe18,0x109b⟩,
    ⟨0,0,3,0,0,0,0,0x17c5⟩,
    ⟨0,0,3,0,388,0,0xc1ce,0x10c4⟩,
    ⟨0,0,3,0,0,0,0xd7ee,0x10d7⟩,
    ⟨0,0,3,0,0x1936,0,0xdda5,0x10a0⟩,
    ⟨0,0,3,0,0,0,0,0x17db⟩,
    ⟨0,0,2,0,0,0,0,0x13a3⟩,
    ⟨0,0,2,0,0x31e6,0,0xd31d,0xf9b⟩,
    ⟨0,0,2,0,0,0,0,0x118f⟩,
    ⟨0,0,3,0,0x106b,0,0xc355,0xe69⟩,
    ⟨0,0,2,0,0,0,0,0x145b⟩,
    ⟨0,0,3,0,0x1ca0,0,0xedeb,0xe4a⟩,
    ⟨0,0,3,0,0,0,0,0x163e⟩,
    ⟨0,0,3,0,0x190c,0,0xef36,0xe6d⟩,
    ⟨0,0,3,0,0x1750,0,0xe62f,0x1094⟩,
    ⟨0,0,3,0,0,0,0,0x165f⟩,
    ⟨0,0,3,0,0,0,0,0x176f⟩,
    ⟨0,0,2,0,0x86e0,0,0xdd11,0xe95⟩,
    ⟨0,0,2,0,0x2f99,0,0x3a0d,0xe2c⟩,
    ⟨0,0,3,0,0x85f5,0,0xdcf6,0xdfe⟩,
    ⟨0,0,2,0,0,0,0,0x11d6⟩,
    ⟨0,0,3,0,0x8a60,0,0xe536,0xe7c⟩,
    ⟨0,0,3,0,0,0,0,0x1581⟩,
    ⟨0,0,3,0,0x11b1,0,0xe273,0x12d9⟩,
    ⟨0,0,3,0,0,0,0,0x17f9⟩,
    ⟨0,0,3,0,0x2e07,0,0xfd9a,0x1089⟩,
    ⟨0,0,3,0,0,0,0,0x16ea⟩,
    ⟨0,0,3,0,0x5a0,0,0xe4b9,0x113e⟩,
    ⟨0,0,3,0,0,0,0,0x19ab⟩,
    ⟨0,0,3,0,0xc04,0,0xd239,0x110c⟩,
    ⟨0,0,3,0,0,0,0,0x186d⟩,
    ⟨0,0,3,0,0,0,0xe0dd,0x1182⟩,
    ⟨0,0,3,0,0,0,0,0x1c93⟩,
    ⟨0,0,3,0,0,0,0,0x16fd⟩,
    ⟨0,0,2,0,0x50d4,0,0xd776,0xb28⟩,
    ⟨0,0,3,0,0x4c59,0,0xdbc4,0xbee⟩,
    ⟨0,0,3,0,0x52ba,0,0xeb08,0xc75⟩,
    ⟨0,0,2,0,0,0,0,0xd80⟩,
    ⟨0,0,3,0,0x577a,0,0xe7ce,0xd05⟩,
    ⟨0,0,3,0,0,0,0,0x1489⟩,
    ⟨0,0,3,0,0x6401,0,0xf72c,0xd52⟩,
    ⟨0,0,3,0,0,0,0,0x19b7⟩,
    ⟨0,0,2,0,0xfb45,0,0xe4fb,0xf7f⟩,
    ⟨0,0,2,0,0x49b2,0,0,0xcd3⟩,
    ⟨0,0,3,0,0x112ea,0,0xf7fc,0xcba⟩,
    ⟨0,0,2,0,0,0,0,0xa88⟩,
    ⟨0,0,3,0,0x12571,0,0x10ba8,0xc92⟩,
    ⟨0,0,3,0,0,0,0,0x12dd⟩,
    ⟨0,0,3,0,0,0,0xe05a,0x1277⟩,
    ⟨0,0,3,0,0,0,0,0x201f⟩,
    ⟨0,0,3,0,0,0,0,0x24f0⟩,
    ⟨0,0,3,0,0,0,0,0x288e⟩,
    ⟨0,0,3,0,0,0,0,0x1b62⟩,
    ⟨0,0,1,0,0,0,0,0x2715⟩,
    ⟨0,0,2,0,0,0,0,0x1327⟩,
    ⟨0,0,2,0,0,0,0,0x127f⟩,
    ⟨0,0,2,0,0,0,0xd772,0⟩,
    ⟨0,0,2,0,0x415f,0,0xd876,0x463⟩,
    ⟨0,0,2,0,0x12f4,0,0xc62b,0x75e⟩,
    ⟨0,0,2,0,0x3cb0,0,0xeb89,0x4e6⟩,
    ⟨0,0,3,0,0x1349,0,0xd507,0x849⟩,
    ⟨0,0,3,0,0x3515,0,0xf4b7,0x6b6⟩,
    ⟨0,0,2,0,0,0,0xba06,0⟩,
    ⟨0,0,2,0,0x30d40,0,0xd6d1,0⟩,
    ⟨0,0,3,0,0x215f,0,0xe761,227⟩,
    ⟨0,0,3,0,0x30d40,0,0xe5c1,124⟩,
    ⟨0,0,3,0,0xbcf,0,0xbd78,0x8ec⟩,
    ⟨0,0,3,0,0x10f7,0,0xd682,0x8da⟩,
    ⟨0,0,3,0,0x3a73,0,0xf7de,244⟩,
    ⟨0,0,3,0,0,0,0xdacc,0x981⟩,
    ⟨0,0,3,0,0xcf9,0x5d9,0xd640,0x491⟩,
    ⟨0,0,3,0,0x1164,0,0xdb7b,0x97f⟩,
    ⟨0,0,3,0,0x35eb,0,0xf607,556⟩,
    ⟨0,0,3,0,0x2877,0,0xdd75,0x8ec⟩,
    ⟨0,0,3,0,0x7c7,256,0xc508,0xa73⟩,
    ⟨0,0,3,0,0xd59,0,0xc868,0xa6a⟩,
    ⟨0,0,2,0,0x893,0,0xd135,0xb14⟩,
    ⟨0,0,2,0,0,0,0,0x1996⟩,
    ⟨0,0,3,0,0x2ba1,0,0xf887,0x971⟩,
    ⟨0,0,3,0,0,0,0,0x1969⟩,
    ⟨0,0,1,0,0,85,0xde3d,0xb76⟩,
    ⟨0,0,3,0,0,0,0,0x1dd1⟩,
    ⟨0,0,3,0,0x2f94,0,0x102e1,0xa96⟩,
    ⟨0,0,0,0,0,0xd1d,0x11b67,0xc62⟩,
    ⟨0,0,0,0,0,0,0,0x2451⟩,
    ⟨0,0,0,0,0,0,0,0x2839⟩,
    ⟨0x186a0,0x186a0,0,0,0,0,0,0x2ee3⟩,
    ⟨0,0,1,0,0x1b4a4,0,0,0⟩,
    ⟨0,0,2,0,0x18b7e,0,0,0⟩,
    ⟨0,0,2,0,0x16da0,0,0,0⟩,
    ⟨0,0,2,0,0x30d40,0,0xd494,0⟩,
    ⟨0,0,2,0,0x30d40,0,0xddbd,231⟩,
    ⟨0,0,3,0,0x30d40,0,0xf26d,344⟩,
    ⟨0,0,3,0,0,0,0,0x21b8⟩,
    ⟨0,0,0,0,0,0,0,0x2e03⟩][i]?.getD ⟨0,0,0,0,0,0,0,0⟩

def seedBox : Block 7 := ![⟨0,0x186a0⟩,⟨0,0x4a38⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0xb7d,0x1047⟩,⟨0,0x105b8⟩]

def seedLBox : Block 7 := Tree.lower seedBox 2 0xc350

def seedLLBox : Block 7 := Tree.lower seedLBox 2 0x61a8

def seedLLLBox : Block 7 := Tree.lower seedLLBox 2 0x30d4

def seedLLLLBox : Block 7 := Tree.lower seedLLLBox 0 0xc350
def seedLLLLTree : Tree 7 :=
  (Bits.readTree 7 0x403c3800020004a38b4302c00020030d41682400020030d41400f00030d4e800038030d40806b80094710085800c351d0000700c350401a600251c2)
theorem seedLLLLRun : seedLLLLTree.run (seedRule.check seedMove) seedLLLLBox = true :=
  by
    decide +kernel

def seedLLLHBox : Block 7 := Tree.upper seedLLLBox 0 0xc350

def seedLLLHLBox : Block 7 := Tree.lower seedLLLHBox 2 0x186a
def seedLLLHLTree : Tree 7 :=
  (Bits.readTree 12 0x761d000050061a82721c000050061a8200200061a82ee0001400186a7b06a1a066000140249f02008000251c5906218000050030d4200200009471003b0061a825e17000050061a825a160560001400c350800800186a0950521404e1304a0001400061a6008000128e400ec0082dcf20000500927c0807100416e3808c0061a8200a700030d180f80009471012e00061a981d000927c2c611042000140249f02008000251c5007c3c0001200c3508007c00251c400e80186a09d0e000048061a826c3419000090061a84003e00c3504c05c2c150a04c00024000c34c00f800251c801cc0105b9e4000120249f0201ba0105b8e02240186a08028e000c34603cc00251c51000090061a850285000c35303c700c350507c900251c2)
theorem seedLLLHLRun : seedLLLHLTree.run (seedRule.check seedMove) seedLLLHLBox = true :=
  by
    decide +kernel

def seedLLLHHBox : Block 7 := Tree.upper seedLLLHBox 2 0x186a
def seedLLLHHTree : Tree 7 :=
  (Bits.readTree 8 0x2a8540c00018020b71c00f40493e1298520c00018020b71c00f40493e1001d0030d41688000580124f9d00000b0124f8101820037aa29e1380002c00927ce684c0000b0082dc7960001600c3509280002c00927cc02c0030d4140478030d41248480000b0082dc78e0001600493e718228000580416e3c40000b00249f3007900c3505861080002c0186a1208400000b0061a84004200c350500b000c3504fc3e0000a00c3504f43c0000a00c3504004000c350500ac00128e202d200251c2)
theorem seedLLLHHRun : seedLLLHHTree.run (seedRule.check seedMove) seedLLLHHBox = true :=
  by
    decide +kernel
def seedLLLHTree : Tree 7 :=
  .fork 2 0x186a seedLLLHLTree seedLLLHHTree
theorem seedLLLHRun : seedLLLHTree.run (seedRule.check seedMove) seedLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLLHLRun,seedLLLHHRun⟩
def seedLLLTree : Tree 7 :=
  .fork 0 0xc350 seedLLLLTree seedLLLHTree
theorem seedLLLRun : seedLLLTree.run (seedRule.check seedMove) seedLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLLLRun,seedLLLHRun⟩

def seedLLHBox : Block 7 := Tree.upper seedLLBox 2 0x30d4

def seedLLHLBox : Block 7 := Tree.lower seedLLHBox 1 0x251c
def seedLLHLTree : Tree 7 :=
  (Bits.readTree 14 0x770ec000160249f09d40002c030d417a070e60001601ca02fc80002c031129e1c438000058062253ef0dc00016018894e0084027ac48016002ab989b436000058062253eb0000b00f424400790124f840186003d09302270124f85d4000160037aa5a40002c0493e0740000580416e3e70cc000160249f090ca1900002c031129f18620000b00c44a70042013d62400b00155cc4c21800002c031129ef80005807a122003c80927c200c3001e849de0000b0061a85ba000160037aa5700002c0493e06d8000580416e381680061a8282ff80249f1da0000b00128e2b21600002c020b71c0108030d406b8560000b00128e2004200c3504)
theorem seedLLHLRun : seedLLHLTree.run (seedRule.check seedMove) seedLLHLBox = true :=
  by
    decide +kernel

def seedLLHHBox : Block 7 := Tree.upper seedLLHBox 1 0x251c

def seedLLHHLBox : Block 7 := Tree.lower seedLLHHBox 0 0xc350
def seedLLHHLTree : Tree 7 :=
  (.leaf 120)
theorem seedLLHHLRun : seedLLHHLTree.run (seedRule.check seedMove) seedLLHHLBox = true :=
  by
    decide +kernel

def seedLLHHHBox : Block 7 := Tree.upper seedLLHHBox 0 0xc350

def seedLLHHHLBox : Block 7 := Tree.lower seedLLHHHBox 4 0xc350
def seedLLHHHLTree : Tree 7 :=
  (Bits.readTree 16 0x122120000180249f091e11c000180105b8f1a0001800c350800f80186a098611800018005cc64007c006f54516000180124f8a0001000de268a0c00018031129c00f8055731001a805573062422000030031129c011000b98ca1c0003003d091002a000dea8803500493e130e10c0001801ca02f0a00018006ddc7080001802ab982015e027ac4980003006225380868014df9009c80aae6200b2801731941c384180006006a52b801f807280bc10000600aae60c080006007a122007100173194000006006225380a600927c20187801bd51019d801e849e0000c0105b8ffc3f0000580927c2002100927c0fd0f818000300416e3801e801bd51003480927c200500030d42fb0f41e40002c020b71fc0000a0061a8400780037aa200af00c3504081900493e3)
theorem seedLLHHHLRun : seedLLHHHLTree.run (seedRule.check seedMove) seedLLHHHLBox = true :=
  by
    decide +kernel

def seedLLHHHHBox : Block 7 := Tree.upper seedLLHHHBox 4 0xc350
def seedLLHHHHTree : Tree 7 :=
  (Bits.readTree 18 0xae0ad0ac0ab0e1c2a80003000dea8800fc039405f854854000060021919d38000600aae60d300006006ddd2005a001bd510073807a1225280006006225380de80927c261c29000030039405e8c0003000dbb8c01dc04f58930000600c44a700d50029bf201010155cc4a20000c0155cc10165002e63283870a10000c00d4a57003f00e5017a009f0000c0036ee39e0000c00dbba4007c00f42449d0000c0155cc10152002e6329c09b0000c00f4244004400c44a701f40124f8403b70037aa203e3003d093060400f4245e13400018006f5453200018018894fc2600003000dea8a5c00030031129c01dc00f424c046803d091005180493e1005c800378981f680493e1658254000300493e1001100493e07000060082dc708b400493e3940930000c00493e3920000c0061a84007c00c3504)
theorem seedLLHHHHRun : seedLLHHHHTree.run (seedRule.check seedMove) seedLLHHHHBox = true :=
  by
    decide +kernel
def seedLLHHHTree : Tree 7 :=
  .fork 4 0xc350 seedLLHHHLTree seedLLHHHHTree
theorem seedLLHHHRun : seedLLHHHTree.run (seedRule.check seedMove) seedLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLHHHLRun,seedLLHHHHRun⟩
def seedLLHHTree : Tree 7 :=
  .fork 0 0xc350 seedLLHHLTree seedLLHHHTree
theorem seedLLHHRun : seedLLHHTree.run (seedRule.check seedMove) seedLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLHHLRun,seedLLHHHRun⟩
def seedLLHTree : Tree 7 :=
  .fork 1 0x251c seedLLHLTree seedLLHHTree
theorem seedLLHRun : seedLLHTree.run (seedRule.check seedMove) seedLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLHLRun,seedLLHHRun⟩
def seedLLTree : Tree 7 :=
  .fork 2 0x30d4 seedLLLTree seedLLHTree
theorem seedLLRun : seedLLTree.run (seedRule.check seedMove) seedLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLLRun,seedLLHRun⟩

def seedLHBox : Block 7 := Tree.upper seedLBox 2 0x61a8
def seedLHTree : Tree 7 :=
  (Bits.readTree 7 0x18c18a188000180186a0a00880124f878000300416e3e18610608000600416e380220055731e005f80006003d091802200493e1df05e85e0000600416e380220055731dd8000600493e1805a0030d4200e60061a825d05c8000600094715c05b8000600927c25b000060009471003e00493e1da85a000060030d42598000600493e1d9058800060004a390022000947100760061a82010200128e1580578000600493e1d0000700c3504007700c3501)
theorem seedLHRun : seedLHTree.run (seedRule.check seedMove) seedLHBox = true :=
  by
    decide +kernel
def seedLTree : Tree 7 :=
  .fork 2 0x61a8 seedLLTree seedLHTree
theorem seedLRun : seedLTree.run (seedRule.check seedMove) seedLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLLRun,seedLHRun⟩

def seedHBox : Block 7 := Tree.upper seedBox 2 0xc350

def seedHLBox : Block 7 := Tree.lower seedHBox 1 0x251c

def seedHLLBox : Block 7 := Tree.lower seedHLBox 1 0x128e
def seedHLLTree : Tree 7 :=
  (Bits.readTree 10 0x1ba1b81b61b41b2140001c0493e0400fc00c351001dc020b71f6035c35828000380927c0801f80186a2003b80416e3805780b71b1d0000700c350101bd0061a84d50d40d30d20a0000e0249f02007e0061a8800ee0105b8fa21a019e140001c0493e0400fc00c351001dc020b71c02bc04f588e800038061a8080de8030d4200fa80aae61820b0061a82670668660658000600416e3e5000060086471d0000700c350100af0061a84c90000c00f4243011f00c350401570124f83c80c70000c0124f8300440009472)
theorem seedHLLRun : seedHLLTree.run (seedRule.check seedMove) seedHLLBox = true :=
  by
    decide +kernel

def seedHLHBox : Block 7 := Tree.upper seedHLBox 1 0x128e

def seedHLHLBox : Block 7 := Tree.lower seedHLHBox 6 0x82dc

def seedHLHLLBox : Block 7 := Tree.lower seedHLHLBox 2 0x124f8
def seedHLHLLTree : Tree 7 :=
  (Bits.readTree 9 0x2f039439038c388000300105b9f84380000300105b9c011004630ce8000380927c0807380186a26f800060086471d0000700c3501018a0061a8401c200c3504bc0de0000c00c3504004400f4243)
theorem seedHLHLLRun : seedHLHLLTree.run (seedRule.check seedMove) seedHLHLLBox = true :=
  by
    decide +kernel

def seedHLHLHBox : Block 7 := Tree.upper seedHLHLBox 2 0x124f8
def seedHLHLHTree : Tree 7 :=
  (Bits.readTree 11 0x2001fe1fc1fa140001c0493e0400fc00c3513f03ec3e83e4000300061a9001100105b9fe03dc28000380aae60801f800c3527b07a85000070155cc1003f00186a4007700416e7011a0162013a0000e0249f0203ea0061a88045a02dc6c740001c030d4040c0c0186a13d03cc3c43c828000380aae60801f800c3527887805000070155cc1003f00186a4007700416e7ee0ef0a0000e02ab982007e0030d49dc1da140001c055730400fc0061a9001dc0105b9c046805265ce8000380927c0814980186a27607507585000070155cc1003f00186a4ea0e90a0000e02ab982007e0030d4800ee0082dcfd01ce140001c055730400fc0061a9398000300105b9c02bc04c4b4e8000380927c0811400186a20130009eb11d0000700c3501058a0061a8405c20155cc3092900c3504)
theorem seedHLHLHRun : seedHLHLHTree.run (seedRule.check seedMove) seedHLHLHBox = true :=
  by
    decide +kernel
def seedHLHLTree : Tree 7 :=
  .fork 2 0x124f8 seedHLHLLTree seedHLHLHTree
theorem seedHLHLRun : seedHLHLTree.run (seedRule.check seedMove) seedHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLHLLRun,seedHLHLHRun⟩

def seedHLHHBox : Block 7 := Tree.upper seedHLHBox 6 0x82dc

def seedHLHHLBox : Block 7 := Tree.lower seedHLHHBox 2 0x124f8
def seedHLHHLTree : Tree 7 :=
  (Bits.readTree 14 0x5e044422010f08704342180001a0037aa4008c01ca02f0b0000d011edd3a0000e02ab98201d60030d490a0000d0118c33a0000e0249f0203200061a8909084041c20c0001a0037aa540001c055730401e40061a920a0001a023186740001c0493e04047800c3510055c031129e080001a02191c740001c030d4040ee00186a100fc4030d41206102080850000700c350100400061a84007900c350400b200f4243)
theorem seedHLHHLRun : seedHLHHLTree.run (seedRule.check seedMove) seedHLHHLBox = true :=
  by
    decide +kernel

def seedHLHHHBox : Block 7 := Tree.upper seedHLHHBox 2 0x124f8

def seedHLHHHLBox : Block 7 := Tree.lower seedHLHHHBox 3 0xc350

def seedHLHHHLLBox : Block 7 := Tree.lower seedHLHHHLBox 2 0x155cc
def seedHLHHHLLTree : Tree 7 :=
  (Bits.readTree 15 0x9884c025e12e0000d0149973a0000e0249f0200f20061a892d09604ac28000380aae608020000c3524a82521c250140001c05b8d864e0001a00186a800f201ca02e0158025624740001c055730404600061a924c0001a0037aa4031402625a740001c0493e04098800c35100a6c04f588e4a12409180006800c352488242140001c055730401000061a9001e405265ce8000380927c0808f00186a248023e11e0a0000e02ab98200800030d491d08e046c234140001c05b8d8401000030d52320001a014726e0164025624740001c055730404780061a90055c04c4b4e301170a0000e02ab98200800030d491608a85000070155cc1004000186a4007901312d3011e0020782a0000e0249f0206f20061a891408984480003404c4b4e8000380927c0803c80186a20059000dea90248009eb1183098062253d0000700c350109eb0061a84)
theorem seedHLHHHLLRun : seedHLHHHLLTree.run (seedRule.check seedMove) seedHLHHHLLBox = true :=
  by
    decide +kernel

def seedHLHHHLHBox : Block 7 := Tree.upper seedHLHHHLBox 2 0x155cc
def seedHLHHHLHTree : Tree 7 :=
  (Bits.readTree 5 0x26a13409984c828000380927c0802000186a2003c80b71b1d0000700c350100e50061a84)
theorem seedHLHHHLHRun : seedHLHHHLHTree.run (seedRule.check seedMove) seedHLHHHLHBox = true :=
  by
    decide +kernel
def seedHLHHHLTree : Tree 7 :=
  .fork 2 0x155cc seedHLHHHLLTree seedHLHHHLHTree
theorem seedHLHHHLRun : seedHLHHHLTree.run (seedRule.check seedMove) seedHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLHHHLLRun,seedHLHHHLHRun⟩

def seedHLHHHHBox : Block 7 := Tree.upper seedHLHHHBox 3 0xc350
def seedHLHHHHTree : Tree 7 :=
  (.leaf 188)
theorem seedHLHHHHRun : seedHLHHHHTree.run (seedRule.check seedMove) seedHLHHHHBox = true :=
  by
    decide +kernel
def seedHLHHHTree : Tree 7 :=
  .fork 3 0xc350 seedHLHHHLTree seedHLHHHHTree
theorem seedHLHHHRun : seedHLHHHTree.run (seedRule.check seedMove) seedHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLHHHLRun,seedHLHHHHRun⟩
def seedHLHHTree : Tree 7 :=
  .fork 2 0x124f8 seedHLHHLTree seedHLHHHTree
theorem seedHLHHRun : seedHLHHTree.run (seedRule.check seedMove) seedHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLHHLRun,seedHLHHHRun⟩
def seedHLHTree : Tree 7 :=
  .fork 6 0x82dc seedHLHLTree seedHLHHTree
theorem seedHLHRun : seedHLHTree.run (seedRule.check seedMove) seedHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLHLRun,seedHLHHRun⟩
def seedHLTree : Tree 7 :=
  .fork 1 0x128e seedHLLTree seedHLHTree
theorem seedHLRun : seedHLTree.run (seedRule.check seedMove) seedHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLLRun,seedHLHRun⟩

def seedHHBox : Block 7 := Tree.upper seedHBox 1 0x251c

def seedHHLBox : Block 7 := Tree.lower seedHHBox 1 0x37aa

def seedHHLLBox : Block 7 := Tree.lower seedHHLBox 2 0x124f8

def seedHHLLLBox : Block 7 := Tree.lower seedHHLLBox 2 0xf424
def seedHHLLLTree : Tree 7 :=
  (Bits.readTree 7 0x9d040c2721380a0000e0249f0200800061a89370000d0082dc79b00006806ddd1d0000700c3501011e0061a84015700c3504)
theorem seedHHLLLRun : seedHHLLLTree.run (seedRule.check seedMove) seedHHLLLBox = true :=
  by
    decide +kernel

def seedHHLLHBox : Block 7 := Tree.upper seedHHLLBox 2 0xf424

def seedHHLLHLBox : Block 7 := Tree.lower seedHHLLHBox 2 0x10c8e
def seedHHLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x27c13e09e85000070124f819e05000070124f8100400030d449d8000680416e3d0000700c350101180061a84015100c3504)
theorem seedHHLLHLRun : seedHHLLHLTree.run (seedRule.check seedMove) seedHHLLHLBox = true :=
  by
    decide +kernel

def seedHHLLHHBox : Block 7 := Tree.upper seedHHLLHBox 2 0x10c8e
def seedHHLLHHTree : Tree 7 :=
  (Bits.readTree 16 0x2b013e09f041570ab05000070155cc1004000186a4007900c44a782aa1540000d00186a4004600c44a700780118c33a0000e0249f0203040061a893e0a9854828000380aae608020000c352544000340105b9ea00001a023186740001c0493e04047800c3510055c020b71e800038061a8081b88030d4201d50061a824f827c14f0a70534298140001c05b8d86960001a0243d474a0a0000e02dc6c3490000d0121ea30079000c354a4051c28000380b71b0d18000340487a8c01e40030d5002c8028e4de8a0001a023dba740001c055730409a00061a92881430a0000e02ab98200800030d4800f20231866068c018894f40001c0493e040ec800c35127c1420a085000070155cc1004000186a4a0000068020b73cfc0003404630ce8000380927c0808f00186a200ab80416e3d0000700c350105a10061a8405da00c35040613002e632)
theorem seedHHLLHHRun : seedHHLLHHTree.run (seedRule.check seedMove) seedHHLLHHBox = true :=
  by
    decide +kernel
def seedHHLLHTree : Tree 7 :=
  .fork 2 0x10c8e seedHHLLHLTree seedHHLLHHTree
theorem seedHHLLHRun : seedHHLLHTree.run (seedRule.check seedMove) seedHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLLHLRun,seedHHLLHHRun⟩
def seedHHLLTree : Tree 7 :=
  .fork 2 0xf424 seedHHLLLTree seedHHLLHTree
theorem seedHHLLRun : seedHHLLTree.run (seedRule.check seedMove) seedHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLLLRun,seedHHLLHRun⟩

def seedHHLHBox : Block 7 := Tree.upper seedHHLBox 2 0x124f8

def seedHHLHLBox : Block 7 := Tree.lower seedHHLHBox 6 0x82dc

def seedHHLHLLBox : Block 7 := Tree.lower seedHHLHLBox 3 0xc350

def seedHHLHLLLBox : Block 7 := Tree.lower seedHHLHLLBox 2 0x155cc

def seedHHLHLLLLBox : Block 7 := Tree.lower seedHHLHLLLBox 3 0x61a8

def seedHHLHLLLLLBox : Block 7 := Tree.lower seedHHLHLLLLBox 0 0xc350
def seedHHLHLLLLLTree : Tree 7 :=
  (.leaf 5)
theorem seedHHLHLLLLLRun : seedHHLHLLLLLTree.run (seedRule.check seedMove) seedHHLHLLLLLBox = true :=
  by
    decide +kernel

def seedHHLHLLLLHBox : Block 7 := Tree.upper seedHHLHLLLLBox 0 0xc350

def seedHHLHLLLLHLBox : Block 7 := Tree.lower seedHHLHLLLLHBox 2 0x13d62
def seedHHLHLLLLHLTree : Tree 7 :=
  (Bits.readTree 12 0x13e0bc05dc2ec0001a00186a9750000d0062257ba05cc000340030d52e40001a00c44ae00fe026e8e740001c055730405740061a92e21700a0000e02ab98200800030d4800f20082dcf6f0b705b42d80001a00186a96b0000d0062257007f012b123a0000e02ab98201d60030d496a0b485000070155cc1004000186a4007900416e701c901312d3a0000e0249f0208c60061a89680b385982ca140001c05b8d86c80001a0274a8600f200186a9630000d0062257b100006809ba39d000070155cc1015700186a4b0858028000380aae608020000c352003c8020b73d7c2bc15d0ae0500007016e3610040000c354ad80006803112b80590095891d000070155cc1011e00186a4ad056428000380aae608020000c352003c8020b7380fe0098969d000070124f8104900030d4404c9002e632)
theorem seedHHLHLLLLHLRun : seedHHLHLLLLHLTree.run (seedRule.check seedMove) seedHHLHLLLLHLBox = true :=
  by
    decide +kernel

def seedHHLHLLLLHHBox : Block 7 := Tree.upper seedHHLHLLLLHBox 2 0x13d62
def seedHHLHLLLLHHTree : Tree 7 :=
  (Bits.readTree 11 0x3301920cb865832a0001a005cc65940c98000680173190023003112b805c00a7d89d000070155cc1012400186a4c9064432018f0000d002e632c70000680105bb803f80a7d89d000070155cc100eb00186a4012400416e7c686303160001a00186a98a0c48000680061aa0023001731962030e1860000d01468930046000c354c2800068017319005c003112be103060001a00186a9820c08500007016e3610040000c3540079002e632c005fc28000380b71b0802000061aa5f80003400b98c802c8018895c0724050df0e8000380aae6081e2000c3525f42f817b0000d002e632bd0000680105bbde400034050df0e8000380aae608075800c35200920020b7382a680a4cb9d000070124f8108590030d44)
theorem seedHHLHLLLLHHRun : seedHHLHLLLLHHTree.run (seedRule.check seedMove) seedHHLHLLLLHHBox = true :=
  by
    decide +kernel
def seedHHLHLLLLHTree : Tree 7 :=
  .fork 2 0x13d62 seedHHLHLLLLHLTree seedHHLHLLLLHHTree
theorem seedHHLHLLLLHRun : seedHHLHLLLLHTree.run (seedRule.check seedMove) seedHHLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHLLLLHLRun,seedHHLHLLLLHHRun⟩
def seedHHLHLLLLTree : Tree 7 :=
  .fork 0 0xc350 seedHHLHLLLLLTree seedHHLHLLLLHTree
theorem seedHHLHLLLLRun : seedHHLHLLLLTree.run (seedRule.check seedMove) seedHHLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHLLLLLRun,seedHHLHLLLLHRun⟩

def seedHHLHLLLHBox : Block 7 := Tree.upper seedHHLHLLLBox 3 0x61a8
def seedHHLHLLLHTree : Tree 7 :=
  (.leaf 318)
theorem seedHHLHLLLHRun : seedHHLHLLLHTree.run (seedRule.check seedMove) seedHHLHLLLHBox = true :=
  by
    decide +kernel
def seedHHLHLLLTree : Tree 7 :=
  .fork 3 0x61a8 seedHHLHLLLLTree seedHHLHLLLHTree
theorem seedHHLHLLLRun : seedHHLHLLLTree.run (seedRule.check seedMove) seedHHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHLLLLRun,seedHHLHLLLHRun⟩

def seedHHLHLLHBox : Block 7 := Tree.upper seedHHLHLLBox 2 0x155cc
def seedHHLHLLHTree : Tree 7 :=
  (Bits.readTree 9 0x1a30d1068428000380927c0802000186a268033e19e0a0000e02ab98200800030d499d0ce05000070155cc1004000186a4007900416e7cd066c28000380aae608020000c352668332140001c055730401000061a9001e40105b9c0478058804e8000380927c0814d80186a2016a00b71b1d0000700c350103ac0061a84)
theorem seedHHLHLLHRun : seedHHLHLLHTree.run (seedRule.check seedMove) seedHHLHLLHBox = true :=
  by
    decide +kernel
def seedHHLHLLTree : Tree 7 :=
  .fork 2 0x155cc seedHHLHLLLTree seedHHLHLLHTree
theorem seedHHLHLLRun : seedHHLHLLTree.run (seedRule.check seedMove) seedHHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHLLLRun,seedHHLHLLHRun⟩

def seedHHLHLHBox : Block 7 := Tree.upper seedHHLHLBox 3 0xc350
def seedHHLHLHTree : Tree 7 :=
  (.leaf 3)
theorem seedHHLHLHRun : seedHHLHLHTree.run (seedRule.check seedMove) seedHHLHLHBox = true :=
  by
    decide +kernel
def seedHHLHLTree : Tree 7 :=
  .fork 3 0xc350 seedHHLHLLTree seedHHLHLHTree
theorem seedHHLHLRun : seedHHLHLTree.run (seedRule.check seedMove) seedHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHLLRun,seedHHLHLHRun⟩

def seedHHLHHBox : Block 7 := Tree.upper seedHHLHBox 6 0x82dc

def seedHHLHHLBox : Block 7 := Tree.lower seedHHLHHBox 3 0xc350

def seedHHLHHLLBox : Block 7 := Tree.lower seedHHLHHLBox 2 0x155cc

def seedHHLHHLLLBox : Block 7 := Tree.lower seedHHLHHLLBox 6 0xc44a

def seedHHLHHLLLLBox : Block 7 := Tree.lower seedHHLHHLLLBox 3 0x61a8

def seedHHLHHLLLLLBox : Block 7 := Tree.lower seedHHLHHLLLLBox 0 0xc350
def seedHHLHHLLLLLTree : Tree 7 :=
  (.leaf 5)
theorem seedHHLHHLLLLLRun : seedHHLHHLLLLLTree.run (seedRule.check seedMove) seedHHLHHLLLLLBox = true :=
  by
    decide +kernel

def seedHHLHHLLLLHBox : Block 7 := Tree.upper seedHHLHHLLLLBox 0 0xc350

def seedHHLHHLLLLHLBox : Block 7 := Tree.lower seedHHLHHLLLLHBox 1 0x2e63

def seedHHLHHLLLLHLLBox : Block 7 := Tree.lower seedHHLHHLLLLHLBox 2 0x13d62

def seedHHLHHLLLLHLLLBox : Block 7 := Tree.lower seedHHLHHLLLLHLLBox 1 0x29bf
def seedHHLHHLLLLHLLLTree : Tree 7 :=
  (Bits.readTree 14 0x6e43701b70db000068051c9bed40003404dd1ce8000380aae608059000c3526d0366140001c055730401000061a93641b10a0000e02dc6c3b00d78500007017a6b1c0000e000c34800e60167dcfae0000d0128053a0000e02dc6c2023000186a9ad0d60500007017a6b1c0000e000c349ab0000d0093377d5000068094029d00007016e3610118000c354015100a3937d486a034e140001c05e9ac70000380030d200398059f73e980003404a014e8000380b71b0808c00061aa694348140001c05b8d8401000030d5001e4028e4dc07d8009db4a8000380aae6082ab000c35202c78095891831a0098969d000070124f81077e0030d44)
theorem seedHHLHHLLLLHLLLRun : seedHHLHHLLLLHLLLTree.run (seedRule.check seedMove) seedHHLHHLLLLHLLLBox = true :=
  by
    decide +kernel

def seedHHLHHLLLLHLLHBox : Block 7 := Tree.upper seedHHLHHLLLLHLLBox 1 0x29bf
def seedHHLHHLLLLHLLHTree : Tree 7 :=
  (Bits.readTree 10 0x13e0e4872028000380aae608020000c35271c38c1c50e20500007016e3610040000c3540079012b123a0000e02ab98201ca0030d48023c02625a7c30e1070428000380b71b0f000003404e950c01e40030d537e1be0000d000c35400460137473a0000e02ab98202ae0030d49bd0de06ec374140001c05b8d8401000030d5001e404ac48e8000380aae608072800c352008f0098969816d0051c9bd000070124f8104fc0030d44)
theorem seedHHLHHLLLLHLLHRun : seedHHLHHLLLLHLLHTree.run (seedRule.check seedMove) seedHHLHHLLLLHLLHBox = true :=
  by
    decide +kernel
def seedHHLHHLLLLHLLTree : Tree 7 :=
  .fork 1 0x29bf seedHHLHHLLLLHLLLTree seedHHLHHLLLLHLLHTree
theorem seedHHLHHLLLLHLLRun : seedHHLHHLLLLHLLTree.run (seedRule.check seedMove) seedHHLHHLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLLLHLLLRun,seedHHLHHLLLLHLLHRun⟩

def seedHHLHHLLLLHLHBox : Block 7 := Tree.upper seedHHLHHLLLLHLBox 2 0x13d62
def seedHHLHHLLLLHLHTree : Tree 7 :=
  (Bits.readTree 9 0x7503a61d20a0000e02ab98200800030d49d10e8073c39c0001a00186a8008c014726fcd0e60000680061aa72c394140001c05b8d8401000030d5001e4028e4dc03ac050df0e8000380aae6080e4800c352010100a4cb9d000070124f8102da0030d44)
theorem seedHHLHHLLLLHLHRun : seedHHLHHLLLLHLHTree.run (seedRule.check seedMove) seedHHLHHLLLLHLHBox = true :=
  by
    decide +kernel
def seedHHLHHLLLLHLTree : Tree 7 :=
  .fork 2 0x13d62 seedHHLHHLLLLHLLTree seedHHLHHLLLLHLHTree
theorem seedHHLHHLLLLHLRun : seedHHLHHLLLLHLTree.run (seedRule.check seedMove) seedHHLHHLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLLLHLLRun,seedHHLHHLLLLHLHRun⟩

def seedHHLHHLLLLHHBox : Block 7 := Tree.upper seedHHLHHLLLLHBox 1 0x2e63
def seedHHLHHLLLLHHTree : Tree 7 :=
  (Bits.readTree 7 0xd187703b6140001c055730401000061a93b41d90a0000e02ab98200800030d4800f202932e740001c0493e04054400c35127c1d80eb85000070155cc1eb07540003404ac48e8000380aae60803c80989698072800c3525000070124f8101510030d44018a013d623)
theorem seedHHLHHLLLLHHRun : seedHHLHHLLLLHHTree.run (seedRule.check seedMove) seedHHLHHLLLLHHBox = true :=
  by
    decide +kernel
def seedHHLHHLLLLHTree : Tree 7 :=
  .fork 1 0x2e63 seedHHLHHLLLLHLTree seedHHLHHLLLLHHTree
theorem seedHHLHHLLLLHRun : seedHHLHHLLLLHTree.run (seedRule.check seedMove) seedHHLHHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLLLHLRun,seedHHLHHLLLLHHRun⟩
def seedHHLHHLLLLTree : Tree 7 :=
  .fork 0 0xc350 seedHHLHHLLLLLTree seedHHLHHLLLLHTree
theorem seedHHLHHLLLLRun : seedHHLHHLLLLTree.run (seedRule.check seedMove) seedHHLHHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLLLLRun,seedHHLHHLLLLHRun⟩

def seedHHLHHLLLHBox : Block 7 := Tree.upper seedHHLHHLLLBox 3 0x61a8
def seedHHLHHLLLHTree : Tree 7 :=
  (.leaf 318)
theorem seedHHLHHLLLHRun : seedHHLHHLLLHTree.run (seedRule.check seedMove) seedHHLHHLLLHBox = true :=
  by
    decide +kernel
def seedHHLHHLLLTree : Tree 7 :=
  .fork 3 0x61a8 seedHHLHHLLLLTree seedHHLHHLLLHTree
theorem seedHHLHHLLLRun : seedHHLHHLLLTree.run (seedRule.check seedMove) seedHHLHHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLLLRun,seedHHLHHLLLHRun⟩

def seedHHLHHLLHBox : Block 7 := Tree.upper seedHHLHHLLBox 6 0xc44a
def seedHHLHHLLHTree : Tree 7 :=
  (Bits.readTree 8 0x27c1e20f085000070124f8100400030d44f005000070124f81ef87783ba140001c055730401000061a9001e404c4b4e8000380927c0807280186a200a8809eb11d0000700c350102290061a84)
theorem seedHHLHHLLHRun : seedHHLHHLLHTree.run (seedRule.check seedMove) seedHHLHHLLHBox = true :=
  by
    decide +kernel
def seedHHLHHLLTree : Tree 7 :=
  .fork 6 0xc44a seedHHLHHLLLTree seedHHLHHLLHTree
theorem seedHHLHHLLRun : seedHHLHHLLTree.run (seedRule.check seedMove) seedHHLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLLRun,seedHHLHHLLHRun⟩

def seedHHLHHLHBox : Block 7 := Tree.upper seedHHLHHLBox 2 0x155cc
def seedHHLHHLHTree : Tree 7 :=
  (Bits.readTree 9 0xd187a03ce1e60f287903c6140001c055730401000061a9001e4031129c02c8058804e8000380927c0808f00186a200ab80b71b1d0000700c350101c30061a84)
theorem seedHHLHHLHRun : seedHHLHHLHTree.run (seedRule.check seedMove) seedHHLHHLHBox = true :=
  by
    decide +kernel
def seedHHLHHLTree : Tree 7 :=
  .fork 2 0x155cc seedHHLHHLLTree seedHHLHHLHTree
theorem seedHHLHHLRun : seedHHLHHLTree.run (seedRule.check seedMove) seedHHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLLRun,seedHHLHHLHRun⟩

def seedHHLHHHBox : Block 7 := Tree.upper seedHHLHHBox 3 0xc350
def seedHHLHHHTree : Tree 7 :=
  (.leaf 318)
theorem seedHHLHHHRun : seedHHLHHHTree.run (seedRule.check seedMove) seedHHLHHHBox = true :=
  by
    decide +kernel
def seedHHLHHTree : Tree 7 :=
  .fork 3 0xc350 seedHHLHHLTree seedHHLHHHTree
theorem seedHHLHHRun : seedHHLHHTree.run (seedRule.check seedMove) seedHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHHLRun,seedHHLHHHRun⟩
def seedHHLHTree : Tree 7 :=
  .fork 6 0x82dc seedHHLHLTree seedHHLHHTree
theorem seedHHLHRun : seedHHLHTree.run (seedRule.check seedMove) seedHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLHLRun,seedHHLHHRun⟩
def seedHHLTree : Tree 7 :=
  .fork 2 0x124f8 seedHHLLTree seedHHLHTree
theorem seedHHLRun : seedHHLTree.run (seedRule.check seedMove) seedHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLLRun,seedHHLHRun⟩

def seedHHHBox : Block 7 := Tree.upper seedHHBox 1 0x37aa

def seedHHHLBox : Block 7 := Tree.lower seedHHHBox 6 0x82dc

def seedHHHLLBox : Block 7 := Tree.lower seedHHHLBox 2 0x124f8
def seedHHHLLTree : Tree 7 :=
  (Bits.readTree 11 0x184f827c13e0f605000070155cc1004000186a49f07ac28000380aae608020000c352003c8020b73fa80003404630ce8000380927c080c500186a24f83d2140001c0493e04010000c351001e4043238e800038061a80814d8030d42016a0061a8261030000d00c3504003f00f4243)
theorem seedHHHLLRun : seedHHHLLTree.run (seedRule.check seedMove) seedHHHLLBox = true :=
  by
    decide +kernel

def seedHHHLHBox : Block 7 := Tree.upper seedHHHLBox 2 0x124f8

def seedHHHLHLBox : Block 7 := Tree.lower seedHHHLHBox 3 0xc350

def seedHHHLHLLBox : Block 7 := Tree.lower seedHHHLHLBox 2 0x155cc

def seedHHHLHLLLBox : Block 7 := Tree.lower seedHHHLHLLBox 3 0x61a8

def seedHHHLHLLLLBox : Block 7 := Tree.lower seedHHHLHLLLBox 0 0xc350
def seedHHHLHLLLLTree : Tree 7 :=
  (.leaf 5)
theorem seedHHHLHLLLLRun : seedHHHLHLLLLTree.run (seedRule.check seedMove) seedHHHLHLLLLBox = true :=
  by
    decide +kernel

def seedHHHLHLLLHBox : Block 7 := Tree.upper seedHHHLHLLLBox 0 0xc350
def seedHHHLHLLLHTree : Tree 7 :=
  (Bits.readTree 10 0x68c202080428000380aae608020800c3524001ff0ff07f4000340082ddc0118053ec4e8000380aae608059000c35200760020b73e8c3f8140001c055730401000061a93461fb0fd0000680207897e43f00001a0081e24008c00416eff70fb0000680207897d4000340082ddc01fc050df0e8000380aae6080cb000c35200e78020b73813a00a4cb9d000070124f8104660030d449f068c3e8140001c055730401000061a93461f30a0000e02ab98200800030d4800f20082dcff209f07c428000380aae608020000c352003c8020b7380590098969d000070124f81022f0030d449f068c3e0140001c055730401000061a93461ef0a0000e02ab98200800030d4800f20082dcf3e0f705000070155cc1004000186a49f07b428000380aae608020000c352003c8020b73808f0098969d000070124f81029b0030d4402d40040f120568013d623)
theorem seedHHHLHLLLHRun : seedHHHLHLLLHTree.run (seedRule.check seedMove) seedHHHLHLLLHBox = true :=
  by
    decide +kernel
def seedHHHLHLLLTree : Tree 7 :=
  .fork 0 0xc350 seedHHHLHLLLLTree seedHHHLHLLLHTree
theorem seedHHHLHLLLRun : seedHHHLHLLLTree.run (seedRule.check seedMove) seedHHHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHHLHLLLLRun,seedHHHLHLLLHRun⟩

def seedHHHLHLLHBox : Block 7 := Tree.upper seedHHHLHLLBox 3 0x61a8
def seedHHHLHLLHTree : Tree 7 :=
  (.leaf 318)
theorem seedHHHLHLLHRun : seedHHHLHLLHTree.run (seedRule.check seedMove) seedHHHLHLLHBox = true :=
  by
    decide +kernel
def seedHHHLHLLTree : Tree 7 :=
  .fork 3 0x61a8 seedHHHLHLLLTree seedHHHLHLLHTree
theorem seedHHHLHLLRun : seedHHHLHLLTree.run (seedRule.check seedMove) seedHHHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHHLHLLLRun,seedHHHLHLLHRun⟩

def seedHHHLHLHBox : Block 7 := Tree.upper seedHHHLHLBox 2 0x155cc
def seedHHHLHLHTree : Tree 7 :=
  (Bits.readTree 9 0x13e0800412140001c0493e04010400c351346104040e10305000070155cc1004100186a4007b00416e78102050a0000e02ab98200820030d49020406140001c055730401040061a9001ec0105b9c0488058804e8000380927c0811b00186a2013780b71b1d0000700c350103480061a84)
theorem seedHHHLHLHRun : seedHHHLHLHTree.run (seedRule.check seedMove) seedHHHLHLHBox = true :=
  by
    decide +kernel
def seedHHHLHLTree : Tree 7 :=
  .fork 2 0x155cc seedHHHLHLLTree seedHHHLHLHTree
theorem seedHHHLHLRun : seedHHHLHLTree.run (seedRule.check seedMove) seedHHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHHLHLLRun,seedHHHLHLHRun⟩

def seedHHHLHHBox : Block 7 := Tree.upper seedHHHLHBox 3 0xc350
def seedHHHLHHTree : Tree 7 :=
  (.leaf 3)
theorem seedHHHLHHRun : seedHHHLHHTree.run (seedRule.check seedMove) seedHHHLHHBox = true :=
  by
    decide +kernel
def seedHHHLHTree : Tree 7 :=
  .fork 3 0xc350 seedHHHLHLTree seedHHHLHHTree
theorem seedHHHLHRun : seedHHHLHTree.run (seedRule.check seedMove) seedHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHHLHLRun,seedHHHLHHRun⟩
def seedHHHLTree : Tree 7 :=
  .fork 2 0x124f8 seedHHHLLTree seedHHHLHTree
theorem seedHHHLRun : seedHHHLTree.run (seedRule.check seedMove) seedHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHHLLRun,seedHHHLHRun⟩

def seedHHHHBox : Block 7 := Tree.upper seedHHHBox 6 0x82dc
def seedHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x1a30bc084428000380927c0802080186a268c2100a0000e0249f0200820061a8800f402dc6c740001c030d40405480186a127c1a3083c28000380927c0802080186a241810705000070124f8100410030d44007b013d623a0000e0186a0202a800c3508031a02ab98606880186a0906041810685000070124f8100410030d4483020b0a0000e0249f0200820061a8800f602191c740001c030d40405540186a120a0000e00f424301c900c350401f50124f83)
theorem seedHHHHRun : seedHHHHTree.run (seedRule.check seedMove) seedHHHHBox = true :=
  by
    decide +kernel
def seedHHHTree : Tree 7 :=
  .fork 6 0x82dc seedHHHLTree seedHHHHTree
theorem seedHHHRun : seedHHHTree.run (seedRule.check seedMove) seedHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHHLRun,seedHHHHRun⟩
def seedHHTree : Tree 7 :=
  .fork 1 0x37aa seedHHLTree seedHHHTree
theorem seedHHRun : seedHHTree.run (seedRule.check seedMove) seedHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHHLRun,seedHHHRun⟩
def seedHTree : Tree 7 :=
  .fork 1 0x251c seedHLTree seedHHTree
theorem seedHRun : seedHTree.run (seedRule.check seedMove) seedHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedHLRun,seedHHRun⟩
def seedTree : Tree 7 :=
  .fork 2 0xc350 seedLTree seedHTree
theorem seedRun : seedTree.run (seedRule.check seedMove) seedBox = true :=
  Bool.and_eq_true_iff.mpr ⟨seedLRun,seedHRun⟩


def stemRule : Rule := ⟨0x15f90,0,0,0,0x12110⟩
def stemMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x13c68,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0x1ac7d,0⟩,
    ⟨0x1388,0x1388,0x124f8,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0x1d1a7,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0x1abf2,0⟩,
    ⟨0x1388,0x1388,0x124f8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0x1d131,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xe678,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x11170,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xf03c,0,0,0,0,0⟩,
    ⟨0,0x186a0,0xfde8,0,0,0,0xf9d1,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0x35d4,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0x12619,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0xfde8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x103c4,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xfa00,0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xec54,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xfa00,0x186a0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xec54,0x186a0,0,0,0,0⟩,
    ⟨0x7530,0x7530,0xf80c,0,0,0,0,0⟩,
    ⟨0x7530,0x7530,0xf80c,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf230,0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0,0x21108,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0,0x789f,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xea60,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf230,0x186a0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0x186a0,0,0x21103,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0x186a0,0x78c4,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xe678,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x11170,0,0,0x44af,0,0⟩,
    ⟨0x61a8,0x61a8,0x11170,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0,0x8119,0,0,0⟩,
    ⟨0xc350,0xc350,0x11170,0,0,0x239b9,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xf424,0,0xeb62,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xf424,0,0x25cf1,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xfa00,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf80c,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0x186a0,0x16889,0,0,0⟩,
    ⟨0xc350,0xc350,0xf424,0x186a0,0,0x20a39,0,0⟩,
    ⟨0xc350,0xc350,0xf230,0x186a0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xf80c,0x186a0,0x1ddb0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xec54,0x186a0,0xfc4d,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xe678,0x186a0,0x1c896,0,0,0⟩,
    ⟨0x2710,0x2710,0xfa00,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xee48,0,0x1c86e,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xee48,0,0x945a,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf03c,0,0x30d40,0x103a3,0,0⟩,
    ⟨0,0x186a0,0xee48,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xe678,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xe678,0x186a0,0x5249,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xe678,0x186a0,0x8f56,0,0,0⟩,
    ⟨0x1388,0x1388,0xfa00,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0x11170,0,0,0x29e99,0,0⟩,
    ⟨0xfa00,0xfa00,0x103c4,0,0x16da0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xe290,0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xea60,0,0x1f6ef,0x6649,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0,0x30d40,0x6241,0,0⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0x1ef2c,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0x25f28,0xda29,0,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0x1abe2,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xfa00,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0,0x1fb19,0,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0x2e521,0x124ce,0,0⟩,
    ⟨0xfa00,0xfa00,0xee48,0,0,0x28b10,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0,0,0x25750,0,0⟩,
    ⟨0xc350,0xc350,0xec54,0,0x2dcfe,0x11822,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0,0,0x18eb2,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0,0x274cf,0,0⟩,
    ⟨0xfa00,0xfa00,0xe09c,0,0,0x230e5,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0,0,0x2b110,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0,0,0x23017,0,0⟩,
    ⟨0x88b8,0x88b8,0xdcb4,0,0xf182,0,0,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0,0x922f,0,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0x30d40,0x12a9d,0,0⟩,
    ⟨0x7530,0x7530,0xe09c,0,0x1af1e,0x1d96,0,0⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0,0,0x259ba,0,0⟩,
    ⟨0x4e20,0x4e20,0xe678,0,0x1a1de,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdcb4,0,0x30d40,0x124c5,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0,0x30d40,0x2c948,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0,0x26db9,0,0⟩,
    ⟨0x186a0,0x186a0,0xdea8,0,0,0x295ad,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0,0,0x1d4db,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0,0x30d40,0x24b3f,0,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xe678,0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xe678,0x186a0,0,0x1edc5,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0x186a0,0x1c3bd,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xe290,0x186a0,0x1ec7d,0xcccc,0,0⟩,
    ⟨0xafc8,0xafc8,0xe290,0x186a0,0x24319,0,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0x186a0,0,0x24914,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x2284f,0,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0x1a8da,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0x186a0,0x229bf,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x23338,0,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0x23142,0,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0,0x24df1,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0x186a0,0,0x25737,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0x186a0,0x2d8cc,0x117f1,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0x186a0,0,0x18e63,0,0⟩,
    ⟨0xfa00,0xfa00,0xdea8,0x186a0,0,0x26aec,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x238ec,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0x186a0,0,0x26423,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x24053,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0x186a0,0,0x23013,0,0⟩,
    ⟨0x88b8,0x88b8,0xdcb4,0x186a0,0xf245,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xdea8,0x186a0,0x28ae2,0,0,0⟩,
    ⟨0x7530,0x7530,0xdcb4,0x186a0,0x27fbf,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xdcb4,0x186a0,0x21c19,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xdcb4,0x186a0,0x1b879,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdcb4,0x186a0,0x26ca4,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xdcb4,0x186a0,0x2c32b,0x71b8,0,0⟩,
    ⟨0x9c40,0x9c40,0xd6d8,0x186a0,0x22717,0xbe1b,0,0⟩,
    ⟨0x88b8,0x88b8,0xd6d8,0x186a0,0x1c4fa,0x8f72,0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x2e2fa,0x9021,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x30d40,0x1ba8c,0,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0x186a0,0x6e2b,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xd6d8,0x186a0,0x30d40,0x12be7,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xd6d8,0x186a0,0x303d6,0x1280b,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x2a6f6,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0x269f0,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0x19760,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0x27a62,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0x299cf,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0x269f5,0,0⟩,
    ⟨0x88b8,0x88b8,0x9c40,0x186a0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0x111fd,0⟩,
    ⟨0,0,0,0,0,0,0x6a2d,0⟩,
    ⟨0,0,0,0,0xe8e1,0,0,0⟩,
    ⟨0,0,0,0,0x2fb41,0xcc0b,0,0⟩,
    ⟨0,0,0,0,0x1e290,0,0,0⟩,
    ⟨0,0,0,0,0,0x1a382,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x115ac,0,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0x1bea3,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x30d40,0x1b9ad,0,0⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0,0x1fdbd,0,0⟩,
    ⟨0,0,0,0,0x2ebec,0xc35a,0,0⟩,
    ⟨0,0,1,0,0,0,0x16a9b,0⟩,
    ⟨0,0,1,0,0,0,0x9f44,0⟩,
    ⟨0,0,2,0,0,0,0x1247e,0⟩,
    ⟨0,0,3,0,0,0,0x13902,0⟩,
    ⟨0,0,3,0,0,0,0x175d5,0⟩,
    ⟨0,0,1,0,0x56c2,0,0,0⟩,
    ⟨0,0,2,0,0x2acd,0,0,0⟩,
    ⟨0,0,3,0,0,0,0x8293,0⟩,
    ⟨0,0,3,0,0,0,0,0⟩,
    ⟨0,0,3,0,0x17ae,0,0,0⟩,
    ⟨0,0,3,0,0x125b,0,0x58da,0⟩,
    ⟨0,0,3,0,0,0,0xdf9b,0⟩,
    ⟨0,0,3,0,0,0,0xedb8,0⟩,
    ⟨0,0,3,0,0,0,0xbcc2,0⟩,
    ⟨0,0,3,0,0x48e2,0x139b,0xce96,0⟩,
    ⟨0,0,3,0,0x3d56,0x815,0xf9c1,0⟩,
    ⟨0,0,3,0,0x1f4b,0,0xaf78,0⟩,
    ⟨0,0,3,0,0x12de,0,0xb3fd,0⟩,
    ⟨0,0,3,0,0,0,0xcf7e,0⟩,
    ⟨0,0,1,0,0x2888,0xb53,0xed55,0⟩,
    ⟨0,0,1,0,0,0,0xdfc9,0⟩,
    ⟨0,0,2,0,0,0,0,0⟩,
    ⟨0,0,3,0,0x1500,0,0xc47c,0⟩,
    ⟨0,0,3,0,0xb8b,0,0xce17,0⟩,
    ⟨0,0,3,0,0x5c3,0,0xdd0b,0⟩,
    ⟨0,0,3,0,0,0,0xd08a,0⟩,
    ⟨0,0,3,0,0x2798e,0,0,0⟩,
    ⟨0,0,2,0,0,0,0xcbfa,0⟩,
    ⟨0,0,3,0,0,0,0x9b49,0⟩,
    ⟨0,0,0,0,0,0,0xd2ee,0⟩,
    ⟨0,0,1,0,0xb0db,0,0,0⟩,
    ⟨0,0,1,0,0x12042,0xb332,0,0⟩][i]?.getD ⟨0,0,0,0,0,0,0,0⟩

def stemBox : Block 7 := ![⟨0x186a0,0x19640⟩,⟨0,0x4a38⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0xb7d,0x1047⟩,⟨0,0x105b8⟩]

def stemLBox : Block 7 := Tree.lower stemBox 2 0xc350

def stemLLBox : Block 7 := Tree.lower stemLBox 2 0x61a8

def stemLLLBox : Block 7 := Tree.lower stemLLBox 2 0x30d4

def stemLLLLBox : Block 7 := Tree.lower stemLLLBox 2 0x186a
def stemLLLLTree : Tree 7 :=
  (Bits.readTree 12 0x1184410800050030d42401f000090082dc7003f00c350500ab00c3504f0000480061a9f4281c000100186a0bc0d800048061a82801f00061a98053800947150340001200251c59000090061a84e0c0000480094715c000240186a1001c8030d416c150a000048030d42482411098482210000090001863003e000947200730082dc700a800030d300dd0061a84011200128e2014700061a301b10124f85f0e000080061a84c0c0b0d0c0b0a000080001863003c000947200700082dc700a400030d300d80061a84010c00128e2014000061a39000080061a8501dc00c350503ee000c353052b00c3504063300251c2)
theorem stemLLLLRun : stemLLLLTree.run (stemRule.check stemMove) stemLLLLBox = true :=
  by
    decide +kernel

def stemLLLHBox : Block 7 := Tree.upper stemLLLBox 2 0x186a
def stemLLLHTree : Tree 7 :=
  (Bits.readTree 10 0x12424060000c0105b8f1c23000058062253e0000c0105b8e00e8005cc65140002c00927ce2060000c0105b8f0c210410000b00c44a7004200f4244c00018020b71c02ac00b98ca00000580124f980a58061a82814580927c20161001bd5170fc0002800dea8be0000a00c44a7f4000280249f13c0000a0061a84ec00028020b71fa0e4380000a0061a8400400082dc7007600249f3dc360000a0037aa2d400028020b71f40cc000280186a1320000a0082dc7007600249f3011800c350502fb00c3504c4300000a0124f84bc00028020b71ee0000a00249f3b42c0000a0124f84ac00028020b71ea0000a00249f300ac00c3505a4280000a00c3505004000128e29c260000a00249f394240000a00249f3004000c350500ac00c350402c800251c2)
theorem stemLLLHRun : stemLLLHTree.run (stemRule.check stemMove) stemLLLHBox = true :=
  by
    decide +kernel
def stemLLLTree : Tree 7 :=
  .fork 2 0x186a stemLLLLTree stemLLLHTree
theorem stemLLLRun : stemLLLTree.run (stemRule.check stemMove) stemLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLLLRun,stemLLLHRun⟩

def stemLLHBox : Block 7 := Tree.upper stemLLBox 2 0x30d4

def stemLLHLBox : Block 7 := Tree.lower stemLLHBox 4 0xc350

def stemLLHLLBox : Block 7 := Tree.lower stemLLHLBox 3 0xc350
def stemLLHLLTree : Tree 7 :=
  (Bits.readTree 8 0x550a800016004a3854c0002c020b71e9000058030d4270a200016006f545400002c031129e78000580493e24e09a00016006f5440084007a127300002c009470a5800058030d424a0000b0082dc701bf00493e3)
theorem stemLLHLLRun : stemLLHLLTree.run (stemRule.check stemMove) stemLLHLLBox = true :=
  by
    decide +kernel

def stemLLHLHBox : Block 7 := Tree.upper stemLLHLBox 3 0xc350
def stemLLHLHTree : Tree 7 :=
  (Bits.readTree 12 0x61a80002c00dea8b48000580128e170cc00016004a385c3400005801bd51660000b00251c2007500e5017ce1980002c00947080108031129c05340493e1384070ca1861903180005801b7718021009eb12003a00aae624070c40001601a94af840002c00dbb8c01d400a6fc802a40493e1005ec00f424c06c8039405c079400b98c8086400dea8a1800002c055731217c0002c055731000f000f424ea05e0000b003d09300420124f84011200251c2c2e8000580128e161702d85a0c2c80005801731960000c014726e00de006ddc7600002c036ee90037400f424c045003d0910052c00dea8ab8000580128e100da00927c2010e806225382e980249f1d60000b0082dc7)
theorem stemLLHLHRun : stemLLHLHTree.run (stemRule.check stemMove) stemLLHLHBox = true :=
  by
    decide +kernel
def stemLLHLTree : Tree 7 :=
  .fork 3 0xc350 stemLLHLLTree stemLLHLHTree
theorem stemLLHLRun : stemLLHLTree.run (stemRule.check stemMove) stemLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHLLRun,stemLLHLHRun⟩

def stemLLHHBox : Block 7 := Tree.upper stemLLHBox 4 0xc350

def stemLLHHLBox : Block 7 := Tree.lower stemLLHHBox 3 0xc350
def stemLLHHLTree : Tree 7 :=
  (Bits.readTree 8 0x1d0398000580416e3e60000b0061a84e41c40002c031129f806f0000b0037aa2003700c44a7006e003d093dc000160124f89b40002c020b71f6000058030d4200c080249f1eb0000b00251c2)
theorem stemLLHHLRun : stemLLHHLTree.run (stemRule.check stemMove) stemLLHHLBox = true :=
  by
    decide +kernel

def stemLLHHHBox : Block 7 := Tree.upper stemLLHHBox 3 0xc350

def stemLLHHHLBox : Block 7 := Tree.lower stemLLHHHBox 6 0x82dc
def stemLLHHHLTree : Tree 7 :=
  (Bits.readTree 2 0x1dc3b0750000b00493e300420124f84)
theorem stemLLHHHLRun : stemLLHHHLTree.run (stemRule.check stemMove) stemLLHHHLBox = true :=
  by
    decide +kernel

def stemLLHHHHBox : Block 7 := Tree.upper stemLLHHHBox 6 0x82dc

def stemLLHHHHLBox : Block 7 := Tree.lower stemLLHHHHBox 4 0x124f8

def stemLLHHHHLLBox : Block 7 := Tree.lower stemLLHHHHLBox 2 0x493e

def stemLLHHHHLLLBox : Block 7 := Tree.lower stemLLHHHHLLBox 6 0xc44a
def stemLLHHHHLLLTree : Tree 7 :=
  (Bits.readTree 9 0x30fe00016004a385f830fa00016006f544007a007a127f030f6187a0000b002e632c00018028e4dc01bc00dbb8fc80005806ddd2006e801bd510087801e84980a3007a122780000b00251c2021d0124f84)
theorem stemLLHHHHLLLRun : stemLLHHHHLLLTree.run (stemRule.check stemMove) stemLLHHHHLLLBox = true :=
  by
    decide +kernel

def stemLLHHHHLLHBox : Block 7 := Tree.upper stemLLHHHHLLBox 6 0xc44a
def stemLLHHHHLLHTree : Tree 7 :=
  (Bits.readTree 10 0x3861c30900808f0000c002e632004000432330078013d62400aa0037aa200dd0155cc4010f00e5017847046800060009471002200aae62003a80128e14230000300639c061160001802ab988007a004a384014c007a127c384500006001bd5170890000c0037aa2003f00f424400aa00e5017cc00016004a385c2038400004007280bc404380006008647200220014df900558017319006f801bd5170e1010c00018005cc64008001ca02f0a0001801b77480156006f54401bc01e8489c2103840418410000600802ca00220017319003c007280b805580864720071801bd5170810000c0037aa2003f00f424401810036ee3800000c00251c20401003d09305410124f84)
theorem stemLLHHHHLLHRun : stemLLHHHHLLHTree.run (stemRule.check stemMove) stemLLHHHHLLHBox = true :=
  by
    decide +kernel
def stemLLHHHHLLTree : Tree 7 :=
  .fork 6 0xc44a stemLLHHHHLLLTree stemLLHHHHLLHTree
theorem stemLLHHHHLLRun : stemLLHHHHLLTree.run (stemRule.check stemMove) stemLLHHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHHHHLLLRun,stemLLHHHHLLHRun⟩

def stemLLHHHHLHBox : Block 7 := Tree.upper stemLLHHHHLBox 2 0x493e
def stemLLHHHHLHTree : Tree 7 :=
  (Bits.readTree 4 0x70940930000c0124f84004400e5017920000c00c44a7910000c00251c2)
theorem stemLLHHHHLHRun : stemLLHHHHLHTree.run (stemRule.check stemMove) stemLLHHHHLHBox = true :=
  by
    decide +kernel
def stemLLHHHHLTree : Tree 7 :=
  .fork 2 0x493e stemLLHHHHLLTree stemLLHHHHLHTree
theorem stemLLHHHHLRun : stemLLHHHHLTree.run (stemRule.check stemMove) stemLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHHHHLLRun,stemLLHHHHLHRun⟩

def stemLLHHHHHBox : Block 7 := Tree.upper stemLLHHHHBox 4 0x124f8
def stemLLHHHHHTree : Tree 7 :=
  (.leaf 149)
theorem stemLLHHHHHRun : stemLLHHHHHTree.run (stemRule.check stemMove) stemLLHHHHHBox = true :=
  by
    decide +kernel
def stemLLHHHHTree : Tree 7 :=
  .fork 4 0x124f8 stemLLHHHHLTree stemLLHHHHHTree
theorem stemLLHHHHRun : stemLLHHHHTree.run (stemRule.check stemMove) stemLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHHHHLRun,stemLLHHHHHRun⟩
def stemLLHHHTree : Tree 7 :=
  .fork 6 0x82dc stemLLHHHLTree stemLLHHHHTree
theorem stemLLHHHRun : stemLLHHHTree.run (stemRule.check stemMove) stemLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHHHLRun,stemLLHHHHRun⟩
def stemLLHHTree : Tree 7 :=
  .fork 3 0xc350 stemLLHHLTree stemLLHHHTree
theorem stemLLHHRun : stemLLHHTree.run (stemRule.check stemMove) stemLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHHLRun,stemLLHHHRun⟩
def stemLLHTree : Tree 7 :=
  .fork 4 0xc350 stemLLHLTree stemLLHHTree
theorem stemLLHRun : stemLLHTree.run (stemRule.check stemMove) stemLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLHLRun,stemLLHHRun⟩
def stemLLTree : Tree 7 :=
  .fork 2 0x30d4 stemLLLTree stemLLHTree
theorem stemLLRun : stemLLTree.run (stemRule.check stemMove) stemLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLLRun,stemLLHRun⟩

def stemLHBox : Block 7 := Tree.upper stemLBox 2 0x61a8
def stemLHTree : Tree 7 :=
  (Bits.readTree 7 0xa10a009f0000c0124f849e0000c00c3505007c00927c300b40037aa29d09c0000c00927c3004400251c29b0000c0082dc79a0990000c00927c3980000c0061a84970960000c0082dc7004400251c200ec00c3504)
theorem stemLHRun : stemLHTree.run (stemRule.check stemMove) stemLHBox = true :=
  by
    decide +kernel
def stemLTree : Tree 7 :=
  .fork 2 0x61a8 stemLLTree stemLHTree
theorem stemLRun : stemLTree.run (stemRule.check stemMove) stemLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLLRun,stemLHRun⟩

def stemHBox : Block 7 := Tree.upper stemBox 2 0xc350
def stemHTree : Tree 7 :=
  (Bits.readTree 13 0xc10c00bf0be0bd0000c0082dc70044016e363bc0bc0000c013d623bb0aa0ba0b90000c01312d300440030d44007c013d62300b40037aa2b80b70b60b50000c014997300440030d44b40000c0040f1200b400416e7aa0b30b20000c01312d300440030d44aa0aa0b10000c00186a400440030d44b00000c01312d3af0000c0040f1200ec00416e70194013d623ae0ad0000c013d62300440037aa2031c0082dc7046c0155cc3aa0ac0ab0000c0118c3300440030d44aa0a90000c0030d4400440082dc7a80000c010c8e3a70000c00f4243015c0124f83a60a50000c0155cc3a40a30000c00f4243a20000c0082dc7007c0124f8300ec00251c207b40061a8407ec00c3504)
theorem stemHRun : stemHTree.run (stemRule.check stemMove) stemHBox = true :=
  by
    decide +kernel
def stemTree : Tree 7 :=
  .fork 2 0xc350 stemLTree stemHTree
theorem stemRun : stemTree.run (stemRule.check stemMove) stemBox = true :=
  Bool.and_eq_true_iff.mpr ⟨stemLRun,stemHRun⟩


def leafRule : Rule := ⟨0x15950,0,0,0,0x12110⟩
def leafMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x13c68,0,0,0,0x16da0,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0x174f4,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0x24dd5,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0x1b5e3,0⟩,
    ⟨0x1388,0x1388,0x124f8,0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0x1729a,0⟩,
    ⟨0,0x186a0,0x124f8,0,0,0,0x16da0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0x2820,0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0x17465,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0x24cca,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0x1b568,0⟩,
    ⟨0x1388,0x1388,0x124f8,0x186a0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0x1720c,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0,0x16da0,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0x284f,0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xfde8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xe678,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x11170,0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x103c4,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0x2710,0x2710,0x103c4,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xf424,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0,0x135f6,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0,0x13a5e,0⟩,
    ⟨0x1388,0x1388,0x101d0,0,0,0,0,0⟩,
    ⟨0,0x186a0,0x103c4,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xfde8,0,0,0x3772,0,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xec54,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xfde8,0x186a0,0,0x377b,0,0⟩,
    ⟨0x186a0,0x186a0,0xfde8,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0x186a0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xec54,0x186a0,0,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf424,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xea60,0,0x3fc9,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf03c,0x186a0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0x186a0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0x186a0,0x4217,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0x124f8,0,0x197fa,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x13af7,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x103c4,0,0x23466,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfa00,0,0,0x62c9,0,0⟩,
    ⟨0x4e20,0x4e20,0xfa00,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf80c,0,0x7224,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xfde8,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x101d0,0,0x6adf,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xfde8,0,0,0x24179,0,0⟩,
    ⟨0x61a8,0x61a8,0x11170,0,0x1d146,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0x1cd23,0,0,0⟩,
    ⟨0x7530,0x7530,0xf03c,0,0,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xf80c,0,0xfe49,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xf80c,0,0,0x94d3,0,0⟩,
    ⟨0x61a8,0x61a8,0xf80c,0,0x15ae7,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf230,0,0x5231,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf424,0,0x10414,0x2d31,0,0⟩,
    ⟨0xafc8,0xafc8,0xf80c,0,0,0x22730,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xf424,0,0x1fc0f,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xea60,0,0,0x206cc,0,0⟩,
    ⟨0xfa00,0xfa00,0xf230,0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf80c,0,0x20a2c,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xf424,0,0x27ef7,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x27330,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xfde8,0,0x15629,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xfa00,0,0x24f81,0xa527,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x16da0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xf03c,0,0x24295,0xae81,0,0⟩,
    ⟨0x88b8,0x88b8,0xf230,0,0x28781,0xc3ff,0,0⟩,
    ⟨0x88b8,0x88b8,0xf424,0,0x2ea6e,0xee58,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xf03c,0,0x1fbe9,0x6055,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0,0x1401c,0,0,0⟩,
    ⟨0x7530,0x7530,0xe678,0,0x18697,0x50e5,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0xe3fe,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xec54,0,0x1fb38,0x96c7,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xea60,0,0x1db56,0x8621,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0,0,0x166e0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xea60,0,0x1ec5e,0x8cd8,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xea60,0,0,0x1447f,0,0⟩,
    ⟨0x4e20,0x4e20,0xee48,0,0xa642,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0,0,0x231ab,0,0⟩,
    ⟨0x186a0,0x186a0,0xf230,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe678,0,0x30d40,0x17454,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x30d40,0x15f33,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xfa00,0,0x255eb,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xfa00,0,0x22f50,0,0,0⟩,
    ⟨0x7530,0x7530,0xf03c,0,0x29f87,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0,0x17614,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0x11170,0,0x2811a,0xa569,0,0⟩,
    ⟨0xc350,0xc350,0x11170,0,0,0x26d2c,0,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0x21877,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xf80c,0,0x21290,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf80c,0,0x276da,0,0,0⟩,
    ⟨0xc350,0xc350,0x101d0,0x186a0,0x17c11,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0x186a0,0,0x8b3e,0,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0x186a0,0xb88f,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf424,0x186a0,0x749c,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf80c,0x186a0,0x10372,0,0,0⟩,
    ⟨0xc350,0xc350,0xf230,0x186a0,0,0x233cc,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xf230,0x186a0,0x162cc,0,0,0⟩,
    ⟨0x7530,0x7530,0xec54,0x186a0,0x1b8ef,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xf03c,0x186a0,0x1edc9,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0x43db,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xec54,0x186a0,0x208cf,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xec54,0x186a0,0x1fe6a,0,0,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0,0x25eb7,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0x186a0,0x21602,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xea60,0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0x186a0,0x17aed,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0x186a0,0xadc1,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0x186a0,0x137ba,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0x186a0,0,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0x186a0,0x89cc,0,0,0⟩,
    ⟨0x7530,0x7530,0xe678,0x186a0,0x195ef,0x75b8,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0x186a0,0,0x1c7b7,0,0⟩,
    ⟨0x7530,0x7530,0xe678,0x186a0,0x686c,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xdcb4,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0,0x186a0,0xc350,0x186a0,0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0x186a0,0xf2a3,0x11925,0,0⟩,
    ⟨0x88b8,0x88b8,0xe290,0x186a0,0x22ed3,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xe678,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe678,0x186a0,0x30d40,0x16f69,0,0⟩,
    ⟨0x88b8,0x88b8,0xe290,0x186a0,0x289d5,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xe678,0x186a0,0x30d40,0x1b725,0,0⟩,
    ⟨0x7530,0x7530,0xe678,0x186a0,0x24c74,0,0,0⟩,
    ⟨0x1388,0x1388,0xfde8,0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x11170,0,0x181d2,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x11170,0,0x157e0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf230,0,0x9e03,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xec54,0,0x16b63,0x8134,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0,0x20986,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0,0x52b3,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xf80c,0,0xd4c1,0,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0,0,0x16a7c,0,0⟩,
    ⟨0x7530,0x7530,0xe678,0,0,0x79b4,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0,0x207d8,0,0⟩,
    ⟨0x88b8,0x88b8,0xea60,0,0,0x16e19,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0,0x22276,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xfde8,0,0,0x1b0a2,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xea60,0,0,0x5fcc,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xea60,0,0,0x1c14a,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0,0,0x1fd37,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0,0x26d97,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0,0,0x20b12,0,0⟩,
    ⟨0xafc8,0xafc8,0xe678,0,0,0x26985,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xea60,0,0x299c5,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xee48,0,0x1c18b,0,0,0⟩,
    ⟨0x7530,0x7530,0xe290,0,0x2167d,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xea60,0,0x2949b,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xee48,0,0,0x87fa,0,0⟩,
    ⟨0x4e20,0x4e20,0xee48,0,0x178b8,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xee48,0x186a0,0,0x23137,0,0⟩,
    ⟨0x3a98,0x3a98,0xea60,0x186a0,0,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0x235b8,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0x186a0,0x1f994,0xbff3,0,0⟩,
    ⟨0x61a8,0x61a8,0xe678,0x186a0,0xa8e9,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe290,0x186a0,0x30d40,0x10822,0,0⟩,
    ⟨0x4e20,0x4e20,0xe290,0x186a0,0x7491,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xe678,0x186a0,0,0x62f8,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xe678,0x186a0,0,0x1d668,0,0⟩,
    ⟨0xafc8,0xafc8,0xe678,0x186a0,0,0x1e674,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0x186a0,0,0x1fce5,0,0⟩,
    ⟨0xfa00,0xfa00,0xe678,0x186a0,0,0x25ce5,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0x186a0,0,0x20af2,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0x186a0,0,0x21214,0,0⟩,
    ⟨0x88b8,0x88b8,0xe678,0x186a0,0,0x20ab2,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xe290,0x186a0,0,0x13d2,0,0⟩,
    ⟨0x4e20,0x4e20,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0x1d187,0,0,0⟩,
    ⟨0x6b6c,0x6b6c,0xe290,0x186a0,0x278e8,0,0,0⟩,
    ⟨0x61a8,0x61a8,0xe290,0x186a0,0x253b3,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xe09c,0x186a0,0x5779,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0,0,0x17a7c,0,0⟩,
    ⟨0x88b8,0x88b8,0xdcb4,0,0x3d0b,0,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0x186a0,0,0x17a73,0,0⟩,
    ⟨0x88b8,0x88b8,0xdcb4,0x186a0,0x3cfe,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0x103c4,0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0x1b02d,0,0,0⟩,
    ⟨0x13880,0x13880,0x11170,0,0x16da0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x103c4,0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0x203b2,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x103c4,0,0x17341,0,0,0⟩,
    ⟨0xfa00,0xfa00,0x101d0,0,0x133c2,0x25002,0,0⟩,
    ⟨0xfa00,0xfa00,0xfa00,0,0,0x27364,0,0⟩,
    ⟨0xfa00,0xfa00,0xfa00,0,0x30d40,0x21e83,0,0⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xf230,0,0x25d6b,0,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0x16da0,0,0,0⟩,
    ⟨0xc350,0xc350,0xec54,0,0x30d40,0xc479,0,0⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0x174ea,0,0,0⟩,
    ⟨0xc350,0xc350,0xf230,0,0x23fe3,0,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0x1754d,0,0,0⟩,
    ⟨0xc350,0xc350,0xec54,0,0x2b0e6,0,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0x30d40,0xcf5b,0,0⟩,
    ⟨0xfa00,0xfa00,0x101d0,0,0x30d40,0xc4ae,0,0⟩,
    ⟨0x186a0,0x186a0,0x103c4,0,0,0x273dd,0,0⟩,
    ⟨0xfa00,0xfa00,0xfa00,0,0x30d40,0x1761d,0,0⟩,
    ⟨0x13880,0x13880,0xf80c,0,0x22610,0,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0x30d40,0x19d2c,0,0⟩,
    ⟨0x13880,0x13880,0xec54,0,0x30d40,0x15f40,0,0⟩,
    ⟨0x186a0,0x186a0,0xe290,0,0,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0x186a0,0,0x215a7,0,0⟩,
    ⟨0xc350,0xc350,0xe678,0x186a0,0x1f419,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0x186a0,0,0x23c72,0,0⟩,
    ⟨0xafc8,0xafc8,0xe290,0x186a0,0x29600,0xa68a,0,0⟩,
    ⟨0x186a0,0x186a0,0xe290,0,0x1fcb0,0,0,0⟩,
    ⟨0x88b8,0x88b8,0xdcb4,0x186a0,0x27e9d,0,0,0⟩,
    ⟨0xafc8,0xafc8,0xdcb4,0x186a0,0x28684,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x2be9f,0x1566a,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0x2a5e2,0x174b8,0,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0,0x2a066,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x2ff69,0x11a29,0,0⟩,
    ⟨0xafc8,0xafc8,0xee48,0,0,0x21cb5,0,0⟩,
    ⟨0xafc8,0xafc8,0xe290,0,0x30d40,0xfbcc,0,0⟩,
    ⟨0x9c40,0x9c40,0xec54,0,0x30738,0x127c6,0,0⟩,
    ⟨0xc350,0xc350,0xe678,0,0,0x22f4e,0,0⟩,
    ⟨0x13880,0x13880,0xe678,0,0,0,0,0⟩,
    ⟨0xc350,0xc350,0xe09c,0,0x30d40,0x1953f,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0,0x30d40,0x10ab8,0,0⟩,
    ⟨0xafc8,0xafc8,0xec54,0,0x30d40,0x1a247,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0,0,0x202e0,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0,0,0x1cf88,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0,0,0x20113,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0,0,0x1d804,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0,0x30d40,0x2838f,0,0⟩,
    ⟨0x9c40,0x9c40,0xe678,0,0,0x2237a,0,0⟩,
    ⟨0xfa00,0xfa00,0xf230,0,0x22c0a,0x25728,0,0⟩,
    ⟨0x13880,0x13880,0xf230,0,0,0x2b560,0,0⟩,
    ⟨0x88b8,0x88b8,0x103c4,0,0x16da0,0,0,0⟩,
    ⟨0x7530,0x7530,0xe09c,0,0xc575,0x19ac,0,0⟩,
    ⟨0xc350,0xc350,0xdea8,0,0,0x19e22,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xdcb4,0,0x30d40,0x2901,0,0⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0,0x30d40,0x2549c,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0,0x30d40,0x20677,0,0⟩,
    ⟨0x13880,0x13880,0xdcb4,0,0,0x2420c,0,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0x30d40,0x30d40,0,0⟩,
    ⟨0xafc8,0xafc8,0xe290,0x186a0,0,0x20db1,0,0⟩,
    ⟨0xfa00,0xfa00,0xe290,0x186a0,0,0x2618f,0,0⟩,
    ⟨0x9c40,0x9c40,0xe09c,0x186a0,0x30d40,0x11ee5,0,0⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0x186a0,0x30d40,0x1ee2a,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0x186a0,0,0x20016,0,0⟩,
    ⟨0xc350,0xc350,0xe290,0x186a0,0,0x1cf07,0,0⟩,
    ⟨0xfa00,0xfa00,0xdea8,0x186a0,0x30d40,0x27f15,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0x186a0,0,0x1ff2a,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0x186a0,0,0x1d7c9,0,0⟩,
    ⟨0xc350,0xc350,0xdea8,0x186a0,0,0x29dc1,0,0⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0x186a0,0,0x26bdc,0,0⟩,
    ⟨0x9c40,0x9c40,0xe290,0x186a0,0,0x22560,0,0⟩,
    ⟨0xc350,0xc350,0xdcb4,0x186a0,0,0x25e03,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0x186a0,0,0x2946d,0,0⟩,
    ⟨0x7530,0x7530,0xe09c,0x186a0,0xc575,0x19ac,0,0⟩,
    ⟨0xc350,0xc350,0xdea8,0x186a0,0,0x19e16,0,0⟩,
    ⟨0x7ef4,0x7ef4,0xdcb4,0x186a0,0x30d40,0x2901,0,0⟩,
    ⟨0xfa00,0xfa00,0xdcb4,0x186a0,0x30d40,0x2549c,0,0⟩,
    ⟨0x7530,0x7530,0xc350,0x186a0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0x186a0,0x30d40,0x2c841,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x30d40,0x29fe8,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x30d40,0x2e975,0,0⟩,
    ⟨0x88b8,0x88b8,0x9c40,0x186a0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0x8b91,0⟩,
    ⟨0,0,0,0,0x157fc,0,0,0⟩,
    ⟨0,0,0,0,0x30d40,0xf0c3,0,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0x30d40,0xeb16,0,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0x1f203,0,0,0⟩,
    ⟨0,0,0,0,0x25d5f,0,0,0⟩,
    ⟨0,0,0,0,0,0x1eb73,0,0⟩,
    ⟨0,0,0,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0x164bc,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x30d40,0x1e2d5,0,0⟩,
    ⟨0,0,0,0,0x25e1a,0,0,0⟩,
    ⟨0,0,1,0,0,0,0x13296,0⟩,
    ⟨0,0,1,0,0,0,0,0⟩,
    ⟨0,0,2,0,0x33af,0,0,0⟩,
    ⟨0,0,3,0,0x4816,0xfda,0xb4d5,0⟩,
    ⟨0,0,1,0,0,0,0x2b22,0⟩,
    ⟨0,0,2,0,0x2f7d,0,0x7e9e,0⟩,
    ⟨0,0,1,0,0x4587,0,0,0⟩,
    ⟨0,0,2,0,0x3e69,0,0,0⟩,
    ⟨0,0,3,0,0,0,0x107dc,0⟩,
    ⟨0,0,3,0,0,0,0xd5a6,0⟩,
    ⟨0,0,3,0,0x5903,0x1095,0xf6a7,0⟩,
    ⟨0,0,3,0,0,0,0,0⟩,
    ⟨0,0,2,0,0x4670,0x1751,0xebe3,0⟩,
    ⟨0,0,3,0,0x2fb0,0,0xa842,0⟩,
    ⟨0,0,1,0,0x3074,130,0xfcbc,0⟩,
    ⟨0,0,3,0,0x405d,0,0,0⟩,
    ⟨0,0,0,0,0,0,0x8336,0⟩,
    ⟨0,0,1,0,0xea49,0,0,0⟩,
    ⟨0,0,1,0,0x21174,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0,0,0⟩

def leafBox : Block 7 := ![⟨0x19640,0x1adb0⟩,⟨0,0x4a38⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0xb7d,0x1047⟩,⟨0,0x105b8⟩]

def leafLBox : Block 7 := Tree.lower leafBox 2 0xc350

def leafLLBox : Block 7 := Tree.lower leafLBox 2 0x61a8

def leafLLLBox : Block 7 := Tree.lower leafLLBox 2 0x30d4

def leafLLLLBox : Block 7 := Tree.lower leafLLLBox 2 0x186a

def leafLLLLLBox : Block 7 := Tree.lower leafLLLLBox 1 0x251c
def leafLLLLLTree : Tree 7 :=
  (Bits.readTree 15 0x1507424000120186a0b4850000140186a0a008000186a6015400251c5384c0001400251c52800050030d424811800050009471440001400c350800ec0186a0b08401f0f07400024020b71c00f80186a12c1c0c86c34160c8000480186a2001f00416e3e02e160a86000070004a32003c0030d44007100416e700a60082dc700db0001863017a000947201af00030d301e400128e202190061a84024e00061a302ed00f424503230124f85a04c24000120105b8e007c00c35096110e080785870000400186a2001e00416e3e86058506000070004a32003b0030d44006f00416e700a30082dc700d700018630173000947201a800030d301dc00128e202110061a84024500061a39000080061a85031800c3505069d000c35307e100c3504)
theorem leafLLLLLRun : leafLLLLLTree.run (leafRule.check leafMove) leafLLLLLBox = true :=
  by
    decide +kernel

def leafLLLLHBox : Block 7 := Tree.upper leafLLLLBox 1 0x251c
def leafLLLLHTree : Tree 7 :=
  (Bits.readTree 4 0xb82d0e84800024030d41400f80186a12c0a02b0000a0061a84004000c35050076000c353011600c3504)
theorem leafLLLLHRun : leafLLLLHTree.run (leafRule.check leafMove) leafLLLLHBox = true :=
  by
    decide +kernel
def leafLLLLTree : Tree 7 :=
  .fork 1 0x251c leafLLLLLTree leafLLLLHTree
theorem leafLLLLRun : leafLLLLTree.run (leafRule.check leafMove) leafLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLLLRun,leafLLLLHRun⟩

def leafLLLHBox : Block 7 := Tree.upper leafLLLBox 2 0x186a

def leafLLLHLBox : Block 7 := Tree.lower leafLLLHBox 1 0x251c
def leafLLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x21f07a000140105b8e00800249f09e0000500124f9c3b0e800028020b71c01000493e1390000a00249f300a700c3505e0370000a00c3505004000128e2d8350d0000280186a1330000a0082dc7007600249f3c8310c0000280186a12f0000a0082dc7007600249f300ac00c3505018400c3504)
theorem leafLLLHLRun : leafLLLHLTree.run (leafRule.check leafMove) leafLLLHLBox = true :=
  by
    decide +kernel

def leafLLLHHBox : Block 7 := Tree.upper leafLLLHBox 1 0x251c

def leafLLLHHLBox : Block 7 := Tree.lower leafLLLHHBox 3 0xc350

def leafLLLHHLLBox : Block 7 := Tree.lower leafLLLHHLBox 4 0xc350

def leafLLLHHLLLBox : Block 7 := Tree.lower leafLLLHHLLBox 3 0x61a8
def leafLLLHHLLLTree : Tree 7 :=
  (Bits.readTree 2 0x821000002c020b71ff0000a0061a85)
theorem leafLLLHHLLLRun : leafLLLHHLLLTree.run (leafRule.check leafMove) leafLLLHHLLLBox = true :=
  by
    decide +kernel

def leafLLLHHLLHBox : Block 7 := Tree.upper leafLLLHHLLBox 3 0x61a8

def leafLLLHHLLHLBox : Block 7 := Tree.lower leafLLLHHLLHBox 1 0x37aa

def leafLLLHHLLHLLBox : Block 7 := Tree.lower leafLLLHHLLHLBox 2 0x249f
def leafLLLHHLLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x4608a000160105b8f10218000580493e2420000b0082dc70079002e632)
theorem leafLLLHHLLHLLRun : leafLLLHHLLHLLTree.run (leafRule.check leafMove) leafLLLHHLLHLLBox = true :=
  by
    decide +kernel

def leafLLLHHLLHLHBox : Block 7 := Tree.upper leafLLLHHLLHLBox 2 0x249f

def leafLLLHHLLHLHLBox : Block 7 := Tree.lower leafLLLHHLLHLHBox 6 0x82dc
def leafLLLHHLLHLHLTree : Tree 7 :=
  (.leaf 71)
theorem leafLLLHHLLHLHLRun : leafLLLHHLLHLHLTree.run (leafRule.check leafMove) leafLLLHHLLHLHLBox = true :=
  by
    decide +kernel

def leafLLLHHLLHLHHBox : Block 7 := Tree.upper leafLLLHHLLHLHBox 6 0x82dc

def leafLLLHHLLHLHHLBox : Block 7 := Tree.lower leafLLLHHLLHLHHBox 4 0x61a8
def leafLLLHHLLHLHHLTree : Tree 7 :=
  (.leaf 72)
theorem leafLLLHHLLHLHHLRun : leafLLLHHLLHLHHLTree.run (leafRule.check leafMove) leafLLLHHLLHLHHLBox = true :=
  by
    decide +kernel

def leafLLLHHLLHLHHHBox : Block 7 := Tree.upper leafLLLHHLLHLHHBox 4 0x61a8

def leafLLLHHLLHLHHHLBox : Block 7 := Tree.lower leafLLLHHLLHLHHHBox 3 0x927c
def leafLLLHHLLHLHHHLTree : Tree 7 :=
  (.leaf 73)
theorem leafLLLHHLLHLHHHLRun : leafLLLHHLLHLHHHLTree.run (leafRule.check leafMove) leafLLLHHLLHLHHHLBox = true :=
  by
    decide +kernel

def leafLLLHHLLHLHHHHBox : Block 7 := Tree.upper leafLLLHHLLHLHHHBox 3 0x927c
def leafLLLHHLLHLHHHHTree : Tree 7 :=
  (Bits.readTree 20 0x6f0dc000160055727b40002c02ab99202031000058014df9001f80173196c0d61a80002c00a6fc8010800b98ca034800058055e03c0680000b002c112ce0001600587e7880002c00a6fcb3000058057ebbe50c40001600537e400840180849900002c02af01f18620000b0029bf2004200bd35401f7002e6320262002dc63030700b3ee780c20001600660c5800002c00b98c801d802dc6d2f85e0000b002e632004201a1f81ba00016001e28d01700002c02cfb9ed8000580173195a0b200016005cc640084016e36801c80155ccb602b800058017319002100493e2d60aa00016005b8c7500002c027ac52980005801731900580055732520000b002e632a2000160155cc800dc001bc4d400002c028e4de784e0000b002e6329a1302580005804f58a4a0000b002e632007900a393700b000aae64011e002ab93096200c44a7)
theorem leafLLLHHLLHLHHHHRun : leafLLLHHLLHLHHHHTree.run (leafRule.check leafMove) leafLLLHHLLHLHHHHBox = true :=
  by
    decide +kernel
def leafLLLHHLLHLHHHTree : Tree 7 :=
  .fork 3 0x927c leafLLLHHLLHLHHHLTree leafLLLHHLLHLHHHHTree
theorem leafLLLHHLLHLHHHRun : leafLLLHHLLHLHHHTree.run (leafRule.check leafMove) leafLLLHHLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLHLHHHLRun,leafLLLHHLLHLHHHHRun⟩
def leafLLLHHLLHLHHTree : Tree 7 :=
  .fork 4 0x61a8 leafLLLHHLLHLHHLTree leafLLLHHLLHLHHHTree
theorem leafLLLHHLLHLHHRun : leafLLLHHLLHLHHTree.run (leafRule.check leafMove) leafLLLHHLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLHLHHLRun,leafLLLHHLLHLHHHRun⟩
def leafLLLHHLLHLHTree : Tree 7 :=
  .fork 6 0x82dc leafLLLHHLLHLHLTree leafLLLHHLLHLHHTree
theorem leafLLLHHLLHLHRun : leafLLLHHLLHLHTree.run (leafRule.check leafMove) leafLLLHHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLHLHLRun,leafLLLHHLLHLHHRun⟩
def leafLLLHHLLHLTree : Tree 7 :=
  .fork 2 0x249f leafLLLHHLLHLLTree leafLLLHHLLHLHTree
theorem leafLLLHHLLHLRun : leafLLLHHLLHLTree.run (leafRule.check leafMove) leafLLLHHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLHLLRun,leafLLLHHLLHLHRun⟩

def leafLLLHHLLHHBox : Block 7 := Tree.upper leafLLLHHLLHBox 1 0x37aa
def leafLLLHHLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x1c3a8740000b002ab93e60001600f424800f2018894fc80002c020b71c038c0249f138800058030d42f00000b00249f3)
theorem leafLLLHHLLHHRun : leafLLLHHLLHHTree.run (leafRule.check leafMove) leafLLLHHLLHHBox = true :=
  by
    decide +kernel
def leafLLLHHLLHTree : Tree 7 :=
  .fork 1 0x37aa leafLLLHHLLHLTree leafLLLHHLLHHTree
theorem leafLLLHHLLHRun : leafLLLHHLLHTree.run (leafRule.check leafMove) leafLLLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLHLRun,leafLLLHHLLHHRun⟩
def leafLLLHHLLTree : Tree 7 :=
  .fork 3 0x61a8 leafLLLHHLLLTree leafLLLHHLLHTree
theorem leafLLLHHLLRun : leafLLLHHLLTree.run (leafRule.check leafMove) leafLLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLLRun,leafLLLHHLLHRun⟩

def leafLLLHHLHBox : Block 7 := Tree.upper leafLLLHHLBox 4 0xc350
def leafLLLHHLHTree : Tree 7 :=
  (Bits.readTree 25 0x70960000c0037aa280950000c00b3ee7940930920000c0029bf2004400b3ee7920000c00b71b400b4002e632910000c00aae64808f08e08080900000c00abc07004000b3ee7007400f424500008006f13006c80927c2808880198314784704684040460000600169d145800060055e03c50000600602127a000140343f031200018017a6a91000018016e36802ac0167dce031401b774b0e00018001e28d0c000180058224046401e848b0a00018001bc4d080001800537e405b40249f0a0624005cc6506000180155cc80976005b8c70400018014726e0cee006f5440d46018894f02000180124f89c2000003000dea8bf80005801bd51001b8062253fe0fa1f00002c00dea880108031129c01e40249f10051c00aae4fd8000580416e3fa0f21e00002c0249f13b8000580416e3803c801bd51005800124f9f60000b0061a84)
theorem leafLLLHHLHRun : leafLLLHHLHTree.run (leafRule.check leafMove) leafLLLHHLHBox = true :=
  by
    decide +kernel
def leafLLLHHLTree : Tree 7 :=
  .fork 4 0xc350 leafLLLHHLLTree leafLLLHHLHTree
theorem leafLLLHHLRun : leafLLLHHLTree.run (leafRule.check leafMove) leafLLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLLRun,leafLLLHHLHRun⟩

def leafLLLHHHBox : Block 7 := Tree.upper leafLLLHHBox 3 0xc350

def leafLLLHHHLBox : Block 7 := Tree.lower leafLLLHHHBox 1 0x37aa

def leafLLLHHHLLBox : Block 7 := Tree.lower leafLLLHHHLBox 6 0x82dc
def leafLLLHHHLLTree : Tree 7 :=
  (.leaf 3)
theorem leafLLLHHHLLRun : leafLLLHHHLLTree.run (leafRule.check leafMove) leafLLLHHHLLBox = true :=
  by
    decide +kernel

def leafLLLHHHLHBox : Block 7 := Tree.upper leafLLLHHHLBox 6 0x82dc

def leafLLLHHHLHLBox : Block 7 := Tree.lower leafLLLHHHLHBox 3 0x124f8

def leafLLLHHHLHLLBox : Block 7 := Tree.lower leafLLLHHHLHLBox 2 0x249f
def leafLLLHHHLHLLTree : Tree 7 :=
  (.leaf 151)
theorem leafLLLHHHLHLLRun : leafLLLHHHLHLLTree.run (leafRule.check leafMove) leafLLLHHHLHLLBox = true :=
  by
    decide +kernel

def leafLLLHHHLHLHBox : Block 7 := Tree.upper leafLLLHHHLHLBox 2 0x249f

def leafLLLHHHLHLHLBox : Block 7 := Tree.lower leafLLLHHHLHLHBox 4 0xc350
def leafLLLHHHLHLHLTree : Tree 7 :=
  (Bits.readTree 19 0x10184060000c0167dcf800030051c9b8036007a122004f0062253d8057800060062253f0ae0e1015a0001800537e4008001a94af5800018005b8c6015601cfde801c601ca02f560001801b77490185505485404053800060057ebbe80000b002c1120077002f4d300af00c96a400e700cf85480a60000c00afd77a50000c002c112a40000c00927c500b0002dc63a30000c00abc07a20000c01a1f81a10000c000f14602a300dbba402d500b3ee780a00000c00bc1c79f0000c00b3ee79e0000c00927c59d0000c00dbba400e80029bf29c0000c00a3937045500c44a79b0000c000de269a0000c002ab93063f00f424406af002e632990980000c00f424400440061a85)
theorem leafLLLHHHLHLHLRun : leafLLLHHHLHLHLTree.run (leafRule.check leafMove) leafLLLHHHLHLHLBox = true :=
  by
    decide +kernel

def leafLLLHHHLHLHHBox : Block 7 := Tree.upper leafLLLHHHLHLHBox 4 0xc350
def leafLLLHHHLHLHHTree : Tree 7 :=
  (Bits.readTree 21 0x31423c3840620000600173190020007280bf080c30000c002e632004000e5017007300dbba4c20000c002ab938e0c10808080c00000c00bc1c700400029bf20074002e632bf0c2f82f42f0202ec0003002bf5de480003000b044ae80003002af01c02c000bd34c03a00325a92480003000a6fc80560033e153080b90000c00afd77c0001802af01c01c8033e152e00003000b044bd0000a0029bf20112002dc6302ce002e632030000dbba4033800b3ee7b70b60b50000c002e632004400dbba4007c01a1f8104b400dbba5b40000c000f146052400f4245b30000c000de26b20000c002ab93b10000c00a3937060400c44a7077a0124f8507b200f4244)
theorem leafLLLHHHLHLHHRun : leafLLLHHHLHLHHTree.run (leafRule.check leafMove) leafLLLHHHLHLHHBox = true :=
  by
    decide +kernel
def leafLLLHHHLHLHTree : Tree 7 :=
  .fork 4 0xc350 leafLLLHHHLHLHLTree leafLLLHHHLHLHHTree
theorem leafLLLHHHLHLHRun : leafLLLHHHLHLHTree.run (leafRule.check leafMove) leafLLLHHHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHHLHLHLRun,leafLLLHHHLHLHHRun⟩
def leafLLLHHHLHLTree : Tree 7 :=
  .fork 2 0x249f leafLLLHHHLHLLTree leafLLLHHHLHLHTree
theorem leafLLLHHHLHLRun : leafLLLHHHLHLTree.run (leafRule.check leafMove) leafLLLHHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHHLHLLRun,leafLLLHHHLHLHRun⟩

def leafLLLHHHLHHBox : Block 7 := Tree.upper leafLLLHHHLHBox 3 0x124f8
def leafLLLHHHLHHTree : Tree 7 :=
  (.leaf 1)
theorem leafLLLHHHLHHRun : leafLLLHHHLHHTree.run (leafRule.check leafMove) leafLLLHHHLHHBox = true :=
  by
    decide +kernel
def leafLLLHHHLHTree : Tree 7 :=
  .fork 3 0x124f8 leafLLLHHHLHLTree leafLLLHHHLHHTree
theorem leafLLLHHHLHRun : leafLLLHHHLHTree.run (leafRule.check leafMove) leafLLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHHLHLRun,leafLLLHHHLHHRun⟩
def leafLLLHHHLTree : Tree 7 :=
  .fork 6 0x82dc leafLLLHHHLLTree leafLLLHHHLHTree
theorem leafLLLHHHLRun : leafLLLHHHLTree.run (leafRule.check leafMove) leafLLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHHLLRun,leafLLLHHHLHRun⟩

def leafLLLHHHHBox : Block 7 := Tree.upper leafLLLHHHBox 1 0x37aa
def leafLLLHHHHTree : Tree 7 :=
  (.leaf 0)
theorem leafLLLHHHHRun : leafLLLHHHHTree.run (leafRule.check leafMove) leafLLLHHHHBox = true :=
  by
    decide +kernel
def leafLLLHHHTree : Tree 7 :=
  .fork 1 0x37aa leafLLLHHHLTree leafLLLHHHHTree
theorem leafLLLHHHRun : leafLLLHHHTree.run (leafRule.check leafMove) leafLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHHLRun,leafLLLHHHHRun⟩
def leafLLLHHTree : Tree 7 :=
  .fork 3 0xc350 leafLLLHHLTree leafLLLHHHTree
theorem leafLLLHHRun : leafLLLHHTree.run (leafRule.check leafMove) leafLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHHLRun,leafLLLHHHRun⟩
def leafLLLHTree : Tree 7 :=
  .fork 1 0x251c leafLLLHLTree leafLLLHHTree
theorem leafLLLHRun : leafLLLHTree.run (leafRule.check leafMove) leafLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLHLRun,leafLLLHHRun⟩
def leafLLLTree : Tree 7 :=
  .fork 2 0x186a leafLLLLTree leafLLLHTree
theorem leafLLLRun : leafLLLTree.run (leafRule.check leafMove) leafLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLLRun,leafLLLHRun⟩

def leafLLHBox : Block 7 := Tree.upper leafLLBox 2 0x30d4

def leafLLHLBox : Block 7 := Tree.lower leafLLHBox 1 0x251c
def leafLLHLTree : Tree 7 :=
  (Bits.readTree 7 0x10cd0cc0cb0ca0000c0082dc70044003d093c70c90c80000c0082dc70044003d093007c00c3505012400493e3015c0124f84c70000c00c3504c60000c00128e2)
theorem leafLLHLRun : leafLLHLTree.run (leafRule.check leafMove) leafLLHLBox = true :=
  by
    decide +kernel

def leafLLHHBox : Block 7 := Tree.upper leafLLHBox 1 0x251c

def leafLLHHLBox : Block 7 := Tree.lower leafLLHHBox 3 0xc350
def leafLLHHLTree : Tree 7 :=
  (Bits.readTree 13 0x1de1dc1c3b43b00003000dbb8fac0003002ab99001f000dea8ba83a400030028e4dc011000dea8801c0031129fa0000300249f139c00030020b71f98000300186a1007cc00f424c08ac0124f8f94384900006001bd5172000060062253f18000600493e271000060030d428073802ab99f08000600416e3f0000060020789001c00493e26f86f07080dd0000c002e632004000e501700730036ee3dc0000c00aae64db0000c00927c4da080d90000c002e63200400036ee3d80000c00aae64d70000c00927c4d60000c00b3ee7d50000c00a3937015800c44a7029f003d09302d70037aa2d40000c0082dc7039f00493e3d30d20000c00493e3d10d00cf0000c003d093ce0000c0030d44007c00493e300b40082dc701240061a84067200c3505)
theorem leafLLHHLRun : leafLLHHLTree.run (leafRule.check leafMove) leafLLHHLBox = true :=
  by
    decide +kernel

def leafLLHHHBox : Block 7 := Tree.upper leafLLHHBox 3 0xc350

def leafLLHHHLBox : Block 7 := Tree.lower leafLLHHHBox 1 0x37aa

def leafLLHHHLLBox : Block 7 := Tree.lower leafLLHHHLBox 6 0x82dc
def leafLLHHHLLTree : Tree 7 :=
  (.leaf 3)
theorem leafLLHHHLLRun : leafLLHHHLLTree.run (leafRule.check leafMove) leafLLHHHLLBox = true :=
  by
    decide +kernel

def leafLLHHHLHBox : Block 7 := Tree.upper leafLLHHHLBox 6 0x82dc

def leafLLHHHLHLBox : Block 7 := Tree.lower leafLLHHHLHBox 3 0x124f8

def leafLLHHHLHLLBox : Block 7 := Tree.lower leafLLHHHLHLBox 4 0xc350
def leafLLHHHLHLLTree : Tree 7 :=
  (Bits.readTree 16 0x202120001a005cc65080000d00c44a780e107080e106080828410000340331dde060001a0067c2600fe004eda40166006ddc601d801a94af000010001bc4d020000d0061a85018c0029bf201c0003d09301f900e5017022c002e63280840030c3fc0003000b98cb0000600a39370070010c8e4c3f820203f40003002f071c010000a6fcbf00003002cfb9e0203ec0003002f071c010000a6fcbe80003002cfb9c02b0039fbd0061000cf84fe40003002ab99407d000b98cb0000600a393780f80000c0033062f7080f60000c0029bf2f50000c00b3ee7f40000c00aae6500b00033e13f30000c00cf8540120002e632f20000c00a393701c400dbba4f10000c00927c5048000f4244f00000c0061a8505860036ee305bf003d09305f800c44a7088400493e3)
theorem leafLLHHHLHLLRun : leafLLHHHLHLLTree.run (leafRule.check leafMove) leafLLHHHLHLLBox = true :=
  by
    decide +kernel

def leafLLHHHLHLHBox : Block 7 := Tree.upper leafLLHHHLHLBox 4 0xc350
def leafLLHHHLHLHTree : Tree 7 :=
  (Bits.readTree 14 0x48023e0001a005cc651e0000d00f424480e11d0808e0708d8404682320001a0198eef180000d0033e13007f00276d200b30036ee300ec00d4a57011f00f4245800008000de26018c0029bf201c0003d09301f900e5017022c002e6328b861160c22a0001a005cc65800030051c9b8038801b7718055008647261140000d002e632c00018028e4df089840404480003402f071c010400a6fca220001a0167dce015c0067c2710080808780006805e0e380208014df94380003402cfb9c02b800cf84c039c039fbd007e800b98cb0000600a3937025e0036ee3868404300003400cc18a02160001a0167dcfcc0001800537e400f2005cc650a0000d00a3937011f0036ee3015800dbba4047f00f42440587003d09305c000c44a7084c00493e308ea0124f85)
theorem leafLLHHHLHLHRun : leafLLHHHLHLHTree.run (leafRule.check leafMove) leafLLHHHLHLHBox = true :=
  by
    decide +kernel
def leafLLHHHLHLTree : Tree 7 :=
  .fork 4 0xc350 leafLLHHHLHLLTree leafLLHHHLHLHTree
theorem leafLLHHHLHLRun : leafLLHHHLHLTree.run (leafRule.check leafMove) leafLLHHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLHHHLHLLRun,leafLLHHHLHLHRun⟩

def leafLLHHHLHHBox : Block 7 := Tree.upper leafLLHHHLHBox 3 0x124f8
def leafLLHHHLHHTree : Tree 7 :=
  (.leaf 1)
theorem leafLLHHHLHHRun : leafLLHHHLHHTree.run (leafRule.check leafMove) leafLLHHHLHHBox = true :=
  by
    decide +kernel
def leafLLHHHLHTree : Tree 7 :=
  .fork 3 0x124f8 leafLLHHHLHLTree leafLLHHHLHHTree
theorem leafLLHHHLHRun : leafLLHHHLHTree.run (leafRule.check leafMove) leafLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLHHHLHLRun,leafLLHHHLHHRun⟩
def leafLLHHHLTree : Tree 7 :=
  .fork 6 0x82dc leafLLHHHLLTree leafLLHHHLHTree
theorem leafLLHHHLRun : leafLLHHHLTree.run (leafRule.check leafMove) leafLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLHHHLLRun,leafLLHHHLHRun⟩

def leafLLHHHHBox : Block 7 := Tree.upper leafLLHHHBox 1 0x37aa
def leafLLHHHHTree : Tree 7 :=
  (.leaf 0)
theorem leafLLHHHHRun : leafLLHHHHTree.run (leafRule.check leafMove) leafLLHHHHBox = true :=
  by
    decide +kernel
def leafLLHHHTree : Tree 7 :=
  .fork 1 0x37aa leafLLHHHLTree leafLLHHHHTree
theorem leafLLHHHRun : leafLLHHHTree.run (leafRule.check leafMove) leafLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLHHHLRun,leafLLHHHHRun⟩
def leafLLHHTree : Tree 7 :=
  .fork 3 0xc350 leafLLHHLTree leafLLHHHTree
theorem leafLLHHRun : leafLLHHTree.run (leafRule.check leafMove) leafLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLHHLRun,leafLLHHHRun⟩
def leafLLHTree : Tree 7 :=
  .fork 1 0x251c leafLLHLTree leafLLHHTree
theorem leafLLHRun : leafLLHTree.run (leafRule.check leafMove) leafLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLHLRun,leafLLHHRun⟩
def leafLLTree : Tree 7 :=
  .fork 2 0x30d4 leafLLLTree leafLLHTree
theorem leafLLRun : leafLLTree.run (leafRule.check leafMove) leafLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLLRun,leafLLHRun⟩

def leafLHBox : Block 7 := Tree.upper leafLBox 2 0x61a8
def leafLHTree : Tree 7 :=
  (Bits.readTree 7 0x84ac2541290000d00c3505004600927c3007f0037aa2940000680128e149c00034020b71c04740493e124c125092000068061a82c8c00034020b71c01fc0249f0e440001a006f545210000d00251c2012a00c3504)
theorem leafLHRun : leafLHTree.run (leafRule.check leafMove) leafLHBox = true :=
  by
    decide +kernel
def leafLTree : Tree 7 :=
  .fork 2 0x61a8 leafLLTree leafLHTree
theorem leafLRun : leafLTree.run (leafRule.check leafMove) leafLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLLRun,leafLHRun⟩

def leafHBox : Block 7 := Tree.upper leafBox 2 0xc350
def leafHTree : Tree 7 :=
  (Bits.readTree 12 0x27c13d09e04ec26e13a0000d0030d449c84dc2701350000d0037aa29b84d8000340061a926a0001a006f54400fe02625a601e20061a8802540082dce02c6027ac4603aa0105b8e041c02ab987340000d00251c29984c80003403d090e621300000d00f42439784b800034043238e5a0001a01e84872c0000d00251c200b800416e7012a0082dc7019c0124f8304480061a84048100c3504)
theorem leafHRun : leafHTree.run (leafRule.check leafMove) leafHBox = true :=
  by
    decide +kernel
def leafTree : Tree 7 :=
  .fork 2 0xc350 leafLTree leafHTree
theorem leafRun : leafTree.run (leafRule.check leafMove) leafBox = true :=
  Bool.and_eq_true_iff.mpr ⟨leafLRun,leafHRun⟩

end Lotus
end Bits

/- Bounds on the charge for small remainders. -/

namespace Bits
open scoped Classical
namespace Lotus
open Stone
variable {a d : ℝ}

lemma budGives (z T : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d T 1 1 1 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (T:=T) (r:=budRule)
    (pick:=budMove) (tr:=budTree) budRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,Rule.side,budRule]) (by norm_num [cv,Rule.side,budRule])
  norm_num [cv,Rule.side,budRule] at k ⊢
  exact k

lemma seedGives (z T : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d T 0.92 (-1) 1 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (T:=T) (r:=seedRule)
    (pick:=seedMove) (tr:=seedTree) seedRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,Rule.side,seedRule]) (by norm_num [cv,Rule.side,seedRule])
  norm_num [cv,Rule.side,seedRule] at k ⊢
  exact k

lemma stemGives (z T : ℝ) (a0 : 1 ≤ a) (a1 : a ≤ 1.04) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d T 0.90 0 0 0.74 := by
  have k := use_run (lo:=100000) (hi:=104000) (a:=a) (z:=z) (T:=T) (r:=stemRule)
    (pick:=stemMove) (tr:=stemTree) stemRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,Rule.side,stemRule]) (by norm_num [cv,Rule.side,stemRule])
  norm_num [cv,Rule.side,stemRule] at k ⊢
  exact k

lemma leafGives (z T : ℝ) (a0 : 1.04 ≤ a) (a1 : a ≤ 1.1) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d T 0.884 0 0 0.74 := by
  have k := use_run (lo:=104000) (hi:=110000) (a:=a) (z:=z) (T:=T) (r:=leafRule)
    (pick:=leafMove) (tr:=leafTree) leafRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,Rule.side,leafRule]) (by norm_num [cv,Rule.side,leafRule])
  norm_num [cv,Rule.side,leafRule] at k ⊢
  exact k

end Lotus
end Bits


namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Rose
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}


open Bits.Lotus
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}


def coarse (s R U a z δ T t k B r w x : ℝ) :=
  k*(r + (s*x*R-rent z T*z)*w - s*x*(2*t-pen a z δ T*x)) +
    B*Bits.Stone.toll s (rent z T) 0 U a z x

lemma coarse_cost {H : ℝ}
    (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) (nu : 0 ≤ γ*u)
    (nb : 0 ≤ B) (np : 0 ≤ P) (pk : 0 < k) (uk : k ≤ 1)
    (ub : c ≤ max 1 c*1+0)
    (uf : 1-δ+F ≤ max 1 c*1+0)
    (ns : 0 ≤ s) (us : s ≤ 1) 
    (spot : Spot a z t (B/z) δ T) (eq : f = max 1 c*t) (ak : a*z = k)
    (win : Wins s H U a z t (B/z) (min 1 (γ*u)) δ T) :
    ∃ x R, 0 ≤ x ∧ x ≤ 1 ∧ Bits.Lotus.Valid a z T x R ∧
      coarse s R U a z δ T (value H a z t δ) k B r (γ*u) x ≤
        z*amount s a z δ T + P := by
  obtain ⟨p,q,x,o,A,R,lp,up,pq,uq,nx,ux,no,uo,am,vr,g⟩ := win
  refine ⟨x,R,nx,ux,vr,?_⟩
  have bill := charge spot pq am g
  rw [ak] at bill
  have zb := mul_le_mul_of_nonneg_left bill spot.pz.le
  rw [mul_add z,← mul_assoc z (B/z),show ∀ A : ℝ, z*(a*A)= k*A by
      intro A; rw [← mul_assoc,mul_comm z,ak],mul_div_cancel₀ _ spot.pz.ne'] at zb
  have bound := mixed h₀ nu nb np (le_refl 1) ub uf (le_refl 0) spot.nt spot.ut eq
    pk uk (le_refl 0) lp up pq uq no uo
  have nm : 0 ≤ rent z T := by unfold rent; linarith only [spot.uz,spot.uT]
  have ls : s*x*R-rent z T*z ≤ 1 := by
    linarith only [mul_le_of_le_one_right ns ux,us,mul_nonneg nm spot.pz.le,
      mul_le_of_le_one_right (mul_nonneg ns nx) vr.1]
  have c1 := mul_le_mul_of_nonneg_right ls
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 (γ*u))))
  unfold coarse
  linarith only [zb,bound,c1]

variable {H W : ℝ}
def loss (δ z T γ : ℝ) := z*(base z δ T+rent z T*γ*T)

lemma compare (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*(k+T) ≤ (1-δ)*pen a z δ T)
    (m3 : δ*(2*c+(k+T)*x) ≤ (1-δ)*γ*R)
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    k*(r-Shell.cost δ γ c k T E (s/(1-δ)) (rent z T*z) u f x) +
      Shell.bound δ γ c k T E (s/(1-δ)) (rent z T*z) ≤
    coarse s R U a z δ T t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+rent z T*z*γ*T+(γ*E)) := by
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse Bits.Stone.toll
  rw [eq]
  simp only [Shell.cost,Shell.rate,Shell.bound,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]


lemma cash_out (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s a z δ T + P +
      (s*c*(1-c)+rent z T*z*γ*T+(γ*E)) =
      loss δ z T γ + (k-z)+P+γ*E := by
  unfold amount loss
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring


open Fold (ask)
structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.02941 ≤ δ
  ud : δ ≤ 0.04167
  pz : 0 < z
  uz : z ≤ 0.19
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.67
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  room : γ*T+1.72*z*z < 2.09*δ
  upper : a ≤ 1.1
  cone : T+2.65*z < 0.815
  cap : 2*z+1.53*T ≤ 1.012
  trend : z*z ≤ δ*(1.012-1.53*T-z*(1-2.34*T))
  rich : δ+(1-a)*z ≤ E
  gap : 3*z+1.53*T ≤ 1.012 ∨ z ≤ δ*(1.09+2.34*T)
  price_cap : γ < 3.06*δ
  deal : 1-δ+F ≤ 1
  budget : γ*E+0.24999*k < z

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma shrink : 0 < 1-0.4*z := by linarith only [g.uz]
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) (mul_pos g.den g.shrink)
lemma uk : k ≤ 1 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.upper g.uz g.pz.le (by norm_num)]
lemma ultra : (1-δ)*γ*(1-0.4*z) = δ*(2+T)*(1+z) := by
  rw [mul_comm _ γ,mul_assoc γ,g.price,ask,div_mul_cancel₀ _ (mul_pos g.den g.shrink).ne']
lemma len {x R : ℝ} (m : Bits.Lotus.Valid a z T x R) :
    δ*(2*c+(k+T)*x) ≤ (1-δ)*γ*R := by
  apply le_of_mul_le_mul_left _ g.shrink
  rw [show c = 1+z-a*z by linarith only [g.edge,g.ak],← g.ak]
  rw [← mul_assoc, mul_comm _ δ,mul_assoc,← mul_assoc _ _ R,
    mul_comm _ ((1-δ)*γ),g.ultra]
  linarith only [mul_le_mul_of_nonneg_left m.2 g.pd.le]
lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.74)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]



lemma slope : 1-δ+δ*(k+T) ≤ (1-δ)*pen a z δ T := by
  unfold pen
  rw [g.ak]
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.045*(1-δ)-1)
    (mul_nonneg g.pd.le (add_nonneg g.pk.le g.nt))]
lemma norm (nt : 0 ≤ t) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 1) ∨ (1 ≤ a ∧ h = 0)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have hg : 1+h*(1-a)*z = max 1 c := by
    rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
    · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
      rw [max_eq_right c1]
      linarith only [g.edge,g.ak]
    · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
      rw [max_eq_left c1]
      ring
  unfold value
  rw [hg,eq,show 1+z-a*z = c by linarith only [g.edge,g.ak]]
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.045*(1-δ)-1)
    (mul_nonneg g.pd.le (mul_nonneg (le_trans zero_le_one (le_max_left 1 c)) nt))]
lemma below : 1.03*(δ*(2+T)*(1+1.4*z)) ≤ γ := by
  rw [g.price,ask,le_div_iff₀ (mul_pos g.den g.shrink)]
  have h₁ : 1.03*(1-δ) ≤ 1 := by linarith only [g.ld]
  have h₂ : (1+1.4*z)*(1-0.4*z) ≤ 1+z := by linarith only [sq_nonneg z]
  have p := g.pz
  have d := g.pd
  have h := g.nt
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (mul_nonneg (by positivity) g.shrink.le) zero_le_one)
    (mul_nonneg d.le (by positivity : 0 ≤ 2+T))]

lemma enough : 1.03*(δ*(2+T)*(1+1.4*z)*(δ+(1-a)*z)) ≤ γ*E := by
  have n : 0 ≤ δ+(1-a)*z := by
    linarith only [g.ld,g.uz,mul_le_mul_of_nonneg_right g.upper g.pz.le]
  linarith only [mul_le_mul g.below g.rich n g.pg.le]

lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) δ T := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,by linarith only [g.upper],g.pz,g.uz,div_nonneg ff p.le,
    (div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,g.nt,g.ut,g.cone,?_,g.cap,g.trend,?_,g.ld,?_,g.gap⟩
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.room,mul_le_mul_of_nonneg_left g.et g.pg.le]
  · intro he
    have b := mul_pos g.pz he
    rw [mul_div_cancel₀ _ g.pz.ne'] at b ⊢
    have ph := (pos_of_mul_pos_right b g.pg.le).trans_le g.et
    exact (mul_le_mul_of_nonneg_left g.et g.pg.le).trans_lt (mul_lt_mul_of_pos_right g.price_cap ph)

  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.enough,mul_nonneg g.pg.le g.ne]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    exact g.enough

lemma claim {y : ℝ} (G : Gives a z δ T s y W U)
    (side : 0 ≤ y*(1-a-0.68*(γ*E/z)))
    (ns : 0 ≤ s) (us : s ≤ 1)
    (hu : (a ≤ 1 ∧ W = 1 ∧ U = 1) ∨ (1 ≤ a ∧ W = 0 ∧ U = 0.74)) :
    Shell.Claim δ z γ c k e T E P F J (loss δ z T γ) (s/(1-δ)) (rent z T*z) := by
  have nm : 0 ≤ rent z T := by unfold rent; linarith only [g.ut,g.uz]
  refine ⟨div_nonneg ns g.den.le,mul_nonneg nm g.pz.le,?_⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..) side
  have ub : c ≤ max 1 c*1+0 := by simp
  have uf : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using g.deal.trans (le_max_left ..)
  obtain ⟨x,R,nx,ux,vr,cost⟩ := coarse_cost P₁ nu nb g.np g.pk g.uk ub uf ns us
    spot eq g.ak win
  refine ⟨x,nx,ux,?_⟩
  refine (compare g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=W) spot.nt eq (by tauto)) g.slope (g.len vr) (g.allowance (U:=U) nx (by tauto))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_out (E:=E) g.edge g.ak)

theorem low (e J : ℝ) :
    ∃ S m, Shell.Claim δ z γ c k e T E P F J (loss δ z T γ) S m := by
  have aa := g.upper
  rcases le_total a 1 with i|i
  · rcases le_total 0 (1-a-0.68*(γ*E/z)) with s|s
    · exact ⟨_,_,g.claim (budGives z T g.pa.le i g.ld g.ud) (by linarith) (by norm_num) le_rfl
        (.inl ⟨i,rfl,rfl⟩)⟩
    exact ⟨_,_,g.claim (seedGives z T g.pa.le i g.ld g.ud) (by linarith) (by norm_num)
        (by norm_num) (.inl ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.04 with b|b
  · exact ⟨_,_,g.claim (stemGives z T i b g.ld g.ud) (by simp) (by norm_num) (by norm_num)
      (.inr ⟨i,rfl,rfl⟩)⟩
  exact ⟨_,_,g.claim (leafGives z T b aa g.ld g.ud) (by simp) (by norm_num) (by norm_num)
      (.inr ⟨i,rfl,rfl⟩)⟩

end Frame
end Rose
end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}





def poppypearRule : Rule := ⟨87800,0,0,100001,107000,100000,74000,0⟩
def poppypearBox : Block 6 := ![⟨110000,117000⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppypearMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨500,500,75000,0,0,0⟩,
    ⟨2000,2000,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨10500,10500,75000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨500,500,75000,100000,0,0⟩,
    ⟨2000,2000,75000,100000,0,0⟩,
    ⟨0,100000,62500,100000,0,0⟩,
    ⟨4000,4000,75000,100000,0,0⟩,
    ⟨10500,10500,75000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨12500,12500,70000,0,0,0⟩,
    ⟨25000,25000,70000,100000,0,0⟩,
    ⟨12500,12500,70000,100000,0,0⟩,
    ⟨37500,37500,66500,0,0,0⟩,
    ⟨37500,37500,66500,100000,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppypearTree : Tree 6 :=
  (Bits.readTree 19 0x70381c0e070381c0d0000480186a2e80002404c4b4c01cc0186a1402a004f588c03740186a100448030d414051c055730f81c0e070381c0e070381c0e06800024033e15740001201f47c600e601b774a015000186a801ba0376b8202240200b26028e0030d49c00009000bb8201b100f424501e60030d44e000048003e8101280086471f0381c0e06800024040165400f8043239401cc039fbcc02a000c3513800012000fa05a0d070340001201cfdeba0000900dbba5d0000480770498054000c3526800024002ee0b40001201cfde6028e0061a89a000090007d0201b100f4245d00004806ddd18192007a12182ea80927c283050030d4270381c0e070381c0d000048089541801f0055732803980ddae08054000c3527000024002ee08044804630cc051c00c351381a00009011edd3d00004803d092e80002404630cc02a00249f17800012000fa04050a00c3509a0d0703400012016e36ba000090106733d000048055732e8000240249f174000120200b2602240061a89a000090007d02017c0061a8401b1010c8e3d000048030d42e80002403d090c1404030d4142db00493e0c3450030d41341a0e0680002405573174000120249f0ba0000900aae6300a80061a84d800048061a82e8000240249f0c051c030d4132180b800048061a82d82a000120186a09409800048061a82001f0061a82c822000120186a0b00f000080061a84a0e0d0b0c000080030d44b0a000080000c33003c000186300a40124f8500d800030d3010c0061a84014000061a3908000080061a8481c286000070030d44a100001c00030cc00e8000618f000060061a8500d200030d301050061a84013800061a301a000c3505037500c350403df000c35304b300186a3051d0030d4305520061a8306fa00c3503)
theorem poppypearRun : poppypearTree.run (poppypearRule.check poppypearMove) poppypearBox = true := by
  decide +kernel


def poppybeeRule : Rule := ⟨86800,0,0,100001,107000,100000,74000,0⟩
def poppybeeBox : Block 6 := ![⟨117000,129000⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppybeeMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨2000,2000,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨10500,10500,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨2000,2000,75000,100000,0,0⟩,
    ⟨0,100000,62500,100000,0,0⟩,
    ⟨4000,4000,75000,100000,0,0⟩,
    ⟨10500,10500,70000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨12500,12500,70000,0,0,0⟩,
    ⟨25000,25000,70000,100000,0,0⟩,
    ⟨12500,12500,70000,100000,0,0⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨37500,37500,65000,100000,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppybeeTree : Tree 6 :=
  (Bits.readTree 14 0x361b0d86c361a0000900dbba3003e0124f85007300f424300a800c3504d06c340001202191c7a000090061a85d00004807a12180540061a82006e8061a8280f300927c1e832180b800048061a82d82a000120186a09409800048061a82001f0061a82c822000120186a0b00f000080061a84a0e0d0a0c0b0a000080000c33003c000186300700030d4400a40124f8500d800030d3010c0061a84014000061a3908000080061a8481c2060a100001c00030cc00e8000618c01b400c3513000060061a8500d200030d301050061a84013800061a301a000c3505037500c350403df000c35304b300186a3051d0030d4305520061a83058700c3503)
theorem poppybeeRun : poppybeeTree.run (poppybeeRule.check poppybeeMove) poppybeeBox = true := by
  decide +kernel


def poppywaxRule : Rule := ⟨85100,0,0,100001,107000,100000,74000,0⟩
def poppywaxBox : Block 6 := ![⟨129000,160000⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppywaxMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨500,500,75000,0,0,0⟩,
    ⟨2000,2000,75000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨500,500,75000,100000,0,0⟩,
    ⟨2000,2000,75000,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨10500,10500,70000,0,0,0⟩,
    ⟨10500,10500,70000,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨10500,10500,66500,0,0,0⟩,
    ⟨25000,25000,70000,100000,0,0⟩,
    ⟨10500,10500,66500,100000,0,0⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨37500,37500,65000,100000,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppywaxTree : Tree 6 :=
  (Bits.readTree 13 0x1a0d06400024030d41400f80493e0f2180b85800024030d416a140000900c3504984800024030d41000f8030d416218100000900061a3e1e00010000c34600760186a0bc1a000100186a0b8161014000100061a89210000100001866007800030c601480249f0a01b000061a7c206000070030d44a100001c00030cc00e8000618f000060061a8500d200030d3010500c3505023d00061a302a50061a84037500c350403aa000c353047e00186a304e80030d43051d0061a83055200c3503)
theorem poppywaxRun : poppywaxTree.run (poppywaxRule.check poppywaxMove) poppywaxBox = true := by
  decide +kernel


def poppyrindRule : Rule := ⟨85500,0,3800,100001,107000,100000,74000,0⟩
def poppyrindBox : Block 6 := ![⟨160000,212000⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppyrindMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,63500,0,0,0⟩,
    ⟨10500,10500,70000,0,0,0⟩,
    ⟨10500,10500,70000,100000,0,0⟩,
    ⟨37500,37500,60000,0,0,0⟩,
    ⟨50000,50000,55000,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppyrindTree : Tree 6 :=
  (Bits.readTree 11 0x8840000240493e0fc383424302c2800020030d4164203800038061a82e0a0000e00030c703000060001863003900c3505009f00030d301060061a84013a00061a301a2000c35301d600c3504020a00186a3023e0030d4302720061a8302a600c3503)
theorem poppyrindRun : poppyrindTree.run (poppyrindRule.check poppyrindMove) poppyrindBox = true := by
  decide +kernel


def poppytwigRule : Rule := ⟨89000,0,12000,100001,107000,100000,74000,0⟩
def poppytwigBox : Block 6 := ![⟨212000,256000⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppytwigMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨10500,10500,66500,0,0,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨62500,62500,62500,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppytwigTree : Tree 6 :=
  (Bits.readTree 6 0x2824000200493e0e03860a1030000600061a30039000c353006c00186a3009f0030d4300d20061a83010600c3503)
theorem poppytwigRun : poppytwigTree.run (poppytwigRule.check poppytwigMove) poppytwigBox = true := by
  decide +kernel


def poppybarkRule : Rule := ⟨90000,0,18500,100001,107000,100000,74000,0⟩
def poppybarkBox : Block 6 := ![⟨256000,300000⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppybarkMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨62500,62500,66500,0,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppybarkTree : Tree 6 :=
  (Bits.readTree 5 0x2420000200493e0f860a10300006000c353003900186a3006c0030d43009f0061a8300d200c3503)
theorem poppybarkRun : poppybarkTree.run (poppybarkRule.check poppybarkMove) poppybarkBox = true := by
  decide +kernel


def poppyfernRule : Rule := ⟨90900,0,25000,100001,107000,100000,74000,0⟩
def poppyfernBox : Block 6 := ![⟨300000,400100⟩,⟨0,4000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2941,4167⟩]
def poppyfernMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨50000,50000,66500,0,0,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def poppyfernTree : Tree 6 :=
  (Bits.readTree 5 0x203860a10300006000c353003900186a3006c0030d43009f0061a8300d200c3503)
theorem poppyfernRun : poppyfernTree.run (poppyfernRule.check poppyfernMove) poppyfernBox = true := by
  decide +kernel

lemma poppytight_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (uz : z ≤ 0.04) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,4000),(0,100000),(0,100000),(0,100000),(2941,4167)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma poppyuse_short {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,4000),(0,100000),(0,100000),(0,100000),(2941,4167)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (uz : z ≤ 0.04) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  have ok := Tree.good (r.verify pick) T (poppytight_cube w ne nu uu uz ld ud a0 a1) run
  unfold Certifies at ok
  simp at ok
  exact ok w step

lemma poppypearGives (a0 : 1.1 ≤ a) (a1 : a ≤ 1.17) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.878 0 0 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=110000) (hi:=117000) (a:=a) (z:=z) (r:=poppypearRule)
    (pick:=poppypearMove) (T:=poppypearTree) poppypearRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppypearRule])
  norm_num [cv,poppypearRule] at k ⊢
  exact k

end Stone
end Bits
end Bounty
