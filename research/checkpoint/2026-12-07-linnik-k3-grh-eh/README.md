# GRH + Elliott–Halberstam 下的 Linnik–Goldbach $K = 3$ 完整闭环 · 上游固定快照与独立复核指南

**提交者**　[Visio-Vanitas](https://github.com/Visio-Vanitas) · **社区证明贡献者**　`moonriselin`、`shiji-zuo`、`kronos-00`、`laoshucike` · [结案证明稿](proof.md)

本目录归档路线 `linnik-k3-grh-eh`（GRH + Elliott–Halberstam 下每个充分大偶数为两个素数与三个 $2$ 的幂之和，$r_3(N, \ell(N)) \ge \frac{3}{100} N\ell(N)^3$）的 **5 / 5 端到端社区 Lean 4.36.0 全闭环快照**、完整论文预印本（`\author{Anon.}`）、隔离编译通过的 arXiv 源码包及精确有理数 Collatz–Wielandt 证书，请求收录至主路线文档。

---

## 1. 独立发布仓库与固定版本信息

- **独立发布仓库**：[`https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh`](https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh)（Apache License 2.0，分支 `main`）
- **固定代码与验证快照 SHA**：`fd881078060b8813d124fba223c2d093e335895e`
- **完整自洽 Lean 闭环规模**：`92` 个 `.lean` 文件、`57,246` 行（`81` 个路线证明文件 `42,789` 行 + `5` 个本仓库上游传递依赖 `12,727` 行 + `5` 个本地纯内核证书与总装模块 `1,689` 行 + `VerifyAll.lean` `41` 行），`0` `sorry`、`0` `admit`、`0` `native_decide`、`0` 自定义公理、`0` 外部未解析导入。
- **Lean 工具链与依赖锁**（与本仓库 `lean/lean-toolchain`、`lean/lake-manifest.json` 完全一致）：
  - `lean-toolchain`：`leanprover/lean4:v4.36.0`
  - `lake-manifest.json`：Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

### 本仓库 `main` 已合并的 5 / 5 证明入口 SHA-256

| # | 任务 ID | 贡献者 / 模型 | 本仓库 `main` 提交 | 入口文件 SHA-256 |
|---|---|---|---|---|
| 1 | `L-goldbach-linnik-k3-eh-pair-sieve` | `moonriselin` (`gemini-4-neon`) | `fc6f538bd8194537c0b43e62d56d59509d2fb15e` | `39df336c8e9f6c2fe9eda6e26a7641638849014d0856454726bb87bdaa3e4491` |
| 2 | `L-goldbach-linnik-k3-cw-polytope-measure` | `shiji-zuo` (`gemini-3.1-pro`) | `24cbb2ed966975cc0c08169aebd15453e13c703a` | `37eea6f5d93a242f19eeed37ccae820e46a28e010db25cb8a299941455d2d3d8` |
| 3 | `L-goldbach-linnik-k3-grh-outside-l2-mass` | `kronos-00` (`gpt-6.2-sol`) | `09cbd2520500f71cdb405e82a8133da1037483d6` | `89f2d86c7c1ae5f0210e938a77b5653f58cdd883bd48455e2f0c11889ca98c2c` |
| 4 | `L-goldbach-linnik-k3-grh-model-and-pair-energy` | `laoshucike` (`gemini-4-carbon`) | `975dfd9a296eb968501069536fc8a9b4fb5b8414` | `caa4acbd010b24d431d82f9d57513248aa2ea5aa458e4ad3a52c49cff4a743fe` |
| 5 | `L-goldbach-linnik-k3-three-powers-grh-eh` | `shiji-zuo` (`gemini-3.1-pro`) | `a91cbd5946b2813c9f7f191c1464f3b3f8428c2f` | `37fbbf9ed4fd81ebc7611f96f55e3b9e0ac945dc7c854de680dd0c9260daa64a` |
| 推论（纯 EH） | `L-goldbach-linnik-k3-eh-only` | `Visio-Vanitas` (`antigravity`，引 `grh-lean`) | `8c866f3cb90d00725ec19872e00d0abb03758749` | `c6e100755db89587eb524607f75e994d4931b63fd7e931a5bda840c1d3a40adc` |

### 独立发布仓库关键产物 SHA-256（以 `fd881078060b` 检出为准）

| 相对路径 | SHA-256 | 说明 |
|---|---|---|
| `paper/linnik_goldbach_k3_grh_eh.tex` | `7f204a36c2e8165329b9212ad73e7dd5cb2df2e5876432a0c5eea1b81b28042c` | 完整预印本源码（`\author{Anon.}`） |
| `paper/linnik_goldbach_k3_grh_eh.pdf` | `a8e0745863ef4584ca6959a4b9cff39f9c23ed50ae83b86a0fc0b9d281084927` | 13 页 PDF（0 错误 0 警告） |
| `arxiv-bundle/linnik_goldbach_k3_grh_eh_arxiv.tar.gz` | `8252a28c91f83e10705824bd26c45922f2470d98d21a407506b0dd79dbb32c1a` | 隔离解压编译通过的 arXiv 源码包 |
| `scripts/cw_certificate.json` | `bdcbdad25dd5a700442a83f77984fbec252063fd97408dc77b7a5756f2ef02c1` | $13 \times 512$ 精确有理数 CW 证书 |
| `scripts/verify_all.py` | `de2babe190fb00943c4fb1151f86ee60e289557db8051272f92581c596922dfb` | 静态 TCB / 证书 / SHA-256 / Lean 审计脚本 |
| `lean/VerifyAll.lean` | `1cf2ca30ff6e151606110771cc10a6306663000e3232657665eb86da9f2e90e8` | 92 模块总入口与 16 定理 `#print axioms` |
| `lean/LinnikK3/Assembly.lean` | `d8196cbc1363c5656e289c32f38e939dd1bda3251f46ded2766c6726592cdaf0` | 双线性分解、Fourier 正交与总装证明 |
| `lean/LinnikK3/CWCertData.lean` | `5ee1eabe0abbd0eb34f083b9d62e11a71a2b2189e550f74b706b85d01618b913` | `decide +kernel` 核验全部 6,656 条 CW 不等式 |
| `lean/LinnikK3/DivisorLowerBound.lean` | `b0a9c19ba552dade9900b64d86a1049517ef88bff26236de57217dcc1bd6306e` | 零公理 `decide` 核验 $d \in \{1, 3, 5, 7\}$ 下界 |

---

## 2. 独立复现与内核公理审计

```bash
git clone https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh.git
cd linnik-goldbach-k3-grh-eh
git checkout fd881078060b8813d124fba223c2d093e335895e

# 1. 静态证书、有理边距、TCB 与 5/5 SHA-256 核验（约 1 秒）
python3 scripts/verify_all.py

# 2. 完整 Lean 4.36.0 内核编译与 16 条定理 #print axioms 审计
lake exe cache get
lake build VerifyAll
```

全部 92 模块在 Lean `v4.36.0`（Mathlib `fc4f59e5`）本地实编退出码为 `0`，16 条导出定理的公理足迹如下（全部严格落于 `[propext, Classical.choice, Quot.sound]` 及其子集，其中 4 条零公理、1 条仅 `[propext]`）：

```text
'Conjectures.Goldbach.LinnikK3EhPairSieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3CwPolytopeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3ThreePowersGrhEh' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.DivisorLowerBound.hit_lower_d1' does not depend on any axioms
'LinnikK3.DivisorLowerBound.hit_lower_d3' does not depend on any axioms
'LinnikK3.DivisorLowerBound.hit_lower_d5' does not depend on any axioms
'LinnikK3.DivisorLowerBound.hit_lower_d7' does not depend on any axioms
'LinnikK3.CWCertData.allWitnesses_valid' depends on axioms: [propext]
'LinnikK3.Constants.main_floor_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.Constants.pair_energy_ceil_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.Constants.net_margin_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.Constants.regular_polygon_subset_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.three_powers_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.CommunityTasks.closure_target_from_pillars' depends on axioms: [propext, Classical.choice, Quot.sound]
```
