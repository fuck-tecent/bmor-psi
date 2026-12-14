# 有限筛与 Zenodo 第 4 节证书附录

## 有限筛的公开件与重放条件

固定来源为 `7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b`。重新计算 SHA-256 后，12 月 7 日检查点的 **231 项**、局部收据及所选件的 **8 项**、**4 个 ZIP** 和 ZIP 内的 **1,322 个 .olean** 全部匹配相应清单。哈希匹配核验了字节完整性；本次未独立重放这些局部行的编译对象。[整行检查点](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-low/checkpoints/2026-12-07/README.md) · [局部收据](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/tree/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-low/checkpoints/2026-12-07/partial/artifacts) · [传递对象包](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/tree/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-low/checkpoints/2026-12-07/partial/object-deltas)。

| 已验收局部 | 可取得的证明材料 | 核对结果 |
| --- | --- | --- |
| 74 Sub8，cap293 频谱 | 选件为终端 `.lean`。对象 ZIP 含同名终端 `.olean`，共 1,184 个对象。 | 源码收据只给源码哈希。ZIP 中终端哈希为 `4aa3f7c850169ddc704eb92ed9f77e52b024c405503b32f8d01b1add6aaa4da3`，与包内清单一致。收据没有可供比对的终端哈希，原验收记录与该编译物的对应关系待核对。 |
| 81 Sub13 Parts38、39，cap373 | 两个选件均为终端 `.olean`，传递包分别含 60 和 59 个对象。 | 两个终端的哈希与各自收据一致；所选目录未同附已验收终端源码。 |
| 83 Sub0 Part23，cap401 | 选件为终端 `.olean`，传递包含 19 个对象。 | 终端哈希与收据一致。验收仅涵盖该局部，收据未确认最终整行采用了此对象。 |

独立重放要求 Linux x86-64 的 Q248 基础工作区、Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，以及对应行的精确传递依赖。基础包 `q248-acceptance-checkpoint-073.tar.gz`、三个后续增量、索引和 SHA-256 清单均已列在公开发布页。本次核验范围未包括这些基础包的本地字节。12 月 8 日交接记录将 32a 本地 SSD 工作数据和 32b 四个历史依赖对象目录列在已核验库存之外。其目录名未见于已查的公开审计文件。[基础包发布页](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/releases/tag/lean-section4-low-80-2026-12-05) · [交接记录](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-source-handoff/README.md)。

**待闭合的实际证明输入。** 135 行中已记录 126 行整行验收。第一段组装缺口 `[60,62]` 中，第 75、76 行已有整行证明，尚待第 74 行 `[60,121/2]` 和第 77 行 `[123/2,62]` 完成。第二段 `[249/4,65]` 中，第 79–85 行仍待整行验收。具体缺项包括 74 行的 Sub1–6，77 行余下有限与频谱项，79 行的六个 cap337 频谱根和 Sub2 W13 的全数据转换，80 行的 p367 Census 及其余依赖，以及 81–85 行各自剩余的数值叶、Census、覆盖或组装。全范围 $1+2$ 归约仍接受显式 Dirichlet GRH 和 $N\le 4\cdot 10^{18}$ 的二元验证作为输入。[逐行记录](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-low/checkpoints/2026-12-07/partial/README.md) · [冻结行表](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/certificate/section4-r016-certificate.jsonl)。

## Zenodo 证书与解析义务

固定 Lean 补充包提交为 `e4aa0464dba2d3c313ac80a23d45e551191ef868`，原始数值输入冻结于 `d5de7d8279fa276736c7413eae9557bd59670378`。使用 LF 字节复核后，**366 项 SHA-256** 全部匹配，其中补充包 245 项、冻结输入 121 项。补充包公开 Lean 源码、证书数据和重放日志，未附 Lean 或 Mathlib 编译缓存。原方案固定 Lean 4.30.0、Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`。[Zenodo 条目](https://zenodo.org/records/24603388) · [补充包说明](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/README.md) · [依赖锁](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/lake-manifest.json)。

数值证书核验 104 次运行、2,019 个闭区间、10,675 个候选，并证明表内最小打印余量为 $11896/10^9$。具体归约还需要每格的 $z,y$ 和截点条件，以及 `ConcreteAnalyticBounds.ordinary_lower` 和 `ConcreteAnalyticBounds.triples_upper` 来证明表值确实控制实际普通筛和及正三重和。当前公开证书提供的是打印余量和区间覆盖；无这些解析输入时，命题 4.1 的具体组装仍保留条件。[核验结果](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/CertificateResults.lean) · [显式解析接口](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/Concrete.lean#L62-L108)。
