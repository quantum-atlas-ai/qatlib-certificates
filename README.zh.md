<div align="center">

# Qatlib · 计算证书

[English](README.md) · [手动运行](https://github.com/quantum-atlas-ai/qatlib-certificates/actions/workflows/certificates.yml) · [证书清单](catalogue.json) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

</div>

本仓提供可按需核验的计算证书。部分证书包含本仓的 Lean 4 证明，其他证书引用上游仓库的固定版本。它们独立于 [Qatlib](https://github.com/quantum-atlas-ai/qatlib) 的默认构建。论文及勘误可在[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html)查阅。

[验证工作流](.github/workflows/certificates.yml)仅在手动选择目标后运行。检查通过后可下载 GitHub Actions 产物。

## 领取与核验

在 **Actions → Certificates → Run workflow** 选择 main。默认 `catalogue` 获取 Gibbs 签名构件、MUB 的指定源码与 ARM 的两份发布索引。检查标签指向的完整提交和锁定文件摘要，不编译 Lean，也不会下载全部 ARM 证明分片。

- `mub` 锁定 [NoFourMUBLean 的研究快照](https://github.com/quantum-atlas-ai/NoFourMUBLean/tree/certificates-snapshot-2026-12-16)。其中有三组基的构造和条件性归约，四组基排除仍未完成。
- `arm-9053` 核验 [9053 正式附件](https://github.com/quantum-atlas-ai/armillary-lean/releases/tag/proof-9053-v1)，下载约 312 MB。
- `arm-p181` 还要填写 0 至 15 的单个分片号，获取该分片、公共件和[完整清单](https://github.com/quantum-atlas-ai/armillary-lean/releases/tag/p181-proof-v1)。单个分片不能证明整套结果。
- `gibbs` 提供 213 个有限模型与 68 个共享依赖的已签名发行构件、原审计和补充结果对应表。原有 Lean 模块及定理全名保持不变。原审计来自完整发行。
- `tao` 独立编译本仓的 [Tao 矩阵证书](Certificates/MUB/TaoMinors.lean)和调用者，检查 400 个位置子式的整数坐标及源定理公理。它不证明六维 MUB 的最大数目。
- `gibbs-source` 需要在确认栏输入 `REBUILD 213`。该项获取锁定的 68 个依赖源文件，再运行源码构建、lint、公理审计和普通消费者。限制 350 分钟，失败时不发放成功产物。

从成功运行的 Artifacts 下载 ZIP，保留期 30 天。解压后在目录内执行 `sha256sum -c --quiet SHA256SUMS`，再将 `sha256sum SHA256SUMS` 与该次运行摘要比对。`report.json` 说明核验范围。引用和签名回读不会被计作重新证明。验证公钥指纹、依赖准备和本机命令见[英文说明](README.md)。
