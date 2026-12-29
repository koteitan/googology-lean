[← 戻る](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# 標準トリオ数列と拡張ブーフホルツ ψ の相互変換

[GoogologyTSS.lean](GoogologyTSS.lean) は [koteitan/trio の対応定理](https://github.com/koteitan/trio/blob/7f7e7a24b4e8e1608a03181989e2e0428237d52e/ebp2bms/lean/Inverse/Correspondence.lean) をこのライブラリにつなぐ。
`toTrio` は可算標準項を SRO 未満の標準トリオ数列に写す。`toPsi` はその逆写像で、空行列を 0 に写す。
SRO 自体からの展開も停止する（`wf_with_sro`）。SRO は翻訳の対象外である。

## 使い方

上流の証明はこのリポジトリの `Googology.Goals.TrioReach` を使う。
依存関係を循環させないため、両者を読む Lake プロジェクトをこのディレクトリに置いた。
リポジトリのルートで次を実行する。初回は上流の証明もビルドするため時間がかかる。

```sh
leanman build -C tss
leanman check -C tss tss/TSSCheck.lean > tss/audit.txt
python3 scripts/check_readme.py --root tss --audit tss/audit.txt
```

`tss/` で次のように使う。

```lean
import GoogologyTSS
open Googology.TSS Ytosk.Inverse.Witness

#eval (toTrio low).1              -- [(0, 0, 0), (1, 0, 0)]
#eval (toPsi highM).1 == high.1   -- true
#check equivalence
#check matrix_rank
#check terminates
```

[Python 版](../python/trans/README-ja.md) は同じ版の `trio` を使う。探索の実装は Lean 版と異なる。

```sh
python/trans/trans --from exb --to tss 'p0(W_w)'
python/trans/trans --from tss --to exb '(0,0,0)(1,1,1)'
```

## [検査結果](TSSCheck.lean)

| 表記 | 展開の定義 | 整礎性 | 整礎性(非標準) |
|---|:-:|:-:|:-:|
| SRO 未満の標準トリオ数列 (BM4) | ✅ | ✅ | |

`evaluation` は行列を `toPsi` で項に戻して順序数値を取る。像は `ψ₀(Λ)` 未満の全順序数で、行列の順序は辞書順である。

| 表記 | 定義 | 単射性 | 全射性 | 展開で値が下がる | 共終性 | 階数と一致 | 順序を保つ |
|---|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| SRO 未満の標準トリオ数列 (BM4) | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |

印は左から、定義、1 手の保存、展開との可換性、単射性、全射性、共終性、階数の保存。❌ はすべて反証済み。

| 翻訳元＼翻訳先 | 拡張ブーフホルツ ψ | SRO 未満の標準トリオ数列 (BM4) |
|---|:-:|:-:|
| 拡張ブーフホルツ ψ | — | ✅❌❌✅✅✅✅ |
| SRO 未満の標準トリオ数列 (BM4) | ✅❌❌✅✅✅✅ | — |

1 手以上で届く関係は両方向で一致する（`reach`、`reverse_reach`）。
例えば `p0(W_w)[0] = w` に対し、対応する行列間では最短 2 手かかる。
逆向きでは、`(0,0,0)(1,1,1)` はコピー数 0 で空行列になるが、`p0(W_w)` から 0 へは 1 手で届かない。

## 従来の写像との関係

`toAll` は `toTrio` の結果を全 3 行行列の系に埋め込む。
[従来の写像](../Googology/Goals/TrioReach.lean) `exbToTrio` との一致と階数の一致は、
いずれも添字 `0 < a < e0` で成り立つ（`agrees_iff`、`rank_iff`）。
添字 0 では、従来の写像は `w` を空行列に写し、`toTrio` は `(0,0,0)(1,0,0)` に写す。
