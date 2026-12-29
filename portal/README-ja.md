[← 戻る](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# 形式証明へのリンク集

巨大数の表記の形式証明をリポジトリごとにまとめる。

- 2026-09-26 時点の一覧に、その後の成果を追記している。
- 完了の ✅ は、主定理が `sorry` と独自の公理なしで証明されていることをいう。
- googology-lean の中のものは、このリポジトリの中へのリンクにした。

## 停止性証明

| 表記 | リンク | 形式化 | 証明 | 手法 | 完了 |
|---|---|---|---|---|:-:|
| ω-Y（公式） | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) | koteitan（Phyrion 氏の Lean の層を一部移した） | koteitan | patterns of resemblance（ω₁ 未満の順序数の Σ₁ 初等性）と、Phyrion 氏の組合せの層を節点ごとの脚の原子に替えたもの | ✅ |
| Weak Magma ω-Y | [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) | Phyrion | Phyrion | ω₁ 以下の順序数のラベルと、有限図式の反映 | ✅ |
| Weak Magma ω-Y | [koteitan/wmwy-wo-por](https://github.com/koteitan/wmwy-wo-por) | koteitan（組合せの層は Phyrion 氏の Lean を移した） | koteitan | patterns of resemblance（Phyrion 氏の組合せの層はそのまま使う） | ✅ |
| 1-Y | [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) | Phyrion | Phyrion | 構成可能宇宙 L の Σ₁ 初等性（Adequate 順序数、Skolem 包と凝縮） | ✅ |
| 1-Y | [koteitan/1y-wo-por](https://github.com/koteitan/1y-wo-por) | koteitan（組合せの層は Phyrion 氏の Lean を移した） | koteitan | patterns of resemblance（層つきの Σ₁ 初等性。Phyrion 氏の組合せの層はそのまま使う） | ✅ |
| 0-Y | [Phyrion1343/0Y-Well-Ordering-Lean](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean) | Phyrion（BMS の整礎性は EgoFakeFantasy 氏の形式化に頼る） | Phyrion | 符号化と復号による BMS への順序同型 | ✅ |
| BMS（全行数・非標準も含む） | [koteitan/bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1) | koteitan | koteitan | 各層で Σ₁ 初等性だけを使って有限反映を示し、展開で最後の列の順序数ラベルが下がることを証明 | ✅ |
| BMS | [koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) | koteitan | koteitan | Carlson の構造 R_N（Σ₁, …, Σ_N 初等部分構造）のラベルと有限反映 | ✅ |
| BMS | [koteitan/dh-bms-wf-formal](https://github.com/koteitan/dh-bms-wf-formal) | koteitan | DH | 論文の証明（安定ラベルと有限反映）に忠実に写す | ✅ |
| 標準トリオ数列（SRO を含む） | [googology-lean TSS](../tss/README-ja.md) | koteitan | koteitan | 拡張ブーフホルツ ψ への評価の下降性（3 行 BMS の整礎性を使用） | ✅ |
| トリオ数列 | [koteitan/trio](https://github.com/koteitan/trio) | koteitan | koteitan | 構文的な証明 | 未完成 |
| ペア数列 | [koteitan/pss-proof](https://github.com/koteitan/pss-proof) | koteitan | P進大好きbot（変換写像の全単射性は Naruyoko 氏） | Buchholz の ψ の項への翻訳 Trans | ✅ |
| ペア数列 | [koteitan/yet-another-pss-proof](https://github.com/koteitan/yet-another-pss-proof) | koteitan | koteitan | 構文的証明 | ✅ |
| 原始数列 | [koteitan/prss-proof](https://github.com/koteitan/prss-proof) | koteitan | koteitan | 構文的証明 | ✅ |
| 拡張ブーフホルツの ψ | googology-lean [Notation/ExBuchholz](../Googology/Notation/ExBuchholz/README.md) | koteitan | koteitan | 項の値（順序数）が展開で下がること。Buchholz の Lemma 3.2〜3.6 を自前で証明 | ✅ |

## 翻訳写像

完了の欄の 🚧α は、α まで完成していて、その先は作業中であることをいう。α の無い 🚧 は、主定理の一部がまだ証明されていないことをいう。

| 表記 | リンク | アルゴリズム | 形式化 | 証明 | 証明内容 | 手法 | 完了 |
|---|---|---|---|---|---|---|:-:|
| 原始数列 ⇒ 拡張ブーフホルツの ψ | googology-lean [Trans/BMS/ExBuchholz](../Googology/Trans/BMS/ExBuchholz/README-ja.md) | koteitan | koteitan | koteitan | 原始数列を ψ₀(Ω) 未満の標準形の項に読む写像。全単射で、展開と可換、値が展開の階数に等しく、共終 | 展開の模倣（一歩を一歩に写す）と、値が展開の階数に等しいこと | ✅ |
| ペア数列 ⇒ 拡張ブーフホルツの ψ | googology-lean [Trans/BMS/ExBuchholz/PSS](../Googology/Trans/BMS/ExBuchholz/PSS/README-ja.md) | P進大好きbot（Trans） | koteitan | koteitan（Trans の全単射性は Naruyoko 氏） | ψ₀(Ω_ω) 未満の標準形への全単射、値が展開の階数に等しく、共終。一歩を一歩には写さない（反証済み） | 順序数への翻訳と、値が展開の階数に等しいこと | ✅ |
| 拡張ブーフホルツの ψ ⇒ トリオ数列 | googology-lean [Trans/ExBuchholz/BMS](../Googology/Trans/ExBuchholz/BMS/README-ja.md) | koteitan | koteitan | koteitan | ψ₀(Ω_α)（α < ε₀）のトリオ行列の規則、ψ₀(Ω₂) 未満での標準形と順序、単射性 | 規則の写像の機械検査と、BM4-Analysis シートとの突き合わせ | 🚧ψ₀(Ω₂) |
| 拡張ブーフホルツの ψ ⇔ SRO 未満の標準トリオ数列 | [koteitan/trio ebp2bms](https://github.com/koteitan/trio/tree/main/ebp2bms) ・ [Lean での接続](../tss/README-ja.md) | Ytosk、hemisemidemipresent、koteitan | koteitan | koteitan | 可算標準項との全単射、順序、到達関係、共終性、階数の一致 | 各段で標準化する評価とその逆写像 | ✅ |
| 拡張ブーフホルツの ψ ⇒ 3 行の DBMS | [koteitan/trio ebp2dbms](https://github.com/koteitan/trio/tree/main/ebp2dbms) | koteitan と MrredsharkFan | なし | なし | ψ₀(Ω_α) に対応する 3 行の DBMS の標準形の対応表 | 拡張ブーフホルツの ψ ⇒ トリオ数列の一般式に、MrredsharkFan 氏の bmsToDbms を合成し、その変換と数値で照合 | 🚧ψ₀(Ω_ω) |
| BMS ⇒ BMS | googology-lean [Trans/BMS/BMS](../Googology/Trans/BMS/BMS/README-ja.md) | koteitan | koteitan | koteitan | 原始数列 ⇒ ペア数列と、r 行 ⇒ r + 1 行（下に 0 の行を足す）。展開と可換で単射、階数を保ち、共終。全射でない（反証済み） | 展開の模倣 | ✅ |
| DBMS ⇒ BMS | googology-lean [Trans/DBMS/BMS](../Googology/Trans/DBMS/BMS/README-ja.md) | koteitan | koteitan | koteitan | 1 行の DBMS ⇒ 原始数列は全単射。r 行の DBMS ⇒ r 行の BMS（全配列）は展開と可換で単射、階数を保ち、共終。後者の全射性は未証明 | 展開の模倣 | 🚧 |
| DBMS ⇒ DBMS | googology-lean [Trans/DBMS/DBMS](../Googology/Trans/DBMS/DBMS/README-ja.md) | koteitan | koteitan | koteitan | r 行 ⇒ r + 1 行（下に 0 の行を足す）。展開と可換で単射、階数を保ち、共終。全射でない（反証済み） | 展開の模倣 | ✅ |
| DBMS ⇒ 拡張ブーフホルツの ψ | googology-lean [Trans/DBMS/ExBuchholz](../Googology/Trans/DBMS/ExBuchholz/README-ja.md) | koteitan | koteitan | koteitan | 1 行と 2 行の DBMS の順序数への翻訳。値が展開の階数に等しく、共終で、順序を保つ | 順序数への翻訳と、値が展開の階数に等しいこと | 🚧ψ₀(Ω_ω) |
| BMS ⇒ Rathjen の ψ | [koteitan/bms-rathjen](https://github.com/koteitan/bms-rathjen) | koteitan | koteitan | koteitan | BMS と Rathjen の順序数崩壊関数の対応表 | 行ごとの証明書の機械検査 | 🚧ε_ω+1 |
| UNOCF ⇒ Taranovsky の C | [koteitan/bms-vs-taranovskys-c](https://github.com/koteitan/bms-vs-taranovskys-c) | koteitan（2 行は P進大好きbot 氏の写像で Buchholz の表記を経由する） | koteitan（定義と照合テストだけ） | なし | UNOCF の項から Taranovsky の表記 C への翻訳写像と対応表 | UNOCF の項を C の項に写す（Lean と JavaScript） | 🚧ψ₀(Ω_ω) |

## その他

| 表記 | リンク | 著者 | 証明内容 | 手法 | 完了 |
|---|---|---|---|---|:-:|
| 1-Y | [koteitan/1y-expand-equiv](https://github.com/koteitan/1y-expand-equiv) | koteitan | 1-Y の展開の 3 つの定義（Yukito 版 `script.js`、Phyrion 版、wiki 版）が同じ関数であること | 各定義を書き写し、関数として等しいことを示す | ✅ |
