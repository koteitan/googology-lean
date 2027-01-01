[English](README.md) | [Japanese](README-ja.md)

# googology-lean

巨大数のための Lean 4 ライブラリ。展開系、順序数表記系、その間の翻訳を扱う。

BMS、DBMS、Y 数列などの巨大数の表記では、展開をくり返すと必ず有限回で止まるか
（整礎性）が問題になる。このライブラリは、整礎性を示すための共通の枠組みを用意している。
各表記は、その表記に固有の部分だけを定義して証明すればよい。

koteitan と Phyrion による形式証明のリンク集は [portal/](portal/README-ja.md) にある。

## 何が証明されているか

どの表記にも同じ目標を立てて証明する。目標の正確な定義は [spec-ja.md](spec-ja.md) の 1 章にある。

3 表の[検証結果](tss/ReadmeAudit.lean)は 149 件中、証明 138 件、反証 11 件である。反証はすべて表記間の翻訳に関するもの。空欄は集計の対象外である。

| 表記 | 展開の定義 | 整礎性 | 整礎性(非標準) |
|---|:-:|:-:|:-:|
| BMS | ✅ | ✅ | ✅ |
| DBMS | ✅ | ✅ | ✅ |
| Y 数列 | ✅ | ✅ | ✅ |
| ω-Y（公式） | ✅ | ✅ | ✅ |
| 拡張ブーフホルツ ψ | ✅ | ✅ |  |
| 強2階探索数列（(0,0,2) 未満） | ✅ | ✅ |  |

[標準トリオ数列（TSS）](tss/README-ja.md) は、端点 SRO から始めても有限回で停止する。
展開ではコピー数 0 も許し、空行列で停止する。SRO 自体は下の双方向翻訳の対象外である。

- 展開の定義：展開を Lean の関数として書き、実際に計算できる。
- 整礎性：標準形の上の展開の関係に無限降下列が無い。停止性（どの展開列も有限で止まる）と同値で、それも証明してある。
- 整礎性(非標準)：標準形でない状態も含めた全体の上で、同じことが成り立つ。
- Y 数列では「全体」は合法な列すべてを指す。合法とは、項がすべて正で、空でなければ先頭が `1` であること。証明は [koteitan/1y-wo-por](https://github.com/koteitan/1y-wo-por) と [koteitan/1y-expand-equiv](https://github.com/koteitan/1y-expand-equiv) から移植した。[Notation/Y](Googology/Notation/Y/README-ja.md) にある。
- ω-Y（公式）は、公式のプログラム [Naruyoko/StudyAndExpandSequence](https://github.com/Naruyoko/StudyAndExpandSequence) の `expand` の展開を持つ ω-Y 数列である。ここでは「全体」は自然数の列すべてを指し、条件は無い。Lean の規則は、想定した手順が実行できないときエラーを返し、そのとき一歩は `()` へ行く。プログラムと照合した 474 件の展開ではエラーは起きないが、標準形で起きないことは証明していない。証明は [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) から移植した。[Notation/OmegaY](Googology/Notation/OmegaY/README-ja.md) にある。
- 強2階探索数列（(0,0,2) 未満）は、Kanrokoti 氏の強2階探索数列（[rev 76153](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:Kanrokoti/%E5%BC%B72%E9%9A%8E%E6%8E%A2%E7%B4%A2%E8%A1%A8%E8%A8%98?oldid=76153)）を、`(0,0,2)` 未満の標準形に制限したものである。標準形は、生成元 `(0,0,1,...,1)` から展開で届く列である。一歩 `a[k]` は悪い部分を `k+1` 個並べ、末尾の `0` は取り除く。扱うのはこの部分だけで、表記全体ではない。証明は [koteitan/ssosn](https://github.com/koteitan/ssosn) から移植した。[Notation/SSOSS](Googology/Notation/SSOSS/README-ja.md) にある。

### 順序数への翻訳写像

各状態に、それが名指す順序数を割り当てる写像。

- 状態：表記の 1 つ 1 つのもので、展開する対象そのもの。BMS・DBMS では行列、Y 数列・ω-Y では数列、拡張ブーフホルツ ψ では項。
- 状態の順序：表記の側で、順序数への写像を使わずに定義した、状態どうしの大小。原始数列と 1 行の DBMS では列の辞書式順序、ペア数列では [koteitan/pss-proof](https://github.com/koteitan/pss-proof) の辞書式順序、2 行の DBMS ではブロックごとの辞書式順序、拡張ブーフホルツ ψ では項の順序。

| 表記 | 定義 | 単射性 | 全射性 | 展開で値が下がる | 共終性 | 階数と一致 | 順序を保つ |
|---|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| 2 行以下の BMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` 未満の 3 行の BMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| 3 行以上の BMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| 1 行の DBMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| 2 行の DBMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| 3 行以上の DBMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| Y 数列 | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| ω-Y | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| 拡張ブーフホルツ ψ | ✅ | ✅ | ✅(*1) | ✅ | ✅ | ✅ | ✅ |
| 強2階探索数列（(0,0,2) 未満） | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |

表の境界の行列を SRO と呼ぶ。SRO 未満の 3 行の BMS では、[標準トリオ数列（TSS）](tss/README-ja.md) について 7 項目すべてを証明した。
行列 `M` の値は `val (toPsi M)` で、展開の階数と一致する。行列の辞書順は値の大小と一致し、像は `ψ₀(Λ)` 未満の全順序数である。
SRO 自体からの展開も停止する。

[任意の行数の BMS と DBMS](Googology/Trans/DBMS/BMS/MatrixOrders.lean) では、列を並べたリストの辞書順を使う。両方で、標準行列の辞書順は展開階数の大小と一致する。

- $`r`$ 行の BMS では、下に零行を加えた行列より小さい標準行列全体の順序型を値とする。像の上端は、$`r+1`$ 行で零列と全成分が 1 の列を並べた生成元の、同じ辞書順での位置である。像はこの上端未満の全順序数で、SRO 以上の入力も含めて証明した。
- DBMS では、零列で始まる各ブロックから先頭列を除き、残りの各列の第 0 成分を 1 減らす。こうして得られる内容の集合を辞書順に並べ、その順序型を $`C_r`$ とする。各ブロックの内容の位置を順に $`a_0,\ldots,a_{k-1}`$ とすると、値は $`\omega^{a_0}+\cdots+\omega^{a_{k-1}}`$ であり、空和は 0 とする。像は $`\omega^{C_r}`$ 未満の全順序数である。

これらの値の定義には順序型を使う。3 行の BMS と DBMS では上端が一致する。SRO 以上での ψ の項への変換は別の問題である。

[Y 数列](Googology/Goals/SequenceOrders.lean) の値は、それより辞書順で小さい標準列全体の順序型である。生成元 $`(1,n+1)`$ の値の上限を $`Y`$ とすると、像は $`Y`$ 未満の全順序数である。標準列では、辞書順で小さいことと、1 回以上の展開で到達できることが同値になる。

[ω-Y の展開](Googology/Notation/OmegaY/Order.lean)では、空でない列は必ず自然数列の辞書順で真に小さくなる。標準列では、辞書順で小さいことと、1 回以上の展開で到達できることが同値である。[順序数値](Googology/Goals/OmegaY.lean) はこの順序で先行する標準列の順序型で、像は生成元 $`(1,n+2)`$ の値の上限未満の全順序数である。

- 定義：写像を Lean で定義してある。原始数列と 1 行の DBMS では、拡張ブーフホルツ ψ の項に読んでその値を取る。ペア数列では、[koteitan/pss-proof](https://github.com/koteitan/pss-proof) の `Trans` で Buchholz 項に写し、拡張ブーフホルツ項に写して `1 + val` を取る（空列は 0）。2 行の DBMS では、標準形を `(0,0)` で始まるブロックに分け、各ブロックの残りをペア数列 `M_i` に読んで、`w^o(M_0) + w^o(M_1) + ...` を取る（`o` はペア数列の順序数）。拡張ブーフホルツ ψ では項の値そのもの。(0,0,2) 未満の強2階探索数列では [koteitan/ssosn](https://github.com/koteitan/ssosn) の写像 `o` で、先頭の `(0,0)` の後ろの列を木に読み、その木の順序数を取る。
- 単射性：異なる標準形は異なる順序数に写る。BMS と DBMS では標準形は行列そのものなので、二つの状態は行列として、つまり成分で比べる。
- 全射性：像がちょうど分かっている。原始数列と 1 行の DBMS では `e0` 未満の順序数全部、ペア数列と 2 行の DBMS では `p0(W_w)` 未満の順序数全部、拡張ブーフホルツ ψ では `p0(Λ)` 未満の順序数全部（*1）。
- [Python 版](python/trans/README-ja.md) の `--candidate` では、`(0,0,2) ≤ s < (0,0,2,1,0,2,1,1)` の標準形の強2階探索数列について、値の候補を計算できる。この部分は未証明で、表の対象外である。
- (0,0,2) 未満の強2階探索数列の標準形は、辞書順で $`\varepsilon_0`$ 未満の順序数と一対一に対応する。
- (*1) 拡張ブーフホルツ ψ の状態は `W` 未満の標準形の項なので、像は `C_0(Λ)` 全部ではなく、その `W` 未満の部分、つまり `p0(Λ)` 未満の順序数全部である。
- 展開で値が下がる：一回展開すると値が真に小さくなる。
- 共終性：値より小さい順序数には、一回の展開で届く。`x < o(a)` なら、`a` を一回展開した状態 `a'` で `x <= o(a')` となるものがある。「展開で値が下がる」と合わせると「階数と一致」が出る（`Googology/Cofinal.lean` の `Eval.Cofinal.rank_eq`）。
- 階数と一致：値が展開の階数（展開で降りられる高さ）に等しい。こうなる写像は一つしかない。
- 順序を保つ：状態の順序と順序数の順序が一致する。

#### 各種性質の関係

```mermaid
flowchart LR
  dec[展開で値が下がる]
  cof[共終性]
  rank[階数と一致]
  ord[順序を保つ]
  inj[単射性]
  sur[全射性]
  wf[整礎性]
  tri[状態の順序が三分律]
  wo[状態の順序が整列順序]
  fs[表記の基本列の共終性]
  and1((かつ))
  and2((かつ))
  and3((かつ))
  and4((かつ))
  dec --> and1
  cof --> and1
  and1 -->|Eval.Cofinal.rank_eq| rank
  dec -->|Eval.wf| wf
  ord --> and2
  tri --> and2
  and2 -->|injective_of_iff| inj
  ord --> and3
  inj --> and3
  and3 -->|isWellOrder_of_iff| wo
  sur -.-> and4
  ord -.-> and4
  fs -.-> and4
  and4 -.->|primEval_cofinal など| cof
```

- 「かつ」に入る矢印をすべて満たすと、出る矢印の先が成り立つ。矢印の名前はその定理である。
- 逆に、階数と一致すれば、展開で値が下がり（mathlib の `IsWellFounded.rank_lt_of_rel`）、共終性も成り立つ（`Eval.cofinal_of_rank_eq`）。つまり「階数と一致」は「展開で値が下がる かつ 共終性」と同値である。図では、この逆向きの矢印を省いている。
- 実線は、どの表記にも使える一般の定理である（`Googology/Cofinal.lean`、`Googology/Core/Morphism.lean`、`Trans/BMS/ExBuchholz/PSS/Rank.lean`、mathlib）。
- 点線は、原始数列とペア数列で共終性を示したときの証明の筋である（`primEval_cofinal`、`pairOrdEval_cofinal`）。値より小さい順序数を全射性で状態に戻し、順序を保つことで元の状態より小さいと分かり、表記の基本列の共終性で一回の展開の下に入れる。一つの一般の定理にはなっていない。
- 整礎性は表記の性質（一つ目の表）、状態の順序が三分律・整列順序であることと、表記の基本列の共終性は、表の列ではない性質である。

### 表記の間の翻訳写像

#### 標準 TSS と拡張ブーフホルツ ψ（v0.6.190）

[双方向翻訳](tss/GoogologyTSS.lean) は、SRO 未満の標準トリオ数列と拡張ブーフホルツ ψ の可算標準項との全単射である。
[両方向の証明と検査結果](tss/README-ja.md) は `tss/` にある。

| 翻訳 | Lean の写像 | 変換例 |
|---|---|---|
| ψ → 標準 TSS | `toTrio` | `p0(W_w)` → `(0,0,0)(1,1,1)` |
| 標準 TSS → ψ | `toPsi` | `(0,0,0)(1,1,1)` → `p0(W_w)` |

どちらの方向でも、往復すると元に戻り、順序、共終性、階数、1 手以上で届く関係を保つ。
1 手の保存と展開との可換性は両方向で反証済みである。
例えば `p0(W_w)[0] = w` に対応する行列の展開には最短 2 手かかる。
逆に、`(0,0,0)(1,1,1)` はコピー数 0 で空行列になるが、`p0(W_w)` から 0 へは 1 手で届かない。

#### 本体の翻訳写像

下表の「トリオ数列」は[従来の部分写像](Googology/Goals/TrioReach.lean) `exbToTrio` の翻訳先である。定義域は `a < e0` を満たす `p0(W_a)` の形の項に限られる。
添字 `0 < a < e0` では `p0(W_a)` の像が新しい写像と一致する。
添字 0 では従来の写像が `w` を空行列に写し、`toTrio` は `(0,0,0)(1,0,0)` に写す。

| 翻訳元＼翻訳先 | 原始数列 | ペア数列 | トリオ数列 | BMS `r` 行 | BMS `r+1` 行 | 1 行の DBMS | DBMS `r` 行 | DBMS `r+1` 行 | 拡張ブーフホルツ ψ |
|---|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| 原始数列 | — | ✅✅✅✅❌✅✅ |  |  |  |  |  |  | ✅✅✅✅✅✅✅ |
| ペア数列 |  | — |  |  |  |  |  |  | ✅❌❌✅✅✅✅(*2) |
| トリオ数列 |  |  | — |  |  |  |  |  |  |
| BMS `r` 行 |  |  |  | — | ✅✅✅✅❌✅✅(*4) |  |  |  |  |
| BMS `r+1` 行 |  |  |  |  | — |  |  |  |  |
| 1 行の DBMS | ✅✅✅✅✅✅✅ |  |  |  |  | — |  |  |  |
| DBMS `r` 行 |  |  |  | ✅✅✅✅❌✅✅ |  |  | — | ✅✅✅✅❌✅✅(*3) |  |
| DBMS `r+1` 行 |  |  |  |  |  |  |  | — |  |
| 拡張ブーフホルツ ψ |  |  | ✅❌❌✅❌❌❌ |  |  |  |  |  | — |

- 行が翻訳元、列が翻訳先である。空のマスは、まだ翻訳写像を定義していない組である。
- 各マスの 7 つの印は、左から順に「定義、展開を保つ、展開と可換、単射性、全射性、共終性、階数を保つ」である。✅ は証明済み、この表の ❌ はすべて反証済みである。
- BMS `r` 行 → BMS `r+1` 行は、任意の `r` についての一つの写像である。DBMS `r` 行 → BMS `r` 行の翻訳先は、標準形に限らない全配列である。
- 定義：写像を Lean で定義してある。原始数列 → 拡張ブーフホルツ ψ の翻訳先は `p0(W)` 未満の標準形、ペア数列 → 拡張ブーフホルツ ψ の翻訳先は `p0(W_w)` 未満の標準形である。原始数列 → ペア数列、BMS `r` 行 → `r+1` 行、DBMS `r` 行 → `r+1` 行は、下に 0 の行を足す写像である。従来の部分写像 `exbToTrio` は [koteitan/trio](https://github.com/koteitan/trio) の写像の書き起こしである。`a < e0` では、像が 3 行の BMS の標準形であること（`trioMatrix_std`）と、順序を保ち、順序を反映すること（`omegaIndexMatrix_lt_iff`）を証明してある。`e0 <= a < Λ` の規則 1〜10 は書き起こして（`TrioRules.lean`）、公開されている対応表と照合した。添字が 0 か 1 だけの項（どれも `p0(W_2)` 未満）で深さが 200 以下なら、規則 1〜10 は標準形を出し、順序を保ち、順序を反映する（`TrioTreeRules.lean`）。
- (*2) ペア数列 → 拡張ブーフホルツ ψ の「展開を保つ」と「展開と可換」は偽である（反証済み）。生成元 `(0,0)(1,1)` を `[0]` で展開すると `(0,0)` になり、それぞれ `p0(W_1)` と `1` に写る。`p0(W_1)` の基本列の項は `1` にならない（`Trans/BMS/ExBuchholz/PSS/Expansion.lean`）。ただし 1 手は、拡張ブーフホルツ ψ の側の 1 手以上に写る。「何手かで届く」は写像で両方向に保たれる（`pairToExb_transGen_iff`、`Trans/BMS/ExBuchholz/PSS/Steps.lean`）。例：`(0,0)(1,1)[0]` は `p0(W_1) →[0] w →[1] 1` に写る。その手数に上限は無い。`(0,0)...(p,p)(p+1,p)[0]` はちょうど `p+1` 手に写る（`pairToExb_steps_unbounded`、`pairToExb_min_steps`）。
- (*3) DBMS `r` 行 → DBMS `r+1` 行は全射でない（反証済み）。像の最下行はすべて 0 だが、生成元 `(0,0)(1,0)(2,1)` はそうでない（`dbmsToSucc_not_surjective`）。
- (*4) BMS `r` 行 → BMS `r+1` 行は全射でない（反証済み）。像の最下行はすべて 0 だが、生成元 `(0,0)(1,1)` はそうでない（`bmsToSucc_not_surjective`）。
- 原始数列からペア数列への写像の像は第2成分がすべて 0 なので、(0,0)(1,1) を含まない。DBMS から全行列への包含写像では、空でない標準形の先頭列が零列なので、1 行 1 列の行列 (1) が像に入らない。
- 展開を保つ：一回の展開が、翻訳先でも一回の展開に写る。
- 展開と可換：括弧の番号まで含めて、展開してから写しても、写してから展開しても同じになる。
- 単射性・全射性は各写像で指定した翻訳先について判定する。原始数列 → 拡張ブーフホルツ ψ は両方を満たし、二つの系は同じ系の書き換えになる。1 行の DBMS → 原始数列も両方を満たす。1 行の DBMS の標準形の行列は、原始数列そのものである。
- 共終性：翻訳先で `F(a)` を一回展開した状態は、どれも、`a` を一回展開した状態 `b` の像 `F(b)` から 0 回以上の展開で届く。展開を（1 回以上の展開に）保つことと合わせると、階数を保つことが出る（`Googology/Cofinal.lean` の `Rewrite.rank_map_of_cofinal`）。
- 階数を保つ：翻訳の前後で階数が等しい。
- 途中の補題を含む定理の一覧は [results-ja.md](results-ja.md) にある。

## 使い方

`lakefile.toml` に足す。

```toml
[[require]]
name = "googology"
git = "https://github.com/koteitan/googology-lean"
```

たとえば次のように使える。

```lean
import Googology

open Googology Notation.BMS

-- 5 行のバシク行列は停止する。
example : (bms 5).Terminates := bms_terminates 5
```

### Python で TSS と ψ を相互変換する

[trans](python/trans/README-ja.md) で標準 TSS を指定する名前は `tss` である。`trio` は従来どおり `bms3` の別名である。
リポジトリのルートから次を実行する。

```sh
(cd tss && lake env true)  # 初回に依存先を取得
python/trans/trans --from exb --to tss 'p0(W_w)'           # (0,0,0)(1,1,1)
python/trans/trans --from tss --to exb '(0,0,0)(1,1,1)'   # p0(W_w)
```

既存の `koteitan/trio` を使う場合は、最初のコマンドを省き、そのルートを `TRIO_ROOT` に指定できる。
Python 版の探索手順は Lean 版と異なる。停止性と正しさの形式証明は Lean 版についてのものである。

## 考え方

展開系は状態の型そのものをフィールドに持つ。だから型の違う系が 1 つの命題を共有
できる。

```lean
structure Rewrite where
  State  : Type
  step   : State → Nat → State
  halted : State → Prop
```

型クラスではなく構造体にしてあるのは意図的である。1 つの状態型に複数の展開規則が
乗るため（BMS の BM4 / 3.3 / 2 / 1.1）で、状態型を鍵にした型クラスでは 1 つしか
持てない。

### 一度だけ証明して、全系が使うもの

| 名前 | 主張 |
|---|---|
| `Rewrite.terminates_of_wf` | 整礎性 ⟹ 停止性 |
| `Rewrite.wf_of_measure` | 任意の整礎順序への測度 ⟹ 整礎性 |
| `Rewrite.terminates_of_measure` | 測度 ⟹ 停止性 |
| `Rewrite.Std.of_terminates` | 全状態の停止性 ⟹ 標準形の停止性 |
| `OrdHom.wf` | 狭義単調な写像で整礎性が移る |
| `OrdHom.injective` | 三分律＋非反射律 ⟹ 単射 |
| `Sim.wf`、`Sim.terminates` | 模倣で整礎性と停止性が移る |
| `Sim.terminates_transfer` | 停止性が模倣に沿って手前に移る |
| `StepHom.toSim` | 展開と可換なら模倣になる |
| `Equiv.wf_iff`、`Equiv.terminates_iff` | 互いに逆な翻訳があれば両者は同値 |
| `Eval.terminates` | 整礎順序への評価 ⟹ 停止性 |
| `Eval.compOrd` | 評価 ∘ 順序を保つ写像 = 評価 |
| `Eval.ofSim` | 模倣で評価を手前に引き戻せる |
| `Rewrite.rankEval` | 整礎な系は自前の順序数の測度を持つ |

最後の 3 つが背骨である。翻訳と行き先の評価を合わせると、元の系の停止性が 1 行で
出る。

```lean
example (trans : Sim Src Tgt) (o : Eval Tgt ltO) (hO : WellFounded ltO) :
    Src.Terminates :=
  (Eval.ofSim trans o).terminates hO
```

## 系を足すには

`Rewrite` の 3 つのフィールドを与え、停止性を証明したいなら測度を 1 つ出す。測度の
行き先は、整礎関係の入った型なら何でもよい（`Nat`、順序数、自作の項）。一歩ごとに
狭義に下がることを言えば、残りは定理として受け取れる。

すでに別のところで停止性が証明されている系なら、数行で繋がる。`Notation/BMS` が
その実例。

## 中身

```
Googology/
  Core/            展開系、標準形、翻訳
  Rank.lean        整礎な系は順序数の測度を持つ
  Notation/        系そのもの
    BMS/             バシク行列。行数は任意
    ExBuchholz/      拡張ブーフホルツ ψ
    DBMS/            生成元の違う BMS
    Y/               Y 数列と、移植したその停止性の証明
    OmegaY/          公式の ω-Y 数列と、移植したその停止性の証明
    SSOSS/           (0,0,2) 未満の強2階探索数列と、移植したその値が階数に等しいことの証明
  Trans/           2 つの系の間の翻訳
tss/               標準トリオ数列と拡張ブーフホルツ ψ の双方向翻訳とその検査
python/
  trans/           TSS を含む表記間の変換を行うコマンド
```

各ディレクトリに README がある。Python の道具は [python](python/README-ja.md) にある。

## ビルド

```sh
lake build
```

[TSS の証明](tss/README-ja.md) は `(cd tss && lake build)` で別にビルドする。
[koteitan/trio の ebp2bms](https://github.com/koteitan/trio/tree/main/ebp2bms) が本体の定理を使うため、
両者を読み込む Lake プロジェクトを `tss/` に置いた。ここでは `import GoogologyTSS` で両方向の写像を使える。

Lean 4 v4.30.0。本体の依存は 3 つで、mathlib と、BMS の停止性証明のための
[koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) と、ペア数列の翻訳写像
`Trans` のための [koteitan/pss-proof](https://github.com/koteitan/pss-proof)。
`Googology.Core` はどれも import しないので、停止性の道具一式は mathlib 無しで
読めて使える。

## 出典

このライブラリが使っている他者の成果と、使っている場所。koteitan のリポジトリは
使う場所でリンクしてあり、ここには挙げない。

| 出典 | 何を取ったか | 場所 |
|---|---|---|
| [mathlib](https://github.com/leanprover-community/mathlib4)（Apache-2.0） | 順序数、基数、その土台 | 依存。`Core` の外で import する |
| BashicuHyudora、[BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:BashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81) | バシク行列システムとその版 BM4 | `Notation/BMS/`。規則の実装は依存先の koteitan/bms-elem-pattern にある |
| Maksudov の拡張ブーフホルツ ψ。[Googology Wiki](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) の記述 | `ψ_v(a)` と `C_v(a)` の定義 | `Notation/ExBuchholz/Ord.lean` |
| p進大好きbot、[拡張Buchholz OCFに伴う順序数表記](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/%E6%8B%A1%E5%BC%B5Buchholz_OCF%E3%81%AB%E4%BC%B4%E3%81%86%E9%A0%86%E5%BA%8F%E6%95%B0%E8%A1%A8%E8%A8%98) | 項、その順序、`G`、`OT`、評価、`dom` と `[ ]`、`val` が `C_0(Λ)` への同型だという主張 | `Notation/ExBuchholz/` |
| W. Buchholz, A new system of proof-theoretic ordinal functions, Annals of Pure and Applied Logic 32 (1986) 195–207 | 基本列が依って立つ補題 3.2–3.6 | `Notation/ExBuchholz/FS.lean`、`Closure.lean` |
| Yukito 氏の Y 数列と、その公式プログラムである Naruyoko/YNySequence の [`script.js`](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js)（revision `2de1397`） | 文ごとに書き起こした定義。検算の期待値 | `Notation/Y/Yukito.lean`、`test/YCheck.lean` |
| [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)（Apache-2.0）、revision `6533b29` | 1-Y が整礎であることの証明の組合せの層。koteitan/1y-wo-por で翻案し、ここで Lean 4.30.0 へ移植した | `Notation/Y/WellOrder/ZeroY/`、`Notation/Y/WellOrder/OneY/` |
| Yukito 氏の ω-Y 数列と、その公式プログラムである [Naruyoko/StudyAndExpandSequence](https://github.com/Naruyoko/StudyAndExpandSequence/blob/b26ba7e5fc2c8edb4065f1d721855a7e0e644ff2/script.js) の `expand`（revision `b26ba7e`、v1.1、既定の設定） | 定義。koteitan/wy-wo-por で規則の説明から書いたもので、プログラムのコードは使っていない。検算の期待値 | `Notation/OmegaY/Official.lean`、`test/OmegaYCheck.lean` |
| [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean)（Apache-2.0）、revision `33c16a8` | 正準の山、公式の規則のもとになった weak-magma の展開、証明のうち森、キー、反映のインターフェース。koteitan/wy-wo-por で翻案し、ここで Lean 4.30.0 へ移植した | `Notation/OmegaY/WellOrder/OmegaY/`（`Official/` を除く）、`Notation/OmegaY/Official.lean` |
| Kanrokoti、[強2階探索表記](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:Kanrokoti/%E5%BC%B72%E9%9A%8E%E6%8E%A2%E7%B4%A2%E8%A1%A8%E8%A8%98?oldid=76153)（rev 76153） | 展開の定義。koteitan/ssosn で書き起こした | `Notation/SSOSS/Def.lean` |
| p進大好きbot、[ペア数列の停止性](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/%E3%83%9A%E3%82%A2%E6%95%B0%E5%88%97%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7)。Naruyoko、[ペア数列システムの停止性証明に用いられた変換写像の全単射性](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:Naruyoko/%E3%83%9A%E3%82%A2%E6%95%B0%E5%88%97%E3%82%B7%E3%82%B9%E3%83%86%E3%83%A0%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E%E3%81%AB%E7%94%A8%E3%81%84%E3%82%89%E3%82%8C%E3%81%9F%E5%A4%89%E6%8F%9B%E5%86%99%E5%83%8F%E3%81%AE%E5%85%A8%E5%8D%98%E5%B0%84%E6%80%A7) | ペア数列から Buchholz 項への変換写像 `Trans` とその全単射性（依存先の koteitan/pss-proof が形式化したものを使う） | `Googology/Trans/PSS/` |
| wiki の記事 [ペア数列数](https://googology.fandom.com/ja/wiki/%E3%83%9A%E3%82%A2%E6%95%B0%E5%88%97%E6%95%B0) と [Y数列](https://googology.fandom.com/ja/wiki/Y%E6%95%B0%E5%88%97) | 背景と対応表 | `memo.md` |

`Notation/Y/Yukito.lean` の書き起こしは `script.js` を Lean に訳したものである。
`Naruyoko/YNySequence` にはライセンスのファイルが無い。
`Naruyoko/StudyAndExpandSequence` にもライセンスのファイルが無い。そのコードは使っていない。
`Notation/OmegaY/Official.lean` は規則の説明から書いたもので、`test/OmegaYCheck.lean` は
プログラムの出力だけを記録している。

## ライセンス

MIT ライセンス。[LICENSE](LICENSE) を参照。

例外は `Googology/Notation/Y/WellOrder/ZeroY/`、`Googology/Notation/Y/WellOrder/OneY/`、
`Googology/Notation/Y/WellOrder/Por/`、`Googology/Notation/OmegaY/WellOrder/` の下のファイルと、
`Googology/Notation/OmegaY/Official.lean`、`test/OmegaYCheck.lean` である。これらは
[koteitan/1y-wo-por](https://github.com/koteitan/1y-wo-por) と
[koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) から来たもので、Apache License 2.0
に従う。[LICENSE-APACHE](LICENSE-APACHE) と [NOTICE](NOTICE) を参照。

---

## 開発する人へ

* [spec-ja.md](spec-ja.md) — ライブラリの構成と書き方の規約。この文書群をどう書くかの
  規則も含む
* [plan-ja.md](plan-ja.md) — これからやることのツリー
* [memo-ja.md](memo-ja.md) — 議論の全体と、作業の現在地

現状：`Core/` は完成。`Notation/ExBuchholz` は表記系としても展開系としても完成
した。停止性は何も仮定せずに証明してある。`Notation/BMS` はどの行数でも停止する。
`Notation/Y` は標準形の上でも、合法な列すべての上でも停止する。
公式の ω-Y の `Notation/OmegaY` は、標準形の上でも、自然数の列すべての上でも停止する。
`Notation/SSOSS` は (0,0,2) 未満の強2階探索数列を扱い、そこでは値の写像が階数に等しい。
`Trans/` は 1 行と 2 行（ペア数列）を決着させた。どの行列についても、翻訳写像の値が
展開の階数と一致し、系全体では 1 行が `e0`、2 行が `p0(W_w)` になる。
3 行では、[SRO 未満の標準 TSS](tss/README-ja.md) の順序数評価と拡張ブーフホルツ ψ への双方向翻訳が完成した。
この範囲を超える BMS にも辞書順による順序数評価がある。3 行の DBMS と順序型が[一致する](Googology/Trans/DBMS/BMS/README-ja.md)。
