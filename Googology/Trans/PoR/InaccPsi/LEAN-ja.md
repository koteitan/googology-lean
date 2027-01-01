[← Back](README-ja.md) | [English](LEAN.md) | [Japanese](LEAN-ja.md)

# Lean での $`R_2^+`$：$`R_2^C`$、核、FRAG、$`\Lambda_{\varepsilon_{x+2}}`$ までのやり直しのブロック、NU-CT、どの段でもの LIFT-0

以下の公理数は各段階の記録である。現在の引用ファイルには定数を含めて 95 個の公理宣言がある。有限部分同型による $`R_1^+`$ の定義から、短い区間の判定と無限に届く点の列挙を導いた。任意の有限の深さの入れ子の存在と、核が可算集合であることも示した。核が初期区間であることは Carlson の定理 14.14 の証明から引き続き仮定する。

このページは、40 回目（[SHIFT10-ja.md](SHIFT10-ja.md) §3.3、段階 1）、41 回目（[SHIFT11-ja.md](SHIFT11-ja.md) §1.3、段階 2）、42 回目（[SHIFT11-ja.md](SHIFT11-ja.md) §2.3、段階 3）、43 回目（[SHIFT11-ja.md](SHIFT11-ja.md) §3.3、段階 4）、44 回目（[SHIFT12-ja.md](SHIFT12-ja.md) §1.3、段階 5）、45 回目（[SHIFT12-ja.md](SHIFT12-ja.md) §2.3、段階 6）、46 回目（[SHIFT12-ja.md](SHIFT12-ja.md) §3.3、段階 7）、47 回目（[SHIFT13-ja.md](SHIFT13-ja.md) §1.3、段階 8）、48 回目（[SHIFT13-ja.md](SHIFT13-ja.md) §2.3、段階 9）で足したディレクトリ [R2/](R2/)（名前空間
`Googology.Trans.PoR.InaccPsi.R2`）の Lean のファイルを説明する。どのファイルもライブラリ全体とともにモジュールとして作られる（`lake build`、緑、`sorry` 無し）。どちらの段階の監査も、
どの公理も引いた論文に忠実で、どの定義も正しく、どの主な定理も Lean が証明していると認め、致命的な点も進行を止める点も見つけなかった。

**これで何が変わるか。** ほかのページの $`\upsilon_{\omega\cdot\omega}`$ より上のほとんどの結果は「FRAG のもと」で述べている。FRAG は今は Lean の定理で、標準でない公理は Wilken の 2 本の論文
から引いた 20 個の事実（とその論文の対象のための 7 個の定数）だけ。だから「FRAG のもと」は「この 20 個の引いた事実のもと」と読める。段階 2 は INC1、核についての Carlson の定理、定理 CP を足す。段階 3 は補題 L と、$`\upsilon_{\omega^3}`$ より下の $`R_2^C`$ の構造（最初の組、
定理 B と TOP つきの B″、RS、SK3）を足す。段階 4 は順序数のやり直しの添字の上のやり直しのブロックを足す：補題 TOP$`_\lambda`$ と RS$`_\lambda`$、定理 BLK$`^\Xi`$、$`V_\omega(1)`$ より下で OFF-V の閉じた形つきの定理 BLK$`^O`$、$`V_\omega(1)`$ より下の CORE-C。新しい公理は無い。段階 5 は 5 個の引いた事実を足し、それを使って、$`\Lambda_\Gamma`$ までと $`\Phi_\Gamma`$ より下で、どの順序数の段でも定理 BLK$`^O`$、$`\Phi_\Gamma`$ より下の CORE-C を足す。段階 6 は新しい公理無しで、再帰的なずれ $`O`$ と $`\Lambda_\varepsilon`$ までのどのやり直しの添字でも定理 BLK$`^O`$、それらの添字 $`B`$ での $`\upsilon_B`$ より下の CORE-C、$`\nu_C`$ より下の届く先を使わない $`R_2^C`$ の SKEL⁺、$`T_C`$ での CAP を足す。段階 7 は Carlson 2009 から 2 個の引いた事実を足し、それを使って、$`\Lambda_\varepsilon \lt \Omega_1`$、ずれの中の項 $`\varepsilon_{x+1}`$ と $`\Lambda_{\varepsilon\cdot 2}`$ までの定理 BLK$`^O`$、$`T_C \lt \Omega_1`$、段 2 での LIFT-0 と O$`^C`$ つきの $`R_2^C`$ での定理 NU-CT（$`\nu_C = T_C`$）を足す。段階 8 は Carlson 2009 から引いた事実を 1 つ（どの $`k`$ でも $`k`$ 個の組の入れ子がある）足し、それとほかの新しい公理無しで、$`\nu_C`$ がやり直しであること、$`\Lambda_{\varepsilon\cdot\omega}`$ までの定理 BLK$`^O`$、$`\upsilon_{\Lambda_{\varepsilon\cdot\omega}} \le \rho_L`$、どの段でもの LIFT-0 と O$`^C`$ を足す。段階 9 は公理を足さずに 1 個減らし（段階 7 の 1 つの入れ子の組の事実は、今は段階 8 の事実の $`k = 2`$ の場合として定理）、$`\Lambda_{\varepsilon_{x+2}}`$ までの定理 BLK$`^O`$、LIFT-0 の残り、定理 SH のブロックの形を足す。公理は 6 つのファイル Cited、CitedR1、CitedC09、CitedL、CitedW、CitedCore にあり、全部で 51 個（定数 10 個と事実 41 個）。この数も、このページのどの公理の数も、
Lean の 3 つの標準の公理 `propext`、`Classical.choice`、`Quot.sound` を除いている（だから `#print axioms` をそのまま見ると 3 個多い）。

## 1. ファイル

| ファイル | 中身 | 使う公理 |
|---|---|---|
| [R2/Defs.lean](R2/Defs.lean) | Carlson 2009 からの $`R_2^C`$ の定義：閉じた集合（Def 2.1、2.3）、被覆（Def 5.2）、$`\le_1^\infty`$ と $`\le_2^\infty`$（Def 5.3）、右端についての再帰での $`\le_1`$、$`\le_2`$（Def 5.4）。どの解釈でも同型、$`\le_{pw}`$、同型最小の集合、核（Def 2.6） | 無し |
| [R2/Basic.lean](R2/Basic.lean) | 再帰の等式。$`\le_1`$、$`\le_2`$ の基本の性質。届く先 | 無し |
| [R2/Loc.lean](R2/Loc.lean) | 補題 LOC とその系 | 無し |
| [R2/Cited.lean](R2/Cited.lean) | 段階 1 の公理（§2.1） | — |
| [R2/Points.lean](R2/Points.lean) | $`R_1^+`$ の $`\upsilon`$ の点、切片、やり直し $`\rho_\lambda`$、届く先 $`r(\lambda)`$ | 引いたもの |
| [R2/Frag.lean](R2/Frag.lean) | 補題 ST、定義域全体での基 1 つの FRAG | 引いたもの |
| [R2/FragBase.lean](R2/FragBase.lean) | 閉包、成分、切片、定義域 $`D_k`$、集合の上の 1 回の基の取りかえ、場合分け | 引いたもの |
| [R2/FragM.lean](R2/FragM.lean) | 高さ、縮める段階、基がいくつでもの定理 FRAG | 引いたもの |
| [R2/Frag2.lean](R2/Frag2.lean) | Lean の $`R_2^C`$ についての定理 FRAG2 | `le1R` だけ |
| [R2/Arith.lean](R2/Arith.lean) | Carlson 2009, L.4.4、L.4.5（閉じた埋め込み）、L.5.5 (7)。成分と閉じた集合 | 無し |
| [R2/CitedC09.lean](R2/CitedC09.lean) | Carlson 2009 からの 2 つの公理（§2.3） | — |
| [R2/CoreC.lean](R2/CoreC.lean) | Thm 14.10 と 14.14 からの核：同型最小の集合は最小、核は始めの切片、核の点には届く先がある | C09 |
| [R2/Move.lean](R2/Move.lean) | 補題 MOVE。定理 CP\* と CP | 無し / C09 |
| [R2/CitedR1.lean](R2/CitedR1.lean) | 段階 2 で足した $`R_1^+`$ と $`T^\tau`$ についての 11 個の公理（§2.2） | — |
| [R2/Ups.lean](R2/Ups.lean) | Lean の $`\upsilon`$ は Wilken の $`\upsilon`$（Wilken 2020, Def 21.4）。$`\upsilon_n`$、$`\upsilon_\omega`$ は可算 | 引いたもの |
| [R2/R1Gap.lean](R2/R1Gap.lean) | $`R_1^+`$ の届く先、区間、区間の中の $`\lt_1`$ の前の点 | 引いたもの |
| [R2/CCF.lean](R2/CCF.lean) | 定理 CC-F（$`R_1^+`$ での閉じた被覆の写し） | 引いたもの |
| [R2/Inc1.lean](R2/Inc1.lean) | LEFT-AT、FANCOF、PI2-UP、CLEAN-C、NOBAD。定理 INC1 | 引いたもの |
| [R2/BlockC.lean](R2/BlockC.lean) | RIGHT-LIM、極限の添字つきの LEFT、RE-U、ブロックの中の SK1、最初の組より下で $`\le_1`$ について $`R_2^C = R_1^+`$、骨組みを減らした FRAG2 と FRAG | 引いたもの |
| [R2/CitedL.lean](R2/CitedL.lean) | 段階 3 の 4 つの公理（§2.4） | — |
| [R2/ChainL.lean](R2/ChainL.lean) | 補題 L（鎖の上限。区間の中でも） | 引いたもの（16 個） |
| [R2/BaseC.lean](R2/BaseC.lean) | 基の取りかえとその逆は加法的に主要な数と $`R_1^+`$ の $`\le_1`$ を保つ。閉じた像 | 引いたもの |
| [R2/Pair1.lean](R2/Pair1.lean) | $`R_2^C`$ での定理 A：最初の組 $`\upsilon_\omega \lt_2 \upsilon_{\omega+1}`$。補題 COMP-C | 引いたもの（35 個） |
| [R2/BlockB.lean](R2/BlockB.lean) | ブロックの中の SK1。定理 B（$`\upsilon_{\omega\cdot\omega}`$ より下の組） | 引いたもの（35 個） |
| [R2/RstC.lean](R2/RstC.lean) | やり直しとその最初のブロック：補題 C″ (a)、B″4、TOP | 引いたもの（35 個） |
| [R2/Blk3.lean](R2/Blk3.lean) | $`\upsilon_{\omega^3}`$ より下のどのやり直しでも：定理 B″、$`\upsilon_{\omega^3}`$ より下の組、SK3 | 引いたもの（35 個） |
| [R2/RS.lean](R2/RS.lean) | 補題 RS と RS$`^h`$：$`\rho_h`$ の届く先 | 引いたもの（41 個） |
| [R2/RstK.lean](R2/RstK.lean) | やり直しより下の蓋を求めないやり直しの文脈。蓋を使わない段階 3 の補題。項 $`x\cdot m + k`$ についての **ずれつきの補題 TOP** | 引いたもの（35 個） |
| [R2/Off.lean](R2/Off.lean) | $`\Xi`$（$`\upsilon`$ の導関数）、$`\Xi_\omega`$。$`c(\lambda) = -1 + \mathrm{logend}(\lambda)`$ とずれ $`c^*`$。$`\Xi_\omega`$ までのずれの補題 | 引いたもの（14 個以下） |
| [R2/BlkX.lean](R2/BlkX.lean) | 要る入力を持つどのずれでも、やり直しの添字に沿ったブロックの構造（FRAG 無し）。TOP$`_\lambda`$ | 引いたもの（35 個） |
| [R2/RSX.lean](R2/RSX.lean) | **やり直しを行き先とする補題 RS**。RS$`_\lambda`$。**定理 BLK$`^\Xi`$**。$`\omega^e`$、$`\Xi_n`$、$`\Xi_\omega`$ での届く先 | 引いたもの（41 個） |
| [R2/OffPhi.lean](R2/OffPhi.lean) | $`\mathrm{logend}`$。$`\Phi_1`$。$`\Phi_1`$ より下のずれ。$`\Phi_1`$ より下の BLK$`^O`$ | 引いたもの（41 個） |
| [R2/OffV.lean](R2/OffV.lean) | $`V_n`$、$`V_\omega(1)`$、OFF-V の閉じた形。**$`V_\omega(1)`$ より下の定理 BLK$`^O`$**。$`V_n(\alpha)`$ と $`\Phi_1`$ での届く先 | 引いたもの（41 個） |
| [R2/CoreX.lean](R2/CoreX.lean) | **CORE-C**：$`[0, V_\omega(1)) \subseteq \mathrm{Core}(R_2^C)`$ | 引いたもの（35 個）+ C09 |
| [R2/CitedW.lean](R2/CitedW.lean) | 段階 5 の 5 個の公理（§2.5）。$`\bar\omega`$（$`\varepsilon`$ 数でない加法的主要数を並べたもの。定義） | — |
| [R2/FragX.lean](R2/FragX.lean) | 結論を 1 つ足した FRAG：$`D_1`$ の上では写像はただ 1 つの基の取りかえ $`\pi`$ | 引いたもの（27 個） |
| [R2/Exact.lean](R2/Exact.lean) | 次の $`\varepsilon`$ 数より下で $`\bar\omega_{\tau+\alpha} = \omega^{\tau+1+\alpha}`$（公理無し）。$`\vartheta^\tau(\gamma) = \omega^{\tau+\gamma}`$。$`\omega^{r+\gamma}`$、$`r\cdot\gamma`$、$`r\cdot r`$ の基の取りかえ | 引いたもの（11 個以下） |
| [R2/RSG.lean](R2/RSG.lean) | 項 $`x\cdot\gamma + e`$、$`x\cdot x + e`$。**補題 EXACT**。これらの項についての **やり直しを行き先とする補題 RS** | 引いたもの（45 個） |
| [R2/TopG.lean](R2/TopG.lean) | **補題 IMG**（写しはこれらの項を小さくしない）。これらの項についての **補題 TOP$`^O`$**（FRAG 無し） | 引いたもの（36 個） |
| [R2/BlkG.lean](R2/BlkG.lean) | これらの項についての、やり直しの添字に沿ったブロックの構造 | 引いたもの（46 個） |
| [R2/OffG.lean](R2/OffG.lean) | どの順序数 $`\gamma`$ でも $`V_\gamma`$、$`\Lambda_\Gamma`$、段とずれ。**$`\Lambda_\Gamma`$ までの定理 BLK$`^O`$**。$`V_\gamma(\alpha)`$、$`V_\omega(1)`$、$`\Lambda_\Gamma`$ での届く先。そこでの CORE-C。届く先の区間の形 | 引いたもの（46 個）+ C09 |
| [R2/OffG2.lean](R2/OffG2.lean) | Γ の点、それを並べる $`G_\Gamma`$ とその最初の不動点 $`\Phi_\Gamma`$。**$`\Phi_\Gamma`$ より下の定理 BLK$`^O`$**。Γ の点での届く先。**$`\Phi_\Gamma`$ より下の CORE-C** | 引いたもの（46 個）+ C09 |
| [R2/OTerm.lean](R2/OTerm.lean) | 1 変数 $`x`$ の項（定数、$`\omega^{x+t}`$、和）とその値。どの項でも **補題 EXACT**。2 つの基での 2 つの項の **一様な比べ方**。$`\varepsilon_{r+1}`$ より下のどの順序数も $`r`$ でのある項の値 | 引いたもの（12 個） |
| [R2/TopO.lean](R2/TopO.lean) | $`\varepsilon_{\rho+1}`$ より下のどの値でも **補題 IMG**。どの項と $`\varepsilon_{x+1}`$ でも **補題 TOP** の入力 | 引いたもの（39 個以下） |
| [R2/RSO.lean](R2/RSO.lean) | どの項でもやり直しを行き先とする **補題 RS$`^O`$** | 引いたもの（45 個） |
| [R2/BlkO.lean](R2/BlkO.lean) | 項で与えたずれについて、やり直しの添字に沿ったブロックの構造（入力は仮定） | 引いたもの（45 個） |
| [R2/ORec.lean](R2/ORec.lean) | **再帰的なずれ $`O`$** と $`\Lambda_\varepsilon`$。**$`\Lambda_\varepsilon`$ までの定理 BLK$`^O`$**。届く先 $`\delta_\lambda + O(\lambda)`$。それらの添字 $`B`$ での $`\upsilon_B`$ より下の **CORE-C** | 引いたもの（46 個） |
| [R2/OPhi.lean](R2/OPhi.lean) | $`\Phi_\Gamma`$ より下で $`O`$ は OffG2 の閉じた形と等しい。$`\Phi_\Gamma \lt \Lambda_\varepsilon`$。$`O(\Phi_\Gamma) = \Phi_\Gamma^2 + \Phi_\Gamma`$。$`\upsilon_{\Phi_\Gamma+\omega^2}`$ より下の BLK$`^O`$ と CORE-C | 引いたもの（46 個）+ C09 |
| [R2/SkelC.lean](R2/SkelC.lean) | **$`\nu_C`$ より下の届く先を使わない $`R_2^C`$ の SKEL⁺**。標準の組、$`\nu_C`$、$`T_C`$。**CAP** | 引いたもの（32 個） |
| [R2/SkelO.lean](R2/SkelO.lean) | $`B \le \Lambda_\varepsilon`$ のどのやり直しの添字でも $`\upsilon_B \le \nu_C`$。$`\Phi_\Gamma \lt \nu_C`$ | 引いたもの（46 個） |
| [R2/NestDef.lean](R2/NestDef.lean) | $`k`$ 重の入れ子の定義（`NestSeq`）。段階 9 で NestK から移した | 無し |
| [R2/CitedCore.lean](R2/CitedCore.lean) | 段階 7 の公理 `C09_cor15_15` と段階 8 の公理 `C09_nestk`（§2.6、§2.7） | — |
| [R2/LamLt.lean](R2/LamLt.lean) | $`\Lambda_\varepsilon \lt \Omega_1`$。$`B = \Lambda_\varepsilon`$ での BLK$`^O`$ と CORE-C | 引いたもの + Cor 15.15 |
| [R2/EpsE.lean](R2/EpsE.lean) | $`\varepsilon_{x+1}`$ と $`\varepsilon_{x+1}+t`$ の **補題 EXACT**（新しい公理無し）。$`\varepsilon_{x+1}+t`$ と $`\varepsilon_{x+1}\cdot 2`$ の **補題 IMG**。どの行き先の項でもの **補題 RS** | 引いたもの |
| [R2/ORecE.lean](R2/ORecE.lean) | 項の集合の上のずれ。項 $`\varepsilon_{x+1}+t`$ つきのずれと、[REACHES-ja.md](REACHES-ja.md) §1 の項の集合でのずれ。$`\Lambda_{\varepsilon+1}`$、$`\Lambda_{\varepsilon\cdot 2}`$ | 引いたもの |
| [R2/BlkE.lean](R2/BlkE.lean) | 届く先と CORE-C つきの **$`\Lambda_{\varepsilon\cdot 2}`$ までの定理 BLK$`^O`$**。$`\Lambda_\varepsilon \lt \Lambda_{\varepsilon+1} \lt \Lambda_{\varepsilon\cdot 2} \lt \Omega_1`$。[REACHES-ja.md](REACHES-ja.md) §1 の $`O`$ が届く先でなくなる所 | 引いたもの + Cor 15.15 |
| [R2/NestC.lean](R2/NestC.lean) | $`T_C \lt \Omega_1`$、$`T_C`$ での CAP、$`[0, T_C] \subseteq \mathrm{Core}(R_2^C)`$。$`\upsilon_{\Lambda_{\varepsilon\cdot 2}} \le \nu_C`$。段階 9 からは定理 `C09_nest`（`C09_nestk` から） | 引いたもの + Cor 15.15 + `C09_nestk` |
| [R2/NuCT.lean](R2/NuCT.lean) | **$`R_2^C`$ での定理 NU-CT**：$`\nu_C = T_C`$。標準でない最初の組はやり直しから始まる | 引いたもの（$`\nu_C = T_C`$ に新しい公理は使わない） |
| [R2/OC2.lean](R2/OC2.lean) | 段 2 での LIFT-0（組と届く先の項）。**段 2 での定理 O$`^C`$** | 引いたもの + 新しい 2 個 |
| [R2/NuRst.lean](R2/NuRst.lean) | $`\nu_C`$ はやり直し。$`\mathrm{lh}(\rho_L) = \nu_C`$。$`U_2 = \mathrm{Pred}_1(\rho_L) \cup \{\rho_L, \nu_C\}`$ | 引いたもの + `C09_nest`（段階 9 からは定理） |
| [R2/EpsM.lean](R2/EpsM.lean) | 項 $`\varepsilon_{x+1}\cdot n + t`$ の **補題 EXACT**、IMG、RS | 引いたもの |
| [R2/BlkGen.lean](R2/BlkGen.lean) | 自分の補題 RS を持つどの項の関数でものブロックの定理。段階 7 の指定はその例。$`B`$ までのどの指定でも $`\rho_L \ge \upsilon_B`$ | 引いたもの |
| [R2/ORecM.lean](R2/ORecM.lean) | 項 $`\varepsilon_{x+1}\cdot(m+1)+t`$ の上のずれ。$`\Lambda_{\varepsilon\cdot\omega}`$。届く先と CORE-C つきの **$`\Lambda_{\varepsilon\cdot\omega}`$ までの定理 BLK$`^O`$**。$`\Lambda_{\varepsilon\cdot\omega} \lt \Omega_1`$ | 引いたもの + Cor 15.15 |
| [R2/LamVal.lean](R2/LamVal.lean) | $`\Lambda_\varepsilon`$、$`\Lambda_{\varepsilon+1}`$、$`\Lambda_{\varepsilon\cdot 2}`$、$`\Lambda_{\varepsilon\cdot\omega}`$ でのずれ。$`\upsilon_{\Lambda_{\varepsilon\cdot\omega}} \le \rho_L \lt \nu_C \lt \Omega_1`$ | 引いたもの + 段階 7 の 2 個 |
| [R2/NestK.lean](R2/NestK.lean) | $`k`$ 重の入れ子と $`T_k`$。与えられた入れ子について：NEST-UP、$`T_k \lt \Omega_1`$、$`T_k`$ での CAP、核、**段 $`k`$ での LIFT-0 と定理 O$`^C`$**。$`T_2 = \nu_C`$ | Carlson 2009 だけ（3 個以下） |
| [R2/LiftK.lean](R2/LiftK.lean) | 仮定無しで、どの段でもの LIFT-0 と O$`^C`$。$`T_1 \lt T_2 \lt T_3 \lt \dots \lt \Omega_1`$ | Carlson 2009 だけ（4 個） |
| [R2/EpsQ.lean](R2/EpsQ.lean) | 定数 $`\beta`$ の原子 $`\omega^{\varepsilon+\beta}`$ の **補題 EXACT** と IMG（$`\varepsilon`$ をそれ自身の基として）。RS | 引いたもの |
| [R2/ORecQ.lean](R2/ORecQ.lean) | 項 $`\varepsilon\cdot q + t`$ の上のずれ。**$`\Lambda_{\varepsilon\cdot\omega}`$ での、そして $`\Lambda_{\varepsilon\cdot x}`$ までの BLK$`^O`$**。$`\Lambda_{\varepsilon\cdot\omega} \lt \Lambda_{\varepsilon\cdot x} \lt \Omega_1`$ | 引いたもの + Cor 15.15 |
| [R2/EpsX.lean](R2/EpsX.lean) | 指数が項の原子 $`\omega^{\varepsilon+t(x)}`$ の EXACT と IMG | 引いたもの |
| [R2/ORecX.lean](R2/ORecX.lean) | **$`\Lambda_{\varepsilon^2}`$ までの BLK$`^O`$**。$`\mathrm{lh}(\rho_{\Lambda_{\varepsilon\cdot x}}) = \delta + \varepsilon\cdot\rho`$ | 引いたもの + Cor 15.15 |
| [R2/EpsY.lean](R2/EpsY.lean) | $`\varepsilon_{x+2}`$ より下の項。$`\varepsilon_{b+2}`$ は $`b`$ より上のどの $`\upsilon`$ 点よりも下。$`\varepsilon_{\rho+2}`$ より下のどの値でも **EXACT** | 引いたもの |
| [R2/ImgY.lean](R2/ImgY.lean) | $`\varepsilon_{\rho+2}`$ より下のどの値でも、そして項 $`\varepsilon_{x+2}`$ でも **IMG** | 引いたもの |
| [R2/ORecY.lean](R2/ORecY.lean) | **$`\Lambda_{\varepsilon_{x+2}}`$ までの、その添字も含めた BLK$`^O`$**。$`\Lambda_{\varepsilon^2}`$ と $`\Lambda_{\varepsilon_{x+2}}`$ での届く先。$`\upsilon_{\Lambda_{\varepsilon_{x+2}}} \le \rho_L`$ | 引いたもの + Carlson 2009 |
| [R2/LiftR.lean](R2/LiftR.lean) | どの段でもの **LIFT-0 の残り**。どの $`\xi`$ の上でも **定理 SH のブロックの形** | Carlson 2009 だけ（4 個以下） |

[R2/Defs.lean](R2/Defs.lean) の 2 つの読みは Carlson の文と同じ意味で、そこで説明している：$`\le_2^\infty`$ の節 (c) と (d) は 1 つの被覆にする（有限集合の被覆は順序の同型）。「どの有限の構造」は
関係つきの順序数の有限の閉じた集合の上を動く（どの有限の算術の構造もそのどれかと同型、Carlson 2009 の L.4.6 のあとの注意）。「$`c`$ より下に共終に多く」は狭い意味で読む（どの
$`c' \lt c`$ にもその上の写しがある）。Carlson 2009 の L.5.5 (1) の証明と同じ。

## 2. 公理

### 2.1 段階 1（[R2/Cited.lean](R2/Cited.lean)）

このファイル（と CitedR1）の公理は $`R_2^C`$ に触れない。Carlson の定義の読み違いは Lean の $`R_2^C`$ を Carlson のものと違うものにしうるだけで、公理を矛盾させることはできない。公理は
$`R_1^+ = (\mathrm{Ord}; 0, +, \le, \le_1)`$ と、基の取りかえ $`\pi_{\sigma,\tau}`$ つきの Wilken の項の体系 $`T^\tau`$ についてのもので、いつも $`\varepsilon`$ 数 $`\sigma \lt \tau \lt \Omega_1`$、$`\Omega_1 = \omega_1`$ について。

論文：[W07a] G. Wilken, "Ordinal arithmetic based on Skolem hulling", APAL 145 (2007) 130–161。[W07b] G. Wilken, "Σ₁-elementarity and Skolem hull operators", APAL 145 (2007) 162–175。

**7 個の定数**（論文の対象で、Lean では定義しない）：`le1R`（$`R_1^+`$ の $`\le_1`$）、`Tset`（$`T^\tau`$）、`Par`（$`\mathrm{Par}^\tau`$、[W07a] Def 3.28）、`pi`（$`\pi_{\sigma,\tau}`$、[W07a] Def 5.1）、`ht`（高さ、
[W07a] L.3.27）、`Dl` と `Dp`（項 $`\vartheta^\tau(\Delta_n)`$ と $`\vartheta^\tau(\Delta_n + 1)`$）。

**20 個の事実：**

| 公理 | 主張（短く） | 出典 |
|---|---|---|
| `le1R_trans`、`le1R_le`、`le1R_of_le` | $`\le_1`$ は推移的、$`\le`$ の中、区間の性質を持つ | [W07b] L.2.1 と §1（主張は [W07b] §2） |
| `le1R_two_iff` | $`a \gt 0`$ で：$`a \le_1 a\cdot 2`$ は $`a`$ が $`\varepsilon`$ 数のときちょうど | [W07b] Thm 2.2 のあとの注意 |
| `TB_inter_lt` | $`T^\tau[\sigma] \cap \tau = \sigma`$ | [W07a] L.5.3 の証明 |
| `pi_lt`、`pi_base`、`pi_Om1` | $`\pi`$ は $`\sigma`$ より下を動かさず、$`\tau`$ を $`\sigma`$ へ送り、$`\Omega_1`$ を動かさない | [W07a] Def 5.1（L.3.27 の証明と Def 3.1 のあとの注意とともに） |
| `pi_bijOn`、`pi_add`、`pi_ht_Par` | $`\pi`$ は順序の同型で、$`+`$、高さ、パラメタを保つ | [W07a] L.5.3 (b)–(e)、Cor 5.4 |
| `lh_pi` | $`\pi`$ は $`R_1^+`$ の届く先 $`\mathrm{lh}`$ を保つ | [W07b] L.4.4、Thm 5.3、Cor 5.7 |
| `T_inter_Om1` | $`T^\tau \cap \Omega_1`$ は、上のすべてと $`\le_1`$ になる $`\alpha \gt \tau`$ の最小 | [W07b] Cor 5.10 |
| `Par_lt`、`Par_comps` | 小さい順序数と和のパラメタ | [W07a] Def 3.28 |
| `ht_spec`、`Dl_spec` | 高さ。項 $`\vartheta^\tau(\Delta_n)`$ | [W07a] L.3.27、Def 3.26 |
| `Dl_E` | $`\vartheta^\tau(\Delta_n)`$ は $`\tau`$ より上の $`\varepsilon`$ 数 | [W07a] L.4.3、Def 3.28 |
| `Dp_spec` | $`\alpha^+ = \vartheta^\alpha(\Delta)`$ | [W07a] Conv. 4.1、L.6.3 |
| `par_track` | 基を変えたあとのパラメタ | [W07a] L.6.10 と L.6.3、L.3.30 |

8 個の公理は引いた 2–3 個の節を 1 つの主張にしたもので、監査はどのつなぎも確かめた。`par_track` では Lean は成分についての閉じ方だけを、論文は成分と途中の和についての閉じ方を
求める。途中の和を足しても閉包は変わらないので、Lean の公理は論文の補題から出る。$`R_1^+`$ についての 3 つの事実（`le1R_trans`、`le1R_of_le`、`le1R_two_iff`）は手元に無い Wilken, AML 45 (2006)
で証明されていて、主張は [W07b] §2 にある。監査は公理どうしの食い違いを見つけなかった。小さいモデルも見つからなかった（$`R_1^+`$ についての事実の安いモデルは `Dl_E` を満たさない）ので、
無矛盾さは論文の対象に頼る。

### 2.2 段階 2、$`R_1^+`$ と $`T^\tau`$（[R2/CitedR1.lean](R2/CitedR1.lean)）

約束は §2.1 と同じ（$`\Omega_1 = \omega_1`$、基は $`1`$ か $`\varepsilon`$ 数、可算）。足した論文：Wilken, "A glimpse of Σ₃-elementarity" (2020)。

| 公理 | 主張（短く） | 出典 |
|---|---|---|
| `le1R_refl` | $`\le_1`$ は反射的 | [W07b] L.2.1 |
| `le1R_limit` | 極限 $`\lambda \gt a`$ で、$`[a, \lambda)`$ のどの $`b`$ でも $`a \le_1 b`$ なら $`a \le_1 \lambda`$ | [W07b] L.2.1 (a) |
| `le1R_lim_P` | ある $`b \gt a`$ で $`a \le_1 b`$ なら、$`a`$ は加法的に主要な数の極限 | [W07b] Thm 2.2 のあとの注意 |
| `tauW`（定数）、`tauW_normal` | Wilken の点 $`\tau_\xi`$ は真に増え、連続 | [W07a] Def 9.1 |
| `ltInf1_iff_tauW` | $`a \lt_1 \infty`$ は、ある $`\rho`$ で $`a = \tau_\rho`$ のときちょうど | [W07b] Cor 5.10 |
| `T_inter_Om1_one` | $`T^1 \cap \Omega_1`$ は $`a \lt_1 \infty`$ となる $`a \gt 1`$ の最小 | [W07b] Cor 5.10 と [W07a] Thm 3.23 |
| `T_one_bound` | $`T^1 \cap \Omega_1`$ は可算個の可算順序数の上限 | [W07a] Thm 3.23 と L.3.30 |
| `le1R_copy` | $`a \le_1 b`$ の有限集合による判定（向き「$`\Rightarrow`$」） | Wilken 2020, Prop 21.6 |
| `le1R_loc` | 加法的に主要な数の $`\tau`$ での局所化 | [W07b] Def 5.8、Cor 5.9 |
| `claim56` | ある有限集合のどの被覆も、その下の部分を動かさないことはない | [W07b] Claim 5.6（Thm 5.3 の証明） |

監査はどれも忠実と認めた。`claim56` の Lean の形は求めることが少ない（被覆と数える写像が少ない）ので、論文の主張より弱い。`le1R_refl`、`le1R_limit`、`le1R_lim_P` は手元に無い
Wilken, AML 45 (2006) の結果の言い直しで、主張は [W07b] §2 にある。Wilken 2020 は Prop 21.6 を手元に無い Carlson, AML 38 (1999) によるとするが、証明を載せ直しているので、その論文から
取るものは無い。$`R_1^+`$ についての事実の安いモデルは `claim56` を破るのでモデルではない。監査は食い違いを見つけなかった。

### 2.3 段階 2、Carlson 2009（[R2/CitedC09.lean](R2/CitedC09.lean)）

| 公理 | 主張（短く） | 出典 |
|---|---|---|
| `C09_thm14_10` | $`R_2^C`$ の有限の閉じた集合 $`A`$ について、$`A`$ と同型で、$`P^*`$ の被覆であるどの閉じた $`Q`$ よりも点ごとに下で、同型最小な $`P^*`$ がある | Carlson 2009, Thm 14.10 (1)–(3) |
| `C09_thm14_14` | $`R_2^C`$ の核は、上のすべてと $`\le_1`$ になる最小の $`\kappa`$。無ければ Ord 全体 | Carlson 2009, Thm 14.14 |

これらは $`R_2^C`$ に触れる最初の公理：Lean の $`R_2^C`$ が Carlson のものと違えば偽になりうる（どちらの監査も定義は文字どおりと認めた）。Thm 14.10 の Lean の形は $`0`$ を含まない
集合も許すが、その場合は $`0`$ を含む場合から出る。$`0 \le_i b`$ は $`b = 0`$ のときだけで、被覆は $`0`$ を外に保つから。

### 2.4 段階 3（[R2/CitedL.lean](R2/CitedL.lean)）

| 公理 | 主張（短く） | 出典 |
|---|---|---|
| `lhT`（定数） | $`\alpha \in T^\tau \cap \Omega_1`$ について定義される $`\mathrm{lh}^\tau(\alpha)`$ | [W07b] Def 4.1 |
| `lh_eq_lhT` | 可算の $`\tau \in \{1\} \cup E`$ と、$`\tau \lt \alpha \lt \Omega_1`$ で加法的に主要な $`\alpha \in T^\tau`$ について、$`R_1^+`$ での $`\alpha`$ の届く先は $`\mathrm{lh}^\tau(\alpha)`$ | [W07b] Thm 5.3 |
| `ht_lhT_lt` | そのような $`\alpha`$ が $`\varepsilon`$ 数なら $`\mathrm{ht}_\alpha(\mathrm{lh}^\tau(\alpha)) \lt \mathrm{ht}_\tau(\alpha)`$ | [W07b] L.4.5 |
| `Par_sub` | $`\mathrm{Par}^\tau(\alpha) \subseteq \tau`$（$`\tau \in E`$ についてだけ述べる。論文は $`\tau = 1`$ も持つが要らない） | [W07a] Def 3.28 |

監査は 4 つとも忠実と認めた。論文の「$`\alpha = \vartheta^\tau(\Delta + \eta)`$」は、CitedR1 にすでにあるつなぎで「$`\alpha`$ は加法的に主要」と読み、「$`\Delta \gt 0`$」は「$`\alpha`$ は
$`\varepsilon`$ 数」と読む（[W07a] L.4.3）。新しい公理はどれも $`R_2^C`$ に触れず、段階 3 のどの定理も CitedC09 の公理を使わない。

### 2.5 段階 5（[R2/CitedW.lean](R2/CitedW.lean)）

| 公理 | 主張（短く） | 出どころ |
|---|---|---|
| `le1R_thm22` | $`0 \lt \xi \le \alpha`$ で、$`R_1^+`$ で $`\alpha \le_1 \alpha + \xi`$ となるのは、$`\alpha' \ne 0`$ かつ $`\xi \le \mathrm{logend}(\alpha')`$ の $`\alpha = \omega^{\alpha'}`$ のときに限る | [W07b] Thm 2.2（§2 の主張） |
| `vt`（定数） | $`\vartheta^\tau`$（基 $`\tau`$ の上の $`\vartheta_0`$） | [W07a] Def 3.22、Conv. 3.25 |
| `vt_wbar` | 可算の $`\tau \in E`$ と $`\alpha \lt \Omega_1`$ で $`\vartheta^\tau(1+\alpha) = \bar\omega_{\tau+\alpha}`$ | [W07a] L.4.2（$`m = 0`$） |
| `vt_mem` | $`\xi \in T^\tau`$、$`\xi \lt \Omega_1`$ で、$`\vartheta^\tau(\xi) \in T^\tau`$ で $`\xi`$ と同じパラメタを持つ | [W07a] Def 3.22、Def 3.28、L.3.30 |
| `pi_vt` | $`\vartheta^\tau`$ の項の基の取りかえ：$`\pi(\vartheta^\tau(\eta)) = \vartheta^\sigma(\pi(\eta))`$ | [W07a] Def 5.1 の 4 つ目の場合 |

監査は 5 個とも忠実と認め、前の公理と矛盾しないことも確かめた（`le1R_thm22` で $`\xi = \alpha`$ とすると `le1R_two_iff` になり、`le1R_lim_P` とも合う）。**[W07b] Thm 2.2 は主張だけを
引く**：その証明は Wilken, AML 45 (2006) にあり、それは使わない。[W07a] の $`\Omega_1`$ は $`\tau`$ より大きい非可算の正則基数。ここでは Cited.lean と同じく $`\omega_1`$ と取る。
`vt_wbar` は論文と同じくどの $`\alpha \lt \Omega_1`$ でも述べる（$`\vartheta_0`$ は $`\vartheta_1 \gt \Omega_1`$ の上の関数）。

### 2.6 段階 7（[R2/CitedCore.lean](R2/CitedCore.lean)）

| 公理 | 主張（短く） | 出どころ |
|---|---|---|
| `C09_cor15_15` | $`R_2^C`$ の核は、ある $`\kappa \lt \Omega_1`$ で $`[0, \kappa)`$ | Carlson 2009, Cor 15.15（「核は可算の順序数」としてだけ使う） |
| `C09_nest` | $`x \le_2 y`$ と $`x' \le_2 y'`$ を満たす $`x \lt x' \lt y' \lt y`$ がある | Carlson 2009, Lemma 15.11 と Thm 14.10 (1)、1 つの型について。**段階 9 で取り除いた**：今は NestC の定理で、`C09_nestk` の $`k = 2`$ から |

監査は 2 つとも忠実と認めた。Cor 15.15 は算術の構造が計算可能であることを仮定する。$`(\mathrm{Ord}; 0, +, \le)`$ でのこれは私たち自身の段階で、説明の行に書いてあり（増えていく
直既約の和は増えない和に直り、そういう和は辞書式に比べられる）、監査が確かめた。`C09_nest` の型（中に組が入れ子になった組）は、Carlson 2009 の Def 5.6 と項目ごとに、「respects」は
Carlson 2001 のもので照らし合わせた。どちらの公理も定義された $`R_2^C`$ についてだけ述べる。リポジトリでは CitedCore は $`\Omega_1`$ を定める Cited も import する。その行が無いと、Lean は
`C09_cor15_15` の $`\Omega_1`$ を自由な変数と読んだ（監査のまとめではそれは見えていた）。自由な変数を禁じた build は新しい 8 個のモジュールで緑。

### 2.7 段階 8（今は [R2/CitedCore.lean](R2/CitedCore.lean)）

| 公理 | 主張（短く） | 出どころ |
|---|---|---|
| `C09_nestk` | どの $`k`$ でも $`k`$ 重の入れ子がある：$`a_i \le_2 b_i`$ となる $`a_0 \lt \dots \lt a_{k-1} \lt b_{k-1} \lt \dots \lt b_0`$ | Carlson 2009, Lemma 15.11 と Thm 14.10 (1)、$`k`$ 個の入れ子の組の型について |

監査は忠実と認めた。私たちの段階、つまり $`k`$ 個の入れ子の組の構造が型であること（Carlson 2009 の Def 5.6 の 1〜7、「respects」は Carlson 2001 のもの）は説明の行に書いてあり、
項目ごとに確かめられた。公理は定義された $`R_2^C`$ についてだけ述べ、§2.6 の `C09_nest` はその $`k = 2`$ の場合。段階 8 の定理は 52 個の公理のうち 51 個を使う（`le1R_limit`
以外）。段階 9 でこの公理は CitedNest（今は消した）から CitedCore に移り、$`k`$ 重の入れ子の定義は新しいモジュール NestDef に移り、`C09_nest` は定理になった：
6 つのファイルに 51 個の公理で、定理はそのうち 50 個を使う。どの Cited\* ファイルも自由な変数を禁じて（`autoImplicit false`）作られ、自由な変数を持つ見本の公理は失敗する。

## 3. 定理

「無し」は Lean の標準の公理 `propext`、`Classical.choice`、`Quot.sound` だけということ（`#print axioms` による）。

| 定理 | 主張 | 公理 |
|---|---|---|
| `le1_iff`、`le2_iff` | Carlson 2009, Def 5.4 の再帰の等式 | 無し |
| `le1_refl`、`le1_trans`、`le1_le`、`le1_antisymm`、`le2_refl`、`le2_trans`、`le2_le1`、`le2_le` | $`\le_1`$、$`\le_2`$ は反射的で推移的、$`\le_2 \subseteq \le_1 \subseteq \le`$ | 無し |
| `le2_of_le1` | Carlson 2009, L.5.5 (6) | 無し |
| `le1_of_le_of_le1`、`le1_limit` | $`\le_1`$ の区間と極限の性質 | 無し |
| `cof_core`、`le1_cof` | Carlson 2009, L.5.5 (1) | 無し |
| `exists_closed` | $`(\mathrm{Ord}; 0, +, \le)`$ についての Carlson 2009, L.2.5 | 無し |
| `exists_reach`、`reach_spec` | $`x`$ がそれより大きいどの順序数とも $`\le_1`$ でない限り $`\mathrm{lh}(x)`$ がある | 無し |
| `isominimal_congr` | 補題 LOC：有限集合が同型最小かどうかは、その最大の元までの構造だけで決まる | 無し |
| `core_subset_of_agree` | $`R`$ と $`R'`$ が $`\kappa`$ より下で一致し $`\mathrm{Core}(R) \subseteq \kappa`$ なら $`\mathrm{Core}(R) \subseteq \mathrm{Core}(R')`$ | 無し |
| `upsPt_inE`、`le1R_lt_ups`、`exists_next` | $`\upsilon`$ の点は $`\varepsilon`$ 数。$`\upsilon`$ の点をまたぐ $`\le_1`$。次の $`\upsilon`$ の点 | 引いたもの |
| `st_le1` | 補題 ST：基の取りかえは $`\le_1`$ を両向きに保つ | 引いたもの（8 個） |
| `frag1` | 定義域全体での基 1 つの FRAG | 引いたもの（16 個） |
| `frag` | **定理 FRAG**：可算の $`\upsilon`$ の点 $`\kappa`$、その上の可算の $`\upsilon`$ の点 $`b_0 \lt \dots \lt b_{m-1}`$ と $`c_0 \lt \dots \lt c_{m-1}`$、有限の $`F \subseteq D_m`$ について、$`\kappa`$ より下で恒等、$`b_k`$ を $`c_k`$ へ、$`b_k`$ の切片を $`c_k`$ の切片へ送り、$`0, +, \le`$ と $`R_1^+`$ の $`\le_1`$ を両向きに保ち、$`\upsilon`$ の点と $`\varepsilon`$ 数を保つ $`\Psi`$ がある | 引いたもの（27 個すべて） |
| `frag2` | **定理 FRAG2**：$`R_2^C`$ が $`Y \cup \Psi[Y]`$ で骨組みなら、$`0, +, \le`$、$`R_1^+`$ の $`\le_1`$、$`\upsilon`$ の点を保つ写像が $`Y`$ の上で $`R_2^C`$ の同型なのは、蓋と $`\upsilon`$ の点の組を保つときちょうど | `le1R` |

**段階 2。**

| 定理 | 主張 | 公理 |
|---|---|---|
| `le_of_le_on_indec`、`ext_arithIso`、`ext_closed`、`ext_unique` | Carlson 2009, L.4.4 と L.4.5：閉じた集合の加法的に主要な数の上の順序を保つ写像は、閉じた埋め込みにただ 1 通りに広がる | 無し |
| `indec_of_lt1`、`indec_of_lt2_right` | Carlson 2009, L.5.5 (7) | 無し |
| `isominimal_least` | 同型最小の集合は、それが覆うどの閉じた集合よりも点ごとに下 | Thm 14.10 |
| `core_downward`、`exists_reach_of_core`、`core_subset_of_agree_C` | 核は始めの切片。核のどの点にも届く先がある。LOC の系をその仮定無しで | Thm 14.14 |
| `move` | 補題 MOVE：加法的に主要な点を 1 つ下に動かすと被覆になる | 無し |
| `cp_star`、`cp` | 定理 CP\* と CP：届く先の $`\le_1`$ の前の点が $`u`$ より下で共終な、核の加法的に主要な点 $`u`$ は組の左端 | Thm 14.10（`cp'` は Thm 14.14 も） |
| `upsilon_normal`、`upsPt_iff_upsilon`、`upsilon_succ_T`、`upsilon_omega_lt_Om1` | Lean の $`\upsilon`$ は Wilken 2020, Def 21.4 を満たし、正規。$`\upsilon_n`$、$`\upsilon_\omega`$ は可算 | 引いたもの |
| `ccf` | 定理 CC-F | 引いたもの |
| `inc1` | **定理 INC1**：$`R_2^C`$ で $`a \le_1 b`$ かつ $`b \lt \Omega_1`$ なら $`R_1^+`$ で $`a \le_1 b`$（$`R_2^C`$ についての公理無し） | 引いたもの（16 個） |
| `left`、`left_limit`、`fan_right_ups`、`right_lim`、`re_u` | LEFT（可算の $`\lt_2`$ の左端は $`\upsilon_\lambda`$、$`\lambda`$ は極限）、NOBAD、RIGHT-LIM、RE-U | 引いたもの |
| `block_le1_iff`、`le1_iff_le1R_below`、`le1_iff_le1R_upsilon_omega` | ブロックの中の SK1。最初の $`\lt_2`$ の右端より下と $`[0, \upsilon_\omega]`$ で、$`R_2^C`$ の $`\le_1`$ は $`R_1^+`$ の $`\le_1`$ に等しい | 引いたもの |
| `frag2_C`、`frag_frag2_C` | INC1 と LEFT で骨組みの仮定を減らした FRAG2。それとあわせた FRAG の写像 | 引いたもの |

INC1 の証明は、このプロジェクトの補題 L の代わりに [W07b] Cor 5.9（区間の中の $`\lt_1`$ の前の点は有限個）を使い、そのぶん簡単になった。監査は 101 個の定理の公理を印字した。どれも
Lean の標準の 3 つと引いた 40 個だけを使う。

**段階 3。** `rI`、`rstCtx`、`thmB2_C`、`rs_h`、`reach_rst` では Lean の添字は論文より 1 小さい（Lean の $`h`$ ＝ 論文の $`h - 1`$）：Lean の $`h`$ はやり直し $`\rho_{h+1} = \upsilon_{\omega^2(h+1)}`$。段階 4 からはこれらのファイルの説明の行にそう書いてあり、`Par_sub` の説明の行は $`\tau \in E`$ についてだけ述べていると書く。

| 定理 | 主張 | 公理 |
|---|---|---|
| `chain_bound`、`chain_bound_gap` | **補題 L**：$`\tau \in \{1\} \cup E`$、$`z_0 \in T^\tau \cap (\tau, \Omega_1)`$ について、$`R_1^+`$ の鎖 $`z_0 \lt_1 \dots \lt_1 z_k`$ は $`k \le \mathrm{ht}_\tau(z_0) + 1`$。区間の中でも同じ | 引いたもの（16 個） |
| `thmA_C`、`first_pair` | **定理 A**：$`\upsilon_\omega \lt_2 \upsilon_{\omega+1}`$ が $`R_2^C`$ の最小の組で、左端は $`\upsilon_\omega`$ だけ。$`\upsilon_{\omega+1}`$ までは $`\le_1`$ は $`R_1^+`$ のもの。$`\upsilon_{\omega+1}`$ 以下のどの点もより大きい点に $`\le_1`$ でない | 引いたもの（35 個） |
| `comp_c` | **補題 COMP-C**：切片の圧縮（定理 CC-F、そして逆向きの基の取りかえ）は $`R_2^C`$ の被覆 | 引いたもの（35 個） |
| `thmB_C` | **定理 B**：$`\upsilon_{\omega\cdot\omega}`$ より下の組はちょうど $`(\upsilon_{\omega(j+1)}, \upsilon_{\omega(j+1)+1})`$。ブロックの頂上で蓋。ブロックの中で $`R_1^+`$ の $`\le_1`$ | 引いたもの（35 個） |
| `thmB2_C` | **TOP つきの定理 B″**。$`\upsilon_{\omega^3}`$ より下のどのやり直しでも（その 7 つの節、[SHIFT11-ja.md](SHIFT11-ja.md) §2.3） | 引いたもの（35 個） |
| `rs_h`、`reach_rst` | **RS、RS$`^h`$**：$`\rho_h \le_1 \delta_h + 1`$、そして $`\mathrm{lh}(\rho_h) = \delta_h + 1`$ | 引いたもの（41 個） |
| `pairs_lt_w3` | $`\upsilon_{\omega^3}`$ より下の組はちょうど $`(\upsilon_\xi, \upsilon_{\xi+1})`$、$`\xi = \omega^2 h + \omega j + \omega`$ | 引いたもの（35 個） |
| `sk3_C` | **SK3**：$`\upsilon_{\omega^3}`$ より下で $`\upsilon`$ の点でないどの点も、どの $`\gamma`$ とも $`R_1^+`$ の $`\le_1`$ を持つ | 引いたもの（35 個） |
| `not_le1_zero` | $`R_2^C`$ で $`0 \le_1 b`$ は $`b = 0`$ のときだけ | 無し |

監査は 11 個の主な主張の公理を印字した。あわせて 44 個の引いた公理のうち 41 個を使う。どのモジュールも、それが取り込むモジュールだけとともに単独でも確かめ、終わりに偽の主張を
足すとその確かめは失敗した。

**段階 4。** 新しい公理は無い。ここで $`\Xi_\alpha`$ は $`\iota \mapsto \upsilon_\iota`$ の 0 でない $`\alpha`$ 番目の固定点、$`V_0 = \upsilon`$、$`V_{n+1}`$ は $`V_n`$ の導関数、$`V_\omega(1) = \sup_n V_{n+1}(1)`$、$`\Phi_1 = V_2(1)`$、
$`\Xi_\omega`$ より下で $`c^*(\lambda) = -1 + \mathrm{logend}(\lambda)`$、$`c^*(\Xi_\omega) = \Xi_\omega + 1`$（[REACHES-ja.md](REACHES-ja.md) §1）。

| 定理 | 主張 | 公理 |
|---|---|---|
| `RstK.top_gen` | **ずれつきの補題 TOP**：$`\rho`$ より下の蓋を求めないやり直しの文脈で、項 $`t(x) = x\cdot m + k`$ について、ある $`x_0 \lt \rho`$ より上のどの組も、項が許すより先にその右端を越えて届く点を持たなければ、$`\rho`$ は $`\delta + t(\rho)`$ より上のどの点にも $`\le_1`$ でない | 引いたもの（35 個） |
| `rs_rst` | **やり直しを行き先とする補題 RS**：$`\rho_r`$ より下で共終なやり直し $`\rho_\mu`$ が $`\rho_\mu \le_1 \delta_\mu + t(\rho_\mu)`$ を満たせば、$`\rho_r \le_1 \delta_r + t(\rho_r) + 1`$（FRAG による） | 引いたもの（41 個） |
| `rs_all`、`reach_all` | **RS$`_\lambda`$ と TOP$`_\lambda`$**：$`\lambda \le \Xi_\omega`$ のどのやり直しの添字でも $`\mathrm{lh}(\rho_\lambda) = \delta_\lambda + c^*(\lambda)`$ | 引いたもの（41 個） |
| `blkXi` | **定理 BLK$`^\Xi`$**：(i) 右端が $`\upsilon_{\Xi_\omega+\omega^2}`$ より下の $`\lt_2`$ の組はちょうど $`(\upsilon_{\mu+\omega j}, \upsilon_{\mu+\omega j+1})`$。(ii) $`\lambda \le \Xi_\omega`$ では、$`\rho_\lambda`$ より下のどの点もそれ以上の点に $`\le_1`$ でなく、$`\rho_\lambda`$ は $`\lt_2`$ の後の点を持たず、その届く先は $`\delta_\lambda + c^*(\lambda)`$。(iii) 上限より下で $`\upsilon`$ の点でないどの点も $`R_1^+`$ の $`\le_1`$ を持つ | 引いたもの（41 個） |
| `blkPhi`、`blkV` | $`\Phi_1`$ より下と $`V_\omega(1)`$ より下の **定理 BLK$`^O`$**。OFF-V の閉じた形つき：ずれは段 0 で $`c(\lambda)`$、$`\lambda = V_n(\alpha)`$ で $`\rho\cdot n + \mathrm{logend}(\alpha)`$ | 引いたもの（41 個） |
| `reach_w3`、`reach_ww`、`reach_Xi`、`reach_XiW`、`reach_XiA`、`reach_Phi1`、`reach_Vn` | 届く先：$`\omega^3`$ で $`\delta + 2`$、$`\omega^\omega`$ で $`\delta + \omega`$、$`\Xi_n`$ で $`\delta + \Xi_n`$、$`\Xi_\omega`$ で $`\delta + \Xi_\omega + 1`$、$`\Xi_\alpha`$（$`\alpha \lt \Phi_1`$）で $`\delta + \Xi_\alpha + \mathrm{logend}(\alpha)`$、$`\Phi_1`$ で $`\delta + \Phi_1\cdot 2`$、$`V_n(\alpha)`$ で $`\delta + V_n(\alpha)\cdot n + \mathrm{logend}(\alpha)`$ | 引いたもの（41 個） |
| `core_Xi`、`core_Phi`、`core_V` | **CORE-C**：$`[0, \upsilon_{\Xi_\omega+\omega^2})`$、$`[0, \Phi_1)`$、$`[0, V_\omega(1))`$ は $`\mathrm{Core}(R_2^C)`$ に入る（FRAG 無し） | 引いたもの（35 個）+ Thm 14.14 |

監査は 76 個の定理の公理を印字した。あわせて 44 個の引いた公理のうち 42 個を使う（`le1R_limit` と `C09_thm14_10` は使わない）。どのモジュールも単独で、そして全部まとめて確かめ直し、
致命的な点も進行を止める点も見つけなかった。3 つの細かい点：(i) は **右** 端が上限より下の組についてのもの（論文の主張は左端で述べる。やり直しについては (ii) が残りを除く）。
(iii) は $`\upsilon`$ の点でない点を覆い、やり直しでない $`\upsilon`$ の点は覆わない。(ii) は `IsReach`（$`\rho \le_1 \gamma`$ となる最大の $`\gamma`$）で述べ、区間の形
$`\{\gamma : \rho \le_1 \gamma\} = [\rho, \delta + c^*]`$ は公理を使わない Basic の `le1_of_le_of_le1` から出る（段階 5 からは定理 `reach_interval` もある）。論文の再帰的なずれ $`O`$ は形式化していない：Lean は $`V_\omega(1)`$ より下で閉じた形を
直接証明する。ずれの項は $`m`$ が有限の $`x\cdot m + k`$ なので、[W07a] L.4.2 と [W07b] Thm 2.2 は要らない。だからこの段階は、ずれ $`\rho\cdot\omega`$ が項 $`\omega^{x+1}`$ を要する $`V_\omega(1)`$ で止まる。

**段階 5。** ここで $`V_\gamma`$ はどの順序数 $`\gamma`$ でも $`\upsilon`$ の上の Veblen の階層（`VG`。Mathlib の `veblenWith` で作る。段階 4 の $`V_n`$ と $`V_\omega(1)`$ と一致する）。Γ の点とは、
すべての $`\gamma \lt \lambda`$ で $`V_\gamma(\lambda) = \lambda`$ となる $`\lambda \gt 0`$。$`\Lambda_\Gamma`$ は最小の Γ の点（[REACHES-ja.md](REACHES-ja.md) §1 の $`\Lambda_\Gamma`$）。$`G_\Gamma`$ は $`\{0\}`$ と Γ の点を並べ、
$`\Phi_\Gamma`$ は $`G_\Gamma(\alpha) = \alpha`$ となる最小の $`\alpha \ge 1`$。

| 定理 | 主張 | 公理 |
|---|---|---|
| `fragX` | FRAG。そして $`F \cap D_1`$ の上では写像はただ 1 つの基の取りかえ $`\pi`$（かその逆か恒等写像） | 引いたもの（27 個） |
| `pi_tq` | **補題 EXACT**：$`\gamma, e \lt s`$ で $`\pi(r\cdot\gamma+e) = s\cdot\gamma+e`$、$`\pi(r\cdot r+e) = s\cdot s+e`$ | 引いたもの（11 個） |
| `rs_rstG` | 項 $`x\cdot\gamma+e`$ と $`x\cdot x+e`$ についての **やり直しを行き先とする補題 RS** | 引いたもの（45 個） |
| `RstK.wit_pow`、`RstK.wit_mul`、`RstK.wit_sq` | **補題 IMG**：$`f(\rho)`$ が $`\upsilon`$ の点の覆う写し $`f`$ で $`f(\omega^{\rho+\gamma}) \ge \omega^{f(\rho)+\gamma}`$、$`f(\rho\cdot\gamma) \ge f(\rho)\cdot\gamma`$、$`f(\rho\cdot\rho) \ge f(\rho)^2`$ | 引いたもの（35 個） |
| `RstK.top_tq` | これらの項についての **補題 TOP$`^O`$**（FRAG 無し） | 引いたもの（36 個） |
| `blkG` | **$`\Lambda_\Gamma`$ までの定理 BLK$`^O`$**：$`\lambda \le \Lambda_\Gamma`$ のどのやり直しの添字でも BLK$`^\Xi`$ の (i)–(iii)（右端は $`\upsilon_{\Lambda_\Gamma+\omega^2}`$ より下）。ずれは段 0 で $`c(\lambda)`$、$`\lambda = V_\gamma(\alpha)`$ で $`\rho\cdot\gamma + \mathrm{logend}(\alpha)`$、$`\Lambda_\Gamma`$ で $`\rho\cdot\rho`$ | 引いたもの（46 個） |
| `blkG2` | **$`\Phi_\Gamma`$ より下の定理 BLK$`^O`$**：同じことを、Γ の点 $`G_\Gamma(\alpha)`$ でのずれ $`\rho^2 + \mathrm{logend}(\alpha)`$ で | 引いたもの（46 個） |
| `reach_VG`、`reach_Vw1`、`reach_LamG`、`reach_GG`、`reach_GG2`、`reach_VG2` | 届く先：$`V_\gamma(\alpha)`$ で $`\delta + V_\gamma(\alpha)\cdot\gamma + \mathrm{logend}(\alpha)`$、$`V_\omega(1)`$ で $`\delta + V_\omega(1)\cdot\omega`$、$`\Lambda_\Gamma`$ で $`\delta + \Lambda_\Gamma^2`$、$`G_\Gamma(\alpha)`$ で $`\delta + G_\Gamma(\alpha)^2 + \mathrm{logend}(\alpha)`$ | 引いたもの（46 個） |
| `coreG2`（と `coreG`） | **CORE-C**：$`[0, \Phi_\Gamma) \subseteq \mathrm{Core}(R_2^C)`$（FRAG 無し。`coreG` の範囲を含む） | 引いたもの（36 個）+ Thm 14.14 |
| `LamG_lt_PhiG`、`Vw_lt_LamG` | $`V_\omega(1) \lt \Lambda_\Gamma \lt \Phi_\Gamma \lt \Omega_1`$ | 引いたもの（14 個） |
| `reach_interval` | 届く先 $`r`$ の区間の形 $`\{\gamma : \rho \le_1 \gamma\} = [\rho, r]`$ | 無し |

監査はこの段階の 160 個の定理すべての公理を印字した。あわせて 49 個の引いた公理のうち 47 個を使う（`le1R_limit` と `C09_thm14_10` は使わない）。どのモジュールも単独で、そして全部まとめて
確かめ直し、終わりに足した偽の主張は失敗した。致命的な点も進行を止める点も見つけなかった。細かい点はこのページに書いた：公理の数 (m1)、Thm 2.2 を主張から引くこと (m2)、
$`\Omega_1 = \omega_1`$ (m3)、CORE-C の範囲は 1 つ (m5)。$`\Phi_\Gamma`$ そのもので見込まれるずれ $`\rho^2 + \rho`$ は紙の上だけで、Lean の結果ではない (m4)。RSX、OffPhi、OffV、BlkX の説明の行は
今は段階 4 の監査の n1–n3 が求めたとおりに書いてある。コードは変わらない。

**段階 6。** 新しい公理は無い。ここで項（`OT`）は定数、$`\omega^{x+t}`$、和から作る。定数より上の $`\varepsilon`$ 数 $`x`$ では、これらは $`x`$ に相対的なカントール標準形のすべて。
再帰的なずれ $`O(\lambda)`$ は、1 と、$`\lambda`$ より下で共終に実現される項 $`t`$ についての $`t(\rho_\lambda)+1`$ の上限。ここで $`t`$ が $`\lambda`$ より下で共終に実現されるとは、どの $`\nu \lt \lambda`$ でも、ある
やり直しの添字 $`\mu \in (\nu, \lambda)`$ で $`t(\rho_\mu) \le O(\mu)`$ となること。$`\Lambda_\varepsilon`$（`LamE`）は、$`\lambda`$ より下で共終なやり直しの添字 $`\mu`$ で $`\varepsilon_{\rho_\mu+1} \le O(\mu)`$ となる
最小のやり直しの添字 $`\lambda`$（無ければ $`\Omega_1`$）。$`\nu_C`$（`nuC`）は標準でない $`\lt_2`$ の組の最小の右端。標準の組とは、$`\mu = 0`$ かやり直しの添字として
$`(\upsilon_{\mu+\omega\cdot(j+1)}, \upsilon_{\mu+\omega\cdot(j+1)+1})`$。$`T_C`$（`TnestC`）は、$`x \lt_2 y`$ と $`x' \lt_2 y'`$ で $`x \lt x' \lt y' \lt y`$ となる最小の頂上 $`y`$（無ければ $`\Omega_1`$）。

| 定理 | 主張 | 公理 |
|---|---|---|
| `pi_ev` | どの項でも **補題 EXACT**：$`r`$ から $`s`$ への基の取りかえ $`\pi`$ について $`t(r) \in T^r[s]`$、$`\pi(t(r)) = t(s)`$ | 引いたもの（12 個） |
| `uni_le`、`uni_lt`、`uni_eq` | **一様な比べ方**：$`t(r) \le u(r) \iff t(s) \le u(s)`$。$`\lt`$ と $`=`$ でも同じ | 引いたもの（12 個） |
| `rep` | どの $`z \lt \varepsilon_{r+1}`$ も、定数が $`r`$ より下のある項 $`t`$ で $`t(r)`$ | 無し |
| `RstK.img_val`、`RstK.top_pkg` | $`\varepsilon_{\rho+1}`$ より下のどの値でも **補題 IMG**。**補題 TOP** | 引いたもの（39 個）、（35 個） |
| `rs_rstT` | どの項でもやり直しを行き先とする **補題 RS$`^O`$** | 引いたもの（45 個） |
| `Orec_eq`、`Orec_le_eN`、`Orec_succ`、`topIn_Orec` | $`O`$ の不動点の式。$`O(\lambda) \le \varepsilon_{\rho_\lambda+1}`$。後続のやり直しの添字で $`O = 1`$。$`O`$ についての TOP の入力（仮定せず証明） | 引いたもの（1 個）、（39 個） |
| `blkO` | **$`\Lambda_\varepsilon`$ までの定理 BLK$`^O`$**：$`B \lt \Omega_1`$ で $`B \le \Lambda_\varepsilon`$ のどのやり直しの添字 $`B`$ でも BLK$`^O`$ の (i)–(iii) | 引いたもの（46 個） |
| `reach_Orec` | $`\lambda \lt \Lambda_\varepsilon`$ のどのやり直しの添字でも $`\mathrm{lh}(\rho_\lambda) = \delta_\lambda + O(\lambda)`$ | 引いたもの（46 個） |
| `coreO` | **CORE-C**：同じ $`B`$ で $`[0, \upsilon_B) \subseteq \mathrm{Core}(R_2^C)`$（FRAG 無し） | 引いたもの（41 個） |
| `Orec_eq_offG2`、`PhiG_lt_LamE`、`Orec_PhiG`、`reach_PhiG` | $`\Phi_\Gamma`$ より下で $`O`$ は閉じた形と等しい。$`\Phi_\Gamma \lt \Lambda_\varepsilon`$。$`O(\Phi_\Gamma) = \Phi_\Gamma^2 + \Phi_\Gamma`$。$`\mathrm{lh}(\Phi_\Gamma) = \delta + \Phi_\Gamma^2 + \Phi_\Gamma`$ | 引いたもの（46 個） |
| `blkPhi1`、`corePhi1` | $`\upsilon_{\Phi_\Gamma+\omega^2}`$ より下の BLK$`^O`$ と CORE-C | 引いたもの（46 個）、（46 個）+ Thm 14.14 |
| `skelPlusC` | **$`[0, \nu_C)`$ での $`R_2^C`$ の SKEL⁺**：右端が $`\nu_C`$ より下のどの $`\lt_2`$ の組も標準で、そのような標準の組はどれも $`\lt_2`$ の組。どの点もやり直しかブロックの中にあり、$`\nu_C`$ より下のブロックの中では $`R_1^+`$ の $`\le_1`$。やり直しはその最初のブロックのどの点にも $`\le_1`$。やり直しの $`\lt_1`$ の前の点はやり直し | 引いたもの（32 個） |
| `capTC`、`nuC_le_TnestC` | **CAP**：$`T_C \lt \Omega_1`$ が実現されれば、$`T_C`$ 以下のどの $`\alpha`$ も $`T_C`$ より上の点に $`\le_1`$ でない。$`\nu_C \le T_C`$ | 引いたもの（16 個） |
| `ups_le_nuC`、`PhiG_lt_nuC` | $`B \lt \Omega_1`$ で $`B \le \Lambda_\varepsilon`$ のどのやり直しの添字でも $`\upsilon_B \le \nu_C`$。$`\Phi_\Gamma \lt \nu_C`$ | 引いたもの（46 個） |

`skelPlusC` の証明はずれも届く先の値も使わない：ちょうどの届く先のかわりに、$`\le_1`$ と $`\le_2`$ を前向きにだけ保つ被覆と、ある点より下で終わる届く先の上の上界 $`\sigma_0`$（`sigma0`、公理
無し）を 1 つ使う。CitedW の公理は使わない。監査は 8 個のモジュールを自分でまとめ、235 個の定理の定数すべての公理を調べる道具を走らせた：あわせて 49 個の引いた公理のうち 47 個を使い（段階 5 と
同じ）、どれも Cited\* のファイルで宣言されている。`sorry` と局所の公理を入れた対照はその道具が見つけた。致命的な点も進行を止める点も見つけなかった。細かい点：(n1) Lean の $`O`$ は
[REACHES-ja.md](REACHES-ja.md) §1 の $`O`$ と害の無い 3 点で違う：Lean は集合に 1 を足す（後続のやり直しの添字で文書は空集合の上限を与えるが、ずれは 1）。Lean には項 $`\varepsilon_{x+1}`$ が無いので、
その $`O`$ は $`\varepsilon_{\rho+1}`$ 以下で、文書と違うのは $`\Lambda_\varepsilon`$ からだけで、そこはどの定理も使わない。Lean は $`\omega^{x+t}`$ だけを使い、それで $`\varepsilon_{x+1}`$ より下の文書の項は
すべて出る。(n2) $`\Lambda_\varepsilon \lt \Omega_1`$ は Lean に無い（$`\Lambda_\varepsilon \le \Omega_1`$ だけ。論文は真の不等号を証明する）ので、Lean の範囲は「$`B \lt \Omega_1`$ で $`B \le \Lambda_\varepsilon`$」。
(n3) `reach_Orec` には余計な仮定 $`\lambda \lt \Omega_1`$ がある。(n4) [W07b] Thm 2.2 は段階 5 と同じく主張だけを引く。(n5) サーバが import をためているので確かめは数秒で終わる。CitedW と OffG2 の
説明の行は今は段階 5 の監査の m2–m5 が求めたとおりに書いてある。コードは変わらない。

**段階 7。** 新しい公理は 2 個（§2.6）。項の集合 $`S`$ の上のずれは、`OT` のかわりに $`S`$ を使って段階 6 と同じく定める。使う集合は 3 つ：`OT`（段階 6）、
[REACHES-ja.md](REACHES-ja.md) §1 の項の集合（`OT` と項 $`\varepsilon_{x+1}`$。ずれ `OrecD`）、項 $`\varepsilon_{x+1}+t`$ を足した `OT`（ずれ `OrecE`）。$`\Lambda_{\varepsilon+1}`$（`LamE1`）と
$`\Lambda_{\varepsilon\cdot 2}`$（`LamE2`）は、その下で $`\varepsilon_{x+1}+1`$、$`\varepsilon_{x+1}\cdot 2`$ がそれぞれ `OrecE` で共終に実現される最小のやり直しの添字（無ければ $`\Omega_1`$）。$`U_2`$ は
$`u \le_1 \nu_C`$ を満たす $`u \le \nu_C`$ の集合で、$`\rho_L`$ は標準でない最初の組の左端。

| 定理 | 主張 | 公理 |
|---|---|---|
| `LamE_lt_Om1`、`blkO_LamE`、`coreO_LamE` | $`\Lambda_\varepsilon \lt \Omega_1`$。$`B = \Lambda_\varepsilon`$ での BLK$`^O`$ と CORE-C | 引いたもの + Cor 15.15 |
| `pi_eN`、`pi_eNt` | $`\varepsilon_{x+1}`$ と $`\varepsilon_{x+1}+t`$ の **補題 EXACT**（[W07b] Thm 2.2 の後の注意から：$`\alpha \gt 0`$ が $`\varepsilon`$ 数であるのは $`\alpha \le_1 \alpha\cdot 2`$ のとき、そのときだけ） | 引いたもの |
| `ImgPkg.add`、`RstK.pkg_eNt`、`RstK.pkg_eN2`、`rs_rstF`、`rs_rstE` | $`\varepsilon_{x+1}+t`$ と $`\varepsilon_{x+1}\cdot 2`$ の **補題 IMG**。どの行き先の項でもの **補題 RS** | 引いたもの |
| `OrecE_eq_Orec`、`OrecE_LamE` | `OrecE` は $`\Lambda_\varepsilon`$ より下で段階 6 の $`O`$ と等しい。$`O(\Lambda_\varepsilon) = \varepsilon_{\rho+1}+1`$ | 引いたもの |
| `LamE_lt_LamE1`、`LamE1_lt_LamE2`、`LamE2_lt_Om1` | $`\Lambda_\varepsilon \lt \Lambda_{\varepsilon+1} \lt \Lambda_{\varepsilon\cdot 2} \lt \Omega_1`$ | 引いたもの + Cor 15.15 |
| `blkE`、`reach_OrecE`、`coreE`、`blkE_LamE2` | **$`\Lambda_{\varepsilon\cdot 2}`$ までの定理 BLK$`^O`$**：$`B \le \Lambda_{\varepsilon\cdot 2}`$ のどのやり直しの添字でも (i)–(iii)、$`\mathrm{lh}(\rho_\lambda) = \delta_\lambda + O(\lambda)`$ と CORE-C つき | 引いたもの + Cor 15.15 |
| `reach_LamE` | $`\mathrm{lh}(\rho_{\Lambda_\varepsilon}) = \delta + \varepsilon_{\rho+1} + 1`$ | 引いたもの |
| `OrecD_eq_OrecE`、`OrecE_LamE1`、`reach_LamE1` | [REACHES-ja.md](REACHES-ja.md) §1 の $`O`$ は $`\Lambda_{\varepsilon+1}`$ より下で届く先を与える。$`\Lambda_{\varepsilon+1}`$ では届く先は $`\delta + \varepsilon_{\rho+1} + 2`$ 以上で、その $`O`$ より大きい | 引いたもの |
| `TnestC_lt_Om1`、`cap_TC`、`TC_lt_core`、`LamE2_le_nuC` | $`T_C \lt \Omega_1`$。仮定無しの $`T_C`$ での CAP。$`[0, T_C] \subseteq \mathrm{Core}(R_2^C)`$。$`\Lambda_{\varepsilon\cdot 2} \le \upsilon_{\Lambda_{\varepsilon\cdot 2}} \le \nu_C`$ | 引いたもの + 新しい 2 個 |
| `nuC_eq_TnestC`、`pairs_cof_nuC` | **$`R_2^C`$ での定理 NU-CT**：$`\nu_C = T_C`$。標準でない最初の組は $`(\rho_L, \nu_C)`$ で $`\rho_L`$ はやり直し、$`\lt_2`$ の組は $`\nu_C`$ より下で共終 | 引いたもの（新しい公理無し） |
| `reach_U2`、`left_unique`、`no_pair_U2` | **段 2 での LIFT-0** の組と届く先の項：$`U_2`$ のどの元も届く先は $`\nu_C`$。$`\rho_L`$ は $`\nu_C`$ のただ 1 つの $`\lt_2`$ の前の点で、$`U_2`$ に端を持つただ 1 つの $`\lt_2`$ の関係 | 引いたもの + 新しい 2 個 |
| `oC2`、`level2` | **段 2 での定理 O$`^C`$**：$`\rho_L`$ の $`\lt_1`$ の前の点の順序型は $`\omega`$ | 引いたもの + 新しい 2 個 |

監査は各モジュールを単独でとまとめて走らせ直し、97 個の定理（93 個と simp 補題 4 個）すべての公理を書き出した：51 個の引いた公理のうち 50 個（`le1R_limit` 以外）、`sorry` 無し。
致命的な点も進行を止める点も無い。細かい点：CitedCore の説明の行に、Carlson の §15 が有限の言語を仮定することを書いた (m1)。「6 個のファイルに 51 個の公理」(m2)。LIFT-0 の形の項
（$`U_2`$ は $`\rho_L`$ の $`\lt_1`$ の前の点と $`\rho_L`$ と $`\nu_C`$ からなる）は Lean の主張でない (m3)。$`\nu_C`$ には記法による上界が無く、$`\nu_C \lt \Omega_1`$ だけ (m4)。ORec の説明の行のうち、その $`O`$ が
論文のものと違う所についての文は紙の上の主張と書いた (m5)。[REACHES-ja.md](REACHES-ja.md) §1 は今はその $`O`$ が届く先でなくなる所を書く (m6)。定理の数 (m7)。ORec の説明の行には段階 6 の
監査の n1 と n3 も書いた。コードは変わらない。

**段階 8。** 新しい公理は 1 つ（§2.7）。$`\varepsilon = \varepsilon_{\rho+1}`$（そのやり直しでの値）。ずれ `OrecM` は `OT` と項 $`\varepsilon_{x+1}\cdot(m+1)+t`$ の上のずれで、
$`\Lambda_{\varepsilon\cdot\omega}`$（`LamEw`）は、その下でどの $`j \lt \omega`$ でも $`\varepsilon_{x+1}\cdot j`$ が共終に実現される最小のやり直しの添字（無ければ $`\Omega_1`$）。$`k`$ 重の入れ子（`NestSeq`）は
$`a_i \le_2 b_i`$ となる $`a_0 \lt \dots \lt a_{k-1} \lt b_{k-1} \lt \dots \lt b_0`$ で、$`T_k`$（`Tk`）はその頂上 $`b_0`$ の最小のもの（無ければ $`\Omega_1`$）、$`x = a_0`$、$`U = \{u \le T_k : u \le_1 T_k\}`$。
リポジトリでは BlkGen の 9 個の名前に接尾辞 `Gen` をつけた（`RsInGen`、`OffSpecGen`、`good_allGen`、`good_BGen`、`rstGen`、`rs_allGen`、`reach_allGen`、`blk_genGen`、`core_genGen`）。BlkG に同じ
名前があるため。監査は接尾辞の無い名前で読んだ。

| 定理 | 主張 | 公理 |
|---|---|---|
| `nuC_restart`、`nuC_reach`、`level2_restart` | $`\nu_C`$ はやり直し $`\rho_\xi`$。$`\mathrm{lh}(\rho_L) = \nu_C`$ | 引いたもの (38) |
| `U2_shape`、`U2_gap` | $`U_2 = \mathrm{Pred}_1(\rho_L) \cup \{\rho_L, \nu_C\}`$（段階 7 の監査の m3） | 引いたもの (5) |
| `pi_eNm`、`pi_eMt`、`RstK.pkg_eNm`、`RstK.pkg_eMt`、`rs_rstM` | $`\varepsilon_{x+1}\cdot n + t`$ の **補題 EXACT**、IMG、RS | 引いたもの |
| `blk_genGen`、`core_genGen`、`left_ge_of_spec` | 自分の RS を持つどの項の関数でもの BLK$`^O`$ と CORE-C。$`\rho_L \ge \upsilon_B`$ | 引いたもの |
| `OrecM_eq_OrecE`、`OrecM_LamE2`、`OrecE_lt_OrecM_LamE2` | `OrecM` は $`\Lambda_{\varepsilon\cdot 2}`$ より下で段階 7 のずれと等しい。$`O(\Lambda_{\varepsilon\cdot 2}) = \varepsilon\cdot 2+1`$ で、そこで段階 7 のずれは届く先でなくなる | 引いたもの |
| `blkM`、`coreM`、`reach_OrecM`、`LamEw_lt_Om1`、`OrecM_LamEw` | $`\mathrm{lh}(\rho_\lambda) = \delta_\lambda + O(\lambda)`$ と CORE-C つきの **$`\Lambda_{\varepsilon\cdot\omega}`$ までの定理 BLK$`^O`$**。$`\Lambda_{\varepsilon\cdot\omega} \lt \Omega_1`$。$`O(\Lambda_{\varepsilon\cdot\omega}) = \varepsilon\cdot\omega`$ | 引いたもの + Cor 15.15 |
| `lam_chain`、`lam_values`、`lam_reaches` | $`\Lambda_\varepsilon \lt \Lambda_{\varepsilon+1} \lt \Lambda_{\varepsilon\cdot 2} \lt \Lambda_{\varepsilon\cdot\omega} \lt \Omega_1`$。そこでのずれ $`\varepsilon+1`$、$`\varepsilon+2`$、$`\varepsilon\cdot 2+1`$、$`\varepsilon\cdot\omega`$ | 引いたもの + Cor 15.15 |
| `left_ge_LamEw`、`nuC_bound` | $`\upsilon_{\Lambda_{\varepsilon\cdot\omega}} \le \rho_L \lt \nu_C \lt \Omega_1`$ | 引いたもの + 段階 7 の 2 個 |
| `nest_up`、`Tk_lt_Om1`、`cap_Tk`、`Tk_core` | 与えられた $`k`$ 重の入れ子について：NEST-UP。$`T_k \lt \Omega_1`$。$`T_k`$ での CAP。$`[0, T_k] \subseteq \mathrm{Core}(R_2^C)`$ | Carlson 2009（3 個以下） |
| `succ_x`、`pred_T`、`noLeft_below`、`noRight_U`、`gap_empty`、`U_shape`、`reach_U`、`nests_below`、`Tk_lt_mem` | **段 $`k`$ での LIFT-0**：組、形、届く先、隙間の項と $`T_{k-1} \lt s_k`$ | Carlson 2009（3 個以下） |
| `oC`、`Tk_lt_succ`、`Tk_two` | **段 $`k`$ での定理 O$`^C`$**。$`T_k \lt T_{k+1}`$。$`T_2 = \nu_C`$ | Carlson 2009 (3)。`Tk_two` は引いたもの (35) |
| `liftK`、`Tk_lt_Om1_all`、`Tk_strictMono` | `C09_nestk` で：どの段でもの LIFT-0 と O$`^C`$。$`T_1 \lt T_2 \lt \dots \lt \Omega_1`$ | Carlson 2009 (4) |

監査は 8 個のモジュールのまとめを作り直して走らせ（緑、警告無し、`sorry` 無し）、116 個の定理すべての公理を書き出した：52 個の引いた公理のうち 51 個で、どれも Cited\* ファイルにある。
致命的な点も進行を止める点も無い。細かい点：`liftK_two` は `C09_nestk` を使わない (n1)。`C09_nest` は `C09_nestk` の $`k = 2`$ の場合 (n2、今は LiftK の説明の行に書いた)。LiftK の説明の行
「$`x_k = \upsilon^k_\omega`$、$`T_k = \upsilon^k_{\omega+1}`$」はこのページ群の記号で、Lean の命題ではない (n3、今はそこに書いた)。$`\Lambda_{\varepsilon+1}`$、$`\Lambda_{\varepsilon\cdot 2}`$、$`\Lambda_{\varepsilon\cdot\omega}`$ の
InaccPsi の名前は紙の上で導いただけで、予想のまま (n4)。

**段階 9。** 新しい公理は無く、`C09_nest` は今は定理（§2.6）。$`\varepsilon = \varepsilon_{\rho+1}`$（問題のやり直し $`\rho`$ での値）で、項の中の $`x`$ は $`\rho`$ を表す。`LamQ`、`LamX`、`LamY` は
$`\Lambda_{\varepsilon\cdot x}`$、$`\Lambda_{\varepsilon^2}`$、$`\Lambda_{\varepsilon_{x+2}}`$：ずれがそれぞれ $`\varepsilon\cdot\rho`$、$`\varepsilon\cdot\varepsilon`$、$`\varepsilon_{\rho+2}`$ になる最小のやり直しの添字（どれも Lean で
定めた順序数。InaccPsi の名前は予想）。`TkA ξ k` は $`T_k(\xi)`$、$`\xi`$ より上の $`k`$ 重の入れ子の最小の上端。数は使う引いた公理の数。

| 定理 | 主張 | 公理 |
|---|---|---|
| `C09_nest` | もとの公理を `C09_nestk` 2 から | 1 |
| `pi_eAtom`、`pi_eAtomT`、`pi_eYt`、`eN_TB_of_ge` | 原子 $`\omega^{\varepsilon+\beta}`$ と $`[\varepsilon, \varepsilon_{\rho+2})`$ のどの値でもの **補題 EXACT**。$`\varepsilon \in T^\rho[\sigma]`$ は値から下りて得る | 引いたもの（30 以下） |
| `RstK.pkg_atom`、`RstK.imgA`、`RstK.imgY`、`RstK.pkg_eNN` | 原子、$`\varepsilon_{\rho+2}`$ より下のどの値、$`\varepsilon_{x+2}`$ の **補題 IMG** | 引いたもの（42 以下） |
| `eNN_lt_ups` | $`\varepsilon_{b+2}`$ は $`b`$ より上のどの $`\upsilon`$ 点よりも下 | 引いたもの (14) |
| `blkQ`、`blkOX`、`blkOY`、`coreQ`、`coreOX`、`coreOY` | $`\Lambda_{\varepsilon\cdot x}`$、$`\Lambda_{\varepsilon^2}`$、$`\Lambda_{\varepsilon_{x+2}}`$ までのどのやり直しの添字でも **定理 BLK$`^O`$** と CORE-C | 引いたもの (46、47) |
| `reach_LamEw`、`reach_LamQ`、`reach_LamX`、`reach_LamY`、`blk_LamEw`、`blk_LamY`、`core_LamY` | 4 つの添字で $`\mathrm{lh}(\rho_\Lambda) = \delta + \varepsilon\cdot\omega`$、$`\delta + \varepsilon\cdot\rho`$、$`\delta + \varepsilon\cdot\varepsilon`$、$`\delta + \varepsilon_{\rho+2}`$。$`\Lambda_{\varepsilon\cdot\omega}`$ と $`\Lambda_{\varepsilon_{x+2}}`$ そのものでの BLK$`^O`$ | 引いたもの + Cor 15.15 (48) |
| `LamEw_lt_LamQ`、`LamQ_lt_LamX`、`LamX_lt_LamY`、`LamY_lt_Om1` | $`\Lambda_{\varepsilon\cdot\omega} \lt \Lambda_{\varepsilon\cdot x} \lt \Lambda_{\varepsilon^2} \lt \Lambda_{\varepsilon_{x+2}} \lt \Omega_1`$ | 引いたもの + Cor 15.15 (48) |
| `left_ge_LamY_ww`、`nuC_boundY` | $`\Lambda_{\varepsilon_{x+2}} + \omega^2 \le L`$。$`\upsilon_{\Lambda_{\varepsilon_{x+2}}} \le \rho_L \lt \nu_C \lt \Omega_1`$ | 引いたもの (48、50) |
| `lh_closed`、`gap_lh`、`same_way`、`le2_cross`、`sK_spec`、`liftK_rest` | **LIFT-0 の残り**：$`[0, s_k)`$ は届く先について閉じている。$`U_k`$ の隣り合う要素の間での届く先。$`u \in U_k`$ より下の点は $`[u, T_k]`$ のすべてと同じ関係。$`s_k`$ がある | 無し、または Carlson 2009 (3) |
| `TkA_zero`、`capA`、`U_shapeA`、`reach_UA`、`pred_TA`、`oCA`、`TkA_le_Tk`、`sh_block` | $`\xi`$ より上の **定理 SH のブロックの形**：CAP、$`U`$、届く先、隙間、O$`^C`$。$`\xi \lt T_j`$ なら $`[0, T_{m+1}(\xi)] \subseteq \mathrm{Core}(R_2^C)`$ | Carlson 2009（4 以下） |

監査はまとめを作り直し（同じバイト列）、走らせ（緑、警告無し、`sorry` 無し）、263 個の定理すべての公理を書き出した：51 個の引いた公理のうち 50 個で、どれも Cited\* ファイルにある。
致命的な点も進行を止める点も無い。細かい点：$`\upsilon_{\Lambda_{\varepsilon_{x+2}}+\omega^2} \le \rho_L`$ を述べる 1 つの定理は無く、`left_ge_LamY_ww` と $`\upsilon`$ の単調性から出る (m1)。このページ群は今は
6 つのファイルに 51 個の公理と書く (m2)。`C09_nest` は名前が引いた事実に見えるが定理 (m3)。記録ではライブラリをモジュールごとに作り、緑 (m4)。`sh_block` は「$`\lt_2`$ で前にある点が
ちょうど 1 つ」を $`\xi`$ より上の点の中でだけ証明するので、定理 SH の全部は未解決 (m5)。引いた事実 $`\vartheta^\tau(\Omega_1) = \varepsilon_{\tau+1}`$ をいつか足すなら、[W07a] Lemma 4.3 だけでなく
数え上げの性質が要る (m6)。Lean は、いちばん下の宇宙に到達不能基数の列があることを証明できない (m7)。記録では新しい名前をライブラリのどのモジュールとも照らし合わせ（ぶつかり無し）、
どの Cited\* ファイルも自由な変数を禁じて作った（緑。NestDef の import を外した見本は失敗する）。

`frag` の定義域 $`D_m`$ は $`D_{m-1}`$ の閉包の中のパラメタを許す。これは論文の証明（[RESTARTS-ja.md](RESTARTS-ja.md) §1）の定義域を含むので、Lean の定理のほうが強い。基はすべて可算で、
これらのページで使うのはその場合だけ。

## 4. まだ Lean に無いもの

この順に（[SHIFT13-ja.md](SHIFT13-ja.md) §2.6 を見よ）：

- $`\Lambda_{\varepsilon_{x+2}}`$ より先の BLK$`^O`$：項 $`\varepsilon_{x+2}\cdot n + s`$、そして $`\varepsilon_{x+n}`$、そして $`x`$ についてのヴェブレンの項。$`\varepsilon_{x+2}`$ の EXACT には、$`\varepsilon_{\rho+2}`$ しか
  $`T^\rho[\sigma]`$ にあると分かっていないときに $`\varepsilon_{\rho+1} \in T^\rho[\sigma]`$ が要る。引いた事実 $`\vartheta^\tau(\Omega_1) = \varepsilon_{\tau+1}`$ をその正確な場所つきで足せば閉じる。
- 点 $`\Lambda`$ の InaccPsi の名前（Lean にはまだ InaccPsi から $`\upsilon`$ へのつながりが無い。$`\Lambda_\varepsilon`$ より先の名前は紙の上で導いただけ）。
- ブロックの形より先の定理 SH（「$`\lt_2`$ で前にある点がちょうど 1 つ」を $`\xi`$ より下でも、段 $`k`$ の上端とやり直しが $`[0, T_\omega)`$ を埋めること、$`T_\omega = \sup_k T_k`$）。
- $`\nu_C`$ の値：記法による上界（目標 $`L(\omega+1)`$）。Lean にあるのは $`\upsilon_{\Lambda_{\varepsilon_{x+2}}} \le \rho_L \lt \nu_C \lt \Omega_1`$ だけ。$`\upsilon_1 \le \psi_{\Omega_1}(\Omega_\omega)`$ でさえ、
  $`T^\tau \cap \Omega_1`$ の順序型を $`\psi`$ で述べる引いた事実が要り、手もとの論文のどれもそれを定理として述べていない。
- $`R_2^S`$ の側は形式化していない。
