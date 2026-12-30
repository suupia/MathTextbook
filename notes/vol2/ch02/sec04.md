# 学習メモ：第2巻 第2章 2.4「テンソル積と双対加群」

## 疑問点・あとで確認したいこと
- 双線形写像 $M \times N \to P$ が「テンソル積からの線形写像」$\mathrm{Hom}_R(M \otimes_R N, P)$ と 1 対 1 に対応し、さらにカリー化で $\mathrm{Hom}_R(M, \mathrm{Hom}_R(N, P))$ とも同型になること（Tensor–Hom 随伴）。
- 有限次元ベクトル空間では二重双対評価 $\mathrm{ev} : V \to V^{**}$ が自然な（基底に依存しない）同型になる。

## 気づき・接続メモ
- テンソル積による係数拡大 $M \otimes_R S$ は、体拡大 $L \otimes_K K'$ や局所化 $S^{-1}M \cong S^{-1}R \otimes_R M$ を統一的に扱う。
- 第3巻ではテンソル代数・対称代数・外積代数（第4章）、$\mathrm{Tor}$ の定義（第6章）へ直接つながる。

## 演習ログ
- [ ] 演習 2.4.1：$\mathbb{Z}/2\mathbb{Z} \otimes_{\mathbb{Z}} \mathbb{Z}/3\mathbb{Z} = 0$ の証明
- [ ] 演習 2.4.2：有限次元ベクトル空間で $\mathrm{ev} : V \to V^{**}$ が単射ゆえ同型であることを示す
