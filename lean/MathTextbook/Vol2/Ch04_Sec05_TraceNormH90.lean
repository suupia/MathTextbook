import MathTextbook.Vol2.Ch04_Sec01_GaloisFT

/-
  MathTextbook — 第2巻 第4章 4.5「トレース・ノルム・正規底とヒルベルトの定理 90」
  トレースの線形性・ノルムの乗法性と、巡回拡大に対するヒルベルトの定理 90 の形式証明。
-/

namespace MathTextbook.Vol2.Ch04.TraceNormH90

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch04.GaloisFT

universe u

/-- 有限リストの和（トレース定義用）。 -/
def rsum {K : Type u} [CommRing K] : List K → K
  | [] => Ring.zero
  | x :: xs => Ring.add x (rsum xs)

/-- 有限リストの積（ノルム定義用）。 -/
def rprod {K : Type u} [CommRing K] : List K → K
  | [] => Ring.one
  | x :: xs => Ring.mul x (rprod xs)

private theorem rsum_add {K : Type u} [CommRing K] {α : Type u} :
    ∀ (l : List α) (f g : α → K),
      rsum (l.map fun x => Ring.add (f x) (g x)) = Ring.add (rsum (l.map f)) (rsum (l.map g))
  | [], _, _ => (Ring.zero_add _).symm
  | x :: xs, f, g => by
    simp only [List.map, rsum, rsum_add xs f g]
    calc Ring.add (Ring.add (f x) (g x)) (Ring.add (rsum (xs.map f)) (rsum (xs.map g)))
        = Ring.add (f x) (Ring.add (Ring.add (g x) (rsum (xs.map f))) (rsum (xs.map g))) := by
          rw [Ring.add_assoc, ← Ring.add_assoc (g x)]
      _ = Ring.add (f x) (Ring.add (Ring.add (rsum (xs.map f)) (g x)) (rsum (xs.map g))) := by
          rw [Ring.add_comm (g x)]
      _ = _ := by rw [Ring.add_assoc (rsum (xs.map f)), ← Ring.add_assoc]

private theorem rprod_mul {K : Type u} [CommRing K] {α : Type u} :
    ∀ (l : List α) (f g : α → K),
      rprod (l.map fun x => Ring.mul (f x) (g x)) = Ring.mul (rprod (l.map f)) (rprod (l.map g))
  | [], _, _ => (Ring.one_mul _).symm
  | x :: xs, f, g => by
    simp only [List.map, rprod, rprod_mul xs f g]
    calc Ring.mul (Ring.mul (f x) (g x)) (Ring.mul (rprod (xs.map f)) (rprod (xs.map g)))
        = Ring.mul (f x) (Ring.mul (Ring.mul (g x) (rprod (xs.map f))) (rprod (xs.map g))) := by
          rw [Ring.mul_assoc, ← Ring.mul_assoc (g x)]
      _ = Ring.mul (f x) (Ring.mul (Ring.mul (rprod (xs.map f)) (g x)) (rprod (xs.map g))) := by
          rw [CommRing.mul_comm (g x)]
      _ = _ := by rw [Ring.mul_assoc (rprod (xs.map f)), ← Ring.mul_assoc]

-- =========================================================================
-- 4.5.1 トレースの加法性とノルムの乗法性
-- =========================================================================

-- @begin:v2-c04-s05-prop-trace-norm
/-- トレース `Tr(x) = ∑_{σ ∈ G} σ(x)` とノルム `N(x) = ∏_{σ ∈ G} σ(x)`。 -/
def traceOf {K L : Type u} [Field K] [Field L] {inc : K → L}
    (G : List (FieldAut K L inc)) (x : L) : L :=
  rsum (G.map fun σ => σ.toFun x)

def normOf {K L : Type u} [Field K] [Field L] {inc : K → L}
    (G : List (FieldAut K L inc)) (x : L) : L :=
  rprod (G.map fun σ => σ.toFun x)

theorem prop_trace_add_norm_mul {K L : Type u} [Field K] [Field L] {inc : K → L}
    (G : List (FieldAut K L inc)) (a b : L) :
    traceOf G (Ring.add a b) = Ring.add (traceOf G a) (traceOf G b) ∧
    normOf G (Ring.mul a b) = Ring.mul (normOf G a) (normOf G b) := by
  constructor
  · simp only [traceOf]
    have h : G.map (fun σ => σ.toFun (Ring.add a b))
        = G.map (fun σ => Ring.add (σ.toFun a) (σ.toFun b)) := by
      congr; funext σ; exact σ.map_add a b
    rw [h]
    exact rsum_add G (fun σ => σ.toFun a) (fun σ => σ.toFun b)
  · simp only [normOf]
    have h : G.map (fun σ => σ.toFun (Ring.mul a b))
        = G.map (fun σ => Ring.mul (σ.toFun a) (σ.toFun b)) := by
      congr; funext σ; exact σ.map_mul a b
    rw [h]
    exact rprod_mul G (fun σ => σ.toFun a) (fun σ => σ.toFun b)
-- @end:v2-c04-s05-prop-trace-norm

-- =========================================================================
-- 4.5.2 ヒルベルトの定理 90（巡回拡大におけるコサイクルの解消）
-- =========================================================================

-- @begin:v2-c04-s05-thm-hilbert90
/-- 巡回拡大（次数 2：`σ² = id`, `N(α) = α · σ(α) = 1`）におけるヒルベルトの定理 90：
    `β = γ + α · σ(γ)` とおくと、厳密に `α · σ(β) = β`（ゆえに `β ≠ 0` のとき `α = β / σ(β)`）。 -/
theorem thm_hilbert90_deg2 {K L : Type u} [Field K] [Field L] {inc : K → L}
    (σ : FieldAut K L inc) (hσ2 : ∀ x, σ.toFun (σ.toFun x) = x)
    (α γ : L) (hnorm : Ring.mul α (σ.toFun α) = Ring.one) :
    let β := Ring.add γ (Ring.mul α (σ.toFun γ))
    Ring.mul α (σ.toFun β) = β := by
  dsimp only
  rw [σ.map_add, σ.map_mul, hσ2, Ring.left_distrib, ← Ring.mul_assoc, hnorm, Ring.one_mul,
      Ring.add_comm]

/-- 巡回拡大（次数 3：`σ³ = id`, `N(α) = α · σ(α) · σ²(α) = 1`）におけるヒルベルトの定理 90：
    `β = γ + α · σ(γ) + α · σ(α) · σ²(γ)` とおくと `α · σ(β) = β`。 -/
theorem thm_hilbert90_deg3 {K L : Type u} [Field K] [Field L] {inc : K → L}
    (σ : FieldAut K L inc) (hσ3 : ∀ x, σ.toFun (σ.toFun (σ.toFun x)) = x)
    (α γ : L) (hnorm : Ring.mul α (Ring.mul (σ.toFun α) (σ.toFun (σ.toFun α))) = Ring.one) :
    let β := Ring.add γ (Ring.add (Ring.mul α (σ.toFun γ))
                                   (Ring.mul (Ring.mul α (σ.toFun α)) (σ.toFun (σ.toFun γ))))
    Ring.mul α (σ.toFun β) = β := by
  dsimp only
  have hterm : Ring.mul α (Ring.mul (Ring.mul (σ.toFun α) (σ.toFun (σ.toFun α))) γ) = γ := by
    rw [← Ring.mul_assoc α (Ring.mul (σ.toFun α) (σ.toFun (σ.toFun α))) γ, hnorm, Ring.one_mul]
  rw [σ.map_add, σ.map_add, σ.map_mul, σ.map_mul, σ.map_mul, hσ3,
      Ring.left_distrib, Ring.left_distrib,
      ← Ring.mul_assoc α (σ.toFun α), hterm,
      Ring.add_comm (Ring.mul (Ring.mul α (σ.toFun α)) (σ.toFun (σ.toFun γ))) γ,
      ← Ring.add_assoc,
      Ring.add_comm (Ring.mul α (σ.toFun γ)) γ,
      Ring.add_assoc]
-- @end:v2-c04-s05-thm-hilbert90

end MathTextbook.Vol2.Ch04.TraceNormH90
