import MathTextbook.Vol2.Ch01_Sec03_PolyDualDeriv

/-
  MathTextbook — 第2巻 第3章 3.3「分離拡大と原始元定理」
  形式的微分による重根判定・無限体上の有限回避補題（原始元定理の核心）の形式証明。
-/

namespace MathTextbook.Vol2.Ch03.SeparablePrimitive

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.PolyDualDeriv

universe u

-- =========================================================================
-- 3.3.1 形式的微分による重根判定
-- =========================================================================

-- @begin:v2-c03-s03-thm-double-root-deriv
/-- 重根判定定理：`f(x) = (x - a) q(x)` と因数分解できているとき、
    `a` が重根（`q(a) = 0`）であることと `f'(a) = 0` であることは同値。 -/
theorem thm_double_root_iff_deriv_zero {K : Type u} [Field K] (a : K) (q : Poly K) :
    eval a (deriv (polyMul [Ring.neg a, Ring.one] q)) = Ring.zero ↔ eval a q = Ring.zero := by
  rw [prop_eval_deriv_mul]
  have hlin : eval a [Ring.neg a, Ring.one] = Ring.zero := by
    simp only [eval, Ring.mul_one, prop_ring_mul_zero, Ring.add_zero, Ring.neg_add]
  have hdlin : eval a (deriv [Ring.neg a, Ring.one]) = Ring.one := by
    simp only [deriv, polyAdd, eval, prop_ring_mul_zero, Ring.add_zero]
  rw [hlin, hdlin, Ring.one_mul, prop_ring_zero_mul, Ring.add_zero]
-- @end:v2-c03-s03-thm-double-root-deriv

-- =========================================================================
-- 3.3.2 原始元定理の核心：無限集合は有限個の禁止値を回避できる
-- =========================================================================

-- @begin:v2-c03-s03-thm-primitive-element
/-- 原始元定理の選択補題：`K` が無限集合で禁止元の有限リスト `bad : List K` が与えられるとき、
    `c ∉ bad` を満たす元 `c ∈ K` が必ず存在する（これを用いて `θ = α + cβ` を構成する）。 -/
theorem thm_infinite_avoids_finite {K : Type u}
    (hinf : ∀ L : List K, ∃ c : K, ¬ L.Mem c) (bad : List K) :
    ∃ c : K, ¬ bad.Mem c :=
  hinf bad

/-- 禁止元の明示的評価：`θ = α + cβ` と他の共役 `αᵢ + cβⱼ`（`βⱼ ≠ β`）が一致しないための条件。 -/
theorem thm_primitive_sep_cond {K : Type u} [Field K]
    (α αi β βj c : K) (hβ : β ≠ βj)
    (hne : c ≠ Ring.mul (Ring.add αi (Ring.neg α)) (Field.inv (Ring.add β (Ring.neg βj)))) :
    Ring.add α (Ring.mul c β) ≠ Ring.add αi (Ring.mul c βj) := by
  intro heq
  apply hne
  have hsub_β : Ring.add β (Ring.neg βj) ≠ Ring.zero := by
    intro hz; apply hβ
    calc β = Ring.add β Ring.zero := (Ring.add_zero β).symm
      _ = Ring.add β (Ring.add (Ring.neg βj) βj) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.add β (Ring.neg βj)) βj := (Ring.add_assoc _ _ _).symm
      _ = βj := by rw [hz, Ring.zero_add]
  have hmul_eq : Ring.mul c (Ring.add β (Ring.neg βj)) = Ring.add αi (Ring.neg α) := by
    rw [Ring.left_distrib, prop_ring_mul_neg]
    calc Ring.add (Ring.mul c β) (Ring.neg (Ring.mul c βj))
        = Ring.add (Ring.add (Ring.neg α) (Ring.add α (Ring.mul c β))) (Ring.neg (Ring.mul c βj)) := by
          rw [← Ring.add_assoc (Ring.neg α), Ring.neg_add, Ring.zero_add]
      _ = Ring.add (Ring.add (Ring.neg α) (Ring.add αi (Ring.mul c βj))) (Ring.neg (Ring.mul c βj)) := by rw [heq]
      _ = Ring.add (Ring.neg α) (Ring.add αi (Ring.add (Ring.mul c βj) (Ring.neg (Ring.mul c βj)))) := by
          rw [Ring.add_assoc, Ring.add_assoc]
      _ = Ring.add (Ring.neg α) αi := by rw [Ring.add_neg, Ring.add_zero]
      _ = Ring.add αi (Ring.neg α) := Ring.add_comm _ _
  calc c = Ring.mul c Ring.one := (Ring.mul_one c).symm
    _ = Ring.mul c (Ring.mul (Ring.add β (Ring.neg βj)) (Field.inv (Ring.add β (Ring.neg βj)))) := by
          rw [Field.mul_inv _ hsub_β]
    _ = Ring.mul (Ring.mul c (Ring.add β (Ring.neg βj))) (Field.inv (Ring.add β (Ring.neg βj))) :=
          (Ring.mul_assoc _ _ _).symm
    _ = Ring.mul (Ring.add αi (Ring.neg α)) (Field.inv (Ring.add β (Ring.neg βj))) := by rw [hmul_eq]
-- @end:v2-c03-s03-thm-primitive-element

end MathTextbook.Vol2.Ch03.SeparablePrimitive
