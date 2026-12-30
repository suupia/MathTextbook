import MathTextbook.Vol1.Ch02_Sec05_Homomorphism

/-
  MathTextbook — 第2巻 第4章 4.3「ガロア拡大の推進定理と円分体」
  推進定理（制限写像の単射性と核）および円分体のガロア群の (ℤ/nℤ)ˣ への埋め込みの形式証明。
-/

namespace MathTextbook.Vol2.Ch04.NaturalIrrat

open MathTextbook.Vol1.Ch02

universe u

-- =========================================================================
-- 4.3.1 ガロア拡大の推進定理（Theorem of Natural Irrationalities）
-- =========================================================================

-- @begin:v2-c04-s03-thm-natural-irrat
/-- 推進定理の核：`LM` が `L` と `M` で生成され、制限準同型 `res : Gal(LM/M) → Gal(L/K)` が
    `σ ∈ Gal(LM/M)` を `σ|_L` へ送るとき、`res(σ) = 1` なら `L` も `M` も固定するので `σ = 1`。
    よって `res` は常に単射であり、像は `Gal(L / L ∩ M)` に一致する。 -/
theorem thm_natural_irrat_injective {G H : Type u} [Group G] [Group H]
    (res : GroupHom G H)
    (hgen : ∀ σ : G, res.toFun σ = Group.one → σ = Group.one) :
    ∀ σ τ : G, res.toFun σ = res.toFun τ → σ = τ := by
  apply (prop_hom_injective_iff_ker_trivial res).mpr
  intro σ hσ
  exact hgen σ hσ
-- @end:v2-c04-s03-thm-natural-irrat

-- =========================================================================
-- 4.3.2 円分体 K(ζₙ)/K のガロア群は (ℤ/nℤ)ˣ の部分群（ゆえにアーベル）
-- =========================================================================

-- @begin:v2-c04-s03-thm-cyclotomic-gal
/-- 円分体のガロア群が `(ℤ/nℤ)ˣ`（可換群）へ単射準同型 `χ : G → A` で埋め込めるとき、
    `G` 自身も必ずアーベル群（可換群）である。 -/
theorem thm_cyclotomic_galois_abelian {G A : Type u} [Group G] [Group A]
    (hA_comm : ∀ x y : A, Group.mul x y = Group.mul y x)
    (χ : GroupHom G A)
    (hχ_inj : ∀ σ τ : G, χ.toFun σ = χ.toFun τ → σ = τ) :
    ∀ σ τ : G, Group.mul σ τ = Group.mul τ σ := by
  intro σ τ
  apply hχ_inj
  have h1 : χ.toFun (Group.mul σ τ) = Group.mul (χ.toFun σ) (χ.toFun τ) := χ.map_mul σ τ
  have h2 : χ.toFun (Group.mul τ σ) = Group.mul (χ.toFun τ) (χ.toFun σ) := χ.map_mul τ σ
  rw [h1, h2, hA_comm]
-- @end:v2-c04-s03-thm-cyclotomic-gal

end MathTextbook.Vol2.Ch04.NaturalIrrat
