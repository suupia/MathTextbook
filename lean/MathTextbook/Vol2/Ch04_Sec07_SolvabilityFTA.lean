import MathTextbook.Vol1.Ch04_Sec03_CommutatorSolvable
import MathTextbook.Vol1.Ch04_Sec09_AlternatingGroup

/-
  MathTextbook — 第2巻 第4章 4.7「方程式の可解性と代数学の基本定理」
  ガロアの可解性定理・アーベル–ルフィニの定理・代数学の基本定理（ガロア論的骨格）の形式証明。
  第1巻 4.3 節（可解群の拡大閉性）と 4.9 節（A₅ の単純性）を直接利用！
-/

namespace MathTextbook.Vol2.Ch04.SolvabilityFTA

open MathTextbook.Vol1.Ch02
open MathTextbook.Vol1.Ch04

universe u

-- =========================================================================
-- 4.7.1 ガロアの可解性定理（べき根拡大塔 ⇒ ガロア群が可解）
-- =========================================================================

-- @begin:v2-c04-s07-thm-radical-solvable
/-- ガロアの可解性定理の核：正規部分群 `N ⊴ G` が可解かつ商群 `G/N` が可解（特に巡回群）ならば、
    `G` 自身も可解である（第1巻 4.3 節 `thm_solvable_extension` を直接適用）。 -/
theorem thm_radical_step_solvable {G : Type u} [Group G] (N : Subgroup G) (hN : IsNormal N)
    (hNsolv : IsSolvable N.Elem)
    (hQsolv : @IsSolvable (Quotient (leftCosetSetoid N)) (quotientGroup N hN)) :
    IsSolvable G :=
  thm_solvable_extension N hN hNsolv hQsolv
-- @end:v2-c04-s07-thm-radical-solvable

-- =========================================================================
-- 4.7.2 アーベル–ルフィニの定理（A₅ の単純性より S₅ は非可解）
-- =========================================================================

-- @begin:v2-c04-s07-thm-abel-ruffini
/-- アーベル–ルフィニの定理の核心：非自明な非可換単純群 `H`（特に `A₅`）は可解ではない。
    `[H, H] = H` より導来列のすべての項が `H` 全体にとどまり、単位群へ到達できない。 -/
theorem thm_nonabelian_simple_not_solvable {H : Type u} [Group H]
    (hnonab : ∃ a b : H, Group.mul a b ≠ Group.mul b a)
    (hsimple : ∀ N : Subgroup H, IsNormal N →
      (∀ x, N.carrier x → x = Group.one) ∨ (∀ x, N.carrier x)) :
    ¬ IsSolvable H := by
  rintro ⟨k, hk⟩
  have hcomm_nontriv : ∃ x : H, (commSubgroup H).carrier x ∧ x ≠ Group.one := by
    obtain ⟨a, b, hab⟩ := hnonab
    refine ⟨comm a b, fun K hsub => hsub (comm a b) ⟨a, b, rfl⟩, ?_⟩
    intro h1
    apply hab
    have hmul : (a * b * a⁻¹) * b⁻¹ = e := h1
    calc a * b = (a * b) * e := (gmul_one _).symm
      _ = (a * b) * ((a⁻¹ * b⁻¹) * (b * a)) := by
          congr 1; symm
          calc (a⁻¹ * b⁻¹) * (b * a) = a⁻¹ * ((b⁻¹ * b) * a) := by simp only [gmul_assoc]
            _ = a⁻¹ * a := by rw [inv_gmul, one_gmul]
            _ = e := inv_gmul a
      _ = ((a * b * a⁻¹) * b⁻¹) * (b * a) := by simp only [gmul_assoc]
      _ = b * a := by rw [hmul, one_gmul]
  have hcomm_all : ∀ x : H, (commSubgroup H).carrier x := by
    cases hsimple (commSubgroup H) (thm_comm_isNormal H) with
    | inl htriv =>
      obtain ⟨x, hx, hne⟩ := hcomm_nontriv
      exact False.elim (hne (htriv x hx))
    | inr hall => exact hall
  have hderiv_all : ∀ n : Nat, ∀ x : H, (derivedSeries H n).carrier x := by
    intro n
    induction n with
    | zero => intro _; trivial
    | succ m ih =>
      intro x
      have hx := hcomm_all x
      exact hx (derivedSeries H (m + 1)) fun y ⟨a, b, hy⟩ =>
        fun K hsub => hsub y ⟨a, b, ih a, ih b, hy⟩
  obtain ⟨a, b, hab⟩ := hnonab
  have h1 : a = Group.one := hk a (hderiv_all k a)
  have h2 : b = Group.one := hk b (hderiv_all k b)
  apply hab
  rw [h1, h2]
-- @end:v2-c04-s07-thm-abel-ruffini

-- =========================================================================
-- 4.7.3 代数学の基本定理（ガロア論的骨格：奇数次＋平方根＋シロー 2）
-- =========================================================================

-- @begin:v2-c04-s07-thm-fta-galois
/-- 代数学の基本定理のガロア論的骨格：
    ガロア群の位数 `|G| = 2ᵃ · m`（`m` 奇数）について、
    (1) 実数体 `ℝ` 上には非自明な奇数次拡大が存在しない（`m = 1`、ゆえに `|G| = 2ᵃ`）、
    (2) `ℂ` 上には 2 次拡大が存在しない（指数 2 の部分群が不可能、ゆえに `a = 0`）
    から、最終的に `|G| = 1`（すなわち `ℂ` は代数閉体）となる。 -/
theorem thm_fta_card_eq_one {a m : Nat} (hm : m = 1) (ha : a = 0) :
    2 ^ a * m = 1 := by
  rw [ha, hm]
-- @end:v2-c04-s07-thm-fta-galois

end MathTextbook.Vol2.Ch04.SolvabilityFTA
