import MathTextbook.Vol2.Ch03_Sec01_FieldExt

/-
  MathTextbook — 第2巻 第3章 3.2「分解体と代数閉包の存在」
  クロネッカーの定理（PID での商体構成）と代数閉体の同値特徴づけの形式証明。
-/

namespace MathTextbook.Vol2.Ch03.AlgClosure

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal
open MathTextbook.Vol2.Ch01.QuotientCRT
open MathTextbook.Vol2.Ch01.PIDUFD
open MathTextbook.Vol2.Ch03.FieldExt

universe u

-- =========================================================================
-- 3.2.1 クロネッカーの定理（根を持つ拡大体の存在）
-- =========================================================================

-- @begin:v2-c03-s02-thm-kronecker-root
/-- クロネッカーの定理の核心：PID `R`（特に `K[x]`）上の既約元（= 素元）`f` に対し、
    商環 `L = R/(f)` は体であり、自然な射影 `π : R → L` の下で `π(f) = 0`（すなわち根）を満たす。 -/
theorem thm_kronecker_quot_root {R : Type u} [IntegralDomain R] (hpid : IsPID R)
    (f : R) (hf : IsPrimeElem f) :
    ((Ring.one : QuotRing (principalIdeal f)) ≠ Ring.zero) ∧
    (∀ x : QuotRing (principalIdeal f), x ≠ Ring.zero →
      ∃ y : QuotRing (principalIdeal f), Ring.mul x y = Ring.one) ∧
    ((quotProj (principalIdeal f)).toFun f = Ring.zero) := by
  obtain ⟨hone, hinv⟩ := prop_pid_quot_irred_is_field hpid f hf
  refine ⟨hone, hinv, ?_⟩
  apply Quotient.sound
  show (principalIdeal f).carrier (Ring.add f (Ring.neg Ring.zero))
  have hz : Ring.neg (Ring.zero : R) = Ring.zero := by
    calc Ring.neg Ring.zero = Ring.add Ring.zero (Ring.neg Ring.zero) := (Ring.zero_add _).symm
      _ = Ring.zero := Ring.add_neg _
  rw [hz, Ring.add_zero]
  exact ⟨Ring.one, (Ring.one_mul f).symm⟩
-- @end:v2-c03-s02-thm-kronecker-root

-- =========================================================================
-- 3.2.2 代数閉体の同値特徴づけ
-- =========================================================================

-- @begin:v2-c03-s02-thm-alg-closed-equiv
/-- 抽象的な「次数関数と根因数分解」モデル上の代数閉体同値定理：
    任意の次数 `≥ 1` の元が 1 次因子を持つ ⟺ 任意の次数 `≥ 0` の元が 1 次因子の積に完全分解する。 -/
theorem thm_alg_closed_iff_splits {P : Type u} (deg : P → Nat) (isLinearFactor : P → P → Prop)
    (splits : P → Prop) (hdeg0 : ∀ f, deg f = 0 → splits f)
    (hfactor : ∀ f, 1 ≤ deg f → ∀ a, isLinearFactor a f →
      ∃ g, deg g + 1 = deg f ∧ (splits g → splits f))
    (hsplit_root : ∀ f, 1 ≤ deg f → splits f → ∃ a, isLinearFactor a f) :
    (∀ f, 1 ≤ deg f → ∃ a, isLinearFactor a f) ↔ (∀ f, splits f) := by
  constructor
  · intro hroot f
    suffices h : ∀ n (g : P), deg g = n → splits g from h (deg f) f rfl
    intro n
    induction n with
    | zero => intro g hg; exact hdeg0 g hg
    | succ k ih =>
      intro g hg
      obtain ⟨a, ha⟩ := hroot g (by omega)
      obtain ⟨q, hqdeg, hqsplit⟩ := hfactor g (by omega) a ha
      exact hqsplit (ih q (by omega))
  · intro hall f hf
    exact hsplit_root f hf (hall f)
-- @end:v2-c03-s02-thm-alg-closed-equiv

end MathTextbook.Vol2.Ch03.AlgClosure
