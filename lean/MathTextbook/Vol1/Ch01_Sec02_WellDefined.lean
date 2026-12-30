import MathTextbook.Vol1.Ch01_Sec01_SetsLogic

/-
  MathTextbook — 第1巻 第1章 1.2「well-defined と自然な対象」
  同値関係・商集合の普遍性・写像の標準分解・カリー化の形式証明。
-/

namespace MathTextbook.Vol1.Ch01

universe u v w

/-- 同値関係 `s` に関する元 `x` の同値類 `[x]`。 -/
def EquivClass {X : Type u} (s : Setoid X) (x : X) : Set X :=
  fun y => s.r x y

-- =========================================================================
-- 1.2.1 同値関係・同値類・商集合
-- =========================================================================

-- @begin:v1-c01-s02-prop-equiv-class-eq
theorem prop_equiv_class_eq_iff {X : Type u} (s : Setoid X) (x y : X) :
    EquivClass s x = EquivClass s y ↔ s.r x y := by
  constructor
  · intro h
    have hy : EquivClass s y y := s.iseqv.refl y
    rw [← h] at hy
    exact hy
  · intro hxy
    apply Set.ext
    intro z
    constructor
    · intro hxz
      exact s.iseqv.trans (s.iseqv.symm hxy) hxz
    · intro hyz
      exact s.iseqv.trans hxy hyz

theorem prop_equiv_class_disjoint_or_eq {X : Type u} (s : Setoid X) (x y : X) :
    (∃ z, EquivClass s x z ∧ EquivClass s y z) → EquivClass s x = EquivClass s y := by
  rintro ⟨z, hxz, hyz⟩
  exact (prop_equiv_class_eq_iff s x y).mpr (s.iseqv.trans hxz (s.iseqv.symm hyz))
-- @end:v1-c01-s02-prop-equiv-class-eq

-- =========================================================================
-- 1.2.2 写像の well-definedness と商集合の普遍性
-- =========================================================================

-- @begin:v1-c01-s02-thm-quotient-universal
theorem thm_quotient_universal {X : Type u} {Y : Type v} (s : Setoid X) (f : X → Y) :
    (∀ x y, s.r x y → f x = f y) ↔
      ∃ fbar : Quotient s → Y,
        (∀ x, fbar (Quotient.mk s x) = f x) ∧
          ∀ g : Quotient s → Y, (∀ x, g (Quotient.mk s x) = f x) → g = fbar := by
  constructor
  · intro hwd
    refine ⟨Quotient.lift f hwd, fun _ => rfl, ?_⟩
    intro g hg
    funext q
    refine Quotient.inductionOn q fun x => ?_
    exact hg x
  · rintro ⟨fbar, hfac, _⟩ x y hxy
    calc
      f x = fbar (Quotient.mk s x) := (hfac x).symm
      _ = fbar (Quotient.mk s y) := congrArg fbar (Quotient.sound hxy)
      _ = f y := hfac y

theorem thm_quotient_lift_injective_iff {X : Type u} {Y : Type v}
    (s : Setoid X) (f : X → Y) (hwd : ∀ x y, s.r x y → f x = f y) :
    Injective (Quotient.lift f hwd) ↔ ∀ x y, f x = f y → s.r x y := by
  constructor
  · intro hinj x y hfx
    exact Quotient.exact (hinj (Quotient.mk s x) (Quotient.mk s y) hfx)
  · intro hker q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ hq
    intro x y hfx
    exact Quotient.sound (hker x y hfx)
-- @end:v1-c01-s02-thm-quotient-universal

/-- 写像 `f : X → Y` の核による同値関係：`x₁ ~ x₂ ↔ f x₁ = f x₂`。 -/
def kernelSetoid {X : Type u} {Y : Type v} (f : X → Y) : Setoid X where
  r x₁ x₂ := f x₁ = f x₂
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- 写像 `f` の像を部分型として表したもの。 -/
def Img {X : Type u} {Y : Type v} (f : X → Y) : Type v :=
  { y : Y // ∃ x, f x = y }

/-- 写像の標準分解における誘導写像 `X/~ → Im(f)`。 -/
def canonicalFactor {X : Type u} {Y : Type v} (f : X → Y) :
    Quotient (kernelSetoid f) → Img f :=
  Quotient.lift (fun x => ⟨f x, ⟨x, rfl⟩⟩) fun _ _ h => Subtype.ext h

-- @begin:v1-c01-s02-prop-canonical-decomp
theorem prop_canonical_decomp_bijective {X : Type u} {Y : Type v} (f : X → Y) :
    Bijective (canonicalFactor f) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ hq
    intro x₁ x₂ hx
    exact Quotient.sound (congrArg Subtype.val hx)
  · rintro ⟨y, x, rfl⟩
    exact ⟨Quotient.mk (kernelSetoid f) x, rfl⟩

theorem prop_canonical_decomp_eq {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    (canonicalFactor f (Quotient.mk (kernelSetoid f) x)).val = f x := rfl
-- @end:v1-c01-s02-prop-canonical-decomp

-- =========================================================================
-- 1.2.3 値が写像である写像（カリー化）
-- =========================================================================

def curry {X : Type u} {Y : Type v} {Z : Type w} (f : X × Y → Z) : X → Y → Z :=
  fun x y => f (x, y)

def uncurry {X : Type u} {Y : Type v} {Z : Type w} (g : X → Y → Z) : X × Y → Z :=
  fun p => g p.1 p.2

-- @begin:v1-c01-s02-thm-currying
theorem thm_currying_bijective {X : Type u} {Y : Type v} {Z : Type w} :
    Bijective (curry (X := X) (Y := Y) (Z := Z)) := by
  apply (thm_bijective_iff_exists_inverse (curry (X := X) (Y := Y) (Z := Z))).mpr
  refine ⟨uncurry, ?_, ?_⟩
  · intro f
    funext p
    cases p
    rfl
  · intro g
    funext x y
    rfl
-- @end:v1-c01-s02-thm-currying

end MathTextbook.Vol1.Ch01
