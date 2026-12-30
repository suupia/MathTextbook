/-
  MathTextbook — 第1巻 第1章 1.1「集合と論理の復習」
  Mathlib なしの素の Lean 4 による軽量・高速な形式証明。
  `Set X := X → Prop` という Mathlib と同一のイディオムを最小構成で定義する。
-/

namespace MathTextbook.Vol1.Ch01

universe u v w

/-- 集合（型 `X` の部分集合）を述語 `X → Prop` として表す。 -/
def Set (X : Type u) : Type u := X → Prop

namespace Set

def mem (x : X) (A : Set X) : Prop := A x

def subset (A B : Set X) : Prop := ∀ x, A x → B x

def union (A B : Set X) : Set X := fun x => A x ∨ B x

def inter (A B : Set X) : Set X := fun x => A x ∧ B x

def compl (A : Set X) : Set X := fun x => ¬ A x

def diff (A B : Set X) : Set X := fun x => A x ∧ ¬ B x

def preimage (f : X → Y) (B : Set Y) : Set X := fun x => B (f x)

def image (f : X → Y) (A : Set X) : Set Y := fun y => ∃ x, A x ∧ f x = y

/-- 集合の外延性：同じ元を持てば集合として等しい。 -/
theorem ext {A B : Set X} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

end Set

/-- 単射性。 -/
def Injective (f : X → Y) : Prop :=
  ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂

/-- 全射性。 -/
def Surjective (f : X → Y) : Prop :=
  ∀ y, ∃ x, f x = y

/-- 全単射性。 -/
def Bijective (f : X → Y) : Prop :=
  Injective f ∧ Surjective f

-- =========================================================================
-- 1.1.1 論理と命題
-- =========================================================================

-- @begin:v1-c01-s01-prop-contraposition
theorem prop_contraposition (P Q : Prop) :
    (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  · intro hpq hnq hp
    exact hnq (hpq hp)
  · intro hnqnp hp
    exact Classical.byContradiction fun hnq => hnqnp hnq hp
-- @end:v1-c01-s01-prop-contraposition

-- @begin:v1-c01-s01-prop-demorgan-logic
theorem prop_demorgan_not_forall {X : Type u} (P : X → Prop) :
    (¬ ∀ x, P x) ↔ (∃ x, ¬ P x) := by
  constructor
  · intro h
    exact Classical.byContradiction fun hne =>
      h fun x =>
        Classical.byContradiction fun hnp =>
          hne ⟨x, hnp⟩
  · intro ⟨x, hnp⟩ hall
    exact hnp (hall x)

theorem prop_demorgan_not_exists {X : Type u} (P : X → Prop) :
    (¬ ∃ x, P x) ↔ (∀ x, ¬ P x) := by
  constructor
  · intro h x hp
    exact h ⟨x, hp⟩
  · intro hall ⟨x, hp⟩
    exact hall x hp
-- @end:v1-c01-s01-prop-demorgan-logic

-- =========================================================================
-- 1.1.2 集合の基本概念と演算
-- =========================================================================

-- @begin:v1-c01-s01-prop-distributive
theorem prop_inter_union_distrib {X : Type u} (A B C : Set X) :
    Set.inter A (Set.union B C) = Set.union (Set.inter A B) (Set.inter A C) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ha, hb | hc⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hc⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩)
    · exact ⟨ha, Or.inl hb⟩
    · exact ⟨ha, Or.inr hc⟩

theorem prop_union_inter_distrib {X : Type u} (A B C : Set X) :
    Set.union A (Set.inter B C) = Set.inter (Set.union A B) (Set.union A C) := by
  apply Set.ext
  intro x
  constructor
  · rintro (ha | ⟨hb, hc⟩)
    · exact ⟨Or.inl ha, Or.inl ha⟩
    · exact ⟨Or.inr hb, Or.inr hc⟩
  · rintro ⟨ha | hb, ha' | hc⟩
    · exact Or.inl ha
    · exact Or.inl ha
    · exact Or.inl ha'
    · exact Or.inr ⟨hb, hc⟩
-- @end:v1-c01-s01-prop-distributive

-- @begin:v1-c01-s01-thm-demorgan-set
theorem thm_demorgan_union_compl {X : Type u} (A B : Set X) :
    Set.compl (Set.union A B) = Set.inter (Set.compl A) (Set.compl B) := by
  apply Set.ext
  intro x
  constructor
  · intro h
    exact ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩
  · rintro ⟨hna, hnb⟩ (ha | hb)
    · exact hna ha
    · exact hnb hb

theorem thm_demorgan_inter_compl {X : Type u} (A B : Set X) :
    Set.compl (Set.inter A B) = Set.union (Set.compl A) (Set.compl B) := by
  apply Set.ext
  intro x
  constructor
  · intro h
    cases Classical.em (A x) with
    | inl ha => exact Or.inr fun hb => h ⟨ha, hb⟩
    | inr hna => exact Or.inl hna
  · rintro (hna | hnb) ⟨ha, hb⟩
    · exact hna ha
    · exact hnb hb
-- @end:v1-c01-s01-thm-demorgan-set

-- =========================================================================
-- 1.1.3 写像・像・逆像
-- =========================================================================

-- @begin:v1-c01-s01-prop-comp-assoc
theorem prop_comp_assoc {X : Type u} {Y : Type v} {Z : Type w} {W : Type _}
    (f : X → Y) (g : Y → Z) (h : Z → W) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl

theorem prop_comp_id_right {X : Type u} {Y : Type v} (f : X → Y) :
    f ∘ id = f := rfl

theorem prop_comp_id_left {X : Type u} {Y : Type v} (f : X → Y) :
    id ∘ f = f := rfl
-- @end:v1-c01-s01-prop-comp-assoc

-- @begin:v1-c01-s01-prop-preimage-ops
theorem prop_preimage_union {X : Type u} {Y : Type v} (f : X → Y) (B₁ B₂ : Set Y) :
    Set.preimage f (Set.union B₁ B₂) = Set.union (Set.preimage f B₁) (Set.preimage f B₂) := by
  apply Set.ext
  intro x
  exact Iff.rfl

theorem prop_preimage_inter {X : Type u} {Y : Type v} (f : X → Y) (B₁ B₂ : Set Y) :
    Set.preimage f (Set.inter B₁ B₂) = Set.inter (Set.preimage f B₁) (Set.preimage f B₂) := by
  apply Set.ext
  intro x
  exact Iff.rfl

theorem prop_preimage_compl {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y) :
    Set.preimage f (Set.compl B) = Set.compl (Set.preimage f B) := by
  apply Set.ext
  intro x
  exact Iff.rfl
-- @end:v1-c01-s01-prop-preimage-ops

-- =========================================================================
-- 1.1.4 単射・全射・全単射と逆写像
-- =========================================================================

-- @begin:v1-c01-s01-thm-comp-inj-surj
theorem thm_injective_comp {X : Type u} {Y : Type v} {Z : Type w}
    {f : X → Y} {g : Y → Z} (hf : Injective f) (hg : Injective g) :
    Injective (g ∘ f) := by
  intro x₁ x₂ h
  exact hf x₁ x₂ (hg (f x₁) (f x₂) h)

theorem thm_surjective_comp {X : Type u} {Y : Type v} {Z : Type w}
    {f : X → Y} {g : Y → Z} (hf : Surjective f) (hg : Surjective g) :
    Surjective (g ∘ f) := by
  intro z
  rcases hg z with ⟨y, rfl⟩
  rcases hf y with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

theorem thm_bijective_comp {X : Type u} {Y : Type v} {Z : Type w}
    {f : X → Y} {g : Y → Z} (hf : Bijective f) (hg : Bijective g) :
    Bijective (g ∘ f) :=
  ⟨thm_injective_comp hf.1 hg.1, thm_surjective_comp hf.2 hg.2⟩

theorem thm_injective_of_comp {X : Type u} {Y : Type v} {Z : Type w}
    {f : X → Y} {g : Y → Z} (h : Injective (g ∘ f)) :
    Injective f := by
  intro x₁ x₂ hfx
  exact h x₁ x₂ (congrArg g hfx)

theorem thm_surjective_of_comp {X : Type u} {Y : Type v} {Z : Type w}
    {f : X → Y} {g : Y → Z} (h : Surjective (g ∘ f)) :
    Surjective g := by
  intro z
  rcases h z with ⟨x, hx⟩
  exact ⟨f x, hx⟩
-- @end:v1-c01-s01-thm-comp-inj-surj

-- @begin:v1-c01-s01-thm-bij-iff-inv
theorem thm_bijective_iff_exists_inverse {X : Type u} {Y : Type v} (f : X → Y) :
    Bijective f ↔ ∃ g : Y → X, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun y => Classical.choose (hsurj y), ?_, ?_⟩
    · intro x
      apply hinj
      exact Classical.choose_spec (hsurj (f x))
    · intro y
      exact Classical.choose_spec (hsurj y)
  · rintro ⟨g, hleft, hright⟩
    constructor
    · intro x₁ x₂ hfx
      calc
        x₁ = g (f x₁) := (hleft x₁).symm
        _ = g (f x₂) := congrArg g hfx
        _ = x₂ := hleft x₂
    · intro y
      exact ⟨g y, hright y⟩

theorem thm_inverse_unique {X : Type u} {Y : Type v} (f : X → Y)
    {g₁ g₂ : Y → X}
    (hg₁ : (∀ x, g₁ (f x) = x) ∧ (∀ y, f (g₁ y) = y))
    (hg₂ : (∀ x, g₂ (f x) = x) ∧ (∀ y, f (g₂ y) = y)) :
    g₁ = g₂ := by
  funext y
  calc
    g₁ y = g₂ (f (g₁ y)) := (hg₂.1 (g₁ y)).symm
    _ = g₂ y := congrArg g₂ (hg₁.2 y)
-- @end:v1-c01-s01-thm-bij-iff-inv

end MathTextbook.Vol1.Ch01
