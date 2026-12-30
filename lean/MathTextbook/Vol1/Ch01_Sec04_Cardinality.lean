import MathTextbook.Vol1.Ch01_Sec01_SetsLogic

/-
  MathTextbook — 第1巻 第1章 1.4「集合の濃度」
  対等関係・ベルンシュタインの定理（Knaster-Tarski 不動点による証明）・
  カントールの定理・ℕ × ℕ の可算性の形式証明。
-/

namespace MathTextbook.Vol1.Ch01

universe u v w

/-- 集合（型）`X` と `Y` が対等であること（全単射が存在すること）。 -/
def Equipotent (X : Type u) (Y : Type v) : Prop :=
  ∃ f : X → Y, Bijective f

/-- 濃度の大小関係 `|X| ≤ |Y|`（単射が存在すること）。 -/
def CardLe (X : Type u) (Y : Type v) : Prop :=
  ∃ f : X → Y, Injective f

-- =========================================================================
-- 1.4.1 集合の濃度と対等性
-- =========================================================================

-- @begin:v1-c01-s04-prop-card-equiv-preorder
theorem prop_equipotent_refl (X : Type u) : Equipotent X X :=
  ⟨id, ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩⟩

theorem prop_equipotent_symm {X : Type u} {Y : Type v} (h : Equipotent X Y) :
    Equipotent Y X := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hleft, hright⟩ := (thm_bijective_iff_exists_inverse f).mp hf
  exact ⟨g, (thm_bijective_iff_exists_inverse g).mpr ⟨f, hright, hleft⟩⟩

theorem prop_equipotent_trans {X : Type u} {Y : Type v} {Z : Type w}
    (hxy : Equipotent X Y) (hyz : Equipotent Y Z) : Equipotent X Z := by
  obtain ⟨f, hf⟩ := hxy
  obtain ⟨g, hg⟩ := hyz
  exact ⟨g ∘ f, thm_bijective_comp hf hg⟩

theorem prop_cardLe_refl (X : Type u) : CardLe X X :=
  ⟨id, fun _ _ h => h⟩

theorem prop_cardLe_trans {X : Type u} {Y : Type v} {Z : Type w}
    (hxy : CardLe X Y) (hyz : CardLe Y Z) : CardLe X Z := by
  obtain ⟨f, hf⟩ := hxy
  obtain ⟨g, hg⟩ := hyz
  exact ⟨g ∘ f, thm_injective_comp hf hg⟩
-- @end:v1-c01-s04-prop-card-equiv-preorder

-- =========================================================================
-- 1.4.2 ベルンシュタインの定理（Knaster–Tarski の不動点による証明）
-- =========================================================================

-- @begin:v1-c01-s04-thm-cantor-bernstein
theorem thm_cantor_bernstein {X : Type u} {Y : Type v}
    (hxy : CardLe X Y) (hyx : CardLe Y X) : Equipotent X Y := by
  obtain ⟨f, hf⟩ := hxy
  obtain ⟨g, hg⟩ := hyx
  -- 単調作用素 F(S) := X \ g(Y \ f(S))
  let F : Set X → Set X := fun S x => ¬ ∃ y : Y, (¬ ∃ a : X, S a ∧ f a = y) ∧ g y = x
  have hmono : ∀ S T : Set X, Set.subset S T → Set.subset (F S) (F T) := by
    intro S T hST x hx ⟨y, hny, hgy⟩
    apply hx
    refine ⟨y, ?_, hgy⟩
    rintro ⟨a, haS, rfl⟩
    exact hny ⟨a, hST a haS, rfl⟩
  -- 最大不動点 A := ⋃ { S | S ⊆ F(S) }
  let A : Set X := fun x => ∃ S : Set X, Set.subset S (F S) ∧ S x
  have hA_sub_FA : Set.subset A (F A) := by
    intro x ⟨S, hSF, hxS⟩
    exact hmono S A (fun z hz => ⟨S, hSF, hz⟩) x (hSF x hxS)
  have hFA_sub_A : Set.subset (F A) A := by
    intro x hx
    exact ⟨F A, hmono A (F A) hA_sub_FA, hx⟩
  -- A の外側の元 x は一意な y ∈ Y \ f(A) の g による像である
  have hnotA_ex : ∀ x : X, ¬ A x → ∃ y : Y, (¬ ∃ a : X, A a ∧ f a = y) ∧ g y = x := by
    intro x hna
    exact Classical.byContradiction fun hne => hna (hFA_sub_A x hne)
  -- x ∈ A なら f(x), x ∉ A なら g⁻¹(x)
  let h : X → Y := fun x =>
    @dite Y (A x) (Classical.propDecidable _)
      (fun _ => f x)
      (fun hna => Classical.choose (hnotA_ex x hna))
  have hh_pos : ∀ {x}, A x → h x = f x := by
    intro x hx
    dsimp only [h]
    rw [dite_eq_left hx]
  have hh_neg : ∀ {x} (hna : ¬ A x),
      (¬ ∃ a : X, A a ∧ f a = h x) ∧ g (h x) = x := by
    intro x hna
    dsimp only [h]
    rw [dite_eq_right hna]
    exact Classical.choose_spec (hnotA_ex x hna)
  refine ⟨h, ?_, ?_⟩
  · -- 単射性
    intro x₁ x₂ heq
    cases Classical.em (A x₁) with
    | inl h₁ =>
      cases Classical.em (A x₂) with
      | inl h₂ =>
        rw [hh_pos h₁, hh_pos h₂] at heq
        exact hf x₁ x₂ heq
      | inr h₂ =>
        exfalso
        exact (hh_neg h₂).1 ⟨x₁, h₁, (hh_pos h₁).symm.trans heq⟩
    | inr h₁ =>
      cases Classical.em (A x₂) with
      | inl h₂ =>
        exfalso
        exact (hh_neg h₁).1 ⟨x₂, h₂, (hh_pos h₂).symm.trans heq.symm⟩
      | inr h₂ =>
        calc
          x₁ = g (h x₁) := (hh_neg h₁).2.symm
          _ = g (h x₂) := congrArg g heq
          _ = x₂ := (hh_neg h₂).2
  · -- 全射性
    intro y
    cases Classical.em (∃ a : X, A a ∧ f a = y) with
    | inl hya =>
      obtain ⟨a, haA, hfa⟩ := hya
      exact ⟨a, (hh_pos haA).trans hfa⟩
    | inr hny =>
      have hg_not_A : ¬ A (g y) := fun hAgy =>
        hA_sub_FA (g y) hAgy ⟨y, hny, rfl⟩
      refine ⟨g y, ?_⟩
      apply hg
      exact (hh_neg hg_not_A).2
-- @end:v1-c01-s04-thm-cantor-bernstein

-- =========================================================================
-- 1.4.3 カントールの定理と ℕ × ℕ の可算性
-- =========================================================================

-- @begin:v1-c01-s04-thm-cantor
theorem thm_cantor_no_surjection {X : Type u} (f : X → Set X) : ¬ Surjective f := by
  intro hsurj
  let D : Set X := fun x => ¬ f x x
  obtain ⟨d, hd⟩ := hsurj D
  have hiff : f d d ↔ ¬ f d d := by
    change f d d ↔ D d
    rw [hd]
  exact (fun hnd => hnd (hiff.mpr hnd)) (fun hd' => hiff.mp hd' hd')

theorem thm_cantor_cardLe_powerset {X : Type u} : CardLe X (Set X) := by
  refine ⟨fun x y => y = x, ?_⟩
  intro x₁ x₂ h
  have h1 : (x₁ = x₁) = (x₁ = x₂) := congrFun h x₁
  exact Eq.mp h1 rfl
-- @end:v1-c01-s04-thm-cantor

-- 三角数 tri k = 0 + 1 + ... + k
private def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

private theorem tri_mono {j k : Nat} (h : j ≤ k) : tri j ≤ tri k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    change tri j ≤ tri _ + (_ + 1)
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem tri_lt_next (k : Nat) : tri k + k < tri (k + 1) := by
  change tri k + k < tri k + (k + 1)
  exact Nat.add_lt_add_left (Nat.lt_succ_self k) (tri k)

private def cantorPair (p : Nat × Nat) : Nat :=
  tri (p.1 + p.2) + p.2

-- @begin:v1-c01-s04-prop-nat-prod-countable
theorem prop_nat_prod_equipotent_nat : Equipotent (Nat × Nat) Nat := by
  refine ⟨cantorPair, ?_, ?_⟩
  · -- 単射性：対角線番号 s = x + y が一意に定まり、そこから y, x も定まる
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    dsimp only [cantorPair] at heq
    have hsum_eq : x₁ + y₁ = x₂ + y₂ := by
      cases Nat.lt_trichotomy (x₁ + y₁) (x₂ + y₂) with
      | inl hlt =>
        have h1 : tri (x₁ + y₁) + y₁ < tri (x₁ + y₁ + 1) :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left y₁ x₁) _) (tri_lt_next _)
        have h2 : tri (x₁ + y₁ + 1) ≤ tri (x₂ + y₂) := tri_mono hlt
        have h3 : tri (x₁ + y₁) + y₁ < tri (x₂ + y₂) + y₂ :=
          Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
        exact False.elim (Nat.ne_of_lt h3 heq)
      | inr hrest =>
        cases hrest with
        | inl h => exact h
        | inr hgt =>
          have h1 : tri (x₂ + y₂) + y₂ < tri (x₂ + y₂ + 1) :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left y₂ x₂) _) (tri_lt_next _)
          have h2 : tri (x₂ + y₂ + 1) ≤ tri (x₁ + y₁) := tri_mono hgt
          have h3 : tri (x₂ + y₂) + y₂ < tri (x₁ + y₁) + y₁ :=
            Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
          exact False.elim (Nat.ne_of_lt h3 heq.symm)
    rw [hsum_eq] at heq
    have hy : y₁ = y₂ := Nat.add_left_cancel heq
    rw [hy] at hsum_eq
    have hx : x₁ = x₂ := Nat.add_right_cancel hsum_eq
    rw [hx, hy]
  · -- 全射性：n に関する帰納法で次の対角点へ進む
    intro n
    induction n with
    | zero => exact ⟨(0, 0), rfl⟩
    | succ k ih =>
      obtain ⟨⟨x, y⟩, hxy⟩ := ih
      cases x with
      | zero =>
        refine ⟨(y + 1, 0), ?_⟩
        dsimp only [cantorPair] at hxy ⊢
        rw [Nat.zero_add] at hxy
        rw [Nat.add_zero, Nat.add_zero]
        change tri y + (y + 1) = k + 1
        omega
      | succ x' =>
        refine ⟨(x', y + 1), ?_⟩
        dsimp only [cantorPair] at hxy ⊢
        have hsum : x' + (y + 1) = x' + 1 + y := by omega
        rw [hsum]
        omega
-- @end:v1-c01-s04-prop-nat-prod-countable

end MathTextbook.Vol1.Ch01
