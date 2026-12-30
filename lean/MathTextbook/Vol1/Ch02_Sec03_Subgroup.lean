import MathTextbook.Vol1.Ch02_Sec01_GroupDef

/-
  MathTextbook — 第1巻 第2章 2.3「部分群と生成元」
  部分群の判定条件・任意個数の共通部分・生成部分群（ガロア接続）の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u v

/-- 群 `G` の部分群を表す構造体。 -/
structure Subgroup (G : Type u) [Group G] where
  carrier : Set G
  one_mem : carrier e
  mul_mem : ∀ {a b : G}, carrier a → carrier b → carrier (a * b)
  inv_mem : ∀ {a : G}, carrier a → carrier a⁻¹

theorem Subgroup.ext {G : Type u} [Group G] {H K : Subgroup G}
    (h : ∀ x : G, H.carrier x ↔ K.carrier x) : H = K := by
  cases H
  cases K
  have hc := Set.ext h
  subst hc
  rfl

-- =========================================================================
-- 2.3.1 部分群の 1 ステップ判定条件
-- =========================================================================

-- @begin:v1-c02-s03-prop-subgroup-criterion
theorem prop_subgroup_criterion {G : Type u} [Group G] (S : Set G) :
    ((∃ x : G, S x) ∧ ∀ a b : G, S a → S b → S (a * b⁻¹)) ↔
      ∃ H : Subgroup G, H.carrier = S := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, hsub⟩
    have hone : S e := by
      have h := hsub x0 x0 hx0 hx0
      rwa [gmul_inv] at h
    have hinv : ∀ {a : G}, S a → S a⁻¹ := by
      intro a ha
      have h := hsub e a hone ha
      rwa [one_gmul] at h
    have hmul : ∀ {a b : G}, S a → S b → S (a * b) := by
      intro a b ha hb
      have h := hsub a b⁻¹ ha (hinv hb)
      rwa [prop_inv_inv] at h
    exact ⟨⟨S, hone, hmul, hinv⟩, rfl⟩
  · rintro ⟨H, rfl⟩
    exact ⟨⟨e, H.one_mem⟩, fun a b ha hb => H.mul_mem ha (H.inv_mem hb)⟩
-- @end:v1-c02-s03-prop-subgroup-criterion

-- =========================================================================
-- 2.3.2 部分群族の共通部分
-- =========================================================================

-- @begin:v1-c02-s03-prop-subgroup-inter
def subgroupInter {G : Type u} [Group G] {I : Type v} (F : I → Subgroup G) : Subgroup G where
  carrier x := ∀ i : I, (F i).carrier x
  one_mem i := (F i).one_mem
  mul_mem ha hb i := (F i).mul_mem (ha i) (hb i)
  inv_mem ha i := (F i).inv_mem (ha i)

theorem prop_subgroup_inter_mem_iff {G : Type u} [Group G] {I : Type v}
    (F : I → Subgroup G) (x : G) :
    (subgroupInter F).carrier x ↔ ∀ i : I, (F i).carrier x := Iff.rfl
-- @end:v1-c02-s03-prop-subgroup-inter

-- =========================================================================
-- 2.3.3 部分集合によって生成される部分群
-- =========================================================================

-- @begin:v1-c02-s03-thm-generated-subgroup
def Subgroup.closure {G : Type u} [Group G] (S : Set G) : Subgroup G where
  carrier x := ∀ H : Subgroup G, Set.subset S H.carrier → H.carrier x
  one_mem _ _ := Subgroup.one_mem _
  mul_mem ha hb H hSH := H.mul_mem (ha H hSH) (hb H hSH)
  inv_mem ha H hSH := H.inv_mem (ha H hSH)

theorem thm_subset_closure {G : Type u} [Group G] (S : Set G) :
    Set.subset S (Subgroup.closure S).carrier :=
  fun _ hx _ hSH => hSH _ hx

theorem thm_closure_le_iff {G : Type u} [Group G] (S : Set G) (H : Subgroup G) :
    Set.subset (Subgroup.closure S).carrier H.carrier ↔ Set.subset S H.carrier := by
  constructor
  · intro h x hx
    exact h x (thm_subset_closure S x hx)
  · intro hSH x hx
    exact hx H hSH
-- @end:v1-c02-s03-thm-generated-subgroup

end MathTextbook.Vol1.Ch02
