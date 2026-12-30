import MathTextbook.Vol1.Ch02_Sec06_CosetsLagrange

/-
  MathTextbook — 第1巻 第2章 2.8「正規部分群と剰余群」
  正規部分群の同値条件・剰余群の構成・指数 2 の部分群の正規性の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u v

/-- 部分群 `N` が正規部分群であること（`∀ g, x ∈ N → gxg⁻¹ ∈ N`）。 -/
def IsNormal {G : Type u} [Group G] (N : Subgroup G) : Prop :=
  ∀ g x : G, N.carrier x → N.carrier (g * x * g⁻¹)

-- =========================================================================
-- 2.8.1 正規部分群の同値条件
-- =========================================================================

-- @begin:v1-c02-s08-prop-normal-equiv
theorem prop_normal_iff_cosets_eq {G : Type u} [Group G] (N : Subgroup G) :
    IsNormal N ↔ ∀ g : G, LeftCoset N g = RightCoset N g := by
  constructor
  · intro hN g
    apply Set.ext
    intro x
    constructor
    · intro hx
      show N.carrier (x * g⁻¹)
      have h := hN g (g⁻¹ * x) hx
      have heq : g * (g⁻¹ * x) * g⁻¹ = x * g⁻¹ := by
        rw [← gmul_assoc g g⁻¹ x, gmul_inv, one_gmul]
      rwa [heq] at h
    · intro hx
      show N.carrier (g⁻¹ * x)
      have h := hN g⁻¹ (x * g⁻¹) hx
      have heq : g⁻¹ * (x * g⁻¹) * (g⁻¹)⁻¹ = g⁻¹ * x := by
        rw [prop_inv_inv, gmul_assoc g⁻¹ (x * g⁻¹) g, gmul_assoc x g⁻¹ g, inv_gmul, gmul_one]
      rwa [heq] at h
  · intro hcos g x hx
    have hL : LeftCoset N g (g * x) := by
      show N.carrier (g⁻¹ * (g * x))
      rw [← gmul_assoc, inv_gmul, one_gmul]
      exact hx
    rw [hcos g] at hL
    exact hL

theorem prop_normal_mul_compat {G : Type u} [Group G] (N : Subgroup G) (hN : IsNormal N)
    {a₁ a₂ b₁ b₂ : G}
    (ha : (leftCosetSetoid N).r a₁ a₂) (hb : (leftCosetSetoid N).r b₁ b₂) :
    (leftCosetSetoid N).r (a₁ * b₁) (a₂ * b₂) := by
  show N.carrier ((a₁ * b₁)⁻¹ * (a₂ * b₂))
  have heq : (a₁ * b₁)⁻¹ * (a₂ * b₂) = (b₁⁻¹ * (a₁⁻¹ * a₂) * (b₁⁻¹)⁻¹) * (b₁⁻¹ * b₂) := by
    rw [prop_inv_mul_rev, prop_inv_inv]
    simp only [gmul_assoc]
    rw [← gmul_assoc b₁ b₁⁻¹ b₂, gmul_inv, one_gmul]
  rw [heq]
  exact N.mul_mem (hN b₁⁻¹ (a₁⁻¹ * a₂) ha) hb
-- @end:v1-c02-s08-prop-normal-equiv

-- =========================================================================
-- 2.8.2 剰余群 G/N と自然な射影準同型
-- =========================================================================

-- @begin:v1-c02-s08-thm-quotient-group
@[instance_reducible]
def quotientGroup {G : Type u} [Group G] (N : Subgroup G) (hN : IsNormal N) :
    Group (Quotient (leftCosetSetoid N)) where
  mul := Quotient.lift₂
    (fun a b => Quotient.mk (leftCosetSetoid N) (a * b))
    (fun _ _ _ _ ha hb => Quotient.sound (prop_normal_mul_compat N hN ha hb))
  one := Quotient.mk (leftCosetSetoid N) e
  inv := Quotient.lift
    (fun a => Quotient.mk (leftCosetSetoid N) a⁻¹)
    (fun a b hab => by
      apply Quotient.sound
      show N.carrier ((a⁻¹)⁻¹ * b⁻¹)
      rw [prop_inv_inv]
      have h1 : N.carrier (b⁻¹ * a) := by
        have := N.inv_mem hab
        rwa [prop_inv_mul_rev, prop_inv_inv] at this
      have h2 := hN b (b⁻¹ * a) h1
      have heq : b * (b⁻¹ * a) * b⁻¹ = a * b⁻¹ := by
        rw [← gmul_assoc b b⁻¹ a, gmul_inv, one_gmul]
      rwa [heq] at h2)
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    exact congrArg (Quotient.mk (leftCosetSetoid N)) (gmul_assoc x y z)
  one_mul a := by
    refine Quotient.inductionOn a fun x => ?_
    exact congrArg (Quotient.mk (leftCosetSetoid N)) (one_gmul x)
  mul_one a := by
    refine Quotient.inductionOn a fun x => ?_
    exact congrArg (Quotient.mk (leftCosetSetoid N)) (gmul_one x)
  inv_mul a := by
    refine Quotient.inductionOn a fun x => ?_
    exact congrArg (Quotient.mk (leftCosetSetoid N)) (inv_gmul x)
  mul_inv a := by
    refine Quotient.inductionOn a fun x => ?_
    exact congrArg (Quotient.mk (leftCosetSetoid N)) (gmul_inv x)

def quotientMkHom {G : Type u} [Group G] (N : Subgroup G) (hN : IsNormal N) :
    @GroupHom G (Quotient (leftCosetSetoid N)) _ (quotientGroup N hN) :=
  @GroupHom.mk G (Quotient (leftCosetSetoid N)) _ (quotientGroup N hN)
    (Quotient.mk (leftCosetSetoid N))
    (fun _ _ => rfl)

theorem thm_quotient_mk_ker {G : Type u} [Group G] (N : Subgroup G) (hN : IsNormal N) :
    (@GroupHom.ker G (Quotient (leftCosetSetoid N)) _ (quotientGroup N hN) (quotientMkHom N hN)) = N := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    have hrel : (leftCosetSetoid N).r x e := Quotient.exact hx
    have hinv := N.inv_mem hrel
    rw [prop_inv_mul_rev, prop_inv_inv, prop_inv_one, one_gmul] at hinv
    exact hinv
  · intro hx
    show Quotient.mk (leftCosetSetoid N) x = Quotient.mk (leftCosetSetoid N) e
    apply Quotient.sound
    show N.carrier (x⁻¹ * e)
    rw [gmul_one]
    exact N.inv_mem hx

theorem thm_ker_isNormal {G : Type u} {H : Type v} [Group G] [Group H] (φ : GroupHom G H) :
    IsNormal φ.ker := by
  intro g x hx
  show φ.toFun (g * x * g⁻¹) = e
  rw [φ.map_mul, φ.map_mul, prop_hom_map_inv, hx, gmul_one, gmul_inv]
-- @end:v1-c02-s08-thm-quotient-group

-- =========================================================================
-- 2.8.3 指数 2 の部分群は正規である
-- =========================================================================

-- @begin:v1-c02-s08-prop-index-two-normal
theorem prop_index_two_normal {G : Type u} [Group G] (H : Subgroup G)
    (hidx2 : ∃ g₀ : G, ¬ H.carrier g₀ ∧ ∀ x : G, H.carrier x ∨ LeftCoset H g₀ x) :
    IsNormal H := by
  obtain ⟨g₀, hg₀_not, hcov⟩ := hidx2
  intro g x hx
  cases hcov g with
  | inl hg =>
    exact H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)
  | inr hgL =>
    cases hcov (g * x * g⁻¹) with
    | inl hmem => exact hmem
    | inr hL =>
      exfalso
      have hg_in : H.carrier (g⁻¹ * g₀) := by
        have := H.inv_mem hgL
        rwa [prop_inv_mul_rev, prop_inv_inv] at this
      have h1 : H.carrier (g₀⁻¹ * g) := hgL
      have hginv_not : ¬ H.carrier g⁻¹ := fun h =>
        hg₀_not (by
          have := H.mul_mem (H.inv_mem h) hg_in
          rwa [prop_inv_inv, ← gmul_assoc, gmul_inv, one_gmul] at this)
      have hx_g : H.carrier (x * g⁻¹) := by
        have hmul := H.mul_mem (H.inv_mem h1) hL
        have heq : (g₀⁻¹ * g)⁻¹ * (g₀⁻¹ * (g * x * g⁻¹)) = x * g⁻¹ := by
          rw [prop_inv_mul_rev, prop_inv_inv]
          simp only [gmul_assoc]
          rw [← gmul_assoc g₀ g₀⁻¹ _, gmul_inv, one_gmul, ← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul]
        rwa [heq] at hmul
      have : H.carrier g⁻¹ := by
        have := H.mul_mem (H.inv_mem hx) hx_g
        rwa [← gmul_assoc, inv_gmul, one_gmul] at this
      exact hginv_not this
-- @end:v1-c02-s08-prop-index-two-normal

end MathTextbook.Vol1.Ch02
