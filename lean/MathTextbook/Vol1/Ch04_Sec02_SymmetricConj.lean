import MathTextbook.Vol1.Ch03_Sec02_WhyGroups

/-
  MathTextbook — 第1巻 第4章 4.2「対称群の共役類」
  互換・3 巡回置換・互いに素な置換の可換性・共役による型保存の形式証明。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02
open MathTextbook.Vol1.Ch03

universe u

/-- 互換 `(a b)`。 -/
def swap {X : Type u} [DecidableEq X] (a b : X) : Perm X :=
  ⟨fun x => if x = a then b else if x = b then a else x,
    (thm_bijective_iff_exists_inverse
      (fun x => if x = a then b else if x = b then a else x)).mpr
      ⟨fun x => if x = a then b else if x = b then a else x,
        fun x => by
          dsimp only
          by_cases h1 : x = a
          · rw [h1]; by_cases h2 : b = a <;> simp [h2]
          · by_cases h2 : x = b
            · rw [h2]; simp
            · simp [h1, h2],
        fun x => by
          dsimp only
          by_cases h1 : x = a
          · rw [h1]; by_cases h2 : b = a <;> simp [h2]
          · by_cases h2 : x = b
            · rw [h2]; simp
            · simp [h1, h2]⟩⟩

/-- 3 巡回置換 `(a b c)`（`a → b → c → a`, `a, b, c` は相異なると仮定）。 -/
def cycle3 {X : Type u} [DecidableEq X] (a b c : X)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : Perm X :=
  ⟨fun x => if x = a then b else if x = b then c else if x = c then a else x,
    (thm_bijective_iff_exists_inverse
      (fun x => if x = a then b else if x = b then c else if x = c then a else x)).mpr
      ⟨fun x => if x = b then a else if x = c then b else if x = a then c else x,
        fun x => by
          dsimp only
          by_cases h1 : x = a
          · rw [h1]; simp
          · by_cases h2 : x = b
            · rw [h2]; simp [hab.symm, hbc.symm]
            · by_cases h3 : x = c
              · rw [h3]; simp [hab, hca, hca.symm, hbc.symm]
              · simp [h1, h2, h3],
        fun x => by
          dsimp only
          by_cases h1 : x = b
          · rw [h1]; simp
          · by_cases h2 : x = c
            · rw [h2]; simp [hbc.symm, hab.symm]
            · by_cases h3 : x = a
              · rw [h3]; simp [hab, hca, hca.symm, hbc.symm]
              · simp [h1, h2, h3]⟩⟩

/-- 置換 `σ` の台（動点）`supp(σ) = { x | σ(x) ≠ x }`。 -/
def supp {X : Type u} (σ : Perm X) : Set X :=
  fun x => σ.val x ≠ x

-- =========================================================================
-- 4.2.1 互いに素な置換は可換
-- =========================================================================

-- @begin:v1-c04-s02-prop-disjoint-comm
theorem prop_disjoint_comm {X : Type u} (σ τ : Perm X)
    (hdisj : ∀ x : X, supp σ x → supp τ x → False) :
    σ * τ = τ * σ := by
  apply Perm.ext
  intro x
  show σ.val (τ.val x) = τ.val (σ.val x)
  have hτ_fix_σ : ∀ y : X, supp σ y → τ.val y = y :=
    fun y hy => Classical.byContradiction fun hne => hdisj y hy hne
  have hσ_fix_τ : ∀ y : X, supp τ y → σ.val y = y :=
    fun y hy => Classical.byContradiction fun hne => hdisj y hne hy
  cases Classical.em (σ.val x = x) with
  | inl hσx =>
    cases Classical.em (τ.val x = x) with
    | inl hτx => rw [hτx, hσx, hτx]
    | inr hτx =>
      have hτ_move : supp τ (τ.val x) := fun heq => hτx (τ.property.1 (τ.val x) x heq)
      rw [hσx, hσ_fix_τ (τ.val x) hτ_move]
  | inr hσx =>
    have hσ_move : supp σ (σ.val x) := fun heq => hσx (σ.property.1 (σ.val x) x heq)
    rw [hτ_fix_σ x hσx, hτ_fix_σ (σ.val x) hσ_move]
-- @end:v1-c04-s02-prop-disjoint-comm

-- =========================================================================
-- 4.2.2 共役による互換・3 巡回置換の変換公式
-- =========================================================================

-- @begin:v1-c04-s02-thm-conj-swap-cycle
theorem thm_conj_swap {X : Type u} [DecidableEq X] (σ : Perm X) (a b : X) :
    σ * swap a b * σ⁻¹ = swap (σ.val a) (σ.val b) := by
  have hinv_l : ∀ x, σ⁻¹.val (σ.val x) = x := fun x =>
    congrFun (congrArg Subtype.val (inv_gmul σ)) x
  have hinv_r : ∀ x, σ.val (σ⁻¹.val x) = x := fun x =>
    congrFun (congrArg Subtype.val (gmul_inv σ)) x
  apply Perm.ext
  intro x
  show σ.val ((swap a b).val (σ⁻¹.val x)) = (swap (σ.val a) (σ.val b)).val x
  dsimp only [swap]
  by_cases h1 : x = σ.val a
  · subst h1; simp [hinv_l]
  · by_cases h2 : x = σ.val b
    · subst h2
      have hba : σ⁻¹.val (σ.val b) = b := hinv_l b
      rw [hba]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, h1]
    · have hna : σ⁻¹.val x ≠ a := fun h => h1 (by rw [← h, hinv_r])
      have hnb : σ⁻¹.val x ≠ b := fun h => h2 (by rw [← h, hinv_r])
      simp [h1, h2, hna, hnb, hinv_r]

theorem thm_conj_cycle3 {X : Type u} [DecidableEq X] (σ : Perm X) (a b c : X)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    σ * cycle3 a b c hab hbc hca * σ⁻¹ =
      cycle3 (σ.val a) (σ.val b) (σ.val c)
        (fun h => hab (σ.property.1 a b h))
        (fun h => hbc (σ.property.1 b c h))
        (fun h => hca (σ.property.1 c a h)) := by
  have hinv_l : ∀ x, σ⁻¹.val (σ.val x) = x := fun x =>
    congrFun (congrArg Subtype.val (inv_gmul σ)) x
  have hinv_r : ∀ x, σ.val (σ⁻¹.val x) = x := fun x =>
    congrFun (congrArg Subtype.val (gmul_inv σ)) x
  apply Perm.ext
  intro x
  show σ.val ((cycle3 a b c hab hbc hca).val (σ⁻¹.val x)) =
    (cycle3 (σ.val a) (σ.val b) (σ.val c) _ _ _).val x
  dsimp only [cycle3]
  by_cases h1 : x = σ.val a
  · subst h1; simp [hinv_l]
  · by_cases h2 : x = σ.val b
    · subst h2; simp [hinv_l, hab.symm, h1]
    · by_cases h3 : x = σ.val c
      · subst h3; simp [hinv_l, hca, hbc.symm, h1, h2]
      · have hna : σ⁻¹.val x ≠ a := fun h => h1 (by rw [← h, hinv_r])
        have hnb : σ⁻¹.val x ≠ b := fun h => h2 (by rw [← h, hinv_r])
        have hnc : σ⁻¹.val x ≠ c := fun h => h3 (by rw [← h, hinv_r])
        simp [h1, h2, h3, hna, hnb, hnc, hinv_r]
-- @end:v1-c04-s02-thm-conj-swap-cycle

end MathTextbook.Vol1.Ch04
