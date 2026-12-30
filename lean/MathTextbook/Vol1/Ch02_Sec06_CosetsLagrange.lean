import MathTextbook.Vol1.Ch02_Sec05_Homomorphism
import MathTextbook.Vol1.Ch01_Sec02_WellDefined
import MathTextbook.Vol1.Ch01_Sec04_Cardinality

/-
  MathTextbook — 第1巻 第2章 2.6「同値関係と剰余類」
  左右の剰余類・全剰余類の対等性・ラグランジュの定理の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u

/-- 部分群 `H` の元の型（部分型 `{ x : G // x ∈ H }`）。 -/
abbrev Subgroup.Elem {G : Type u} [Group G] (H : Subgroup G) : Type u :=
  { x : G // H.carrier x }

/-- 部分群 `H.Elem` に誘導される群構造。 -/
instance {G : Type u} [Group G] (H : Subgroup G) : Group H.Elem where
  mul a b := ⟨a.val * b.val, H.mul_mem a.property b.property⟩
  one := ⟨e, H.one_mem⟩
  inv a := ⟨a.val⁻¹, H.inv_mem a.property⟩
  mul_assoc a b c := Subtype.ext (gmul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_gmul a.val)
  mul_one a := Subtype.ext (gmul_one a.val)
  inv_mul a := Subtype.ext (inv_gmul a.val)
  mul_inv a := Subtype.ext (gmul_inv a.val)

/-- 左剰余類 `aH = { x ∈ G | a⁻¹x ∈ H }`。 -/
def LeftCoset {G : Type u} [Group G] (H : Subgroup G) (a : G) : Set G :=
  fun x => H.carrier (a⁻¹ * x)

/-- 右剰余類 `Ha = { x ∈ G | xa⁻¹ ∈ H }`。 -/
def RightCoset {G : Type u} [Group G] (H : Subgroup G) (a : G) : Set G :=
  fun x => H.carrier (x * a⁻¹)

/-- 左剰余類を定める同値関係 `x ~ y ↔ x⁻¹y ∈ H`。 -/
def leftCosetSetoid {G : Type u} [Group G] (H : Subgroup G) : Setoid G where
  r x y := H.carrier (x⁻¹ * y)
  iseqv :=
    { refl := fun x => by
        rw [inv_gmul]
        exact H.one_mem
      symm := fun {x y} h => by
        have h' := H.inv_mem h
        rwa [prop_inv_mul_rev, prop_inv_inv] at h'
      trans := fun {x y z} hxy hyz => by
        have h := H.mul_mem hxy hyz
        have heq : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by
          calc
            (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * (y * (y⁻¹ * z)) := gmul_assoc _ _ _
            _ = x⁻¹ * ((y * y⁻¹) * z) := by rw [← gmul_assoc y y⁻¹ z]
            _ = x⁻¹ * (e * z) := by rw [gmul_inv]
            _ = x⁻¹ * z := by rw [one_gmul]
        rwa [heq] at h }

/-- 右剰余類を定める同値関係 `x ~ y ↔ yx⁻¹ ∈ H`。 -/
def rightCosetSetoid {G : Type u} [Group G] (H : Subgroup G) : Setoid G where
  r x y := H.carrier (y * x⁻¹)
  iseqv :=
    { refl := fun x => by
        rw [gmul_inv]
        exact H.one_mem
      symm := fun {x y} h => by
        have h' := H.inv_mem h
        rwa [prop_inv_mul_rev, prop_inv_inv] at h'
      trans := fun {x y z} hxy hyz => by
        have h := H.mul_mem hyz hxy
        have heq : (z * y⁻¹) * (y * x⁻¹) = z * x⁻¹ := by
          calc
            (z * y⁻¹) * (y * x⁻¹) = z * (y⁻¹ * (y * x⁻¹)) := gmul_assoc _ _ _
            _ = z * ((y⁻¹ * y) * x⁻¹) := by rw [← gmul_assoc y⁻¹ y x⁻¹]
            _ = z * (e * x⁻¹) := by rw [inv_gmul]
            _ = z * x⁻¹ := by rw [one_gmul]
        rwa [heq] at h }

-- =========================================================================
-- 2.6.1 左剰余類の同値関係と類別
-- =========================================================================

-- @begin:v1-c02-s06-prop-coset-equiv
theorem prop_left_coset_equiv_class {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    EquivClass (leftCosetSetoid H) a = LeftCoset H a := rfl

theorem prop_left_coset_mem_iff {G : Type u} [Group G] (H : Subgroup G) (a x : G) :
    LeftCoset H a x ↔ ∃ h : G, H.carrier h ∧ x = a * h := by
  constructor
  · intro hx
    refine ⟨a⁻¹ * x, hx, ?_⟩
    calc
      x = e * x := (one_gmul x).symm
      _ = (a * a⁻¹) * x := by rw [gmul_inv]
      _ = a * (a⁻¹ * x) := gmul_assoc _ _ _
  · rintro ⟨h, hh, rfl⟩
    show H.carrier (a⁻¹ * (a * h))
    rw [← gmul_assoc, inv_gmul, one_gmul]
    exact hh
-- @end:v1-c02-s06-prop-coset-equiv

-- =========================================================================
-- 2.6.2 剰余類と H の対等性・左右剰余類集合の対等性
-- =========================================================================

-- @begin:v1-c02-s06-prop-coset-equipotent
theorem prop_left_coset_equipotent_subgroup {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    Equipotent H.Elem { x : G // LeftCoset H a x } := by
  let f : H.Elem → { x : G // LeftCoset H a x } := fun h =>
    ⟨a * h.val, by
      show H.carrier (a⁻¹ * (a * h.val))
      rw [← gmul_assoc, inv_gmul, one_gmul]
      exact h.property⟩
  let g : { x : G // LeftCoset H a x } → H.Elem := fun x =>
    ⟨a⁻¹ * x.val, x.property⟩
  refine ⟨f, (thm_bijective_iff_exists_inverse f).mpr ⟨g, ?_, ?_⟩⟩
  · intro h
    apply Subtype.ext
    show a⁻¹ * (a * h.val) = h.val
    rw [← gmul_assoc, inv_gmul, one_gmul]
  · intro x
    apply Subtype.ext
    show a * (a⁻¹ * x.val) = x.val
    rw [← gmul_assoc, gmul_inv, one_gmul]

theorem prop_left_right_cosets_equipotent {G : Type u} [Group G] (H : Subgroup G) :
    Equipotent (Quotient (leftCosetSetoid H)) (Quotient (rightCosetSetoid H)) := by
  let f : Quotient (leftCosetSetoid H) → Quotient (rightCosetSetoid H) :=
    Quotient.lift (fun a => Quotient.mk (rightCosetSetoid H) a⁻¹) fun a b h => by
      apply Quotient.sound
      show H.carrier (b⁻¹ * (a⁻¹)⁻¹)
      rw [prop_inv_inv]
      have h' := H.inv_mem h
      rwa [prop_inv_mul_rev, prop_inv_inv] at h'
  let g : Quotient (rightCosetSetoid H) → Quotient (leftCosetSetoid H) :=
    Quotient.lift (fun a => Quotient.mk (leftCosetSetoid H) a⁻¹) fun a b h => by
      apply Quotient.sound
      show H.carrier ((a⁻¹)⁻¹ * b⁻¹)
      rw [prop_inv_inv]
      have h' := H.inv_mem h
      rwa [prop_inv_mul_rev, prop_inv_inv] at h'
  refine ⟨f, (thm_bijective_iff_exists_inverse f).mpr ⟨g, ?_, ?_⟩⟩
  · intro q
    refine Quotient.inductionOn q fun a => ?_
    show Quotient.mk (leftCosetSetoid H) (a⁻¹)⁻¹ = Quotient.mk (leftCosetSetoid H) a
    rw [prop_inv_inv]
  · intro q
    refine Quotient.inductionOn q fun a => ?_
    show Quotient.mk (rightCosetSetoid H) (a⁻¹)⁻¹ = Quotient.mk (rightCosetSetoid H) a
    rw [prop_inv_inv]
-- @end:v1-c02-s06-prop-coset-equipotent

-- =========================================================================
-- 2.6.3 ラグランジュの定理
-- =========================================================================

/-- 有限集合間の単射が存在すれば要素数は以下になる（鳩の巣原理の補助）。 -/
private theorem fin_inj_le : ∀ {a b : Nat}, (f : Fin a → Fin b) → Injective f → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, f, hf => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let g : Fin a → Fin b := fun i =>
      let j := f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩
      if hlt : j.val < (f last).val then
        ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
      else
        ⟨j.val - 1, by
          have hjne : j.val ≠ (f last).val := fun heq => by
            have hidx := hf ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩ last (Fin.ext heq)
            have : i.val = a := congrArg Fin.val hidx
            exact Nat.ne_of_lt i.isLt this
          have hgt : (f last).val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hjne.symm
          have hjlt : j.val < b + 1 := j.isLt
          omega⟩
    have hg : Injective g := by
      intro i₁ i₂ heq
      have hval := congrArg Fin.val heq
      dsimp only [g] at hval
      let j₁ := f ⟨i₁.val, Nat.lt_trans i₁.isLt (Nat.lt_succ_self a)⟩
      let j₂ := f ⟨i₂.val, Nat.lt_trans i₂.isLt (Nat.lt_succ_self a)⟩
      have hj₁_ne : j₁.val ≠ (f last).val := fun h =>
        Nat.ne_of_lt i₁.isLt (congrArg Fin.val (hf _ _ (Fin.ext h)))
      have hj₂_ne : j₂.val ≠ (f last).val := fun h =>
        Nat.ne_of_lt i₂.isLt (congrArg Fin.val (hf _ _ (Fin.ext h)))
      have hjeq : j₁ = j₂ := by
        apply Fin.ext
        by_cases h₁ : j₁.val < (f last).val <;> by_cases h₂ : j₂.val < (f last).val
        · rw [dite_eq_left h₁, dite_eq_left h₂] at hval; exact hval
        · rw [dite_eq_left h₁, dite_eq_right h₂] at hval; dsimp only at hval; omega
        · rw [dite_eq_right h₁, dite_eq_left h₂] at hval; dsimp only at hval; omega
        · rw [dite_eq_right h₁, dite_eq_right h₂] at hval; dsimp only at hval; omega
      have harg := hf _ _ hjeq
      exact Fin.ext (congrArg (fun x : Fin (a + 1) => x.val) harg)
    exact Nat.succ_le_succ (fin_inj_le g hg)

private theorem fin_equipotent_eq {a b : Nat} (h : Equipotent (Fin a) (Fin b)) : a = b := by
  obtain ⟨f, hf_bij⟩ := h
  obtain ⟨g, hg_bij⟩ := prop_equipotent_symm ⟨f, hf_bij⟩
  exact Nat.le_antisymm (fin_inj_le f hf_bij.1) (fin_inj_le g hg_bij.1)

-- @begin:v1-c02-s06-thm-lagrange
theorem thm_group_coset_decomp {G : Type u} [Group G] (H : Subgroup G) :
    Equipotent G (Quotient (leftCosetSetoid H) × H.Elem) := by
  let rep : Quotient (leftCosetSetoid H) → G :=
    fun q => Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q, Quotient.mk (leftCosetSetoid H) (rep q) = q :=
    fun q => Classical.choose_spec (Quotient.exists_rep q)
  let f : Quotient (leftCosetSetoid H) × H.Elem → G :=
    fun p => rep p.1 * p.2.val
  let g : G → Quotient (leftCosetSetoid H) × H.Elem :=
    fun x =>
      let q := Quotient.mk (leftCosetSetoid H) x
      (q, ⟨(rep q)⁻¹ * x, by
        have hrel : (leftCosetSetoid H).r (rep q) x := Quotient.exact (hrep q)
        exact hrel⟩)
  have hbij_f : Bijective f := by
    apply (thm_bijective_iff_exists_inverse f).mpr
    refine ⟨g, ?_, ?_⟩
    · rintro ⟨q, h⟩
      have hq : Quotient.mk (leftCosetSetoid H) (rep q * h.val) = q := by
        calc
          Quotient.mk (leftCosetSetoid H) (rep q * h.val)
              = Quotient.mk (leftCosetSetoid H) (rep q) := by
                symm
                apply Quotient.sound
                show H.carrier ((rep q)⁻¹ * (rep q * h.val))
                rw [← gmul_assoc, inv_gmul, one_gmul]
                exact h.property
          _ = q := hrep q
      dsimp only [f, g]
      apply Prod.ext
      · exact hq
      · apply Subtype.ext
        show (rep (Quotient.mk (leftCosetSetoid H) (rep q * h.val)))⁻¹ * (rep q * h.val) = h.val
        rw [hq, ← gmul_assoc, inv_gmul, one_gmul]
    · intro x
      dsimp only [f, g]
      rw [← gmul_assoc, gmul_inv, one_gmul]
  exact prop_equipotent_symm ⟨f, hbij_f⟩

theorem thm_lagrange {G : Type u} [Group G] (H : Subgroup G) {n m k : Nat}
    (hG : Equipotent G (Fin n))
    (hH : Equipotent H.Elem (Fin m))
    (hIdx : Equipotent (Quotient (leftCosetSetoid H)) (Fin k)) :
    n = k * m ∧ m ∣ n := by
  have hdecomp : Equipotent G (Quotient (leftCosetSetoid H) × H.Elem) := thm_group_coset_decomp H
  have hprod : Equipotent (Quotient (leftCosetSetoid H) × H.Elem) (Fin k × Fin m) := by
    obtain ⟨f₁, hf₁⟩ := hIdx
    obtain ⟨f₂, hf₂⟩ := hH
    obtain ⟨g₁, hl₁, hr₁⟩ := (thm_bijective_iff_exists_inverse f₁).mp hf₁
    obtain ⟨g₂, hl₂, hr₂⟩ := (thm_bijective_iff_exists_inverse f₂).mp hf₂
    refine ⟨fun p => (f₁ p.1, f₂ p.2), ?_⟩
    apply (thm_bijective_iff_exists_inverse _).mpr
    exact ⟨fun p => (g₁ p.1, g₂ p.2),
      fun p => Prod.ext (hl₁ p.1) (hl₂ p.2),
      fun p => Prod.ext (hr₁ p.1) (hr₂ p.2)⟩
  have hfin_prod : Equipotent (Fin k × Fin m) (Fin (k * m)) := by
    let φ : Fin k × Fin m → Fin (k * m) := fun ⟨i, j⟩ =>
      ⟨i.val * m + j.val, by
        have h1 : i.val + 1 ≤ k := i.isLt
        calc
          i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * m := by rw [Nat.succ_mul]
          _ ≤ k * m := Nat.mul_le_mul_right m h1⟩
    let ψ : Fin (k * m) → Fin k × Fin m := fun t =>
      have hm_pos : 0 < m := by
        cases m with
        | zero =>
          have : t.val < 0 := by simpa using t.isLt
          exact False.elim (Nat.not_lt_zero _ this)
        | succ m' => exact Nat.zero_lt_succ m'
      (⟨t.val / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr t.isLt⟩,
       ⟨t.val % m, Nat.mod_lt t.val hm_pos⟩)
    refine ⟨φ, (thm_bijective_iff_exists_inverse φ).mpr ⟨ψ, ?_, ?_⟩⟩
    · rintro ⟨i, j⟩
      have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      apply Prod.ext
      · apply Fin.ext
        show (i.val * m + j.val) / m = i.val
        rw [Nat.mul_comm i.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      · apply Fin.ext
        show (i.val * m + j.val) % m = j.val
        rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · intro t
      apply Fin.ext
      show (t.val / m) * m + t.val % m = t.val
      rw [Nat.mul_comm, Nat.div_add_mod]
  have hEqFin : Equipotent (Fin n) (Fin (k * m)) :=
    prop_equipotent_trans (prop_equipotent_symm hG)
      (prop_equipotent_trans hdecomp (prop_equipotent_trans hprod hfin_prod))
  have heq : n = k * m := fin_equipotent_eq hEqFin
  exact ⟨heq, ⟨k, by rw [Nat.mul_comm]; exact heq⟩⟩
-- @end:v1-c02-s06-thm-lagrange

end MathTextbook.Vol1.Ch02
