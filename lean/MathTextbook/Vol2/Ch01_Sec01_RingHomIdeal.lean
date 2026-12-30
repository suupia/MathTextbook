import MathTextbook.Vol1.Ch02_Sec02_RingField

/-
  MathTextbook — 第2巻 第1章 1.1「環の定義・準同型・部分環とイデアル」
  環準同型の基本保存則・単射判定・単項イデアルの最小性の形式証明。
-/

namespace MathTextbook.Vol2.Ch01.RingHomIdeal

open MathTextbook.Vol1.Ch02.RingSec

universe u v

/-- 単位元つき環の準同型。 -/
structure RingHom (R : Type u) (S : Type v) [Ring R] [Ring S] where
  toFun : R → S
  map_one : toFun Ring.one = Ring.one
  map_zero : toFun Ring.zero = Ring.zero
  map_add : ∀ a b, toFun (Ring.add a b) = Ring.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (Ring.mul a b) = Ring.mul (toFun a) (toFun b)

@[ext]
theorem RingHom.ext {R : Type u} {S : Type v} [Ring R] [Ring S]
    {f g : RingHom R S} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

/-- 両側イデアル。 -/
structure Ideal (R : Type u) [Ring R] where
  carrier : R → Prop
  zero_mem : carrier Ring.zero
  add_mem : ∀ {a b}, carrier a → carrier b → carrier (Ring.add a b)
  neg_mem : ∀ {a}, carrier a → carrier (Ring.neg a)
  mul_left_mem : ∀ r {a}, carrier a → carrier (Ring.mul r a)
  mul_right_mem : ∀ {a} r, carrier a → carrier (Ring.mul a r)

/-- 環準同型の核。 -/
def ker {R : Type u} {S : Type v} [Ring R] [Ring S] (f : RingHom R S) : Ideal R where
  carrier x := f.toFun x = Ring.zero
  zero_mem := f.map_zero
  add_mem ha hb := by
    rw [f.map_add, ha, hb, Ring.zero_add]
  neg_mem {a} ha := by
    have hsum : Ring.add (f.toFun (Ring.neg a)) (f.toFun a) = Ring.zero := by
      rw [← f.map_add, Ring.neg_add, f.map_zero]
    rw [ha, Ring.add_zero] at hsum
    exact hsum
  mul_left_mem r {a} ha := by
    rw [f.map_mul, ha, prop_ring_mul_zero]
  mul_right_mem {a} r ha := by
    rw [f.map_mul, ha, prop_ring_zero_mul]

-- =========================================================================
-- 1.1.1 環準同型の基本保存則
-- =========================================================================

-- @begin:v2-c01-s01-prop-ringhom-basic
theorem prop_ringhom_map_neg {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : RingHom R S) (a : R) :
    f.toFun (Ring.neg a) = Ring.neg (f.toFun a) := by
  have h : Ring.add (f.toFun a) (f.toFun (Ring.neg a)) = Ring.zero := by
    rw [← f.map_add, Ring.add_neg, f.map_zero]
  calc
    f.toFun (Ring.neg a)
        = Ring.add Ring.zero (f.toFun (Ring.neg a)) := (Ring.zero_add _).symm
    _ = Ring.add (Ring.add (Ring.neg (f.toFun a)) (f.toFun a)) (f.toFun (Ring.neg a)) := by
          rw [Ring.neg_add]
    _ = Ring.add (Ring.neg (f.toFun a)) (Ring.add (f.toFun a) (f.toFun (Ring.neg a))) :=
          Ring.add_assoc _ _ _
    _ = Ring.add (Ring.neg (f.toFun a)) Ring.zero := by rw [h]
    _ = Ring.neg (f.toFun a) := Ring.add_zero _

theorem prop_ringhom_map_sub {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : RingHom R S) (a b : R) :
    f.toFun (Ring.add a (Ring.neg b)) = Ring.add (f.toFun a) (Ring.neg (f.toFun b)) := by
  rw [f.map_add, prop_ringhom_map_neg]

theorem prop_ker_is_ideal {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : RingHom R S) : (ker f).carrier Ring.zero ∧
    (∀ r a, (ker f).carrier a → (ker f).carrier (Ring.mul r a)) ∧
    (∀ a r, (ker f).carrier a → (ker f).carrier (Ring.mul a r)) :=
  ⟨(ker f).zero_mem, fun r _ ha => (ker f).mul_left_mem r ha, fun _ r ha => (ker f).mul_right_mem r ha⟩
-- @end:v2-c01-s01-prop-ringhom-basic

-- =========================================================================
-- 1.1.2 環準同型の単射判定
-- =========================================================================

-- @begin:v2-c01-s01-thm-ringhom-inj-ker
theorem thm_ringhom_inj_iff_ker_trivial {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : RingHom R S) :
    (∀ a b, f.toFun a = f.toFun b → a = b) ↔
    (∀ a, (ker f).carrier a → a = Ring.zero) := by
  constructor
  · intro hinj a ha
    apply hinj a Ring.zero
    rw [ha, f.map_zero]
  · intro hker a b hab
    have hsub : (ker f).carrier (Ring.add a (Ring.neg b)) := by
      show f.toFun (Ring.add a (Ring.neg b)) = Ring.zero
      rw [prop_ringhom_map_sub, hab, Ring.add_neg]
    have hz : Ring.add a (Ring.neg b) = Ring.zero := hker _ hsub
    calc
      a = Ring.add a Ring.zero := (Ring.add_zero a).symm
      _ = Ring.add a (Ring.add (Ring.neg b) b) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.add a (Ring.neg b)) b := (Ring.add_assoc _ _ _).symm
      _ = Ring.add Ring.zero b := by rw [hz]
      _ = b := Ring.zero_add b
-- @end:v2-c01-s01-thm-ringhom-inj-ker

-- =========================================================================
-- 1.1.3 単項イデアル (a) の最小性
-- =========================================================================

/-- 可換環における単項イデアル `(a) = { r * a | r ∈ R }`。 -/
def principalIdeal {R : Type u} [CommRing R] (a : R) : Ideal R where
  carrier x := ∃ r : R, x = Ring.mul r a
  zero_mem := ⟨Ring.zero, (prop_ring_zero_mul a).symm⟩
  add_mem := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨Ring.add r s, (Ring.right_distrib r s a).symm⟩
  neg_mem := by
    rintro _ ⟨r, rfl⟩
    exact ⟨Ring.neg r, (prop_ring_neg_mul r a).symm⟩
  mul_left_mem s := by
    rintro _ ⟨r, rfl⟩
    exact ⟨Ring.mul s r, (Ring.mul_assoc s r a).symm⟩
  mul_right_mem {x} s hx := by
    obtain ⟨r, rfl⟩ := hx
    refine ⟨Ring.mul r s, ?_⟩
    calc
      Ring.mul (Ring.mul r a) s = Ring.mul r (Ring.mul a s) := Ring.mul_assoc r a s
      _ = Ring.mul r (Ring.mul s a) := by rw [CommRing.mul_comm a s]
      _ = Ring.mul (Ring.mul r s) a := (Ring.mul_assoc r s a).symm

-- @begin:v2-c01-s01-prop-principal-ideal
theorem prop_principal_ideal_min {R : Type u} [CommRing R] (a : R) (I : Ideal R) :
    I.carrier a ↔ (∀ x, (principalIdeal a).carrier x → I.carrier x) := by
  constructor
  · intro ha x ⟨r, hr⟩
    rw [hr]
    exact I.mul_left_mem r ha
  · intro hsub
    exact hsub a ⟨Ring.one, (Ring.one_mul a).symm⟩
-- @end:v2-c01-s01-prop-principal-ideal

end MathTextbook.Vol2.Ch01.RingHomIdeal
