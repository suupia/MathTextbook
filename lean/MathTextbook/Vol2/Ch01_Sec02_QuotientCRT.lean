import MathTextbook.Vol2.Ch01_Sec01_RingHomIdeal

/-
  MathTextbook — 第2巻 第1章 1.2「剰余環・準同型定理・中国剰余定理」
  剰余環の構成と普遍性・環の第1準同型定理・中国剰余定理の形式証明。
-/

namespace MathTextbook.Vol2.Ch01.QuotientCRT

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal

universe u v

/-- イデアル `I` による合同関係：`a - b ∈ I`。 -/
def idealSetoid {R : Type u} [Ring R] (I : Ideal R) : Setoid R where
  r a b := I.carrier (Ring.add a (Ring.neg b))
  iseqv := {
    refl a := by
      rw [Ring.add_neg]
      exact I.zero_mem
    symm := by
      intro a b hab
      have h := I.neg_mem hab
      have heq : Ring.neg (Ring.add a (Ring.neg b)) = Ring.add b (Ring.neg a) := by
        have hsum : Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg a)) = Ring.zero := by
          calc
            Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg a))
                = Ring.add a (Ring.add (Ring.neg b) (Ring.add b (Ring.neg a))) := Ring.add_assoc _ _ _
            _ = Ring.add a (Ring.add (Ring.add (Ring.neg b) b) (Ring.neg a)) := by
                  rw [← Ring.add_assoc (Ring.neg b) b (Ring.neg a)]
            _ = Ring.add a (Ring.add Ring.zero (Ring.neg a)) := by rw [Ring.neg_add]
            _ = Ring.add a (Ring.neg a) := by rw [Ring.zero_add]
            _ = Ring.zero := Ring.add_neg a
        calc
          Ring.neg (Ring.add a (Ring.neg b))
              = Ring.add (Ring.neg (Ring.add a (Ring.neg b))) Ring.zero := (Ring.add_zero _).symm
          _ = Ring.add (Ring.neg (Ring.add a (Ring.neg b)))
                (Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg a))) := by rw [hsum]
          _ = Ring.add (Ring.add (Ring.neg (Ring.add a (Ring.neg b))) (Ring.add a (Ring.neg b)))
                (Ring.add b (Ring.neg a)) := (Ring.add_assoc _ _ _).symm
          _ = Ring.add Ring.zero (Ring.add b (Ring.neg a)) := by rw [Ring.neg_add]
          _ = Ring.add b (Ring.neg a) := Ring.zero_add _
      rwa [heq] at h
    trans := by
      intro a b c hab hbc
      have h := I.add_mem hab hbc
      have heq : Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg c))
          = Ring.add a (Ring.neg c) := by
        calc
          Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg c))
              = Ring.add a (Ring.add (Ring.neg b) (Ring.add b (Ring.neg c))) := Ring.add_assoc _ _ _
          _ = Ring.add a (Ring.add (Ring.add (Ring.neg b) b) (Ring.neg c)) := by
                rw [← Ring.add_assoc (Ring.neg b) b (Ring.neg c)]
          _ = Ring.add a (Ring.add Ring.zero (Ring.neg c)) := by rw [Ring.neg_add]
          _ = Ring.add a (Ring.neg c) := by rw [Ring.zero_add]
      rwa [heq] at h
  }

/-- 剰余環 `R / I`。 -/
def QuotRing {R : Type u} [Ring R] (I : Ideal R) : Type u :=
  Quotient (idealSetoid I)

/-- 商射影 `π : R → R / I`。 -/
def mkQ {R : Type u} [Ring R] (I : Ideal R) (a : R) : QuotRing I :=
  Quotient.mk (idealSetoid I) a

private theorem neg_add_comm {R : Type u} [Ring R] (a b : R) :
    Ring.neg (Ring.add a b) = Ring.add (Ring.neg a) (Ring.neg b) := by
  have hsum : Ring.add (Ring.add a b) (Ring.add (Ring.neg a) (Ring.neg b)) = Ring.zero := by
    calc
      Ring.add (Ring.add a b) (Ring.add (Ring.neg a) (Ring.neg b))
          = Ring.add a (Ring.add b (Ring.add (Ring.neg a) (Ring.neg b))) := Ring.add_assoc _ _ _
      _ = Ring.add a (Ring.add (Ring.add b (Ring.neg a)) (Ring.neg b)) := by rw [← Ring.add_assoc b]
      _ = Ring.add a (Ring.add (Ring.add (Ring.neg a) b) (Ring.neg b)) := by rw [Ring.add_comm b (Ring.neg a)]
      _ = Ring.add a (Ring.add (Ring.neg a) (Ring.add b (Ring.neg b))) := by rw [Ring.add_assoc (Ring.neg a)]
      _ = Ring.add a (Ring.add (Ring.neg a) Ring.zero) := by rw [Ring.add_neg]
      _ = Ring.add a (Ring.neg a) := by rw [Ring.add_zero]
      _ = Ring.zero := Ring.add_neg a
  calc
    Ring.neg (Ring.add a b)
        = Ring.add (Ring.neg (Ring.add a b)) Ring.zero := (Ring.add_zero _).symm
    _ = Ring.add (Ring.neg (Ring.add a b)) (Ring.add (Ring.add a b) (Ring.add (Ring.neg a) (Ring.neg b))) := by rw [hsum]
    _ = Ring.add (Ring.add (Ring.neg (Ring.add a b)) (Ring.add a b)) (Ring.add (Ring.neg a) (Ring.neg b)) := (Ring.add_assoc _ _ _).symm
    _ = Ring.add Ring.zero (Ring.add (Ring.neg a) (Ring.neg b)) := by rw [Ring.neg_add]
    _ = Ring.add (Ring.neg a) (Ring.neg b) := Ring.zero_add _

private theorem neg_neg_ring {R : Type u} [Ring R] (a : R) :
    Ring.neg (Ring.neg a) = a := by
  calc
    Ring.neg (Ring.neg a)
        = Ring.add (Ring.neg (Ring.neg a)) Ring.zero := (Ring.add_zero _).symm
    _ = Ring.add (Ring.neg (Ring.neg a)) (Ring.add (Ring.neg a) a) := by rw [Ring.neg_add]
    _ = Ring.add (Ring.add (Ring.neg (Ring.neg a)) (Ring.neg a)) a := (Ring.add_assoc _ _ _).symm
    _ = Ring.add Ring.zero a := by rw [Ring.neg_add]
    _ = a := Ring.zero_add a

private theorem sub_add_sub {R : Type u} [Ring R] (a₁ a₂ b₁ b₂ : R) :
    Ring.add (Ring.add a₁ b₁) (Ring.neg (Ring.add a₂ b₂))
      = Ring.add (Ring.add a₁ (Ring.neg a₂)) (Ring.add b₁ (Ring.neg b₂)) := by
  rw [neg_add_comm]
  calc
    Ring.add (Ring.add a₁ b₁) (Ring.add (Ring.neg a₂) (Ring.neg b₂))
        = Ring.add a₁ (Ring.add b₁ (Ring.add (Ring.neg a₂) (Ring.neg b₂))) := Ring.add_assoc _ _ _
    _ = Ring.add a₁ (Ring.add (Ring.add b₁ (Ring.neg a₂)) (Ring.neg b₂)) := by rw [← Ring.add_assoc b₁]
    _ = Ring.add a₁ (Ring.add (Ring.add (Ring.neg a₂) b₁) (Ring.neg b₂)) := by rw [Ring.add_comm b₁ (Ring.neg a₂)]
    _ = Ring.add a₁ (Ring.add (Ring.neg a₂) (Ring.add b₁ (Ring.neg b₂))) := by rw [Ring.add_assoc (Ring.neg a₂)]
    _ = Ring.add (Ring.add a₁ (Ring.neg a₂)) (Ring.add b₁ (Ring.neg b₂)) := (Ring.add_assoc _ _ _).symm

-- =========================================================================
-- 1.2.1 剰余環の環構造と普遍性
-- =========================================================================

-- @begin:v2-c01-s02-thm-quotient-ring
instance quotRingInst {R : Type u} [Ring R] (I : Ideal R) : Ring (QuotRing I) where
  add := Quotient.lift₂ (fun a b => mkQ I (Ring.add a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    show I.carrier (Ring.add (Ring.add a₁ b₁) (Ring.neg (Ring.add a₂ b₂)))
    rw [sub_add_sub]
    exact I.add_mem ha hb
  zero := mkQ I Ring.zero
  neg := Quotient.lift (fun a => mkQ I (Ring.neg a)) fun a b hab => by
    apply Quotient.sound
    show I.carrier (Ring.add (Ring.neg a) (Ring.neg (Ring.neg b)))
    rw [neg_neg_ring, Ring.add_comm]
    have h := I.neg_mem hab
    rw [neg_add_comm, neg_neg_ring, Ring.add_comm] at h
    exact h
  mul := Quotient.lift₂ (fun a b => mkQ I (Ring.mul a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    show I.carrier (Ring.add (Ring.mul a₁ b₁) (Ring.neg (Ring.mul a₂ b₂)))
    have hdecomp : Ring.add (Ring.mul a₁ b₁) (Ring.neg (Ring.mul a₂ b₂))
        = Ring.add (Ring.mul (Ring.add a₁ (Ring.neg a₂)) b₁)
                   (Ring.mul a₂ (Ring.add b₁ (Ring.neg b₂))) := by
      rw [Ring.right_distrib, Ring.left_distrib, prop_ring_neg_mul, prop_ring_mul_neg]
      calc
        Ring.add (Ring.mul a₁ b₁) (Ring.neg (Ring.mul a₂ b₂))
            = Ring.add (Ring.mul a₁ b₁) (Ring.add Ring.zero (Ring.neg (Ring.mul a₂ b₂))) := by rw [Ring.zero_add]
        _ = Ring.add (Ring.mul a₁ b₁) (Ring.add (Ring.add (Ring.neg (Ring.mul a₂ b₁)) (Ring.mul a₂ b₁))
              (Ring.neg (Ring.mul a₂ b₂))) := by rw [Ring.neg_add]
        _ = Ring.add (Ring.mul a₁ b₁) (Ring.add (Ring.neg (Ring.mul a₂ b₁))
              (Ring.add (Ring.mul a₂ b₁) (Ring.neg (Ring.mul a₂ b₂)))) := by rw [Ring.add_assoc (Ring.neg _)]
        _ = Ring.add (Ring.add (Ring.mul a₁ b₁) (Ring.neg (Ring.mul a₂ b₁)))
              (Ring.add (Ring.mul a₂ b₁) (Ring.neg (Ring.mul a₂ b₂))) := (Ring.add_assoc _ _ _).symm
    rw [hdecomp]
    exact I.add_mem (I.mul_right_mem b₁ ha) (I.mul_left_mem a₂ hb)
  one := mkQ I Ring.one
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    exact congrArg (mkQ I) (Ring.add_assoc x y z)
  zero_add := fun a => Quotient.inductionOn a fun x => congrArg (mkQ I) (Ring.zero_add x)
  add_zero := fun a => Quotient.inductionOn a fun x => congrArg (mkQ I) (Ring.add_zero x)
  neg_add := fun a => Quotient.inductionOn a fun x => congrArg (mkQ I) (Ring.neg_add x)
  add_neg := fun a => Quotient.inductionOn a fun x => congrArg (mkQ I) (Ring.add_neg x)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => congrArg (mkQ I) (Ring.add_comm x y)
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg (mkQ I) (Ring.mul_assoc x y z)
  one_mul := fun a => Quotient.inductionOn a fun x => congrArg (mkQ I) (Ring.one_mul x)
  mul_one := fun a => Quotient.inductionOn a fun x => congrArg (mkQ I) (Ring.mul_one x)
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg (mkQ I) (Ring.left_distrib x y z)
  right_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => congrArg (mkQ I) (Ring.right_distrib x y z)

def quotProj {R : Type u} [Ring R] (I : Ideal R) : RingHom R (QuotRing I) where
  toFun := mkQ I
  map_one := rfl
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def quotLift {R : Type u} {S : Type v} [Ring R] [Ring S] (I : Ideal R)
    (f : RingHom R S) (hI : ∀ x, I.carrier x → f.toFun x = Ring.zero) :
    RingHom (QuotRing I) S where
  toFun := Quotient.lift f.toFun fun a b hab => by
    have hsub : f.toFun (Ring.add a (Ring.neg b)) = Ring.zero := hI _ hab
    rw [prop_ringhom_map_sub] at hsub
    calc
      f.toFun a = Ring.add (f.toFun a) Ring.zero := (Ring.add_zero _).symm
      _ = Ring.add (f.toFun a) (Ring.add (Ring.neg (f.toFun b)) (f.toFun b)) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.add (f.toFun a) (Ring.neg (f.toFun b))) (f.toFun b) := (Ring.add_assoc _ _ _).symm
      _ = Ring.add Ring.zero (f.toFun b) := by rw [hsub]
      _ = f.toFun b := Ring.zero_add _
  map_one := f.map_one
  map_zero := f.map_zero
  map_add a b := Quotient.inductionOn₂ a b fun x y => f.map_add x y
  map_mul a b := Quotient.inductionOn₂ a b fun x y => f.map_mul x y

theorem thm_quotient_ring_univ {R : Type u} {S : Type v} [Ring R] [Ring S]
    (I : Ideal R) (f : RingHom R S) (hI : ∀ x, I.carrier x → f.toFun x = Ring.zero) :
    ∃ g : RingHom (QuotRing I) S,
      (∀ x : R, g.toFun (mkQ I x) = f.toFun x) ∧
      (∀ g' : RingHom (QuotRing I) S, (∀ x : R, g'.toFun (mkQ I x) = f.toFun x) → g' = g) := by
  refine ⟨quotLift I f hI, fun _ => rfl, ?_⟩
  intro g hg
  apply RingHom.ext
  intro q
  exact Quotient.inductionOn q hg
-- @end:v2-c01-s02-thm-quotient-ring

-- =========================================================================
-- 1.2.2 環の第 1 準同型定理
-- =========================================================================

/-- 環準同型の像部分環の担い手型。 -/
def ImgSubring {R : Type u} {S : Type v} [Ring R] [Ring S] (f : RingHom R S) : Type v :=
  { y : S // ∃ x : R, f.toFun x = y }

instance imgRingInst {R : Type u} {S : Type v} [Ring R] [Ring S] (f : RingHom R S) :
    Ring (ImgSubring f) where
  add a b := ⟨Ring.add a.val b.val, by
    obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
    exact ⟨Ring.add x y, by rw [f.map_add, hx, hy]⟩⟩
  zero := ⟨Ring.zero, ⟨Ring.zero, f.map_zero⟩⟩
  neg a := ⟨Ring.neg a.val, by
    obtain ⟨x, hx⟩ := a.property
    exact ⟨Ring.neg x, by rw [prop_ringhom_map_neg, hx]⟩⟩
  mul a b := ⟨Ring.mul a.val b.val, by
    obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
    exact ⟨Ring.mul x y, by rw [f.map_mul, hx, hy]⟩⟩
  one := ⟨Ring.one, ⟨Ring.one, f.map_one⟩⟩
  add_assoc a b c := Subtype.ext (Ring.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (Ring.zero_add a.val)
  add_zero a := Subtype.ext (Ring.add_zero a.val)
  neg_add a := Subtype.ext (Ring.neg_add a.val)
  add_neg a := Subtype.ext (Ring.add_neg a.val)
  add_comm a b := Subtype.ext (Ring.add_comm a.val b.val)
  mul_assoc a b c := Subtype.ext (Ring.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (Ring.one_mul a.val)
  mul_one a := Subtype.ext (Ring.mul_one a.val)
  left_distrib a b c := Subtype.ext (Ring.left_distrib a.val b.val c.val)
  right_distrib a b c := Subtype.ext (Ring.right_distrib a.val b.val c.val)

-- @begin:v2-c01-s02-thm-first-iso-ring
theorem thm_first_iso_ring {R : Type u} {S : Type v} [Ring R] [Ring S] (f : RingHom R S) :
    ∃ g : RingHom (QuotRing (ker f)) (ImgSubring f),
      (∀ q₁ q₂, g.toFun q₁ = g.toFun q₂ → q₁ = q₂) ∧
      (∀ y, ∃ q, g.toFun q = y) := by
  let fImg : RingHom R (ImgSubring f) := {
    toFun := fun x => ⟨f.toFun x, ⟨x, rfl⟩⟩
    map_one := Subtype.ext f.map_one
    map_zero := Subtype.ext f.map_zero
    map_add := fun a b => Subtype.ext (f.map_add a b)
    map_mul := fun a b => Subtype.ext (f.map_mul a b)
  }
  let g := quotLift (ker f) fImg fun x hx => Subtype.ext hx
  refine ⟨g, ?_, ?_⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) heq
    apply Quotient.sound
    show f.toFun (Ring.add a (Ring.neg b)) = Ring.zero
    have hf : f.toFun a = f.toFun b := congrArg Subtype.val hab
    rw [prop_ringhom_map_sub, hf, Ring.add_neg]
  · intro ⟨y, ⟨x, hx⟩⟩
    exact ⟨mkQ (ker f) x, Subtype.ext hx⟩
-- @end:v2-c01-s02-thm-first-iso-ring

-- =========================================================================
-- 1.2.3 中国剰余定理（環版）
-- =========================================================================

/-- 直積環。 -/
instance prodRingInst {R : Type u} {S : Type v} [Ring R] [Ring S] : Ring (R × S) where
  add p q := (Ring.add p.1 q.1, Ring.add p.2 q.2)
  zero := (Ring.zero, Ring.zero)
  neg p := (Ring.neg p.1, Ring.neg p.2)
  mul p q := (Ring.mul p.1 q.1, Ring.mul p.2 q.2)
  one := (Ring.one, Ring.one)
  add_assoc a b c := Prod.ext (Ring.add_assoc a.1 b.1 c.1) (Ring.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Ring.zero_add a.1) (Ring.zero_add a.2)
  add_zero a := Prod.ext (Ring.add_zero a.1) (Ring.add_zero a.2)
  neg_add a := Prod.ext (Ring.neg_add a.1) (Ring.neg_add a.2)
  add_neg a := Prod.ext (Ring.add_neg a.1) (Ring.add_neg a.2)
  add_comm a b := Prod.ext (Ring.add_comm a.1 b.1) (Ring.add_comm a.2 b.2)
  mul_assoc a b c := Prod.ext (Ring.mul_assoc a.1 b.1 c.1) (Ring.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (Ring.one_mul a.1) (Ring.one_mul a.2)
  mul_one a := Prod.ext (Ring.mul_one a.1) (Ring.mul_one a.2)
  left_distrib a b c := Prod.ext (Ring.left_distrib a.1 b.1 c.1) (Ring.left_distrib a.2 b.2 c.2)
  right_distrib a b c := Prod.ext (Ring.right_distrib a.1 b.1 c.1) (Ring.right_distrib a.2 b.2 c.2)

/-- 2 つのイデアルの共通部分。 -/
def interIdeal {R : Type u} [Ring R] (I J : Ideal R) : Ideal R where
  carrier x := I.carrier x ∧ J.carrier x
  zero_mem := ⟨I.zero_mem, J.zero_mem⟩
  add_mem ha hb := ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2 hb.2⟩
  neg_mem ha := ⟨I.neg_mem ha.1, J.neg_mem ha.2⟩
  mul_left_mem r {_} ha := ⟨I.mul_left_mem r ha.1, J.mul_left_mem r ha.2⟩
  mul_right_mem {_} r ha := ⟨I.mul_right_mem r ha.1, J.mul_right_mem r ha.2⟩

-- @begin:v2-c01-s02-thm-crt-ring
theorem thm_crt_ring {R : Type u} [Ring R] (I J : Ideal R)
    (hcop : ∃ u v : R, I.carrier u ∧ J.carrier v ∧ Ring.add u v = Ring.one) :
    ∃ g : RingHom (QuotRing (interIdeal I J)) (QuotRing I × QuotRing J),
      (∀ q₁ q₂, g.toFun q₁ = g.toFun q₂ → q₁ = q₂) ∧
      (∀ p, ∃ q, g.toFun q = p) := by
  let diag : RingHom R (QuotRing I × QuotRing J) := {
    toFun := fun r => (mkQ I r, mkQ J r)
    map_one := rfl
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
  }
  have hker : ∀ x, (interIdeal I J).carrier x → diag.toFun x = Ring.zero := by
    intro x ⟨hxI, hxJ⟩
    apply Prod.ext
    · apply Quotient.sound
      show I.carrier (Ring.add x (Ring.neg Ring.zero))
      have hz : Ring.neg (Ring.zero : R) = Ring.zero := by
        calc Ring.neg Ring.zero = Ring.add Ring.zero (Ring.neg Ring.zero) := (Ring.zero_add _).symm
          _ = Ring.zero := Ring.add_neg Ring.zero
      rw [hz, Ring.add_zero]; exact hxI
    · apply Quotient.sound
      show J.carrier (Ring.add x (Ring.neg Ring.zero))
      have hz : Ring.neg (Ring.zero : R) = Ring.zero := by
        calc Ring.neg Ring.zero = Ring.add Ring.zero (Ring.neg Ring.zero) := (Ring.zero_add _).symm
          _ = Ring.zero := Ring.add_neg Ring.zero
      rw [hz, Ring.add_zero]; exact hxJ
  let g := quotLift (interIdeal I J) diag hker
  refine ⟨g, ?_, ?_⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) heq
    have hI : mkQ I a = mkQ I b := congrArg Prod.fst hab
    have hJ : mkQ J a = mkQ J b := congrArg Prod.snd hab
    apply Quotient.sound
    exact ⟨Quotient.exact (s := idealSetoid I) hI, Quotient.exact (s := idealSetoid J) hJ⟩
  · intro ⟨qa, qb⟩
    refine Quotient.inductionOn₂ qa qb fun a b => ?_
    obtain ⟨u, v, hu, hv, huv⟩ := hcop
    let x := Ring.add (Ring.mul a v) (Ring.mul b u)
    refine ⟨mkQ (interIdeal I J) x, ?_⟩
    apply Prod.ext
    · apply Quotient.sound
      show I.carrier (Ring.add x (Ring.neg a))
      have hcalc : Ring.add x (Ring.neg a)
          = Ring.add (Ring.mul (Ring.neg a) u) (Ring.mul b u) := by
        calc
          Ring.add (Ring.add (Ring.mul a v) (Ring.mul b u)) (Ring.neg a)
              = Ring.add (Ring.add (Ring.mul a v) (Ring.neg a)) (Ring.mul b u) := by
                rw [Ring.add_assoc, Ring.add_comm (Ring.mul b u), ← Ring.add_assoc]
          _ = Ring.add (Ring.add (Ring.mul a v) (Ring.neg (Ring.mul a (Ring.add u v)))) (Ring.mul b u) := by
                rw [huv, Ring.mul_one]
          _ = Ring.add (Ring.add (Ring.mul a v) (Ring.add (Ring.neg (Ring.mul a u)) (Ring.neg (Ring.mul a v))))
                (Ring.mul b u) := by rw [Ring.left_distrib, neg_add_comm]
          _ = Ring.add (Ring.add (Ring.add (Ring.mul a v) (Ring.neg (Ring.mul a v))) (Ring.neg (Ring.mul a u)))
                (Ring.mul b u) := by
              congr 1
              rw [Ring.add_assoc, Ring.add_comm (Ring.neg (Ring.mul a u)) (Ring.neg (Ring.mul a v)), ← Ring.add_assoc]
          _ = Ring.add (Ring.neg (Ring.mul a u)) (Ring.mul b u) := by rw [Ring.add_neg, Ring.zero_add]
          _ = Ring.add (Ring.mul (Ring.neg a) u) (Ring.mul b u) := by rw [prop_ring_neg_mul]
      rw [hcalc]
      exact I.add_mem (I.mul_left_mem (Ring.neg a) hu) (I.mul_left_mem b hu)
    · apply Quotient.sound
      show J.carrier (Ring.add x (Ring.neg b))
      have hcalc : Ring.add x (Ring.neg b)
          = Ring.add (Ring.mul a v) (Ring.mul (Ring.neg b) v) := by
        calc
          Ring.add (Ring.add (Ring.mul a v) (Ring.mul b u)) (Ring.neg b)
              = Ring.add (Ring.mul a v) (Ring.add (Ring.mul b u) (Ring.neg b)) := Ring.add_assoc _ _ _
          _ = Ring.add (Ring.mul a v) (Ring.add (Ring.mul b u) (Ring.neg (Ring.mul b (Ring.add u v)))) := by
                rw [huv, Ring.mul_one]
          _ = Ring.add (Ring.mul a v)
                (Ring.add (Ring.mul b u) (Ring.add (Ring.neg (Ring.mul b u)) (Ring.neg (Ring.mul b v)))) := by
                rw [Ring.left_distrib, neg_add_comm]
          _ = Ring.add (Ring.mul a v)
                (Ring.add (Ring.add (Ring.mul b u) (Ring.neg (Ring.mul b u))) (Ring.neg (Ring.mul b v))) := by
                rw [← Ring.add_assoc (Ring.mul b u)]
          _ = Ring.add (Ring.mul a v) (Ring.neg (Ring.mul b v)) := by rw [Ring.add_neg, Ring.zero_add]
          _ = Ring.add (Ring.mul a v) (Ring.mul (Ring.neg b) v) := by rw [prop_ring_neg_mul]
      rw [hcalc]
      exact J.add_mem (J.mul_left_mem a hv) (J.mul_left_mem (Ring.neg b) hv)
-- @end:v2-c01-s02-thm-crt-ring

end MathTextbook.Vol2.Ch01.QuotientCRT
