import MathTextbook.Vol1.Ch04_Sec05_Sylow

/-
  MathTextbook — 第1巻 第4章 4.6「生成元と関係式」
  自由群の普遍性、群の表示（正規閉包による商）の普遍性、二面体群の定義関係と位数。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u v

-- =========================================================================
-- 4.6.1 自由群とその普遍性
-- =========================================================================

/-- 文字 `s ∈ S` とその逆元（`b = false` で `s`, `b = true` で `s⁻¹`）。 -/
abbrev FreeLetter (S : Type u) := S × Bool

/-- 語 `w` の形式的逆語。 -/
def invWord {S : Type u} : List (FreeLetter S) → List (FreeLetter S)
  | [] => []
  | (s, b) :: rest => invWord rest ++ [(s, !b)]

/-- 隣接逆元キャンセルから生成される自由群の基本同値関係。 -/
inductive FreeRel {S : Type u} : List (FreeLetter S) → List (FreeLetter S) → Prop where
  | refl (w) : FreeRel w w
  | symm {u v} : FreeRel u v → FreeRel v u
  | trans {u v w} : FreeRel u v → FreeRel v w → FreeRel u w
  | append_left (p) {u v} : FreeRel u v → FreeRel (p ++ u) (p ++ v)
  | append_right {u v} (q) : FreeRel u v → FreeRel (u ++ q) (v ++ q)
  | cancel (s : S) (b : Bool) : FreeRel [(s, b), (s, !b)] []

def freeSetoid (S : Type u) : Setoid (List (FreeLetter S)) where
  r := FreeRel
  iseqv := ⟨FreeRel.refl, FreeRel.symm, FreeRel.trans⟩

/-- 集合 `S` で生成される自由群 `F(S)`。 -/
def FreeGroup (S : Type u) : Type u := Quotient (freeSetoid S)

theorem freeRel_append {S : Type u} {u₁ v₁ u₂ v₂ : List (FreeLetter S)}
    (h₁ : FreeRel u₁ v₁) (h₂ : FreeRel u₂ v₂) : FreeRel (u₁ ++ u₂) (v₁ ++ v₂) :=
  FreeRel.trans (FreeRel.append_right u₂ h₁) (FreeRel.append_left v₁ h₂)

theorem freeRel_inv_mul {S : Type u} (w : List (FreeLetter S)) :
    FreeRel (invWord w ++ w) [] := by
  induction w with
  | nil => exact FreeRel.refl []
  | cons a rest ih =>
    rcases a with ⟨s, b⟩
    change FreeRel ((invWord rest ++ [(s, !b)]) ++ ((s, b) :: rest)) []
    have h1 : (invWord rest ++ [(s, !b)]) ++ ((s, b) :: rest) =
        invWord rest ++ ([(s, !b), (s, b)] ++ rest) := by
      simp [List.append_assoc]
    rw [h1]
    have hcan : FreeRel [(s, !b), (s, b)] [] := by
      have := FreeRel.cancel s (!b)
      simpa using this
    refine FreeRel.trans (FreeRel.append_left (invWord rest) (FreeRel.append_right rest hcan)) ?_
    simpa using ih

theorem freeRel_mul_inv {S : Type u} (w : List (FreeLetter S)) :
    FreeRel (w ++ invWord w) [] := by
  induction w with
  | nil => exact FreeRel.refl []
  | cons a rest ih =>
    rcases a with ⟨s, b⟩
    change FreeRel (((s, b) :: rest) ++ (invWord rest ++ [(s, !b)])) []
    have h1 : ((s, b) :: rest) ++ (invWord rest ++ [(s, !b)]) =
        [(s, b)] ++ ((rest ++ invWord rest) ++ [(s, !b)]) := by
      simp [List.append_assoc]
    rw [h1]
    refine FreeRel.trans
      (FreeRel.append_left [(s, b)] (FreeRel.append_right [(s, !b)] ih)) ?_
    simpa using FreeRel.cancel s b

instance freeGroupInst (S : Type u) : Group (FreeGroup S) where
  mul := Quotient.lift₂ (fun u v => Quotient.mk (freeSetoid S) (u ++ v))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (freeRel_append h₁ h₂)
  one := Quotient.mk (freeSetoid S) []
  inv := Quotient.lift (fun w => Quotient.mk (freeSetoid S) (invWord w))
    fun u v h => by
      have hinv : FreeRel (invWord u) (invWord v) := by
        have hstep : FreeRel (invWord u) (invWord u ++ (v ++ invWord v)) := by
          have := FreeRel.append_left (invWord u) (FreeRel.symm (freeRel_mul_inv v))
          simpa using this
        have hstep2 : FreeRel (invWord u ++ (v ++ invWord v))
            ((invWord u ++ u) ++ invWord v) := by
          have := FreeRel.append_left (invWord u) (FreeRel.append_right (invWord v) (FreeRel.symm h))
          simpa [List.append_assoc] using this
        have hstep3 : FreeRel ((invWord u ++ u) ++ invWord v) (invWord v) := by
          have := FreeRel.append_right (invWord v) (freeRel_inv_mul u)
          simpa using this
        exact FreeRel.trans hstep (FreeRel.trans hstep2 hstep3)
      exact Quotient.sound hinv
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun u v w =>
    congrArg (Quotient.mk (freeSetoid S)) (List.append_assoc u v w)
  one_mul a := Quotient.inductionOn a fun u =>
    congrArg (Quotient.mk (freeSetoid S)) (List.nil_append u)
  mul_one a := Quotient.inductionOn a fun u =>
    congrArg (Quotient.mk (freeSetoid S)) (List.append_nil u)
  inv_mul a := Quotient.inductionOn a fun u => Quotient.sound (freeRel_inv_mul u)
  mul_inv a := Quotient.inductionOn a fun u => Quotient.sound (freeRel_mul_inv u)

/-- 生成集合 `S` から自由群 `F(S)` への自然な埋め込み。 -/
def freeGen {S : Type u} (s : S) : FreeGroup S :=
  Quotient.mk (freeSetoid S) [(s, false)]

/-- 写像 `f : S → H` の語への評価。 -/
def evalWord {S : Type u} {H : Type v} [Group H] (f : S → H) : List (FreeLetter S) → H
  | [] => e
  | (s, false) :: rest => f s * evalWord f rest
  | (s, true) :: rest => (f s)⁻¹ * evalWord f rest

theorem evalWord_append {S : Type u} {H : Type v} [Group H] (f : S → H)
    (u v : List (FreeLetter S)) : evalWord f (u ++ v) = evalWord f u * evalWord f v := by
  induction u with
  | nil => simp [evalWord, one_gmul]
  | cons a rest ih =>
    rcases a with ⟨s, b⟩
    cases b <;> simp [evalWord, ih, gmul_assoc]

theorem evalWord_respects_rel {S : Type u} {H : Type v} [Group H] (f : S → H)
    {u v : List (FreeLetter S)} (h : FreeRel u v) : evalWord f u = evalWord f v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append_left p _ ih => rw [evalWord_append, evalWord_append, ih]
  | append_right q _ ih => rw [evalWord_append, evalWord_append, ih]
  | cancel s b =>
    cases b <;> simp [evalWord, gmul_one, gmul_inv, inv_gmul]

-- @begin:v1-c04-s06-thm-free-group-universal
def freeLift {S : Type u} {H : Type v} [Group H] (f : S → H) :
    GroupHom (FreeGroup S) H where
  toFun := Quotient.lift (evalWord f) (fun _ _ h => evalWord_respects_rel f h)
  map_mul a b := Quotient.inductionOn₂ a b fun u v => evalWord_append f u v

theorem thm_free_group_universal {S : Type u} {H : Type v} [Group H] (f : S → H) :
    (∀ s : S, (freeLift f).toFun (freeGen s) = f s) ∧
    (∀ φ : GroupHom (FreeGroup S) H,
      (∀ s : S, φ.toFun (freeGen s) = f s) → φ = freeLift f) := by
  constructor
  · intro s
    show evalWord f [(s, false)] = f s
    simp [evalWord, gmul_one]
  · intro φ hφ
    apply GroupHom.ext
    intro x
    refine Quotient.inductionOn x fun w => ?_
    induction w with
    | nil =>
      change φ.toFun e = e
      exact prop_hom_map_one φ
    | cons a rest ih =>
      rcases a with ⟨s, b⟩
      let u1 : FreeGroup S := Quotient.mk (freeSetoid S) [(s, b)]
      let u2 : FreeGroup S := Quotient.mk (freeSetoid S) rest
      have hsplit : (Quotient.mk (freeSetoid S) ((s, b) :: rest) : FreeGroup S) = u1 * u2 := rfl
      rw [hsplit, φ.map_mul, (freeLift f).map_mul, ih]
      have hletter : φ.toFun u1 = (freeLift f).toFun u1 := by
        cases b with
        | false =>
          show φ.toFun (freeGen s) = f s * e
          rw [hφ s, gmul_one]
        | true =>
          have hinv : u1 = (freeGen s)⁻¹ := rfl
          rw [hinv, prop_hom_map_inv, hφ s]
          show (f s)⁻¹ = (f s)⁻¹ * e
          rw [gmul_one]
      rw [hletter]
-- @end:v1-c04-s06-thm-free-group-universal

-- =========================================================================
-- 4.6.2 群の表示（生成元と関係式）の普遍性
-- =========================================================================

/-- 関係子の集合 `R ⊆ F(S)` の正規閉包。 -/
def normalClosure {S : Type u} (R : Set (FreeGroup S)) : Subgroup (FreeGroup S) :=
  Subgroup.closure (fun x => ∃ (g : FreeGroup S) (r : FreeGroup S), R r ∧ x = g * r * g⁻¹)

theorem normalClosure_isNormal {S : Type u} (R : Set (FreeGroup S)) :
    IsNormal (normalClosure R) := by
  intro h x hx
  let K : Subgroup (FreeGroup S) :=
    { carrier := fun y => (normalClosure R).carrier (h * y * h⁻¹)
      one_mem := by
        show (normalClosure R).carrier (h * e * h⁻¹)
        rw [gmul_one, gmul_inv]; exact (normalClosure R).one_mem
      mul_mem := fun {a b} ha hb => by
        show (normalClosure R).carrier (h * (a * b) * h⁻¹)
        have heq : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by
          calc
            h * (a * b) * h⁻¹ = h * (a * (e * b)) * h⁻¹ := by rw [one_gmul]
            _ = h * (a * ((h⁻¹ * h) * b)) * h⁻¹ := by rw [inv_gmul]
            _ = (h * a * h⁻¹) * (h * b * h⁻¹) := by simp only [gmul_assoc]
        rw [heq]; exact (normalClosure R).mul_mem ha hb
      inv_mem := fun {a} ha => by
        show (normalClosure R).carrier (h * a⁻¹ * h⁻¹)
        have heq : h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by
          rw [prop_inv_mul_rev, prop_inv_mul_rev, prop_inv_inv]; simp only [gmul_assoc]
        rw [heq]; exact (normalClosure R).inv_mem ha }
  apply (thm_closure_le_iff _ K).mpr _ x hx
  rintro _ ⟨g, r, hr, rfl⟩
  show (normalClosure R).carrier (h * (g * r * g⁻¹) * h⁻¹)
  have heq : h * (g * r * g⁻¹) * h⁻¹ = (h * g) * r * (h * g)⁻¹ := by
    rw [prop_inv_mul_rev]; simp only [gmul_assoc]
  rw [heq]
  exact thm_subset_closure _ _ ⟨h * g, r, hr, rfl⟩

/-- 表示 `⟨S | R⟩ = F(S) / ⟨⟨R⟩⟩`。 -/
def PresentedGroup (S : Type u) (R : Set (FreeGroup S)) : Type u :=
  Quotient (leftCosetSetoid (normalClosure R))

instance presentedGroupInst (S : Type u) (R : Set (FreeGroup S)) : Group (PresentedGroup S R) :=
  quotientGroup (normalClosure R) (normalClosure_isNormal R)

-- @begin:v1-c04-s06-thm-presentation-universal
theorem thm_presentation_universal {S : Type u} (R : Set (FreeGroup S))
    {H : Type v} [Group H] (f : S → H)
    (hrel : ∀ r : FreeGroup S, R r → (freeLift f).toFun r = e) :
    ∃ ψ : @GroupHom (PresentedGroup S R) H (presentedGroupInst S R) _,
      (∀ s : S, ψ.toFun (Quotient.mk (leftCosetSetoid (normalClosure R)) (freeGen s)) = f s) ∧
      (∀ ψ' : @GroupHom (PresentedGroup S R) H (presentedGroupInst S R) _,
        (∀ s : S, ψ'.toFun (Quotient.mk (leftCosetSetoid (normalClosure R)) (freeGen s)) = f s) →
        ψ' = ψ) := by
  let qInst := presentedGroupInst S R
  let φ := freeLift f
  have hker : Set.subset (normalClosure R).carrier φ.ker.carrier := by
    apply (thm_closure_le_iff _ φ.ker).mpr
    rintro _ ⟨g, r, hr, rfl⟩
    show φ.toFun (g * r * g⁻¹) = e
    rw [φ.map_mul, φ.map_mul, prop_hom_map_inv, hrel r hr, gmul_one, gmul_inv]
  let ψ : @GroupHom (PresentedGroup S R) H qInst _ :=
    { toFun := Quotient.lift φ.toFun fun a b hab => by
        have hmem : φ.ker.carrier (a⁻¹ * b) := hker _ hab
        have heq : φ.toFun (a⁻¹ * b) = e := hmem
        rw [φ.map_mul, prop_hom_map_inv] at heq
        have := congrArg (fun z => φ.toFun a * z) heq
        simp only [← gmul_assoc, gmul_inv, one_gmul, gmul_one] at this
        exact this.symm
      map_mul := fun x y => Quotient.inductionOn₂ x y fun a b => φ.map_mul a b }
  refine ⟨ψ, ?_, ?_⟩
  · intro s
    exact (thm_free_group_universal f).1 s
  · intro ψ' hψ'
    let π : @GroupHom (FreeGroup S) (PresentedGroup S R) _ qInst :=
      quotientMkHom (normalClosure R) (normalClosure_isNormal R)
    have hcomp : @GroupHom.comp (FreeGroup S) (PresentedGroup S R) H _ qInst _ ψ' π = φ :=
      (thm_free_group_universal f).2 _ (fun s => hψ' s)
    apply @GroupHom.ext (PresentedGroup S R) H qInst _
    intro q
    refine Quotient.inductionOn q fun w => ?_
    exact congrFun (congrArg GroupHom.toFun hcomp) w
-- @end:v1-c04-s06-thm-presentation-universal

-- =========================================================================
-- 4.6.3 二面体群 D_n（位数 2n と定義関係）
-- =========================================================================

/-- 位数 `2n`（`n ≥ 1`）の二面体群 `D_n` の元 `(k, b) = r^k s^b`。 -/
structure Dihedral (n : Nat) where
  rot : Fin n
  flip : Bool

@[ext]
theorem Dihedral.ext {n : Nat} {x y : Dihedral n}
    (hr : x.rot = y.rot) (hf : x.flip = y.flip) : x = y := by
  cases x; cases y; cases hr; cases hf; rfl

@[instance_reducible]
def dihedralGroup (n : Nat) (hn : 0 < n) : Group (Dihedral n) where
  mul a b :=
    match a.flip with
    | true => ⟨⟨(a.rot.val + (n - b.rot.val % n) % n) % n, Nat.mod_lt _ hn⟩, !b.flip⟩
    | false => ⟨⟨(a.rot.val + b.rot.val) % n, Nat.mod_lt _ hn⟩, b.flip⟩
  one := ⟨⟨0, hn⟩, false⟩
  inv a :=
    match a.flip with
    | true => a
    | false => ⟨⟨(n - a.rot.val % n) % n, Nat.mod_lt _ hn⟩, false⟩
  mul_assoc a b c := by
    have hsub_eq : ∀ x : Nat, x < n → (n - x % n) % n = (n - x) % n := by
      intro x hx; rw [Nat.mod_eq_of_lt hx]
    have hmod_assoc : ∀ x y z : Nat, ((x + y) % n + z) % n = (x + (y + z) % n) % n := by
      intro x y z
      rw [Nat.add_mod ((x + y) % n) z, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod x ((y + z) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rcases a with ⟨ar, af⟩
    rcases b with ⟨br, bf⟩
    rcases c with ⟨cr, cf⟩
    cases af <;> cases bf <;> cases cf
    · apply Dihedral.ext
      · apply Fin.ext; dsimp only; exact hmod_assoc ar.val br.val cr.val
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext; dsimp only; exact hmod_assoc ar.val br.val cr.val
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt cr.isLt]
        exact hmod_assoc ar.val br.val ((n - cr.val) % n)
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt cr.isLt]
        exact hmod_assoc ar.val br.val ((n - cr.val) % n)
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext
        show ((ar.val + (n - br.val % n) % n) % n + (n - cr.val % n) % n) % n =
          (ar.val + (n - (br.val + cr.val) % n % n) % n) % n
        rw [Nat.mod_eq_of_lt br.isLt, Nat.mod_eq_of_lt cr.isLt]
        rw [hsub_eq ((br.val + cr.val) % n) (Nat.mod_lt _ hn)]
        rw [Nat.add_mod ((ar.val + (n - br.val) % n) % n) ((n - cr.val) % n), Nat.mod_mod, ← Nat.add_mod]
        by_cases hb0 : br.val = 0
        · by_cases hc0 : cr.val = 0
          · simp only [hb0, hc0, Nat.add_zero, Nat.sub_zero, Nat.zero_mod, Nat.mod_self]
          · simp only [hb0, Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.add_zero,
              Nat.mod_eq_of_lt cr.isLt, Nat.mod_eq_of_lt (by omega : n - cr.val < n)]
        · by_cases hc0 : cr.val = 0
          · simp only [hc0, Nat.add_zero, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt br.isLt]
          · by_cases hlt : br.val + cr.val < n
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - (br.val + cr.val) < n)]
              have : ar.val + (n - br.val) % n + (n - cr.val) % n =
                  (ar.val + (n - (br.val + cr.val))) + n := by
                rw [Nat.mod_eq_of_lt (by omega : n - br.val < n),
                    Nat.mod_eq_of_lt (by omega : n - cr.val < n)]; omega
              rw [this, Nat.add_mod_right]
            · have heq : (br.val + cr.val) % n = br.val + cr.val - n := by
                have := Nat.mod_eq_sub_mod (show n ≤ br.val + cr.val by omega)
                rw [this, Nat.mod_eq_of_lt (by have := br.isLt; have := cr.isLt; omega)]
              by_cases hsum : br.val + cr.val = n
              · rw [heq, hsum, Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero,
                    Nat.mod_eq_of_lt (by omega : n - br.val < n),
                    Nat.mod_eq_of_lt (by omega : n - cr.val < n),
                    show ar.val + (n - br.val) + (n - cr.val) = ar.val + n by omega,
                    Nat.add_mod_right]
              · have hlt1 : n - (br.val + cr.val - n) < n := by
                  have := br.isLt; have := cr.isLt; omega
                rw [heq, Nat.mod_eq_of_lt hlt1]
                rw [Nat.mod_eq_of_lt (by omega : n - br.val < n),
                    Nat.mod_eq_of_lt (by omega : n - cr.val < n)]
                congr 1; omega
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext
        show ((ar.val + (n - br.val % n) % n) % n + (n - cr.val % n) % n) % n =
          (ar.val + (n - (br.val + cr.val) % n % n) % n) % n
        rw [Nat.mod_eq_of_lt br.isLt, Nat.mod_eq_of_lt cr.isLt]
        rw [hsub_eq ((br.val + cr.val) % n) (Nat.mod_lt _ hn)]
        rw [Nat.add_mod ((ar.val + (n - br.val) % n) % n) ((n - cr.val) % n), Nat.mod_mod, ← Nat.add_mod]
        by_cases hb0 : br.val = 0
        · by_cases hc0 : cr.val = 0
          · simp only [hb0, hc0, Nat.add_zero, Nat.sub_zero, Nat.zero_mod, Nat.mod_self]
          · simp only [hb0, Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.add_zero,
              Nat.mod_eq_of_lt cr.isLt, Nat.mod_eq_of_lt (by omega : n - cr.val < n)]
        · by_cases hc0 : cr.val = 0
          · simp only [hc0, Nat.add_zero, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt br.isLt]
          · by_cases hlt : br.val + cr.val < n
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - (br.val + cr.val) < n)]
              have : ar.val + (n - br.val) % n + (n - cr.val) % n =
                  (ar.val + (n - (br.val + cr.val))) + n := by
                rw [Nat.mod_eq_of_lt (by omega : n - br.val < n),
                    Nat.mod_eq_of_lt (by omega : n - cr.val < n)]; omega
              rw [this, Nat.add_mod_right]
            · have heq : (br.val + cr.val) % n = br.val + cr.val - n := by
                have := Nat.mod_eq_sub_mod (show n ≤ br.val + cr.val by omega)
                rw [this, Nat.mod_eq_of_lt (by have := br.isLt; have := cr.isLt; omega)]
              by_cases hsum : br.val + cr.val = n
              · rw [heq, hsum, Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero,
                    Nat.mod_eq_of_lt (by omega : n - br.val < n),
                    Nat.mod_eq_of_lt (by omega : n - cr.val < n),
                    show ar.val + (n - br.val) + (n - cr.val) = ar.val + n by omega,
                    Nat.add_mod_right]
              · have hlt1 : n - (br.val + cr.val - n) < n := by
                  have := br.isLt; have := cr.isLt; omega
                rw [heq, Nat.mod_eq_of_lt hlt1]
                rw [Nat.mod_eq_of_lt (by omega : n - br.val < n),
                    Nat.mod_eq_of_lt (by omega : n - cr.val < n)]
                congr 1; omega
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext
        show ((ar.val + (n - br.val % n) % n) % n + cr.val) % n =
          (ar.val + (n - (br.val + (n - cr.val % n) % n) % n % n) % n) % n
        rw [Nat.mod_eq_of_lt br.isLt, Nat.mod_eq_of_lt cr.isLt]
        rw [Nat.add_mod ((ar.val + (n - br.val) % n) % n), Nat.mod_mod, ← Nat.add_mod]
        have hmm : (br.val + (n - cr.val) % n) % n % n = (br.val + (n - cr.val) % n) % n := Nat.mod_mod _ _
        rw [hmm]
        have hcr_lt := cr.isLt
        have hbr_lt := br.isLt
        by_cases hb0 : br.val = 0
        · by_cases hc0 : cr.val = 0
          · simp only [hb0, hc0, Nat.add_zero, Nat.sub_zero, Nat.zero_mod, Nat.mod_self]
          · simp only [hb0, Nat.zero_add, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : n - cr.val < n),
              Nat.mod_eq_of_lt (by omega : n - (n - cr.val) < n)]
            rw [Nat.add_zero, show n - (n - cr.val) = cr.val by omega]
        · by_cases hc0 : cr.val = 0
          · simp only [hc0, Nat.add_zero, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : n - br.val < n),
              Nat.mod_eq_of_lt hbr_lt]
          · rw [Nat.mod_eq_of_lt (by omega : n - br.val < n),
                Nat.mod_eq_of_lt (by omega : n - cr.val < n)]
            by_cases hlt : br.val + (n - cr.val) < n
            · rw [Nat.mod_eq_of_lt hlt,
                  Nat.mod_eq_of_lt (by omega : n - (br.val + (n - cr.val)) < n)]
              rw [show ar.val + (n - br.val) + cr.val = ar.val + (n - (br.val + (n - cr.val))) + n by omega]
              -- wait: br + n - cr < n means br < cr, so n - (br + n - cr) = cr - br!
              rw [Nat.add_mod_right]
            · have heq : (br.val + (n - cr.val)) % n = br.val - cr.val := by
                have := Nat.mod_eq_sub_mod (show n ≤ br.val + (n - cr.val) by omega)
                rw [this, Nat.mod_eq_of_lt (by omega : br.val + (n - cr.val) - n < n)]
                omega
              rw [heq]
              by_cases hbc_eq : br.val = cr.val
              · rw [hbc_eq]
                simp only [Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
                rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : cr.val ≤ n), Nat.add_mod_right]
              · rw [Nat.mod_eq_of_lt (by omega : n - (br.val - cr.val) < n)]
                congr 1; omega
      · rfl
    · apply Dihedral.ext
      · apply Fin.ext
        show ((ar.val + (n - br.val % n) % n) % n + cr.val) % n =
          (ar.val + (n - (br.val + (n - cr.val % n) % n) % n % n) % n) % n
        rw [Nat.mod_eq_of_lt br.isLt, Nat.mod_eq_of_lt cr.isLt]
        rw [Nat.add_mod ((ar.val + (n - br.val) % n) % n), Nat.mod_mod, ← Nat.add_mod]
        have hmm : (br.val + (n - cr.val) % n) % n % n = (br.val + (n - cr.val) % n) % n := Nat.mod_mod _ _
        rw [hmm]
        have hcr_lt := cr.isLt
        have hbr_lt := br.isLt
        by_cases hb0 : br.val = 0
        · by_cases hc0 : cr.val = 0
          · simp only [hb0, hc0, Nat.add_zero, Nat.sub_zero, Nat.zero_mod, Nat.mod_self]
          · simp only [hb0, Nat.zero_add, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : n - cr.val < n),
              Nat.mod_eq_of_lt (by omega : n - (n - cr.val) < n)]
            rw [Nat.add_zero, show n - (n - cr.val) = cr.val by omega]
        · by_cases hc0 : cr.val = 0
          · simp only [hc0, Nat.add_zero, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : n - br.val < n),
              Nat.mod_eq_of_lt hbr_lt]
          · rw [Nat.mod_eq_of_lt (by omega : n - br.val < n),
                Nat.mod_eq_of_lt (by omega : n - cr.val < n)]
            by_cases hlt : br.val + (n - cr.val) < n
            · rw [Nat.mod_eq_of_lt hlt,
                  Nat.mod_eq_of_lt (by omega : n - (br.val + (n - cr.val)) < n)]
              rw [show ar.val + (n - br.val) + cr.val = ar.val + (n - (br.val + (n - cr.val))) + n by omega]
              rw [Nat.add_mod_right]
            · have heq : (br.val + (n - cr.val)) % n = br.val - cr.val := by
                have := Nat.mod_eq_sub_mod (show n ≤ br.val + (n - cr.val) by omega)
                rw [this, Nat.mod_eq_of_lt (by omega : br.val + (n - cr.val) - n < n)]
                omega
              rw [heq]
              by_cases hbc_eq : br.val = cr.val
              · rw [hbc_eq]
                simp only [Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
                rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : cr.val ≤ n), Nat.add_mod_right]
              · rw [Nat.mod_eq_of_lt (by omega : n - (br.val - cr.val) < n)]
                congr 1; omega
      · rfl
  one_mul a := by
    apply Dihedral.ext
    · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.rot.isLt]
    · simp
  mul_one a := by
    rcases a with ⟨ar, af⟩
    cases af <;> apply Dihedral.ext
    · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt ar.isLt]
    · rfl
    · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt ar.isLt]
    · rfl
  inv_mul a := by
    rcases a with ⟨ar, af⟩
    cases af <;> apply Dihedral.ext
    · apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt ar.isLt]
      by_cases h0 : ar.val = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : n - ar.val < n)]
        have : n - ar.val + ar.val = n := by omega
        rw [this, Nat.mod_self]
    · rfl
    · apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt ar.isLt]
      by_cases h0 : ar.val = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : n - ar.val < n)]
        have : ar.val + (n - ar.val) = n := by omega
        rw [this, Nat.mod_self]
    · rfl
  mul_inv a := by
    rcases a with ⟨ar, af⟩
    cases af <;> apply Dihedral.ext
    · apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt ar.isLt]
      by_cases h0 : ar.val = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : n - ar.val < n)]
        have : ar.val + (n - ar.val) = n := by omega
        rw [this, Nat.mod_self]
    · rfl
    · apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt ar.isLt]
      by_cases h0 : ar.val = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : n - ar.val < n)]
        have : ar.val + (n - ar.val) = n := by omega
        rw [this, Nat.mod_self]
    · rfl

-- @begin:v1-c04-s06-prop-dihedral-group
theorem prop_dihedral_relations (n : Nat) (hn : 2 ≤ n) :
    letI := dihedralGroup n (by omega)
    let r : Dihedral n := ⟨⟨1, by omega⟩, false⟩
    let s : Dihedral n := ⟨⟨0, by omega⟩, true⟩
    npow r n = e ∧ s * s = e ∧ s * r * s = r⁻¹ ∧ HasCard (Dihedral n) (2 * n) := by
  letI : Group (Dihedral n) := dihedralGroup n (by omega)
  let r : Dihedral n := ⟨⟨1, by omega⟩, false⟩
  let s : Dihedral n := ⟨⟨0, by omega⟩, true⟩
  have hrpow : ∀ k : Nat, npow r k = ⟨⟨k % n, Nat.mod_lt k (by omega)⟩, false⟩ := by
    intro k
    induction k with
    | zero =>
      apply Dihedral.ext
      · apply Fin.ext; show (0 : Nat) = 0 % n; simp
      · rfl
    | succ k' ih =>
      show npow r k' * r = _
      rw [ih]
      apply Dihedral.ext
      · apply Fin.ext
        show (k' % n + 1) % n = (k' + 1) % n
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrpow n]
    apply Dihedral.ext
    · apply Fin.ext; exact Nat.mod_self n
    · rfl
  · apply Dihedral.ext
    · apply Fin.ext; show (0 + (n - 0 % n) % n) % n = 0; simp
    · rfl
  · apply Dihedral.ext
    · apply Fin.ext
      show (((0 + (n - 1 % n) % n) % n) + (n - 0 % n) % n) % n = (n - 1 % n) % n
      simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
    · rfl
  · refine ⟨fun d => ⟨if d.flip then n + d.rot.val else d.rot.val, by
      cases d.flip <;> have := d.rot.isLt <;> simp <;> omega⟩, ?_⟩
    apply (thm_bijective_iff_exists_inverse _).mpr
    refine ⟨fun i => if h : i.val < n then ⟨⟨i.val, h⟩, false⟩
      else ⟨⟨i.val - n, by omega⟩, true⟩, ?_, ?_⟩
    · rintro ⟨dr, df⟩
      cases df
      · simp [dr.isLt]
      · have hnot : ¬ (n + dr.val < n) := by omega
        simp [hnot]
    · intro i
      apply Fin.ext
      by_cases h : i.val < n
      · simp [h]
      · simp [h]; omega
-- @end:v1-c04-s06-prop-dihedral-group

end MathTextbook.Vol1.Ch04
