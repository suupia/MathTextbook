import MathTextbook.Vol1.Ch04_Sec05_Sylow
import MathTextbook.Vol1.Ch04_Sec02_SymmetricConj

/-
  MathTextbook — 第1巻 第4章 4.9「交代群 Aₙ の単純性」
  3 巡回置換が偶置換の積（互換の積 2 つ）を生成することと、
  A₅ の共役類サイズ {1, 12, 12, 15, 20} による単純性の証明。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02
open MathTextbook.Vol1.Ch03

universe u

-- =========================================================================
-- 4.9.1 任意の 2 つの互換の積は 3 巡回置換の積で表せる
-- =========================================================================

/-- `σ` が長さ 3 の巡回置換であること。 -/
def IsCycle3 {X : Type u} [DecidableEq X] (σ : Perm X) : Prop :=
  ∃ (a b c : X) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
    σ = cycle3 a b c hab hbc hca

-- @begin:v1-c04-s09-thm-an-gen-3cycles
theorem thm_two_swaps_in_cycle3_closure {X : Type u} [DecidableEq X]
    (a b c d : X) (hab : a ≠ b) (hcd : c ≠ d) :
    (Subgroup.closure (IsCycle3 (X := X))).carrier (swap a b * swap c d) := by
  let C := Subgroup.closure (IsCycle3 (X := X))
  have hmem3 : ∀ x y z (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
      C.carrier (cycle3 x y z hxy hyz hzx) :=
    fun x y z hxy hyz hzx => thm_subset_closure _ _ ⟨x, y, z, hxy, hyz, hzx, rfl⟩
  have hswap_share : ∀ (x y z : X) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
      swap x y * swap y z = cycle3 x y z hxy hyz hzx := by
    intro x y z hxy hyz hzx
    apply Perm.ext; intro w
    show (swap x y).val ((swap y z).val w) = (cycle3 x y z hxy hyz hzx).val w
    dsimp only [swap, cycle3]
    by_cases h1 : w = x
    · rw [h1]; simp [hxy, hzx.symm]
    · by_cases h2 : w = y
      · rw [h2]; simp [hxy.symm, hyz.symm, hzx]
      · by_cases h3 : w = z
        · rw [h3]; simp [hxy.symm, hyz.symm, hzx]
        · simp [h1, h2, h3]
  have hswap_sq : ∀ x y : X, swap x y * swap x y = e := fun x y => by
    apply Perm.ext; intro w
    show (swap x y).val ((swap x y).val w) = w
    dsimp only [swap]
    by_cases h1 : w = x
    · rw [h1]; by_cases hxy : x = y <;> simp [hxy]
    · by_cases h2 : w = y
      · rw [h2]; simp
      · simp [h1, h2]
  have hswap_comm : ∀ x y : X, swap x y = swap y x := fun x y => by
    apply Perm.ext; intro w; dsimp only [swap]
    by_cases h1 : w = x
    · rw [h1]; by_cases hxy : x = y <;> simp [hxy]
    · by_cases h2 : w = y
      · rw [h2]; simp
      · simp [h1, h2]
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; rw [hswap_sq]; exact C.one_mem
    · rw [hswap_comm a b]
      rw [hswap_share b a d hab.symm hcd (Ne.symm hbd)]
      exact hmem3 b a d hab.symm hcd (Ne.symm hbd)
  · by_cases had : a = d
    · subst had
      rw [hswap_comm c a, hswap_comm a b]
      by_cases hbc : b = c
      · subst hbc; rw [hswap_comm b a, hswap_sq]; exact C.one_mem
      · rw [hswap_share b a c hab.symm hcd.symm (Ne.symm hbc)]
        exact hmem3 b a c hab.symm hcd.symm (Ne.symm hbc)
    · by_cases hbc : b = c
      · subst hbc
        rw [hswap_share a b d hab hcd (Ne.symm had)]
        exact hmem3 a b d hab hcd (Ne.symm had)
      · by_cases hbd : b = d
        · subst hbd
          rw [hswap_comm c b]
          rw [hswap_share a b c hab hcd.symm (Ne.symm hac)]
          exact hmem3 a b c hab hcd.symm (Ne.symm hac)
        · -- 4 元 a, b, c, d がすべて相異なる：(a b)(c d) = (a b)(b c)(b c)(c d)
          have hsplit : swap a b * swap c d = (swap a b * swap b c) * (swap b c * swap c d) := by
            rw [gmul_assoc (swap a b) (swap b c) (swap b c * swap c d),
                ← gmul_assoc (swap b c) (swap b c) (swap c d),
                hswap_sq, one_gmul]
          rw [hsplit, hswap_share a b c hab hbc (Ne.symm hac), hswap_share b c d hbc hcd (Ne.symm hbd)]
          exact C.mul_mem
            (hmem3 a b c hab hbc (Ne.symm hac))
            (hmem3 b c d hbc hcd (Ne.symm hbd))
-- @end:v1-c04-s09-thm-an-gen-3cycles

-- =========================================================================
-- 4.9.2 単純群の定義と A₅ の単純性（共役類サイズ判定）
-- =========================================================================

/-- 群 `G` が単純群である（自明でない正規部分群を持たない）。 -/
def IsSimple (G : Type u) [Group G] : Prop :=
  (∃ x : G, x ≠ e) ∧
  ∀ N : Subgroup G, IsNormal N →
    (∀ x : G, N.carrier x → x = e) ∨ (∀ x : G, N.carrier x)

-- @begin:v1-c04-s09-thm-a5-simple
/-- `A₅` の共役類サイズ `(1, 12, 12, 15, 20)` のうち `1` を含む部分和が `60` を割り切るのは
    `1` と `60` のみである。 -/
theorem thm_a5_conjugacy_sum_dvd_60 (b1 b2 b3 b4 : Bool) :
    let s := 1 + (if b1 then 12 else 0) + (if b2 then 12 else 0) +
      (if b3 then 15 else 0) + (if b4 then 20 else 0)
    s ∣ 60 → s = 1 ∨ s = 60 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- 共役類サイズ `1, 12, 12, 15, 20` を持つ位数 60 の群は単純群である。 -/
theorem thm_a5_simple_of_class_sizes {G : Type u} [Group G] (hG : HasCard G 60)
    (C1 C2 C3 C4 : Set G)
    (hconj1 : ∀ x y : G, C1 x → C1 y → ∃ g : G, g * x * g⁻¹ = y)
    (hconj2 : ∀ x y : G, C2 x → C2 y → ∃ g : G, g * x * g⁻¹ = y)
    (hconj3 : ∀ x y : G, C3 x → C3 y → ∃ g : G, g * x * g⁻¹ = y)
    (hconj4 : ∀ x y : G, C4 x → C4 y → ∃ g : G, g * x * g⁻¹ = y)
    (hpart : ∀ x : G, x = e ∨ C1 x ∨ C2 x ∨ C3 x ∨ C4 x)
    (hdisj : ∀ x : G,
      (x = e → ¬ C1 x ∧ ¬ C2 x ∧ ¬ C3 x ∧ ¬ C4 x) ∧
      (C1 x → ¬ C2 x ∧ ¬ C3 x ∧ ¬ C4 x) ∧
      (C2 x → ¬ C3 x ∧ ¬ C4 x) ∧
      (C3 x → ¬ C4 x))
    (hc1 : HasCard { x : G // C1 x } 12)
    (hc2 : HasCard { x : G // C2 x } 12)
    (hc3 : HasCard { x : G // C3 x } 15)
    (hc4 : HasCard { x : G // C4 x } 20) :
    IsSimple G := by
  have hnon_triv : ∃ x : G, x ≠ e := by
    obtain ⟨f, hf⟩ := hG
    obtain ⟨g, _, hgr⟩ := (thm_bijective_iff_exists_inverse f).mp hf
    have hne : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ := fun h => by
      have := congrArg f h; rw [hgr, hgr] at this
      have h01 : (0 : Nat) = 1 := congrArg Fin.val this
      omega
    by_cases h0 : g ⟨0, by omega⟩ = e
    · exact ⟨g ⟨1, by omega⟩, fun h1 => hne (h0.trans h1.symm)⟩
    · exact ⟨g ⟨0, by omega⟩, h0⟩
  refine ⟨hnon_triv, fun N hN => ?_⟩
  have hcls : ∀ (C : Set G), (∀ x y, C x → C y → ∃ g : G, g * x * g⁻¹ = y) →
      (∃ x, C x ∧ N.carrier x) → ∀ y, C y → N.carrier y := by
    intro C hconj ⟨x, hxC, hxN⟩ y hyC
    obtain ⟨g, rfl⟩ := hconj x y hxC hyC
    exact hN g x hxN
  let b1 : Bool := @decide (∃ x, C1 x ∧ N.carrier x) (Classical.propDecidable _)
  let b2 : Bool := @decide (∃ x, C2 x ∧ N.carrier x) (Classical.propDecidable _)
  let b3 : Bool := @decide (∃ x, C3 x ∧ N.carrier x) (Classical.propDecidable _)
  let b4 : Bool := @decide (∃ x, C4 x ∧ N.carrier x) (Classical.propDecidable _)
  have hcard_union : ∀ (P Q : Set G) {m n : Nat},
      (∀ x, P x → ¬ Q x) → HasCard { x : G // P x } m → HasCard { x : G // Q x } n →
      HasCard { x : G // P x ∨ Q x } (m + n) := by
    intro P Q m n hdis hP hQ
    obtain ⟨fp, hfp⟩ := hP
    obtain ⟨fq, hfq⟩ := hQ
    let f : { x : G // P x ∨ Q x } → Fin (m + n) := fun x =>
      @dite _ (P x.val) (Classical.propDecidable _)
        (fun hp => ⟨(fp ⟨x.val, hp⟩).val, by have := (fp ⟨x.val, hp⟩).isLt; omega⟩)
        (fun hn => ⟨m + (fq ⟨x.val, x.property.resolve_left hn⟩).val,
          by have := (fq ⟨x.val, x.property.resolve_left hn⟩).isLt; omega⟩)
    refine ⟨f, ?_, ?_⟩
    · intro x y heq
      have hv : (f x).val = (f y).val := congrArg (fun z : Fin (m + n) => z.val) heq
      by_cases hx : P x.val <;> by_cases hy : P y.val
      · have hfx : (f x).val = (fp ⟨x.val, hx⟩).val := by dsimp only [f]; rw [dite_eq_left hx]
        have hfy : (f y).val = (fp ⟨y.val, hy⟩).val := by dsimp only [f]; rw [dite_eq_left hy]
        rw [hfx, hfy] at hv
        exact Subtype.ext (show x.val = y.val from congrArg (fun z : { w : G // P w } => z.val) (hfp.1 ⟨x.val, hx⟩ ⟨y.val, hy⟩ (Fin.ext hv)))
      · have hfx : (f x).val = (fp ⟨x.val, hx⟩).val := by dsimp only [f]; rw [dite_eq_left hx]
        have hfy : (f y).val = m + (fq ⟨y.val, y.property.resolve_left hy⟩).val := by
          dsimp only [f]; rw [dite_eq_right hy]
        have := (fp ⟨x.val, hx⟩).isLt; omega
      · have hfx : (f x).val = m + (fq ⟨x.val, x.property.resolve_left hx⟩).val := by
          dsimp only [f]; rw [dite_eq_right hx]
        have hfy : (f y).val = (fp ⟨y.val, hy⟩).val := by dsimp only [f]; rw [dite_eq_left hy]
        have := (fp ⟨y.val, hy⟩).isLt; omega
      · have hfx : (f x).val = m + (fq ⟨x.val, x.property.resolve_left hx⟩).val := by
          dsimp only [f]; rw [dite_eq_right hx]
        have hfy : (f y).val = m + (fq ⟨y.val, y.property.resolve_left hy⟩).val := by
          dsimp only [f]; rw [dite_eq_right hy]
        rw [hfx, hfy] at hv
        exact Subtype.ext (show x.val = y.val from congrArg (fun z : { w : G // Q w } => z.val)
          (hfq.1 ⟨x.val, x.property.resolve_left hx⟩ ⟨y.val, y.property.resolve_left hy⟩ (Fin.ext (by omega))))
    · intro i
      by_cases hi : i.val < m
      · obtain ⟨x, hx⟩ := hfp.2 ⟨i.val, hi⟩
        refine ⟨⟨x.val, Or.inl x.property⟩, Fin.ext ?_⟩
        show (f ⟨x.val, Or.inl x.property⟩).val = i.val
        dsimp only [f]; rw [dite_eq_left x.property]
        exact congrArg (fun z : Fin m => z.val) hx
      · obtain ⟨y, hy⟩ := hfq.2 ⟨i.val - m, by omega⟩
        have hnP : ¬ P y.val := fun hp => hdis y.val hp y.property
        refine ⟨⟨y.val, Or.inr y.property⟩, Fin.ext ?_⟩
        show (f ⟨y.val, Or.inr y.property⟩).val = i.val
        have hfy : (f ⟨y.val, Or.inr y.property⟩).val = m + (fq y).val := by
          dsimp only [f]; rw [dite_eq_right hnP]
        rw [hfy]
        have hyv : (fq y).val = i.val - m := congrArg (fun z : Fin n => z.val) hy
        omega
  have hN_equiv : ∀ x : G, N.carrier x ↔
      x = e ∨ (b1 = true ∧ C1 x) ∨ (b2 = true ∧ C2 x) ∨
      (b3 = true ∧ C3 x) ∨ (b4 = true ∧ C4 x) := by
    intro x; constructor
    · intro hx
      rcases hpart x with rfl | h1 | h2 | h3 | h4
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨@decide_eq_true _ (Classical.propDecidable _) ⟨x, h1, hx⟩, h1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨@decide_eq_true _ (Classical.propDecidable _) ⟨x, h2, hx⟩, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨@decide_eq_true _ (Classical.propDecidable _) ⟨x, h3, hx⟩, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨@decide_eq_true _ (Classical.propDecidable _) ⟨x, h4, hx⟩, h4⟩)))
    · rintro (rfl | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩)
      · exact N.one_mem
      · exact hcls C1 hconj1 (@of_decide_eq_true _ (Classical.propDecidable _) hb) x hc
      · exact hcls C2 hconj2 (@of_decide_eq_true _ (Classical.propDecidable _) hb) x hc
      · exact hcls C3 hconj3 (@of_decide_eq_true _ (Classical.propDecidable _) hb) x hc
      · exact hcls C4 hconj4 (@of_decide_eq_true _ (Classical.propDecidable _) hb) x hc
  have hcard_opt : ∀ (b : Bool) (C : Set G) {m : Nat}, HasCard { x : G // C x } m →
      HasCard { x : G // b = true ∧ C x } (if b then m else 0) := by
    intro b C m hC; cases b
    · exact ⟨fun x => False.elim (Bool.false_ne_true x.property.1),
        fun x => False.elim (Bool.false_ne_true x.property.1),
        fun i => False.elim (Nat.not_lt_zero i.val (by simpa using i.isLt))⟩
    · exact hasCard_of_iff (P := C) (Q := fun x => true = true ∧ C x)
        (fun x => ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩) hC
  have hc0 : HasCard { x : G // x = e } 1 :=
    ⟨fun _ => ⟨0, by omega⟩,
      fun a b _ => Subtype.ext (a.property.trans b.property.symm),
      fun i => ⟨⟨e, rfl⟩, Fin.ext (by have := i.isLt; omega)⟩⟩
  have h1 := hcard_opt b1 C1 hc1
  have h2 := hcard_opt b2 C2 hc2
  have h3 := hcard_opt b3 C3 hc3
  have h4 := hcard_opt b4 C4 hc4
  have h34 := hcard_union _ _ (fun x hx hy => (hdisj x).2.2.2 hx.2 hy.2) h3 h4
  have h234 := hcard_union _ _ (fun x hx hy => by
    rcases hy with hy3 | hy4
    · exact ((hdisj x).2.2.1 hx.2).1 hy3.2
    · exact ((hdisj x).2.2.1 hx.2).2 hy4.2) h2 h34
  have h1234 := hcard_union _ _ (fun x hx hy => by
    rcases hy with hy2 | hy3 | hy4
    · exact ((hdisj x).2.1 hx.2).1 hy2.2
    · exact ((hdisj x).2.1 hx.2).2.1 hy3.2
    · exact ((hdisj x).2.1 hx.2).2.2 hy4.2) h1 h234
  have hN_card : HasCard N.Elem
      (1 + (if b1 then 12 else 0) + (if b2 then 12 else 0) +
        (if b3 then 15 else 0) + (if b4 then 20 else 0)) := by
    have h0_1234 := hcard_union _ _ (fun x hx hy => by
      rcases hy with hy1 | hy2 | hy3 | hy4
      · exact ((hdisj x).1 hx).1 hy1.2
      · exact ((hdisj x).1 hx).2.1 hy2.2
      · exact ((hdisj x).1 hx).2.2.1 hy3.2
      · exact ((hdisj x).1 hx).2.2.2 hy4.2) hc0 h1234
    have heq_sz : 1 + ((if b1 then 12 else 0) + ((if b2 then 12 else 0) +
        ((if b3 then 15 else 0) + (if b4 then 20 else 0)))) =
        1 + (if b1 then 12 else 0) + (if b2 then 12 else 0) +
          (if b3 then 15 else 0) + (if b4 then 20 else 0) := by omega
    rw [heq_sz] at h0_1234
    exact hasCard_of_iff (fun x => (hN_equiv x).symm) h0_1234
  obtain ⟨idx, _, hmul⟩ := hasCard_quotient_exists N hG hN_card
  have hs_dvd : (1 + (if b1 then 12 else 0) + (if b2 then 12 else 0) +
      (if b3 then 15 else 0) + (if b4 then 20 else 0)) ∣ 60 := ⟨idx, by rw [Nat.mul_comm]; exact hmul⟩
  rcases thm_a5_conjugacy_sum_dvd_60 b1 b2 b3 b4 hs_dvd with hs1 | hs60
  · left
    intro x hx
    have hN1 : HasCard N.Elem 1 := by rwa [hs1] at hN_card
    obtain ⟨f, hf⟩ := hN1
    have h0 := hf.1 ⟨x, hx⟩ ⟨e, N.one_mem⟩ (Fin.ext (by
      have := (f ⟨x, hx⟩).isLt; have := (f ⟨e, N.one_mem⟩).isLt; omega))
    exact congrArg Subtype.val h0
  · right
    intro x
    apply Classical.byContradiction; intro hnx
    obtain ⟨d, hd⟩ := hasCard_subtype_exists hG (fun y => ¬ N.carrier y)
    have hNinG : HasCard { y : G // N.carrier y } 60 := by rwa [hs60] at hN_card
    have hpart_G := hasCard_partition N.carrier hG hNinG hd
    have hd_pos : 0 < d := hasCard_pos_of_nonempty hd ⟨x, hnx⟩
    omega
-- @end:v1-c04-s09-thm-a5-simple

end MathTextbook.Vol1.Ch04
