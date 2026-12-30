import MathTextbook.Vol1.Ch04_Sec01_GroupAction
import MathTextbook.Vol1.Ch02_Sec08_NormalQuotient

/-
  MathTextbook — 第1巻 第4章 4.4「p 群」
  有限集合の濃度補題・p 群の不動点合同式 |X| ≡ |X^G| (mod p)・
  非自明な p 群の中心の非自明性・位数 p² の群の可換性の形式証明。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u v

/-- 自然数 `p` が素数であること。 -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 素数 `p` が積 `a * b` を割れば `a` または `b` を割る（ユークリッドの補題）。 -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a = 1 ∨ Nat.gcd p a = p := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  cases hg with
  | inl h1 => exact Or.inr ((show Nat.Coprime p a from h1).dvd_of_dvd_mul_left h)
  | inr hp_eq => exact Or.inl (hp_eq ▸ Nat.gcd_dvd_right p a)

/-- 素数 `p` と `d > 1` に対し `d ∣ p ^ k` ならば `p ∣ d`。 -/
theorem prime_dvd_of_dvd_pow {p d k : Nat} (hp : IsPrime p) (hd : 1 < d) (hdvd : d ∣ p ^ k) :
    p ∣ d := by
  induction k with
  | zero =>
    have : d ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  | succ k' ih =>
    have hg : Nat.gcd d p = 1 ∨ Nat.gcd d p = p :=
      hp.2 (Nat.gcd d p) (Nat.gcd_dvd_right d p)
    cases hg with
    | inr hgp => exact hgp ▸ Nat.gcd_dvd_left d p
    | inl h1 =>
      rw [Nat.pow_succ] at hdvd
      have hdvd' : d ∣ p ^ k' :=
        (show Nat.Coprime d p from h1).dvd_of_dvd_mul_right hdvd
      exact ih hdvd'

/-- 有限濃度 `|X| = n` の略記。 -/
abbrev HasCard (X : Type u) (n : Nat) : Prop :=
  Equipotent X (Fin n)

/-- `Fin a` と `Fin b` が対等なら `a = b`。 -/
theorem hasCard_unique {X : Type u} {a b : Nat} (ha : HasCard X a) (hb : HasCard X b) :
    a = b := by
  obtain ⟨f, hf⟩ := prop_equipotent_trans (prop_equipotent_symm ha) hb
  obtain ⟨g, hg⟩ := prop_equipotent_symm ⟨f, hf⟩
  have fin_le : ∀ {m n : Nat}, (h : Fin m → Fin n) → Injective h → m ≤ n := by
    intro m
    induction m with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ m' ih =>
      intro n h hh
      cases n with
      | zero => exact Fin.elim0 (h ⟨0, Nat.zero_lt_succ m'⟩)
      | succ n' =>
        let last : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
        let h' : Fin m' → Fin n' := fun i =>
          let j := h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩
          if hlt : j.val < (h last).val then
            ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (h last).isLt)⟩
          else
            ⟨j.val - 1, by
              have hjne : j.val ≠ (h last).val := fun heq =>
                Nat.ne_of_lt i.isLt (congrArg (fun x : Fin (m' + 1) => x.val) (hh _ _ (Fin.ext heq)))
              have : (h last).val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hjne.symm
              have := j.isLt
              omega⟩
        have hh' : Injective h' := by
          intro i₁ i₂ heq
          have hv := congrArg Fin.val heq
          dsimp only [h'] at hv
          let j₁ := h ⟨i₁.val, Nat.lt_trans i₁.isLt (Nat.lt_succ_self m')⟩
          let j₂ := h ⟨i₂.val, Nat.lt_trans i₂.isLt (Nat.lt_succ_self m')⟩
          have h₁n : j₁.val ≠ (h last).val := fun heq' =>
            Nat.ne_of_lt i₁.isLt (congrArg (fun x : Fin (m' + 1) => x.val) (hh _ _ (Fin.ext heq')))
          have h₂n : j₂.val ≠ (h last).val := fun heq' =>
            Nat.ne_of_lt i₂.isLt (congrArg (fun x : Fin (m' + 1) => x.val) (hh _ _ (Fin.ext heq')))
          have hj : j₁ = j₂ := by
            apply Fin.ext
            by_cases c1 : j₁.val < (h last).val <;> by_cases c2 : j₂.val < (h last).val
            · rw [dite_eq_left c1, dite_eq_left c2] at hv; exact hv
            · rw [dite_eq_left c1, dite_eq_right c2] at hv; dsimp only at hv; omega
            · rw [dite_eq_right c1, dite_eq_left c2] at hv; dsimp only at hv; omega
            · rw [dite_eq_right c1, dite_eq_right c2] at hv; dsimp only at hv; omega
          exact Fin.ext (congrArg (fun x : Fin (m' + 1) => x.val) (hh _ _ hj))
        exact Nat.succ_le_succ (ih h' hh')
  exact Nat.le_antisymm (fin_le f hf.1) (fin_le g hg.1)

/-- 有限型 `X` の任意の部分集合 `P : Set X` は有限濃度を持つ。 -/
theorem hasCard_subtype_exists {X : Type u} {n : Nat} (hX : HasCard X n) (P : Set X) :
    ∃ m : Nat, HasCard { x : X // P x } m := by
  have hfin : ∀ {k : Nat} (Q : Set (Fin k)), ∃ m : Nat, HasCard { i : Fin k // Q i } m := by
    intro k
    induction k with
    | zero =>
      intro Q
      refine ⟨0, ⟨fun x => Fin.elim0 x.val, fun x => Fin.elim0 x.val, fun y => Fin.elim0 y⟩⟩
    | succ k' ih =>
      intro Q
      obtain ⟨m, f, hf_bij⟩ := ih (fun i => Q ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k')⟩)
      obtain ⟨g, hgl, hgr⟩ := (thm_bijective_iff_exists_inverse f).mp hf_bij
      let last : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
      by_cases hlast : Q last
      · let F : { i : Fin (k' + 1) // Q i } → Fin (m + 1) := fun x =>
          if hlt : x.val.val < k' then
            let idx := f ⟨⟨x.val.val, hlt⟩, x.property⟩
            ⟨idx.val, Nat.lt_trans idx.isLt (Nat.lt_succ_self m)⟩
          else
            ⟨m, Nat.lt_succ_self m⟩
        let G : Fin (m + 1) → { i : Fin (k' + 1) // Q i } := fun y =>
          if hlt : y.val < m then
            let prev := g ⟨y.val, hlt⟩
            ⟨⟨prev.val.val, Nat.lt_trans prev.val.isLt (Nat.lt_succ_self k')⟩, prev.property⟩
          else
            ⟨last, hlast⟩
        refine ⟨m + 1, F, (thm_bijective_iff_exists_inverse F).mpr ⟨G, ?_, ?_⟩⟩
        · rintro ⟨i, hi⟩
          apply Subtype.ext; apply Fin.ext
          dsimp only [F, G]
          by_cases hlt : i.val < k'
          · rw [dite_eq_left hlt]
            have hfm : (f ⟨⟨i.val, hlt⟩, hi⟩).val < m := (f ⟨⟨i.val, hlt⟩, hi⟩).isLt
            rw [dite_eq_left hfm]
            exact congrArg (fun z => z.val.val) (hgl ⟨⟨i.val, hlt⟩, hi⟩)
          · rw [dite_eq_right hlt, dite_eq_right (Nat.lt_irrefl m)]
            have := i.isLt; dsimp only [last]; omega
        · intro y
          apply Fin.ext
          dsimp only [F, G]
          by_cases hlt : y.val < m
          · rw [dite_eq_left hlt]
            have hpk : (g ⟨y.val, hlt⟩).val.val < k' := (g ⟨y.val, hlt⟩).val.isLt
            rw [dite_eq_left hpk]
            exact congrArg (fun z : Fin m => z.val) (hgr ⟨y.val, hlt⟩)
          · rw [dite_eq_right hlt, dite_eq_right (Nat.lt_irrefl k')]
            dsimp only; have := y.isLt; omega
      · let F : { i : Fin (k' + 1) // Q i } → Fin m := fun x =>
          f ⟨⟨x.val.val, by
            have := x.val.isLt
            have hne : x.val.val ≠ k' := fun heq => hlast (by
              have : x.val = last := Fin.ext heq
              exact this ▸ x.property)
            omega⟩, x.property⟩
        let G : Fin m → { i : Fin (k' + 1) // Q i } := fun y =>
          let prev := g y
          ⟨⟨prev.val.val, Nat.lt_trans prev.val.isLt (Nat.lt_succ_self k')⟩, prev.property⟩
        refine ⟨m, F, (thm_bijective_iff_exists_inverse F).mpr ⟨G, ?_, ?_⟩⟩
        · rintro ⟨i, hi⟩
          apply Subtype.ext; apply Fin.ext
          exact congrArg (fun z => z.val.val) (hgl _)
        · intro y
          exact hgr y
  obtain ⟨eF, heF⟩ := hX
  obtain ⟨eG, hG_l, hG_r⟩ := (thm_bijective_iff_exists_inverse eF).mp heF
  obtain ⟨m, hm⟩ := hfin (fun i => P (eG i))
  have heq : Equipotent { x : X // P x } { i : Fin n // P (eG i) } := by
    let F : { x : X // P x } → { i : Fin n // P (eG i) } :=
      fun x => ⟨eF x.val, by rw [hG_l]; exact x.property⟩
    let G : { i : Fin n // P (eG i) } → { x : X // P x } :=
      fun i => ⟨eG i.val, i.property⟩
    exact ⟨F, (thm_bijective_iff_exists_inverse F).mpr
      ⟨G, fun x => Subtype.ext (hG_l x.val), fun i => Subtype.ext (hG_r i.val)⟩⟩
  exact ⟨m, prop_equipotent_trans heq hm⟩

/-- 有限集合の非交和による分割：`X ≃ Fin n`, `P ≃ Fin a`, `¬P ≃ Fin b` なら `n = a + b`。 -/
theorem hasCard_partition {X : Type u} {n a b : Nat} (P : Set X)
    (hX : HasCard X n) (hP : HasCard { x : X // P x } a) (hNP : HasCard { x : X // ¬ P x } b) :
    n = a + b := by
  obtain ⟨fa, hfa⟩ := hP
  obtain ⟨ga, hla, hra⟩ := (thm_bijective_iff_exists_inverse fa).mp hfa
  obtain ⟨fb, hfb⟩ := hNP
  obtain ⟨gb, hlb, hrb⟩ := (thm_bijective_iff_exists_inverse fb).mp hfb
  let F : X → Fin (a + b) := fun x =>
    @dite (Fin (a + b)) (P x) (Classical.propDecidable _)
      (fun hx => ⟨(fa ⟨x, hx⟩).val, Nat.lt_of_lt_of_le (fa ⟨x, hx⟩).isLt (Nat.le_add_right a b)⟩)
      (fun hnx => ⟨a + (fb ⟨x, hnx⟩).val, Nat.add_lt_add_left (fb ⟨x, hnx⟩).isLt a⟩)
  let G : Fin (a + b) → X := fun y =>
    if hlt : y.val < a then (ga ⟨y.val, hlt⟩).val
    else (gb ⟨y.val - a, by have := y.isLt; omega⟩).val
  have hbij : Bijective F := by
    apply (thm_bijective_iff_exists_inverse F).mpr
    refine ⟨G, ?_, ?_⟩
    · intro x
      dsimp only [F, G]
      by_cases hx : P x
      · rw [dite_eq_left hx, dite_eq_left (fa ⟨x, hx⟩).isLt]
        exact congrArg Subtype.val (hla ⟨x, hx⟩)
      · rw [dite_eq_right hx]
        have hge : ¬ (a + (fb ⟨x, hx⟩).val < a) := by omega
        rw [dite_eq_right hge]
        have hsub : a + (fb ⟨x, hx⟩).val - a = (fb ⟨x, hx⟩).val := Nat.add_sub_cancel_left a _
        have : (⟨a + (fb ⟨x, hx⟩).val - a, by have := (fb ⟨x, hx⟩).isLt; omega⟩ : Fin b) = fb ⟨x, hx⟩ :=
          Fin.ext hsub
        rw [this]
        exact congrArg Subtype.val (hlb ⟨x, hx⟩)
    · intro y
      apply Fin.ext
      dsimp only [F, G]
      by_cases hlt : y.val < a
      · rw [dite_eq_left hlt, dite_eq_left (ga ⟨y.val, hlt⟩).property]
        exact congrArg (fun z : Fin a => z.val) (hra ⟨y.val, hlt⟩)
      · rw [dite_eq_right hlt, dite_eq_right (gb ⟨y.val - a, by have := y.isLt; omega⟩).property]
        have hv : (fb (gb ⟨y.val - a, by have := y.isLt; omega⟩)).val = y.val - a :=
          congrArg Fin.val (hrb _)
        show a + (fb (gb ⟨y.val - a, _⟩)).val = y.val
        rw [hv]
        omega
  exact hasCard_unique hX ⟨F, hbij⟩

/-- 有限集合の任意の要素は `1 ≤ n` を与え、空なら `n = 0`。 -/
theorem hasCard_pos_of_nonempty {X : Type u} {n : Nat} (hX : HasCard X n) (x : X) : 0 < n := by
  obtain ⟨f, _⟩ := hX
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (f x).isLt

theorem hasCard_ge_two_of_ne {X : Type u} {n : Nat} (hX : HasCard X n) {x y : X} (hne : x ≠ y) :
    2 ≤ n := by
  obtain ⟨f, hf⟩ := hX
  have hfn : (f x).val ≠ (f y).val := fun h => hne (hf.1 x y (Fin.ext h))
  have hx := (f x).isLt
  have hy := (f y).isLt
  omega

/-- 有限集合の同値な部分集合への濃度輸送。 -/
theorem hasCard_of_iff {X : Type u} {P Q : Set X} {n : Nat}
    (h : ∀ x, P x ↔ Q x) (hP : HasCard { x : X // P x } n) :
    HasCard { x : X // Q x } n := by
  have heq : Equipotent { x : X // Q x } { x : X // P x } :=
    ⟨fun x => ⟨x.val, (h x.val).mpr x.property⟩,
      (thm_bijective_iff_exists_inverse _).mpr
        ⟨fun x => ⟨x.val, (h x.val).mp x.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
  exact prop_equipotent_trans heq hP

/-- 有限 `p` 群の定義（`|G| = p^k`）。 -/
def IsPGroup (p : Nat) (G : Type u) [Group G] : Prop :=
  ∃ k : Nat, HasCard G (p ^ k)

-- =========================================================================
-- 4.4.1 p 群の不動点合同式 |X| ≡ |X^G| (mod p)
-- =========================================================================

-- @begin:v1-c04-s04-thm-pgroup-fixed-mod
theorem thm_pgroup_fixed_mod {p : Nat} (hp : IsPrime p)
    {G : Type u} [Group G] (hP : IsPGroup p G)
    {X : Type v} (act : GroupAction G X) {m f : Nat}
    (hX : HasCard X m) (hF : HasCard { x : X // FixedPoints act x } f) :
    m % p = f % p := by
  obtain ⟨k, hGk⟩ := hP
  have aux : ∀ n : Nat, ∀ {Y : Type v} (a : GroupAction G Y) {fy : Nat},
      HasCard Y n → HasCard { y : Y // FixedPoints a y } fy → n % p = fy % p := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Y a fy hY hFy
      by_cases hall : ∀ y : Y, FixedPoints a y
      · have htot : Equipotent Y { y : Y // FixedPoints a y } :=
          ⟨fun y => ⟨y, hall y⟩,
            (thm_bijective_iff_exists_inverse _).mpr
              ⟨Subtype.val, fun _ => rfl, fun _ => rfl⟩⟩
        have heq : n = fy := hasCard_unique hY (prop_equipotent_trans htot hFy)
        rw [heq]
      · have hex : ∃ y : Y, ¬ FixedPoints a y :=
          Classical.byContradiction fun hne => hall fun y =>
            Classical.byContradiction fun hn => hne ⟨y, hn⟩
        obtain ⟨y₀, hy₀_not_fix⟩ := hex
        let O : Set Y := Orbit a y₀
        obtain ⟨d, hOd⟩ := hasCard_subtype_exists hY O
        obtain ⟨n', hYn'⟩ := hasCard_subtype_exists hY (fun y => ¬ O y)
        have hsum : n = d + n' := hasCard_partition O hY hOd hYn'
        -- y₀ は不動点でないので軌道 O は 2 元以上
        have hex_move : ∃ g : G, a.smul g y₀ ≠ y₀ :=
          Classical.byContradiction fun hne => hy₀_not_fix fun g =>
            Classical.byContradiction fun h => hne ⟨g, h⟩
        obtain ⟨g₀, hg₀⟩ := hex_move
        have hd_ge2 : 2 ≤ d :=
          hasCard_ge_two_of_ne hOd
            (x := ⟨y₀, ⟨e, a.one_smul y₀⟩⟩)
            (y := ⟨a.smul g₀ y₀, ⟨g₀, rfl⟩⟩)
            (fun heq => hg₀ (congrArg Subtype.val heq).symm)
        -- 軌道・安定化群定理により d ∣ p^k、よって p ∣ d
        obtain ⟨s, hStab⟩ := hasCard_subtype_exists hGk (Stab a y₀).carrier
        have ⟨hpk_eq, _⟩ := thm_orbit_stabilizer_finite a y₀ hGk hStab hOd
        have hd_dvd : d ∣ p ^ k := ⟨s, hpk_eq⟩
        have hp_dvd_d : p ∣ d := prime_dvd_of_dvd_pow hp (by omega) hd_dvd
        -- 補集合 Y' = { y | ¬ O y } は G 不変で不動点の個数が同じ
        let Y' := { y : Y // ¬ O y }
        let a' : GroupAction G Y' :=
          { smul := fun g y => ⟨a.smul g y.val, fun ⟨g', hg'⟩ =>
              y.property ⟨g⁻¹ * g', by
                rw [a.mul_smul, hg']
                rw [← a.mul_smul, inv_gmul, a.one_smul]⟩⟩
            one_smul := fun y => Subtype.ext (a.one_smul y.val)
            mul_smul := fun g₁ g₂ y => Subtype.ext (a.mul_smul g₁ g₂ y.val) }
        have hfix_bij : Equipotent { y : Y' // FixedPoints a' y } { y : Y // FixedPoints a y } := by
          let F' : { y : Y' // FixedPoints a' y } → { y : Y // FixedPoints a y } :=
            fun y => ⟨y.val.val, fun g => congrArg Subtype.val (y.property g)⟩
          let G' : { y : Y // FixedPoints a y } → { y : Y' // FixedPoints a' y } :=
            fun y => ⟨⟨y.val, fun ⟨g, hg⟩ => hy₀_not_fix fun g' => by
              have hy₀_eq : y₀ = y.val := by
                calc
                  y₀ = a.smul e y₀ := (a.one_smul y₀).symm
                  _ = a.smul (g⁻¹ * g) y₀ := by rw [inv_gmul]
                  _ = a.smul g⁻¹ (a.smul g y₀) := a.mul_smul _ _ _
                  _ = a.smul g⁻¹ y.val := by rw [hg]
                  _ = y.val := y.property g⁻¹
              rw [hy₀_eq]
              exact y.property g'⟩, fun g => Subtype.ext (y.property g)⟩
          exact ⟨F', (thm_bijective_iff_exists_inverse F').mpr ⟨G', fun _ => rfl, fun _ => rfl⟩⟩
        have hmod' : n' % p = fy % p := ih n' (by omega) a' hYn' (prop_equipotent_trans hfix_bij hFy)
        have hd_mod : d % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_d
        rw [hsum, Nat.add_mod, hd_mod, Nat.zero_add, Nat.mod_mod]
        exact hmod'
  exact aux m act hX hF
-- @end:v1-c04-s04-thm-pgroup-fixed-mod

-- =========================================================================
-- 4.4.2 非自明な p 群の中心は非自明である
-- =========================================================================

-- @begin:v1-c04-s04-thm-pgroup-center-nontrivial
theorem thm_pgroup_center_nontrivial {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k)
    {G : Type u} [Group G] (hG : HasCard G (p ^ k)) :
    ∃ z : G, (∀ g : G, z * g = g * z) ∧ z ≠ e := by
  obtain ⟨zcard, hZcard⟩ := hasCard_subtype_exists hG (FixedPoints (conjAction G))
  have hmod : (p ^ k) % p = zcard % p :=
    thm_pgroup_fixed_mod hp ⟨k, hG⟩ (conjAction G) hG hZcard
  have hpow_dvd : p ∣ p ^ k := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨p ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hz_mod : zcard % p = 0 := by
    rw [← hmod]
    exact Nat.mod_eq_zero_of_dvd hpow_dvd
  have hz_pos : 0 < zcard := hasCard_pos_of_nonempty hZcard ⟨e, fun g => by
    show g * e * g⁻¹ = e
    rw [gmul_one, gmul_inv]⟩
  have hz_ge2 : 2 ≤ zcard := by
    have : p ∣ zcard := Nat.dvd_of_mod_eq_zero hz_mod
    have : p ≤ zcard := Nat.le_of_dvd hz_pos this
    have := hp.1
    omega
  -- 中心は 2 元以上なので e でない元がある
  obtain ⟨f, hf⟩ := hZcard
  obtain ⟨g, _, hgr⟩ := (thm_bijective_iff_exists_inverse f).mp hf
  let y0 : Fin zcard := ⟨0, by omega⟩
  let y1 : Fin zcard := ⟨1, by omega⟩
  have hne : g y0 ≠ g y1 := fun heq => by
    have h1 : f (g y0) = f (g y1) := congrArg f heq
    rw [hgr y0, hgr y1] at h1
    have h01 : (0 : Nat) = 1 := congrArg Fin.val h1
    omega
  by_cases h0 : (g y0).val = e
  · exact ⟨(g y1).val, (thm_conj_fixed_iff_center _).mp (g y1).property, fun h1 => hne (Subtype.ext (h0.trans h1.symm))⟩
  · exact ⟨(g y0).val, (thm_conj_fixed_iff_center _).mp (g y0).property, h0⟩
-- @end:v1-c04-s04-thm-pgroup-center-nontrivial

-- =========================================================================
-- 4.4.3 位数 p² の群はアーベル群である
-- =========================================================================

-- @begin:v1-c04-s04-cor-p2-abelian
theorem lem_abelian_of_quotient_center_cyclic {G : Type u} [Group G]
    (Z : Subgroup G) (hZN : IsNormal Z)
    (hZsub : ∀ z : G, Z.carrier z → ∀ g : G, z * g = g * z)
    (hcyc : @IsCyclic (Quotient (leftCosetSetoid Z)) (quotientGroup Z hZN)) :
    ∀ x y : G, x * y = y * x := by
  let qZ := quotientGroup Z hZN
  obtain ⟨q, hgen⟩ := hcyc
  revert hgen
  refine Quotient.inductionOn q fun g hgen => ?_
  have hdecomp : ∀ x : G, ∃ k : Int, ∃ z : G, Z.carrier z ∧ x = gpow g k * z := by
    intro x
    obtain ⟨k, hk⟩ := hgen (Quotient.mk (leftCosetSetoid Z) x)
    have hpow_mk : @gpow _ qZ (Quotient.mk (leftCosetSetoid Z) g) k =
        Quotient.mk (leftCosetSetoid Z) (gpow g k) := by
      have hnp : ∀ n : Nat, @npow _ qZ (Quotient.mk (leftCosetSetoid Z) g) n =
          Quotient.mk (leftCosetSetoid Z) (npow g n) := by
        intro n
        induction n with
        | zero => rfl
        | succ n' ih =>
          show @Group.mul _ qZ (@npow _ qZ _ n') (Quotient.mk (leftCosetSetoid Z) g) =
            Quotient.mk (leftCosetSetoid Z) (npow g n' * g)
          rw [ih]; rfl
      cases k with
      | ofNat n => exact hnp n
      | negSucc n =>
        show @Group.inv _ qZ (@npow _ qZ _ (n + 1)) =
          Quotient.mk (leftCosetSetoid Z) (npow g (n + 1))⁻¹
        rw [hnp (n + 1)]; rfl
    rw [hpow_mk] at hk
    have hrel : Z.carrier ((gpow g k)⁻¹ * x) := Quotient.exact hk.symm
    refine ⟨k, (gpow g k)⁻¹ * x, hrel, ?_⟩
    rw [← gmul_assoc, gmul_inv, one_gmul]
  intro x y
  obtain ⟨j, z₁, hz₁, rfl⟩ := hdecomp x
  obtain ⟨k, z₂, hz₂, rfl⟩ := hdecomp y
  calc
    (gpow g j * z₁) * (gpow g k * z₂)
        = gpow g j * (z₁ * (gpow g k * z₂)) := gmul_assoc _ _ _
    _ = gpow g j * (gpow g k * (z₁ * z₂)) := by
        rw [← gmul_assoc z₁ _ z₂, hZsub z₁ hz₁ (gpow g k), gmul_assoc]
    _ = (gpow g j * gpow g k) * (z₁ * z₂) := (gmul_assoc _ _ _).symm
    _ = (gpow g k * gpow g j) * (z₂ * z₁) := by
        rw [prop_gpow_comm g j k, hZsub z₁ hz₁ z₂]
    _ = gpow g k * (gpow g j * (z₂ * z₁)) := gmul_assoc _ _ _
    _ = gpow g k * (z₂ * (gpow g j * z₁)) := by
        rw [← gmul_assoc (gpow g j) z₂ z₁, (hZsub z₂ hz₂ (gpow g j)).symm, gmul_assoc]
    _ = (gpow g k * z₂) * (gpow g j * z₁) := (gmul_assoc _ _ _).symm
-- @end:v1-c04-s04-cor-p2-abelian

end MathTextbook.Vol1.Ch04
