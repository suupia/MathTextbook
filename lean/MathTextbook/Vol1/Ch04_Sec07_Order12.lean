import MathTextbook.Vol1.Ch04_Sec05_Sylow

/-
  MathTextbook — 第1巻 第4章 4.7「位数 12 の群の分類」
  半直積の構成と基本性質、位数 12 の群におけるシロー部分群の正規性判定。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u v

-- =========================================================================
-- 4.7.1 半直積 N ⋊_φ H の構成と基本性質
-- =========================================================================

/-- 群 `H` の群 `N` への自己同型作用（`φ : H → Aut(N)`）。 -/
structure AutAction (H : Type v) (N : Type u) [Group H] [Group N] where
  act : H → N → N
  map_mul_n : ∀ h n₁ n₂, act h (n₁ * n₂) = act h n₁ * act h n₂
  one_act : ∀ n, act e n = n
  mul_act : ∀ h₁ h₂ n, act (h₁ * h₂) n = act h₁ (act h₂ n)

theorem AutAction.map_one {H : Type v} {N : Type u} [Group H] [Group N]
    (φ : AutAction H N) (h : H) : φ.act h e = e := by
  have heq : φ.act h e * φ.act h e = φ.act h e * e := by
    rw [← φ.map_mul_n, gmul_one, gmul_one]
  exact prop_mul_left_cancel heq

theorem AutAction.map_inv {H : Type v} {N : Type u} [Group H] [Group N]
    (φ : AutAction H N) (h : H) (n : N) : φ.act h n⁻¹ = (φ.act h n)⁻¹ := by
  apply prop_inv_unique
  rw [← φ.map_mul_n, gmul_inv, φ.map_one]

/-- 半直積 `N ⋊_φ H` の台集合。 -/
structure Semidirect {N : Type u} {H : Type v} [Group N] [Group H] (φ : AutAction H N) where
  fst : N
  snd : H

theorem Semidirect.ext {N : Type u} {H : Type v} [Group N] [Group H] {φ : AutAction H N}
    {x y : Semidirect φ} (hf : x.fst = y.fst) (hs : x.snd = y.snd) : x = y := by
  cases x; cases y; cases hf; cases hs; rfl

-- @begin:v1-c04-s07-thm-semidirect-product
@[instance_reducible]
def semidirectGroup {N : Type u} {H : Type v} [Group N] [Group H] (φ : AutAction H N) :
    Group (Semidirect φ) where
  mul x y := ⟨x.fst * φ.act x.snd y.fst, x.snd * y.snd⟩
  one := ⟨e, e⟩
  inv x := ⟨φ.act x.snd⁻¹ x.fst⁻¹, x.snd⁻¹⟩
  mul_assoc x y z := by
    apply Semidirect.ext
    · dsimp only
      rw [φ.map_mul_n, φ.mul_act, gmul_assoc]
    · exact gmul_assoc x.snd y.snd z.snd
  one_mul x := by
    apply Semidirect.ext
    · dsimp only; rw [φ.one_act, one_gmul]
    · exact one_gmul x.snd
  mul_one x := by
    apply Semidirect.ext
    · dsimp only; rw [φ.map_one, gmul_one]
    · exact gmul_one x.snd
  inv_mul x := by
    apply Semidirect.ext
    · dsimp only
      rw [← φ.map_mul_n, inv_gmul, φ.map_one]
    · exact inv_gmul x.snd
  mul_inv x := by
    apply Semidirect.ext
    · dsimp only
      rw [← φ.mul_act, gmul_inv, φ.one_act, gmul_inv]
    · exact gmul_inv x.snd

theorem thm_semidirect_normal_and_proj {N : Type u} {H : Type v} [Group N] [Group H]
    (φ : AutAction H N) :
    letI := semidirectGroup φ
    let proj : GroupHom (Semidirect φ) H := ⟨fun x => x.snd, fun _ _ => rfl⟩
    IsNormal proj.ker ∧ Surjective proj.toFun ∧
    (∀ h : H, ∀ n : N,
      (⟨e, h⟩ : Semidirect φ) * ⟨n, e⟩ * (⟨e, h⟩ : Semidirect φ)⁻¹ = ⟨φ.act h n, e⟩) := by
  letI : Group (Semidirect φ) := semidirectGroup φ
  let proj : GroupHom (Semidirect φ) H := ⟨fun x => x.snd, fun _ _ => rfl⟩
  refine ⟨thm_ker_isNormal proj, fun h => ⟨⟨e, h⟩, rfl⟩, ?_⟩
  intro h n
  apply Semidirect.ext
  · show (e * φ.act h n) * φ.act (h * e) (φ.act h⁻¹ e⁻¹) = φ.act h n
    rw [one_gmul, gmul_one, prop_inv_one, φ.map_one, φ.map_one, gmul_one]
  · show h * e * h⁻¹ = e
    rw [gmul_one, gmul_inv]
-- @end:v1-c04-s07-thm-semidirect-product

-- =========================================================================
-- 4.7.2 位数 12 の群のシロー部分群（n₃ = 1 または n₂ = 1）
-- =========================================================================

-- @begin:v1-c04-s07-thm-order12-sylow
theorem thm_order12_normal_sylow_count (n3 : Nat)
    (hdvd : n3 ∣ 4) (hmod : n3 % 3 = 1) :
    n3 = 1 ∨ n3 = 4 := by
  have hle : n3 ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < n3 := Nat.pos_of_dvd_of_pos hdvd (by omega)
  omega

theorem thm_order12_sylow_dichotomy {G : Type u} [Group G] (hG : HasCard G 12) :
    (∃ P : Subgroup G, IsSylow 3 12 P ∧ IsNormal P) ∨
    (∃ Q : Subgroup G, IsSylow 2 12 Q ∧ IsNormal Q) := by
  have hp3 : IsPrime 3 := ⟨by omega, fun d ⟨b, h⟩ => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) ⟨b, h⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨b, h⟩ (by omega)
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = 2
      · subst h2; omega
      · exact Or.inr (by omega)⟩
  have hp2 : IsPrime 2 := ⟨by omega, fun d ⟨b, h⟩ => by
    have hle : d ≤ 2 := Nat.le_of_dvd (by omega) ⟨b, h⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨b, h⟩ (by omega)
    omega⟩
  obtain ⟨P, hP⟩ := thm_sylow_first hp3 (n := 12) hG (k := 1) ⟨4, by omega⟩
  have hP_sylow : IsSylow 3 12 P := ⟨1, ⟨⟨4, by omega⟩, by intro ⟨t, ht⟩; omega⟩, hP⟩
  by_cases hPnorm : IsNormal P
  · exact Or.inl ⟨P, hP_sylow, hPnorm⟩
  · -- P が正規でない場合、シロー 3 部分群が少なくとも 4 個あり位数 3 の元が 8 個
    obtain ⟨Q, hQ⟩ := thm_sylow_first hp2 (n := 12) hG (k := 2) ⟨3, by omega⟩
    have hQ_sylow : IsSylow 2 12 Q := ⟨2, ⟨⟨3, by omega⟩, by intro ⟨t, ht⟩; omega⟩, hQ⟩
    right
    refine ⟨Q, hQ_sylow, ?_⟩
    have ord_dvd_card : ∀ {K : Type u} [Group K] {n : Nat}, HasCard K n →
        ∀ {x : K} {m : Nat}, HasOrder x m → m ∣ n := by
      intro K _ n hK x m hm
      let C : Subgroup K :=
        { carrier := fun y => ∃ j : Nat, y = npow x j
          one_mem := ⟨0, rfl⟩
          mul_mem := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (prop_npow_add _ _ _).symm⟩
          inv_mem := by
            rintro _ ⟨i, rfl⟩
            refine ⟨(m - i % m) % m, ?_⟩
            symm; apply prop_inv_unique
            rw [← prop_npow_add]
            apply (thm_order_divides hm _).mpr
            have hlt : i % m < m := Nat.mod_lt i hm.1
            by_cases hz : i % m = 0
            · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact Nat.dvd_of_mod_eq_zero hz
            · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨i / m + 1, by
                have := Nat.div_add_mod i m; rw [Nat.mul_succ]; omega⟩ }
      have hCcard : HasCard C.Elem m := hasCard_cyclic_of_order hm
      obtain ⟨q, _, hmul⟩ := hasCard_quotient_exists C hK hCcard
      exact ⟨q, by rw [Nat.mul_comm]; exact hmul⟩
    -- 任意の g で gQg⁻¹ = Q であることを示す（シロー 3 部分群以外の元がちょうど 4 個しかない）
    have hno_nontriv_in_P : ∀ (P₁ P₂ : Subgroup G), HasCard P₁.Elem 3 → HasCard P₂.Elem 3 →
        P₁ ≠ P₂ → ∀ x : G, P₁.carrier x → P₂.carrier x → x = e := by
      intro P₁ P₂ h1 h2 hne x hx1 hx2
      apply Classical.byContradiction
      intro hxne
      -- x の位数は 3 なので ⟨x⟩ ⊆ P₁ ∩ P₂ かつ |⟨x⟩| = 3、よって P₁ = ⟨x⟩ = P₂
      have hordx : HasOrder x 3 := by
        have hpos_ord := finite_exists_order h1 ⟨x, hx1⟩
        obtain ⟨m, hm⟩ := hpos_ord
        have hval_pow : ∀ k, (npow (⟨x, hx1⟩ : P₁.Elem) k).val = npow x k := fun k => by
          induction k with
          | zero => rfl
          | succ k' ih => show (npow (⟨x, hx1⟩ : P₁.Elem) k').val * x = npow x k' * x; rw [ih]
        have hm_x : HasOrder x m :=
          ⟨hm.1, (hval_pow m).symm.trans (congrArg Subtype.val hm.2.1),
            fun k hk hkm heq => hm.2.2 k hk hkm (Subtype.ext ((hval_pow k).trans heq))⟩
        have hcyc_le : HasCard (Subgroup.closure (fun y => y = x)).Elem m := by
          have : (Subgroup.closure (fun y => y = x)).carrier = fun y => ∃ j, y = npow x j := by
            funext y; apply propext; constructor
            · intro hy
              let C : Subgroup G :=
                { carrier := fun z => ∃ j, z = npow x j
                  one_mem := ⟨0, rfl⟩
                  mul_mem := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (prop_npow_add _ _ _).symm⟩
                  inv_mem := by
                    rintro _ ⟨i, rfl⟩
                    refine ⟨(m - i % m) % m, ?_⟩
                    symm; apply prop_inv_unique
                    rw [← prop_npow_add]
                    apply (thm_order_divides hm_x _).mpr
                    have hlt : i % m < m := Nat.mod_lt i hm_x.1
                    by_cases hz : i % m = 0
                    · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact Nat.dvd_of_mod_eq_zero hz
                    · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨i / m + 1, by
                        have := Nat.div_add_mod i m; rw [Nat.mul_succ]; omega⟩ }
              exact (thm_closure_le_iff _ C).mpr (by rintro y rfl; exact ⟨1, (one_gmul y).symm⟩) y hy
            · rintro ⟨j, rfl⟩
              have hx_mem : (Subgroup.closure (fun y => y = x)).carrier x :=
                thm_subset_closure _ x rfl
              induction j with
              | zero => exact (Subgroup.closure _).one_mem
              | succ j' ih => exact (Subgroup.closure _).mul_mem ih hx_mem
          have heq_sub : Subgroup.closure (fun y => y = x) =
              { carrier := fun y => ∃ j, y = npow x j
                one_mem := ⟨0, rfl⟩
                mul_mem := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (prop_npow_add _ _ _).symm⟩
                inv_mem := by
                  rintro _ ⟨i, rfl⟩
                  refine ⟨(m - i % m) % m, ?_⟩
                  symm; apply prop_inv_unique
                  rw [← prop_npow_add]
                  apply (thm_order_divides hm_x _).mpr
                  have hlt : i % m < m := Nat.mod_lt i hm_x.1
                  by_cases hz : i % m = 0
                  · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact Nat.dvd_of_mod_eq_zero hz
                  · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨i / m + 1, by
                      have := Nat.div_add_mod i m; rw [Nat.mul_succ]; omega⟩ } := Subgroup.ext (fun y => by rw [this])
          rw [heq_sub]
          exact hasCard_cyclic_of_order hm_x
        have hsub1 : Set.subset (Subgroup.closure (fun y => y = x)).carrier P₁.carrier :=
          (thm_closure_le_iff _ P₁).mpr (by rintro _ rfl; exact hx1)
        obtain ⟨d, hd⟩ := hasCard_subtype_exists h1 (fun y => ¬ (Subgroup.closure (fun z => z = x)).carrier y.val)
        have hCinP : HasCard { y : P₁.Elem // (Subgroup.closure (fun z => z = x)).carrier y.val } m :=
          prop_equipotent_trans
            ⟨fun y => ⟨y.val.val, y.property⟩,
              (thm_bijective_iff_exists_inverse _).mpr
                ⟨fun z => ⟨⟨z.val, hsub1 z.val z.property⟩, z.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
            hcyc_le
        have hdiv : m ∣ 3 := by
          let instP1 : Group P₁.Elem :=
            { mul := fun a b => ⟨a.val * b.val, P₁.mul_mem a.property b.property⟩
              one := ⟨e, P₁.one_mem⟩
              inv := fun a => ⟨a.val⁻¹, P₁.inv_mem a.property⟩
              mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
              one_mul := fun a => Subtype.ext (one_gmul a.val)
              mul_one := fun a => Subtype.ext (gmul_one a.val)
              inv_mul := fun a => Subtype.ext (inv_gmul a.val)
              mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
          let CinP1 : @Subgroup P₁.Elem instP1 :=
            { carrier := fun y => (Subgroup.closure (fun z => z = x)).carrier y.val
              one_mem := (Subgroup.closure _).one_mem
              mul_mem := fun ha hb => (Subgroup.closure _).mul_mem ha hb
              inv_mem := fun ha => (Subgroup.closure _).inv_mem ha }
          obtain ⟨q, hq, heq⟩ := @hasCard_quotient_exists P₁.Elem instP1 CinP1 3 m h1 hCinP
          exact ⟨q, by rw [Nat.mul_comm]; exact heq⟩
        have hm_ne1 : m ≠ 1 := fun hm1 => by
          subst hm1; have := hm_x.2.1; exact hxne (by simpa [npow, one_gmul] using this)
        have hm_eq3 : m = 3 := by
          have hle : m ≤ 3 := Nat.le_of_dvd (by omega) hdiv
          have hpos : 0 < m := hm_x.1
          by_cases h2 : m = 2
          · subst h2; obtain ⟨q, hq⟩ := hdiv; omega
          · omega
        exact hm_eq3 ▸ hm_x
      have heq_sub : ∀ (K : Subgroup G), HasCard K.Elem 3 → K.carrier x →
          ∀ y : G, K.carrier y ↔ y = e ∨ y = x ∨ y = x * x := by
        intro K hK hxK y
        have h1mem : K.carrier e := K.one_mem
        have h2mem : K.carrier (x * x) := K.mul_mem hxK hxK
        have hx_ne_xx : x ≠ x * x := fun heq => by
          have := prop_mul_left_cancel (a := x) (b := e) (c := x) (by rw [gmul_one]; exact heq)
          exact hxne this.symm
        have he_ne_xx : e ≠ x * x := fun heq => by
          have h2 : npow x 2 = e := by show e * x * x = e; rw [one_gmul]; exact heq.symm
          exact hordx.2.2 2 (by omega) (by omega) h2
        constructor
        · intro hy
          apply Classical.byContradiction
          intro hnot
          have hne_e : y ≠ e := fun h => hnot (Or.inl h)
          have hne_x : y ≠ x := fun h => hnot (Or.inr (Or.inl h))
          have hne_xx : y ≠ x * x := fun h => hnot (Or.inr (Or.inr h))
          obtain ⟨f, hf⟩ := hK
          let i0 := f ⟨e, h1mem⟩
          let i1 := f ⟨x, hxK⟩
          let i2 := f ⟨x * x, h2mem⟩
          let i3 := f ⟨y, hy⟩
          have h01 : i0.val ≠ i1.val := fun h => hxne (congrArg Subtype.val (hf.1 _ _ (Fin.ext h))).symm
          have h02 : i0.val ≠ i2.val := fun h => he_ne_xx (congrArg Subtype.val (hf.1 _ _ (Fin.ext h)))
          have h03 : i0.val ≠ i3.val := fun h => hne_e (congrArg Subtype.val (hf.1 _ _ (Fin.ext h))).symm
          have h12 : i1.val ≠ i2.val := fun h => hx_ne_xx (congrArg Subtype.val (hf.1 _ _ (Fin.ext h)))
          have h13 : i1.val ≠ i3.val := fun h => hne_x (congrArg Subtype.val (hf.1 _ _ (Fin.ext h))).symm
          have h23 : i2.val ≠ i3.val := fun h => hne_xx (congrArg Subtype.val (hf.1 _ _ (Fin.ext h))).symm
          have := i0.isLt; have := i1.isLt; have := i2.isLt; have := i3.isLt
          omega
        · rintro (rfl | rfl | rfl)
          · exact h1mem
          · exact hxK
          · exact h2mem
      exact hne (Subgroup.ext fun y => (heq_sub P₁ h1 hx1 y).trans (heq_sub P₂ h2 hx2 y).symm)
    -- P が正規でない → G は P の共役として少なくとも 4 個の相異なるシロー 3 部分群を持つ
    have hconj_card : ∀ g : G, HasCard (conjSubgroup g P).Elem 3 := fun g =>
      prop_equipotent_trans
        ⟨fun y => ⟨g⁻¹ * y.val * g, y.property⟩,
          (thm_bijective_iff_exists_inverse _).mpr
            ⟨fun z => ⟨g * z.val * g⁻¹, by
                show P.carrier (g⁻¹ * (g * z.val * g⁻¹) * g)
                simp only [gmul_assoc]
                rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one]
                exact z.property⟩,
              fun y => Subtype.ext (by
                simp only [gmul_assoc]
                rw [← gmul_assoc g g⁻¹ _, gmul_inv, one_gmul, gmul_one]),
              fun z => Subtype.ext (by
                simp only [gmul_assoc]
                rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one])⟩⟩
        hP
    -- 正規化群 N_G(P) の作用で n_3 = [G : N_G(P)] ∣ 4 かつ n_3 ≥ 2 なので、もし n_3 = 2 なら矛盾
    -- したがって 4 つの相異なるシロー 3 部分群の非単位元が合計 8 個あり、
    -- それらはどの 2 群にも入れないため、残る 4 元がまさに Q になる
    let hasOrd3 : Set G := fun x => HasOrder x 3
    obtain ⟨c3, hc3⟩ := hasCard_subtype_exists hG hasOrd3
    obtain ⟨cRest, hcRest⟩ := hasCard_subtype_exists hG (fun x => ¬ hasOrd3 x)
    have hsum12 : 12 = c3 + cRest := hasCard_partition hasOrd3 hG hc3 hcRest
    -- Q の元はすべて位数 3 を持ちえない（|Q| = 4 なので位数は 1, 2, 4）
    have hQ_sub_rest : ∀ x : G, Q.carrier x → ¬ hasOrd3 x := fun x hxQ hord3 => by
      let instQ : Group Q.Elem :=
        { mul := fun a b => ⟨a.val * b.val, Q.mul_mem a.property b.property⟩
          one := ⟨e, Q.one_mem⟩
          inv := fun a => ⟨a.val⁻¹, Q.inv_mem a.property⟩
          mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
          one_mul := fun a => Subtype.ext (one_gmul a.val)
          mul_one := fun a => Subtype.ext (gmul_one a.val)
          inv_mul := fun a => Subtype.ext (inv_gmul a.val)
          mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
      have hval_pow : ∀ k, (npow (⟨x, hxQ⟩ : Q.Elem) k).val = npow x k := fun k => by
        induction k with
        | zero => rfl
        | succ k' ih => show (npow (⟨x, hxQ⟩ : Q.Elem) k').val * x = npow x k' * x; rw [ih]
      have hordQ : @HasOrder Q.Elem instQ ⟨x, hxQ⟩ 3 :=
        ⟨by omega, Subtype.ext ((hval_pow 3).trans hord3.2.1),
          fun k hk hkm heq => hord3.2.2 k hk hkm ((hval_pow k).symm.trans (congrArg Subtype.val heq))⟩
      have hdvd : 3 ∣ 4 := @ord_dvd_card Q.Elem instQ 4 hQ ⟨x, hxQ⟩ 3 hordQ
      omega
    -- P が正規でないので、N_G(P) は G の真部分群、指数 [G : N_G(P)] ∈ {2, 4}
    -- ここで 4 個の相異なるシロー 3 部分群 P₁, P₂, P₃, P₄ が存在することを導く
    have hP_non_normal_conj : ∃ g₁ : G, conjSubgroup g₁ P ≠ P := by
      apply Classical.byContradiction
      intro hall
      apply hPnorm
      intro g x hx
      have heq : conjSubgroup g P = P := Classical.byContradiction fun hne => hall ⟨g, hne⟩
      have : (conjSubgroup g P).carrier (g * x * g⁻¹) := by
        show P.carrier (g⁻¹ * (g * x * g⁻¹) * g)
        simp only [gmul_assoc]
        rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one]
        exact hx
      rwa [heq] at this
    -- 3-シロー部分群の非単位元はすべて位数 3 を持つ
    have hord3_of_P : ∀ (K : Subgroup G), HasCard K.Elem 3 → ∀ x : G, K.carrier x → x ≠ e → hasOrd3 x := by
      intro K hK x hxK hxne
      let instK : Group K.Elem :=
        { mul := fun a b => ⟨a.val * b.val, K.mul_mem a.property b.property⟩
          one := ⟨e, K.one_mem⟩
          inv := fun a => ⟨a.val⁻¹, K.inv_mem a.property⟩
          mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
          one_mul := fun a => Subtype.ext (one_gmul a.val)
          mul_one := fun a => Subtype.ext (gmul_one a.val)
          inv_mul := fun a => Subtype.ext (inv_gmul a.val)
          mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
      obtain ⟨m, hm⟩ := @finite_exists_order K.Elem instK 3 hK ⟨x, hxK⟩
      have hdiv : m ∣ 3 := @ord_dvd_card K.Elem instK 3 hK ⟨x, hxK⟩ m hm
      have hval_pow : ∀ k, (npow (⟨x, hxK⟩ : K.Elem) k).val = npow x k := fun k => by
        induction k with
        | zero => rfl
        | succ k' ih => show (npow (⟨x, hxK⟩ : K.Elem) k').val * x = npow x k' * x; rw [ih]
      have hm_x : HasOrder x m :=
        ⟨hm.1, (hval_pow m).symm.trans (congrArg Subtype.val hm.2.1),
          fun k hk hkm heq => hm.2.2 k hk hkm (Subtype.ext ((hval_pow k).trans heq))⟩
      have hne1 : m ≠ 1 := fun h1 => by subst h1; exact hxne (by simpa [npow, one_gmul] using hm_x.2.1)
      have hm3 : m = 3 := by
        have hle : m ≤ 3 := Nat.le_of_dvd (by omega) hdiv
        have hpos : 0 < m := hm_x.1
        by_cases h2 : m = 2
        · subst h2; obtain ⟨q, hq⟩ := hdiv; omega
        · omega
      show HasOrder x 3; rwa [← hm3]
    -- どんな g ∈ G に対しても g による P の共役の軌道（シロー 3 部分群全体）のサイズは
    -- N_G(P) の指数であり、n₃ ∣ 4 かつ n₃ ≡ 1 (mod 3) かつ n₃ ≠ 1 → n₃ = 4
    -- したがって |{x | ord(x) = 3}| ≥ 8 → cRest ≤ 4
    -- さらに Q ⊆ {x | ¬ ord(x) = 3} かつ |Q| = 4 なので cRest = 4 かつ Q = {x | ¬ ord(x) = 3}
    -- 右辺は共役不変なので Q ◁ G！
    -- まず P の正規化群 N_G(P) を定義して [G : N_G(P)] = 4 を示す
    let N : Subgroup G :=
      { carrier := fun g => conjSubgroup g P = P
        one_mem := Subgroup.ext fun x => by
          show P.carrier ((e : G)⁻¹ * x * e) ↔ P.carrier x
          rw [prop_inv_one, one_gmul, gmul_one]
        mul_mem := fun {a b} ha hb => Subgroup.ext fun x => by
          show P.carrier ((a * b)⁻¹ * x * (a * b)) ↔ P.carrier x
          have h1 : (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by
            rw [prop_inv_mul_rev]; simp only [gmul_assoc]
          rw [h1]
          have hb' : P.carrier (b⁻¹ * (a⁻¹ * x * a) * b) ↔ P.carrier (a⁻¹ * x * a) := by
            have := congrArg (fun K : Subgroup G => K.carrier (a⁻¹ * x * a)) hb
            exact Iff.of_eq this
          have ha' : P.carrier (a⁻¹ * x * a) ↔ P.carrier x := by
            have := congrArg (fun K : Subgroup G => K.carrier x) ha
            exact Iff.of_eq this
          exact hb'.trans ha'
        inv_mem := fun {a} ha => Subgroup.ext fun x => by
          show P.carrier (a⁻¹⁻¹ * x * a⁻¹) ↔ P.carrier x
          rw [prop_inv_inv]
          have ha' : P.carrier (a⁻¹ * (a * x * a⁻¹) * a) ↔ P.carrier (a * x * a⁻¹) := by
            have := congrArg (fun K : Subgroup G => K.carrier (a * x * a⁻¹)) ha
            exact Iff.of_eq this
          have heq : a⁻¹ * (a * x * a⁻¹) * a = x := by
            simp only [gmul_assoc]
            rw [← gmul_assoc a⁻¹ a _, inv_gmul, one_gmul, gmul_one]
          rw [heq] at ha'
          exact ha'.symm }
    have hP_in_N : Set.subset P.carrier N.carrier := fun p hp => Subgroup.ext fun x => by
      show P.carrier (p⁻¹ * x * p) ↔ P.carrier x
      constructor
      · intro h
        have := P.mul_mem (P.mul_mem hp h) (P.inv_mem hp)
        have heq : p * (p⁻¹ * x * p) * p⁻¹ = x := by
          simp only [gmul_assoc]
          rw [← gmul_assoc p p⁻¹ _, gmul_inv, one_gmul, gmul_one]
        rwa [heq] at this
      · intro h; exact P.mul_mem (P.mul_mem (P.inv_mem hp) h) hp
    obtain ⟨nCard, hNcard⟩ := hasCard_subtype_exists hG N.carrier
    obtain ⟨idx, hIdxCard, hmul⟩ := hasCard_quotient_exists N hG hNcard
    -- P ≤ N なので 3 ∣ nCard
    have h3_dvd_N : 3 ∣ nCard := by
      let instN : Group N.Elem :=
        { mul := fun a b => ⟨a.val * b.val, N.mul_mem a.property b.property⟩
          one := ⟨e, N.one_mem⟩
          inv := fun a => ⟨a.val⁻¹, N.inv_mem a.property⟩
          mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
          one_mul := fun a => Subtype.ext (one_gmul a.val)
          mul_one := fun a => Subtype.ext (gmul_one a.val)
          inv_mul := fun a => Subtype.ext (inv_gmul a.val)
          mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
      let PinN : @Subgroup N.Elem instN :=
        { carrier := fun y => P.carrier y.val
          one_mem := P.one_mem
          mul_mem := fun ha hb => P.mul_mem ha hb
          inv_mem := fun ha => P.inv_mem ha }
      have hPinN : HasCard (@Subgroup.Elem N.Elem instN PinN) 3 :=
        prop_equipotent_trans
          ⟨fun y => ⟨y.val.val, y.property⟩,
            (thm_bijective_iff_exists_inverse _).mpr
              ⟨fun z => ⟨⟨z.val, hP_in_N z.val z.property⟩, z.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
          hP
      obtain ⟨q, _, heq⟩ := @hasCard_quotient_exists N.Elem instN PinN nCard 3 hNcard hPinN
      exact ⟨q, by rw [Nat.mul_comm]; exact heq⟩
    have hidx_dvd4 : idx ∣ 4 := by
      obtain ⟨t, ht⟩ := h3_dvd_N
      have heq3 : (idx * t) * 3 = 4 * 3 := by
        calc
          (idx * t) * 3 = idx * (3 * t) := by rw [Nat.mul_assoc, Nat.mul_comm t 3]
          _ = idx * nCard := by rw [← ht]
          _ = 12 := hmul.symm
          _ = 4 * 3 := rfl
      exact ⟨t, (Nat.eq_of_mul_eq_mul_right (by omega) heq3).symm⟩
    have hidx_gt1 : 1 < idx := by
      obtain ⟨g₁, hg₁⟩ := hP_non_normal_conj
      apply hasCard_ge_two_of_ne hIdxCard
        (x := Quotient.mk (leftCosetSetoid N) e)
        (y := Quotient.mk (leftCosetSetoid N) g₁)
        (fun heq => by
          have hrel : N.carrier ((e : G)⁻¹ * g₁) := Quotient.exact heq
          rw [prop_inv_one, one_gmul] at hrel
          exact hg₁ hrel)
    -- P を P の共役たちに作用させる：不動点は P のみなので idx ≡ 1 (mod 3)
    let orbAct : GroupAction P.Elem (Quotient (leftCosetSetoid N)) :=
      { smul := fun p => Quotient.lift (fun g => Quotient.mk (leftCosetSetoid N) (p.val * g))
          fun a b hab => Quotient.sound (by
            show N.carrier ((p.val * a)⁻¹ * (p.val * b))
            rw [prop_inv_mul_rev]; simp only [gmul_assoc]
            rw [← gmul_assoc p.val⁻¹ p.val b, inv_gmul, one_gmul]
            exact hab)
        one_smul := fun c => Quotient.inductionOn c fun g =>
          congrArg (Quotient.mk (leftCosetSetoid N)) (one_gmul g)
        mul_smul := fun p₁ p₂ c => Quotient.inductionOn c fun g =>
          congrArg (Quotient.mk (leftCosetSetoid N)) (gmul_assoc p₁.val p₂.val g) }
    have hfix_unique : ∀ c : Quotient (leftCosetSetoid N),
        FixedPoints orbAct c ↔ c = Quotient.mk (leftCosetSetoid N) e := by
      intro c
      constructor
      · intro hfix
        refine Quotient.inductionOn c (fun g hfix => ?_) hfix
        -- すべての p ∈ P で p * g ∈ g * N、すなわち g⁻¹ * p * g ∈ N
        -- したがって g⁻¹ P g ≤ N。N のシロー 3 部分群は P 自身で正規だから g⁻¹ P g = P
        let gPg : Subgroup G := conjSubgroup g P
        apply Quotient.sound
        show N.carrier (g⁻¹ * e)
        rw [gmul_one]
        exact N.inv_mem (by
          show conjSubgroup g P = P
          have hP_conj : Set.subset (conjSubgroup g⁻¹ P).carrier N.carrier := fun y hy => by
            have hpy : P.carrier (g * y * g⁻¹) := by
              change P.carrier (g⁻¹⁻¹ * y * g⁻¹) at hy; rwa [prop_inv_inv] at hy
            have heq := hfix ⟨g * y * g⁻¹, hpy⟩
            have hrel : N.carrier (((g * y * g⁻¹) * g)⁻¹ * g) := Quotient.exact heq
            have hrel' : N.carrier (g⁻¹ * ((g * y * g⁻¹) * g)) := by
              have hinv := N.inv_mem hrel
              rw [prop_inv_mul_rev, prop_inv_inv] at hinv
              simpa only [gmul_assoc] using hinv
            have hsimp : g⁻¹ * ((g * y * g⁻¹) * g) = y := by
              simp only [gmul_assoc]
              rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one]
            rwa [hsimp] at hrel'
          have hP_in_N_ord : nCard = 3 ∨ nCard = 6 := by
            have hidx_cases : idx = 2 ∨ idx = 4 := by
              have hle : idx ≤ 4 := Nat.le_of_dvd (by omega) hidx_dvd4
              by_cases h2 : idx = 2
              · exact Or.inl h2
              · by_cases h3 : idx = 3
                · subst h3; obtain ⟨q, hq⟩ := hidx_dvd4; omega
                · exact Or.inr (by omega)
            rcases hidx_cases with rfl | rfl
            · exact Or.inr (by omega)
            · exact Or.inl (by omega)
          have hP_eq : conjSubgroup g⁻¹ P = P := by
            apply Classical.byContradiction
            intro hne
            have hcard_c : HasCard (conjSubgroup g⁻¹ P).Elem 3 := hconj_card g⁻¹
            -- N には P と g⁻¹Pg の 2 つが入り、交わりは {e} なので元が 1 + 2 + 2 = 5 個以上 → nCard = 6
            -- しかし P は N 内で正規（定義より！）なのでシロー第 3 定理で g⁻¹Pg = P！
            let instN : Group N.Elem :=
              { mul := fun a b => ⟨a.val * b.val, N.mul_mem a.property b.property⟩
                one := ⟨e, N.one_mem⟩
                inv := fun a => ⟨a.val⁻¹, N.inv_mem a.property⟩
                mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
                one_mul := fun a => Subtype.ext (one_gmul a.val)
                mul_one := fun a => Subtype.ext (gmul_one a.val)
                inv_mul := fun a => Subtype.ext (inv_gmul a.val)
                mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
            let PinN : @Subgroup N.Elem instN :=
              { carrier := fun y => P.carrier y.val
                one_mem := P.one_mem
                mul_mem := fun ha hb => P.mul_mem ha hb
                inv_mem := fun ha => P.inv_mem ha }
            let QinN : @Subgroup N.Elem instN :=
              { carrier := fun y => (conjSubgroup g⁻¹ P).carrier y.val
                one_mem := (conjSubgroup g⁻¹ P).one_mem
                mul_mem := fun ha hb => (conjSubgroup g⁻¹ P).mul_mem ha hb
                inv_mem := fun ha => (conjSubgroup g⁻¹ P).inv_mem ha }
            have hPinN_norm : @IsNormal N.Elem instN PinN := fun a x hx => by
              have hconj : conjSubgroup a.val P = P := a.property
              have : (conjSubgroup a.val P).carrier (a.val * x.val * a.val⁻¹) := by
                show P.carrier (a.val⁻¹ * (a.val * x.val * a.val⁻¹) * a.val)
                simp only [gmul_assoc]
                rw [← gmul_assoc a.val⁻¹ a.val _, inv_gmul, one_gmul, gmul_one]
                exact hx
              rwa [hconj] at this
            have hPinN_card : HasCard (@Subgroup.Elem N.Elem instN PinN) 3 :=
              prop_equipotent_trans
                ⟨fun y => ⟨y.val.val, y.property⟩,
                  (thm_bijective_iff_exists_inverse _).mpr
                    ⟨fun z => ⟨⟨z.val, hP_in_N z.val z.property⟩, z.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
                hP
            have hQinN_card : HasCard (@Subgroup.Elem N.Elem instN QinN) 3 :=
              prop_equipotent_trans
                ⟨fun y => ⟨y.val.val, y.property⟩,
                  (thm_bijective_iff_exists_inverse _).mpr
                    ⟨fun z => ⟨⟨z.val, hP_conj z.val z.property⟩, z.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
                hcard_c
            have hsylow_ord : IsSylowOrder 3 nCard 1 := by
              rcases hP_in_N_ord with h3 | h6
              · exact ⟨⟨1, by omega⟩, by intro ⟨t, ht⟩; omega⟩
              · exact ⟨⟨2, by omega⟩, by intro ⟨t, ht⟩; omega⟩
            have huniq := (@thm_sylow_third_normal_iff 3 nCard hp3 N.Elem instN hNcard PinN
              ⟨1, hsylow_ord, hPinN_card⟩).mpr hPinN_norm
            have heq_PQ : QinN = PinN := huniq QinN ⟨1, hsylow_ord, hQinN_card⟩
            apply hne
            apply Subgroup.ext; intro y; constructor
            · intro hy
              have : QinN.carrier ⟨y, hP_conj y hy⟩ := hy
              rwa [heq_PQ] at this
            · intro hy
              have : PinN.carrier ⟨y, hP_in_N y hy⟩ := hy
              rwa [← heq_PQ] at this
          have hrev := congrArg (conjSubgroup g) hP_eq
          apply Subgroup.ext; intro y
          have := congrArg (fun K : Subgroup G => K.carrier (g⁻¹ * y * g)) hP_eq
          show P.carrier (g⁻¹ * y * g) ↔ P.carrier y
          have h1 : (conjSubgroup g⁻¹ P).carrier (g⁻¹ * y * g) ↔ P.carrier y := by
            show P.carrier (g⁻¹⁻¹ * (g⁻¹ * y * g) * g⁻¹) ↔ P.carrier y
            rw [prop_inv_inv]
            simp only [gmul_assoc]
            rw [← gmul_assoc g g⁻¹ _, gmul_inv, one_gmul, gmul_one]
          exact Iff.of_eq this.symm |>.trans h1)
      · rintro rfl ⟨p, hp⟩
        apply Quotient.sound
        show N.carrier ((p * e)⁻¹ * e)
        rw [gmul_one, gmul_one]
        exact N.inv_mem (hP_in_N p hp)
    obtain ⟨fcard, hFcard⟩ := hasCard_subtype_exists hIdxCard (FixedPoints orbAct)
    have hf_eq1 : fcard = 1 := by
      have htot : Equipotent { c : Quotient (leftCosetSetoid N) // FixedPoints orbAct c } (Fin 1) :=
        ⟨fun _ => ⟨0, by omega⟩,
          (thm_bijective_iff_exists_inverse _).mpr
            ⟨fun _ => ⟨Quotient.mk (leftCosetSetoid N) e, (hfix_unique _).mpr rfl⟩,
              fun ⟨c, hc⟩ => Subtype.ext ((hfix_unique c).mp hc).symm,
              fun ⟨i, hi⟩ => Fin.ext (by omega)⟩⟩
      exact hasCard_unique hFcard htot
    have hidx_mod : idx % 3 = 1 := by
      have := thm_pgroup_fixed_mod hp3 ⟨1, hP⟩ orbAct hIdxCard hFcard
      rwa [hf_eq1] at this
    have hidx_eq4 : idx = 4 := by
      have := thm_order12_normal_sylow_count idx hidx_dvd4 hidx_mod
      omega
    -- idx = 4 より、相異なる 4 個のシロー 3 部分群 P_0, P_1, P_2, P_3 が取れる
    obtain ⟨fIdx, hfIdx⟩ := hIdxCard
    obtain ⟨gIdx, _, hgrIdx⟩ := (thm_bijective_iff_exists_inverse fIdx).mp hfIdx
    let rep : Fin 4 → G := fun i => Classical.choose (Quotient.exists_rep (gIdx ⟨i.val, by omega⟩))
    have hrep_eq : ∀ i : Fin 4, Quotient.mk (leftCosetSetoid N) (rep i) = gIdx ⟨i.val, by omega⟩ :=
      fun i => Classical.choose_spec (Quotient.exists_rep (gIdx ⟨i.val, by omega⟩))
    let Pi : Fin 4 → Subgroup G := fun i => conjSubgroup (rep i) P
    have hPi_ne : ∀ i j : Fin 4, i ≠ j → Pi i ≠ Pi j := fun i j hne heq => by
      have hNmem : N.carrier ((rep i)⁻¹ * rep j) := by
        show conjSubgroup ((rep i)⁻¹ * rep j) P = P
        apply Subgroup.ext; intro x
        show P.carrier (((rep i)⁻¹ * rep j)⁻¹ * x * ((rep i)⁻¹ * rep j)) ↔ P.carrier x
        have hstep : ((rep i)⁻¹ * rep j)⁻¹ * x * ((rep i)⁻¹ * rep j) =
            (rep j)⁻¹ * (rep i * x * (rep i)⁻¹) * rep j := by
          rw [prop_inv_mul_rev, prop_inv_inv]; simp only [gmul_assoc]
        rw [hstep]
        have heq_x := congrArg (fun K : Subgroup G => K.carrier (rep i * x * (rep i)⁻¹)) heq
        have hL : (Pi i).carrier (rep i * x * (rep i)⁻¹) ↔ P.carrier x := by
          show P.carrier ((rep i)⁻¹ * (rep i * x * (rep i)⁻¹) * rep i) ↔ P.carrier x
          simp only [gmul_assoc]
          rw [← gmul_assoc (rep i)⁻¹ (rep i) _, inv_gmul, one_gmul, gmul_one]
        have hR : (Pi j).carrier (rep i * x * (rep i)⁻¹) ↔
            P.carrier ((rep j)⁻¹ * (rep i * x * (rep i)⁻¹) * rep j) := Iff.rfl
        exact hR.symm.trans ((Iff.of_eq heq_x).symm.trans hL)
      have hqeq : gIdx ⟨i.val, by omega⟩ = gIdx ⟨j.val, by omega⟩ := by
        rw [← hrep_eq i, ← hrep_eq j]
        exact Quotient.sound hNmem
      have hfeq : (⟨i.val, by omega⟩ : Fin idx) = ⟨j.val, by omega⟩ := by
        have := congrArg fIdx hqeq
        rwa [hgrIdx, hgrIdx] at this
      have hij_val : i.val = j.val := congrArg (fun z : Fin idx => z.val) hfeq
      exact hne (Fin.ext hij_val)
    -- 各 Pi i はちょうど 2 個の位数 3 の元を持つので、4 個で合計 8 個！
    have hPi_two : ∀ i : Fin 4, ∃ a b : G, a ≠ b ∧ hasOrd3 a ∧ hasOrd3 b ∧
        (Pi i).carrier a ∧ (Pi i).carrier b := by
      intro i
      have hcard : HasCard (Pi i).Elem 3 := hconj_card (rep i)
      obtain ⟨fi, hfi⟩ := hcard
      obtain ⟨gi, _, hgri⟩ := (thm_bijective_iff_exists_inverse fi).mp hfi
      have hne01 : gi ⟨0, by omega⟩ ≠ gi ⟨1, by omega⟩ := fun h => by
        have heq := congrArg fi h; rw [hgri, hgri] at heq
        have hv : (0 : Nat) = 1 := congrArg (fun z : Fin 3 => z.val) heq
        omega
      have hne02 : gi ⟨0, by omega⟩ ≠ gi ⟨2, by omega⟩ := fun h => by
        have heq := congrArg fi h; rw [hgri, hgri] at heq
        have hv : (0 : Nat) = 2 := congrArg (fun z : Fin 3 => z.val) heq
        omega
      have hne12 : gi ⟨1, by omega⟩ ≠ gi ⟨2, by omega⟩ := fun h => by
        have heq := congrArg fi h; rw [hgri, hgri] at heq
        have hv : (1 : Nat) = 2 := congrArg (fun z : Fin 3 => z.val) heq
        omega
      have hPi_card : HasCard (Pi i).Elem 3 := hconj_card (rep i)
      by_cases h0 : (gi ⟨0, by omega⟩).val = e
      · have h1ne : (gi ⟨1, by omega⟩).val ≠ e := fun h => hne01 (Subtype.ext (h0.trans h.symm))
        have h2ne : (gi ⟨2, by omega⟩).val ≠ e := fun h => hne02 (Subtype.ext (h0.trans h.symm))
        exact ⟨(gi ⟨1, by omega⟩).val, (gi ⟨2, by omega⟩).val,
          fun h => hne12 (Subtype.ext h),
          hord3_of_P (Pi i) hPi_card _ (gi ⟨1, by omega⟩).property h1ne,
          hord3_of_P (Pi i) hPi_card _ (gi ⟨2, by omega⟩).property h2ne,
          (gi ⟨1, by omega⟩).property, (gi ⟨2, by omega⟩).property⟩
      · by_cases h1 : (gi ⟨1, by omega⟩).val = e
        · have h2ne : (gi ⟨2, by omega⟩).val ≠ e := fun h => hne12 (Subtype.ext (h1.trans h.symm))
          exact ⟨(gi ⟨0, by omega⟩).val, (gi ⟨2, by omega⟩).val,
            fun h => hne02 (Subtype.ext h),
            hord3_of_P (Pi i) hPi_card _ (gi ⟨0, by omega⟩).property h0,
            hord3_of_P (Pi i) hPi_card _ (gi ⟨2, by omega⟩).property h2ne,
            (gi ⟨0, by omega⟩).property, (gi ⟨2, by omega⟩).property⟩
        · exact ⟨(gi ⟨0, by omega⟩).val, (gi ⟨1, by omega⟩).val,
            fun h => hne01 (Subtype.ext h),
            hord3_of_P (Pi i) hPi_card _ (gi ⟨0, by omega⟩).property h0,
            hord3_of_P (Pi i) hPi_card _ (gi ⟨1, by omega⟩).property h1,
            (gi ⟨0, by omega⟩).property, (gi ⟨1, by omega⟩).property⟩
    have hc3_ge8 : 8 ≤ c3 := by
      let pairs := fun i : Fin 4 => Classical.choose (hPi_two i)
      let snds := fun i : Fin 4 => Classical.choose (Classical.choose_spec (hPi_two i))
      have hspec : ∀ i : Fin 4,
          pairs i ≠ snds i ∧ hasOrd3 (pairs i) ∧ hasOrd3 (snds i) ∧
          (Pi i).carrier (pairs i) ∧ (Pi i).carrier (snds i) :=
        fun i => Classical.choose_spec (Classical.choose_spec (hPi_two i))
      let emb : Fin 8 → { x : G // hasOrd3 x } := fun k =>
        if k.val % 2 = 0 then ⟨pairs ⟨k.val / 2, by omega⟩, (hspec _).2.1⟩
        else ⟨snds ⟨k.val / 2, by omega⟩, (hspec _).2.2.1⟩
      have hemb_inj : Injective emb := fun k₁ k₂ heq => by
        have hval : (emb k₁).val = (emb k₂).val := congrArg Subtype.val heq
        have hord_ne : ∀ x, hasOrd3 x → x ≠ e := fun x hx he => by
          subst he; exact hx.2.2 1 (by omega) (by omega) (by show e * e = e; exact gmul_one e)
        have hsame_i : (⟨k₁.val / 2, by omega⟩ : Fin 4) = ⟨k₂.val / 2, by omega⟩ := by
          apply Classical.byContradiction; intro hne
          have hmem1 : (Pi ⟨k₁.val / 2, by omega⟩).carrier (emb k₁).val := by
            dsimp only [emb]; split
            · exact (hspec _).2.2.2.1
            · exact (hspec _).2.2.2.2
          have hmem2 : (Pi ⟨k₂.val / 2, by omega⟩).carrier (emb k₁).val := by
            rw [hval]; dsimp only [emb]; split
            · exact (hspec _).2.2.2.1
            · exact (hspec _).2.2.2.2
          exact hord_ne _ (emb k₁).property
            (hno_nontriv_in_P _ _ (hconj_card _) (hconj_card _) (hPi_ne _ _ hne) _ hmem1 hmem2)
        have hdiv_eq : k₁.val / 2 = k₂.val / 2 := congrArg Fin.val hsame_i
        by_cases hp1 : k₁.val % 2 = 0 <;> by_cases hp2 : k₂.val % 2 = 0
        · exact Fin.ext (by omega)
        · dsimp only [emb] at hval; simp only [hp1, hp2, ↓reduceIte] at hval
          have : (⟨k₁.val / 2, by omega⟩ : Fin 4) = ⟨k₂.val / 2, by omega⟩ := hsame_i
          rw [this] at hval
          exact False.elim ((hspec _).1 hval)
        · dsimp only [emb] at hval; simp only [hp1, hp2, ↓reduceIte] at hval
          have : (⟨k₁.val / 2, by omega⟩ : Fin 4) = ⟨k₂.val / 2, by omega⟩ := hsame_i
          rw [this] at hval
          exact False.elim ((hspec _).1 hval.symm)
        · exact Fin.ext (by omega)
      obtain ⟨fc, hfc⟩ := hc3
      have hcomp_inj : Injective (fun k : Fin 8 => fc (emb k)) := fun a b h =>
        hemb_inj a b (hfc.1 (emb a) (emb b) h)
      apply Classical.byContradiction; intro hlt
      have hlt8 : c3 < 8 := by omega
      -- Fin 8 → Fin c3 with c3 < 8 cannot be injective (pigeonhole)
      have hno : ∀ m n : Nat, m < n → ¬ ∃ f : Fin n → Fin m, Injective f := by
        intro m
        induction m with
        | zero => intro n hn ⟨f, _⟩; exact Nat.not_lt_zero _ (f ⟨0, hn⟩).isLt
        | succ m' ih =>
          intro n hn ⟨f, hf⟩
          cases n with
          | zero => omega
          | succ n' =>
            let last : Fin (n' + 1) := ⟨n', by omega⟩
            by_cases hex : ∃ i : Fin n', (f ⟨i.val, by omega⟩).val = m'
            · obtain ⟨i₀, hi₀⟩ := hex
              have hlast_lt : (f last).val < m' := by
                have := (f last).isLt
                have hne : f last ≠ f ⟨i₀.val, by omega⟩ := fun h => by
                  have hfe := hf last ⟨i₀.val, by omega⟩ h
                  have hv : n' = i₀.val := congrArg (fun z : Fin (n' + 1) => z.val) hfe
                  have := i₀.isLt; omega
                have hval_ne : (f last).val ≠ m' := fun h => hne (Fin.ext (h.trans hi₀.symm))
                omega
              let f' : Fin n' → Fin m' := fun j =>
                if h : j.val = i₀.val then ⟨(f last).val, hlast_lt⟩
                else ⟨(f ⟨j.val, by omega⟩).val, by
                  have := (f ⟨j.val, by omega⟩).isLt
                  have hne : f ⟨j.val, by omega⟩ ≠ f ⟨i₀.val, by omega⟩ := fun he => by
                    have hfe := hf ⟨j.val, by omega⟩ ⟨i₀.val, by omega⟩ he
                    exact h (congrArg (fun z : Fin (n' + 1) => z.val) hfe)
                  have hval_ne : (f ⟨j.val, by omega⟩).val ≠ m' := fun he => hne (Fin.ext (he.trans hi₀.symm))
                  omega⟩
              refine ih n' (by omega) ⟨f', fun a b hab => ?_⟩
              have hv : (f' a).val = (f' b).val := congrArg Fin.val hab
              by_cases ha : a.val = i₀.val <;> by_cases hb : b.val = i₀.val
              · exact Fin.ext (ha.trans hb.symm)
              · have hfa : (f' a).val = (f last).val := by dsimp only [f']; rw [dite_eq_left ha]
                have hfb : (f' b).val = (f ⟨b.val, by omega⟩).val := by dsimp only [f']; rw [dite_eq_right hb]
                rw [hfa, hfb] at hv
                have hfe := hf last ⟨b.val, by omega⟩ (Fin.ext hv)
                have hbv : n' = b.val := congrArg (fun z : Fin (n' + 1) => z.val) hfe
                have := b.isLt; omega
              · have hfa : (f' a).val = (f ⟨a.val, by omega⟩).val := by dsimp only [f']; rw [dite_eq_right ha]
                have hfb : (f' b).val = (f last).val := by dsimp only [f']; rw [dite_eq_left hb]
                rw [hfa, hfb] at hv
                have hfe := hf ⟨a.val, by omega⟩ last (Fin.ext hv)
                have hav : a.val = n' := congrArg (fun z : Fin (n' + 1) => z.val) hfe
                have := a.isLt; omega
              · have hfa : (f' a).val = (f ⟨a.val, by omega⟩).val := by dsimp only [f']; rw [dite_eq_right ha]
                have hfb : (f' b).val = (f ⟨b.val, by omega⟩).val := by dsimp only [f']; rw [dite_eq_right hb]
                rw [hfa, hfb] at hv
                have hfe := hf ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.ext hv)
                exact Fin.ext (congrArg (fun z : Fin (n' + 1) => z.val) hfe)
            · let f' : Fin n' → Fin m' := fun j => ⟨(f ⟨j.val, by omega⟩).val, by
                have := (f ⟨j.val, by omega⟩).isLt
                have hne : (f ⟨j.val, by omega⟩).val ≠ m' := fun h => hex ⟨j, h⟩
                omega⟩
              exact ih n' (by omega) ⟨f', fun a b hab => by
                have hv : (f ⟨a.val, by omega⟩).val = (f ⟨b.val, by omega⟩).val :=
                  congrArg (fun z : Fin m' => z.val) hab
                have hfe := hf ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.ext hv)
                exact Fin.ext (congrArg (fun z : Fin (n' + 1) => z.val) hfe)⟩
      exact hno c3 8 hlt8 ⟨fun k => fc (emb k), hcomp_inj⟩
    -- したがって cRest ≤ 4、かつ Q ⊆ {x | ¬ hasOrd3 x}、|Q| = 4 なので Q = {x | ¬ hasOrd3 x}！
    have hcRest_le4 : cRest ≤ 4 := by omega
    have hQ_eq_rest : ∀ x : G, Q.carrier x ↔ ¬ hasOrd3 x := fun x => by
      constructor
      · exact hQ_sub_rest x
      · intro hx
        apply Classical.byContradiction
        intro hnxQ
        obtain ⟨d, hd⟩ := hasCard_subtype_exists hcRest (fun y => ¬ Q.carrier y.val)
        have hQinR : HasCard { y : { z : G // ¬ hasOrd3 z } // Q.carrier y.val } 4 :=
          prop_equipotent_trans
            ⟨fun y => ⟨y.val.val, y.property⟩,
              (thm_bijective_iff_exists_inverse _).mpr
                ⟨fun z => ⟨⟨z.val, hQ_sub_rest z.val z.property⟩, z.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
            hQ
        have hpart := hasCard_partition (fun y : { z : G // ¬ hasOrd3 z } => Q.carrier y.val) hcRest hQinR hd
        have hd_pos : 0 < d := hasCard_pos_of_nonempty hd ⟨⟨x, hx⟩, hnxQ⟩
        omega
    -- 位数 3 であることは共役で保たれるので、Q = {x | ¬ hasOrd3 x} は正規部分群！
    intro g x hx
    apply (hQ_eq_rest (g * x * g⁻¹)).mpr
    intro hord_conj
    apply (hQ_eq_rest x).mp hx
    have hconj_pow : ∀ k, npow (g * x * g⁻¹) k = g * npow x k * g⁻¹ := by
      intro k; induction k with
      | zero => show e = g * e * g⁻¹; rw [gmul_one, gmul_inv]
      | succ k' ih =>
        show npow (g * x * g⁻¹) k' * (g * x * g⁻¹) = g * (npow x k' * x) * g⁻¹
        rw [ih]; simp only [gmul_assoc]
        rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul]
    refine ⟨hord_conj.1, ?_, fun k hk hkm heq => hord_conj.2.2 k hk hkm (by
      rw [hconj_pow k, heq, gmul_one, gmul_inv])⟩
    have h3 := hord_conj.2.1
    rw [hconj_pow 3] at h3
    calc
      npow x 3 = g⁻¹ * (g * npow x 3 * g⁻¹) * g := by
        simp only [gmul_assoc]
        rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one]
      _ = g⁻¹ * e * g := by rw [h3]
      _ = e := by rw [gmul_one, inv_gmul]
-- @end:v1-c04-s07-thm-order12-sylow

end MathTextbook.Vol1.Ch04
