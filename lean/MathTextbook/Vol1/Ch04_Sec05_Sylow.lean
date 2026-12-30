import MathTextbook.Vol1.Ch04_Sec04_PGroups
import MathTextbook.Vol1.Ch02_Sec10_IsoTheorems

/-
  MathTextbook — 第1巻 第4章 4.5「シローの定理」
  コーシーの定理（アーベル群版）・シローの第 1・第 2・第 3 定理の完全形式証明。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u

/-- 有限群の任意の部分群 `H` の左剰余類集合は有限濃度 `k` を持ち `|G| = k * |H|`。 -/
theorem hasCard_quotient_exists {G : Type u} [Group G] (H : Subgroup G) {n m : Nat}
    (hG : HasCard G n) (hH : HasCard H.Elem m) :
    ∃ k : Nat, HasCard (Quotient (leftCosetSetoid H)) k ∧ n = k * m := by
  let rep : Quotient (leftCosetSetoid H) → G :=
    fun q => Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q, Quotient.mk (leftCosetSetoid H) (rep q) = q :=
    fun q => Classical.choose_spec (Quotient.exists_rep q)
  have hinj : Injective rep := fun q₁ q₂ h => by
    rw [← hrep q₁, ← hrep q₂, h]
  obtain ⟨k, hImg⟩ := hasCard_subtype_exists hG (fun x => ∃ q, rep q = x)
  have hQ : HasCard (Quotient (leftCosetSetoid H)) k := by
    let F : Quotient (leftCosetSetoid H) → { x : G // ∃ q, rep q = x } :=
      fun q => ⟨rep q, ⟨q, rfl⟩⟩
    have hbij : Bijective F :=
      ⟨fun q₁ q₂ h => hinj q₁ q₂ (congrArg Subtype.val h),
       fun ⟨_, q, rfl⟩ => ⟨q, rfl⟩⟩
    exact prop_equipotent_trans ⟨F, hbij⟩ hImg
  exact ⟨k, hQ, (thm_lagrange H hG hH hQ).1⟩

/-- `p` が `p ^ k` の最大冪であることを表す：`p^k ∣ n ∧ ¬ (p^(k+1) ∣ n)`。 -/
def IsSylowOrder (p n k : Nat) : Prop :=
  p ^ k ∣ n ∧ ¬ (p ^ (k + 1) ∣ n)

/-- 部分群 `P` が `G`（位数 `n`）のシロー `p` 部分群であること。 -/
def IsSylow {G : Type u} [Group G] (p n : Nat) (P : Subgroup G) : Prop :=
  ∃ k : Nat, IsSylowOrder p n k ∧ HasCard P.Elem (p ^ k)

/-- 群の元 `a` が `a^m = e`（`m > 0`）を満たせば有限位数 `d` を持つ。 -/
theorem exists_order_of_pow_eq_one {G : Type u} [Group G] {a : G}
    (hex : ∃ m : Nat, 0 < m ∧ npow a m = e) :
    ∃ d : Nat, HasOrder a d := by
  have hmin : ∃ d : Nat, (0 < d ∧ npow a d = e) ∧ ∀ k : Nat, 0 < k → k < d → npow a k ≠ e := by
    obtain ⟨m, hm⟩ := hex
    have aux : ∀ r : Nat, (0 < r ∧ npow a r = e) →
        ∃ d : Nat, (0 < d ∧ npow a d = e) ∧ ∀ k : Nat, 0 < k → k < d → npow a k ≠ e := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro hr
        by_cases h : ∀ k : Nat, 0 < k → k < r → npow a k ≠ e
        · exact ⟨r, hr, h⟩
        · have hex' : ∃ k : Nat, 0 < k ∧ k < r ∧ npow a k = e :=
            Classical.byContradiction fun hne => h fun k hk hkr heq => hne ⟨k, hk, hkr, heq⟩
          obtain ⟨k, hk, hkr, heq⟩ := hex'
          exact ih k hkr ⟨hk, heq⟩
    exact aux m hm
  obtain ⟨d, ⟨hd, hpow⟩, hsmall⟩ := hmin
  exact ⟨d, hd, hpow, hsmall⟩

/-- 有限群の任意の元は有限位数を持つ。 -/
theorem finite_exists_order {G : Type u} [Group G] {n : Nat} (hG : HasCard G n) (a : G) :
    ∃ d : Nat, HasOrder a d := by
  obtain ⟨f, hf⟩ := hG
  -- 鳩の巣原理：`i < j` で `a^i = a^j` なる組がある
  have hnot_inj : ¬ Injective (fun k : Fin (n + 1) => f (npow a k.val)) := by
    intro hinj
    have := hasCard_unique (X := Fin (n + 1)) (a := n + 1) (b := n + 1)
      (prop_equipotent_refl _) (prop_equipotent_refl _)
    have hle : ∀ {p q : Nat}, (h : Fin p → Fin q) → Injective h → p ≤ q := by
      intro p
      induction p with
      | zero => intro _ _ _; exact Nat.zero_le _
      | succ p' ih =>
        intro q h hh
        cases q with
        | zero => exact Fin.elim0 (h ⟨0, Nat.zero_lt_succ p'⟩)
        | succ q' =>
          let last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
          let h' : Fin p' → Fin q' := fun i =>
            let j := h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self p')⟩
            if hlt : j.val < (h last).val then
              ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (h last).isLt)⟩
            else
              ⟨j.val - 1, by
                have hjne : j.val ≠ (h last).val := fun heq =>
                  Nat.ne_of_lt i.isLt (congrArg (fun x : Fin (p' + 1) => x.val) (hh _ _ (Fin.ext heq)))
                have := j.isLt; omega⟩
          have hh' : Injective h' := by
            intro i₁ i₂ heq
            have hv := congrArg Fin.val heq
            dsimp only [h'] at hv
            let j₁ := h ⟨i₁.val, Nat.lt_trans i₁.isLt (Nat.lt_succ_self p')⟩
            let j₂ := h ⟨i₂.val, Nat.lt_trans i₂.isLt (Nat.lt_succ_self p')⟩
            have h₁n : j₁.val ≠ (h last).val := fun heq' =>
              Nat.ne_of_lt i₁.isLt (congrArg (fun x : Fin (p' + 1) => x.val) (hh _ _ (Fin.ext heq')))
            have h₂n : j₂.val ≠ (h last).val := fun heq' =>
              Nat.ne_of_lt i₂.isLt (congrArg (fun x : Fin (p' + 1) => x.val) (hh _ _ (Fin.ext heq')))
            have hj : j₁ = j₂ := by
              apply Fin.ext
              by_cases c1 : j₁.val < (h last).val <;> by_cases c2 : j₂.val < (h last).val
              · rw [dite_eq_left c1, dite_eq_left c2] at hv; exact hv
              · rw [dite_eq_left c1, dite_eq_right c2] at hv; dsimp only at hv; omega
              · rw [dite_eq_right c1, dite_eq_left c2] at hv; dsimp only at hv; omega
              · rw [dite_eq_right c1, dite_eq_right c2] at hv; dsimp only at hv; omega
            exact Fin.ext (congrArg (fun x : Fin (p' + 1) => x.val) (hh _ _ hj))
          exact Nat.succ_le_succ (ih h' hh')
    have := hle _ hinj
    omega
  have hex_pair : ∃ i j : Fin (n + 1), i ≠ j ∧ npow a i.val = npow a j.val :=
    Classical.byContradiction fun hne => hnot_inj fun i j heq =>
      Classical.byContradiction fun hij => hne ⟨i, j, hij, hf.1 _ _ heq⟩
  obtain ⟨i, j, hij, heq⟩ := hex_pair
  have hcancel : ∀ u v : Nat, u < v → npow a u = npow a v → npow a (v - u) = e := by
    intro u v huv hpow
    have hsplit : v = u + (v - u) := by omega
    rw [hsplit, prop_npow_add] at hpow
    have h1 : npow a u * e = npow a u * npow a (v - u) := (gmul_one (npow a u)).trans hpow
    exact (prop_mul_left_cancel h1).symm
  cases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with
  | inl hlt => exact exists_order_of_pow_eq_one ⟨j.val - i.val, by omega, hcancel i.val j.val hlt heq⟩
  | inr hgt => exact exists_order_of_pow_eq_one ⟨i.val - j.val, by omega, hcancel j.val i.val hgt heq.symm⟩

/-- 元 `a` が位数 `d` を持てば巡回部分群 `⟨a⟩` の位数は `d`。 -/
theorem hasCard_cyclic_of_order {G : Type u} [Group G] {a : G} {d : Nat}
    (hord : HasOrder a d) :
    HasCard { x : G // ∃ k : Nat, x = npow a k } d := by
  let F : Fin d → { x : G // ∃ k : Nat, x = npow a k } :=
    fun i => ⟨npow a i.val, ⟨i.val, rfl⟩⟩
  have hinj : Injective F := by
    intro i j heq
    have hp : npow a i.val = npow a j.val := congrArg Subtype.val heq
    have haux : ∀ u v : Nat, u < v → v < d → npow a u = npow a v → False := by
      intro u v huv hvd hpow
      have hsplit : v = u + (v - u) := by omega
      rw [hsplit, prop_npow_add] at hpow
      have h1 : npow a (v - u) = e :=
        (prop_mul_left_cancel ((gmul_one (npow a u)).trans hpow)).symm
      exact hord.2.2 (v - u) (by omega) (by omega) h1
    cases Nat.lt_trichotomy i.val j.val with
    | inl hlt => exact False.elim (haux i.val j.val hlt j.isLt hp)
    | inr hrest =>
      cases hrest with
      | inl h => exact Fin.ext h
      | inr hgt => exact False.elim (haux j.val i.val hgt i.isLt hp.symm)
  have hsurj : Surjective F := by
    rintro ⟨x, k, rfl⟩
    refine ⟨⟨k % d, Nat.mod_lt k hord.1⟩, ?_⟩
    apply Subtype.ext
    show npow a (k % d) = npow a k
    have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
    have hqd : npow a (d * (k / d)) = e := (thm_order_divides hord _).mpr ⟨k / d, rfl⟩
    calc
      npow a (k % d) = e * npow a (k % d) := (one_gmul _).symm
      _ = npow a (d * (k / d)) * npow a (k % d) := by rw [hqd]
      _ = npow a (d * (k / d) + k % d) := (prop_npow_add _ _ _).symm
      _ = npow a k := by rw [hdiv]
  exact prop_equipotent_symm ⟨F, hinj, hsurj⟩

/-- 有限アーベル群に対するコーシーの定理：`p ∣ |G|` なら位数 `p` の元が存在する。 -/
theorem thm_cauchy_abelian {p : Nat} (hp : IsPrime p) :
    ∀ n : Nat, ∀ {G : Type u} [Group G],
      (∀ a b : G, a * b = b * a) → HasCard G n → p ∣ n → ∃ a : G, HasOrder a p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ hab hG hpn
    have hge2 : 2 ≤ n := Nat.le_trans hp.1 (Nat.le_of_dvd (by
      have := hasCard_pos_of_nonempty hG e; exact this) hpn)
    -- e でない元 g をとる
    obtain ⟨f, hf⟩ := hG
    obtain ⟨invf, _, hr⟩ := (thm_bijective_iff_exists_inverse f).mp hf
    let y0 : Fin n := ⟨0, by omega⟩
    let y1 : Fin n := ⟨1, by omega⟩
    have hne01 : invf y0 ≠ invf y1 := fun heq => by
      have : f (invf y0) = f (invf y1) := congrArg f heq
      rw [hr y0, hr y1] at this
      have h01 : (0 : Nat) = 1 := congrArg Fin.val this
      omega
    obtain ⟨g, hge⟩ : ∃ g : G, g ≠ e :=
      @dite (∃ g : G, g ≠ e) (invf y0 = e) (Classical.propDecidable _)
        (fun h0 => ⟨invf y1, fun h1 => hne01 (h0.trans h1.symm)⟩)
        (fun h0 => ⟨invf y0, h0⟩) |> fun ⟨g, hg⟩ => ⟨g, hg⟩
    obtain ⟨d, hord⟩ := finite_exists_order ⟨f, hf⟩ g
    by_cases hpd : p ∣ d
    · obtain ⟨q, hq⟩ := hpd
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq; have := hord.1; omega
        | succ q' => exact Nat.zero_lt_succ q'
      refine ⟨npow g q, by have := hp.1; omega, ?_, ?_⟩
      · rw [← prop_npow_mul, Nat.mul_comm, ← hq]; exact hord.2.1
      · intro k hk hkp heq
        rw [← prop_npow_mul] at heq
        have hdvd : d ∣ q * k := (thm_order_divides hord _).mp heq
        have hlt : q * k < d := by
          rw [hq, Nat.mul_comm p q]
          exact Nat.mul_lt_mul_of_pos_left hkp hq_pos
        have := Nat.le_of_dvd (Nat.mul_pos hq_pos hk) hdvd
        omega
    · -- N = ⟨g⟩ ◁ G, 1 < |N| = d かつ p ∣ |G/N| < n
      let N : Subgroup G :=
        { carrier := fun x => ∃ k : Nat, x = npow g k
          one_mem := ⟨0, rfl⟩
          mul_mem := by
            rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
            exact ⟨i + j, (prop_npow_add g i j).symm⟩
          inv_mem := by
            rintro _ ⟨i, rfl⟩
            refine ⟨(d - i % d) % d, ?_⟩
            symm
            apply prop_inv_unique
            rw [← prop_npow_add]
            apply (thm_order_divides hord _).mpr
            have hmod : i % d < d := Nat.mod_lt i hord.1
            by_cases hz : i % d = 0
            · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
              exact Nat.dvd_of_mod_eq_zero hz
            · have hsub_lt : d - i % d < d := by omega
              rw [Nat.mod_eq_of_lt hsub_lt]
              have hdiv := Nat.div_add_mod i d
              refine ⟨i / d + 1, ?_⟩
              rw [Nat.mul_succ]; omega }
      have hNnorm : IsNormal N := fun x y hy => by
        rw [hab x y, gmul_assoc y x x⁻¹, gmul_inv, gmul_one]; exact hy
      have hNcard : HasCard N.Elem d := hasCard_cyclic_of_order hord
      have hd_ge2 : 2 ≤ d := by
        have := hasCard_pos_of_nonempty hNcard ⟨e, N.one_mem⟩
        cases Nat.eq_or_lt_of_le (show 1 ≤ d by omega) with
        | inl h1 =>
          subst h1
          exact False.elim (hge (by
            have : e * g = e := hord.2.1
            rwa [one_gmul] at this))
        | inr h2 => omega
      obtain ⟨qcard, hQcard, hnq⟩ := hasCard_quotient_exists N ⟨f, hf⟩ hNcard
      have hq_lt : qcard < n := by
        have hq_pos : 0 < qcard := hasCard_pos_of_nonempty hQcard (Quotient.mk _ e)
        have : qcard * 1 < qcard * d := Nat.mul_lt_mul_of_pos_left (by omega) hq_pos
        omega
      have hp_q : p ∣ qcard := by
        have hpmul : p ∣ qcard * d := hnq ▸ hpn
        cases prime_dvd_mul hp hpmul with
        | inl h => exact h
        | inr h => exact False.elim (hpd h)
      let qG := quotientGroup N hNnorm
      have hqab : ∀ a b : Quotient (leftCosetSetoid N),
          @Group.mul _ qG a b = @Group.mul _ qG b a := by
        intro a b
        refine Quotient.inductionOn₂ a b fun x y => ?_
        exact congrArg (Quotient.mk (leftCosetSetoid N)) (hab x y)
      obtain ⟨q0, hqord⟩ := @ih qcard hq_lt _ qG hqab hQcard hp_q
      refine Quotient.inductionOn q0 (fun x hqord => ?_) hqord
      obtain ⟨rx, hrx⟩ := finite_exists_order ⟨f, hf⟩ x
      have hpx_eq : ∀ m : Nat, @npow _ qG (Quotient.mk (leftCosetSetoid N) x) m =
          Quotient.mk (leftCosetSetoid N) (npow x m) := by
        intro m
        induction m with
        | zero => rfl
        | succ k ihk =>
          show @Group.mul _ qG (@npow _ qG _ k) (Quotient.mk _ x) = Quotient.mk _ (npow x k * x)
          rw [ihk]; rfl
      have hpow_one : @npow _ qG (Quotient.mk (leftCosetSetoid N) x) rx = @e _ qG := by
        rw [hpx_eq rx, hrx.2.1]; rfl
      have hprx : p ∣ rx := (@thm_order_divides _ qG _ p hqord rx).mp hpow_one
      obtain ⟨q, hq⟩ := hprx
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq; have := hrx.1; omega
        | succ q' => exact Nat.zero_lt_succ q'
      refine ⟨npow x q, by have := hp.1; omega, ?_, ?_⟩
      · rw [← prop_npow_mul, Nat.mul_comm, ← hq]; exact hrx.2.1
      · intro k hk hkp heq
        rw [← prop_npow_mul] at heq
        have hdvd : rx ∣ q * k := (thm_order_divides hrx _).mp heq
        have hlt : q * k < rx := by
          rw [hq, Nat.mul_comm p q]
          exact Nat.mul_lt_mul_of_pos_left hkp hq_pos
        have := Nat.le_of_dvd (Nat.mul_pos hq_pos hk) hdvd
        omega

-- =========================================================================
-- 4.5.1 シローの第 1 定理（p^k ∣ |G| なる任意の部分群の存在）
-- =========================================================================

-- @begin:v1-c04-s05-thm-sylow-first
theorem thm_sylow_first {p : Nat} (hp : IsPrime p) :
    ∀ n : Nat, ∀ {G : Type u} [Group G], ∀ k : Nat,
      HasCard G n → p ^ k ∣ n → ∃ H : Subgroup G, HasCard H.Elem (p ^ k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ k hG hpk
    cases k with
    | zero =>
      let T : Subgroup G :=
        { carrier := fun x => x = e
          one_mem := rfl
          mul_mem := fun ha hb => by rw [ha, hb, one_gmul]
          inv_mem := fun ha => by rw [ha, prop_inv_one] }
      have hT : HasCard T.Elem 1 :=
        ⟨fun _ => ⟨0, by decide⟩,
          (thm_bijective_iff_exists_inverse _).mpr
            ⟨fun _ => ⟨e, rfl⟩,
              fun x => Subtype.ext x.property.symm,
              fun y => Fin.ext (by have := y.isLt; omega)⟩⟩
      exact ⟨T, by simpa using hT⟩
    | succ k' =>
      -- 場合分け：中心外の元で p ∤ [G : C_G(x)] なるものがあるか
      by_cases hex : ∃ x : G, ¬ FixedPoints (conjAction G) x ∧
          ∃ c : Nat, HasCard (Centralizer x).Elem c ∧ c < n ∧ p ^ (k' + 1) ∣ c
      · obtain ⟨x, _, c, hCc, hc_lt, hpk_c⟩ := hex
        obtain ⟨H0, hH0⟩ := ih c hc_lt (k' + 1) hCc hpk_c
        let H : Subgroup G :=
          { carrier := fun g => ∃ h : (Centralizer x).Elem, H0.carrier h ∧ h.val = g
            one_mem := ⟨e, H0.one_mem, rfl⟩
            mul_mem := by
              rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
              exact ⟨a * b, H0.mul_mem ha hb, rfl⟩
            inv_mem := by
              rintro _ ⟨a, ha, rfl⟩
              exact ⟨a⁻¹, H0.inv_mem ha, rfl⟩ }
        have hEq : Equipotent H0.Elem H.Elem :=
          ⟨fun h => ⟨h.val.val, ⟨h.val, h.property, rfl⟩⟩,
            fun h₁ h₂ heq => Subtype.ext (Subtype.ext (congrArg (fun z : H.Elem => z.val) heq)),
            fun ⟨_, h, hh0, rfl⟩ => ⟨⟨h, hh0⟩, rfl⟩⟩
        exact ⟨H, prop_equipotent_trans (prop_equipotent_symm hEq) hH0⟩
      · -- すべての非中心元で p ∣ [G : C_G(x)] となるため、p ∣ |Z(G)|
        let Z : Subgroup G :=
          { carrier := FixedPoints (conjAction G)
            one_mem := fun g => by show g * e * g⁻¹ = e; rw [gmul_one, gmul_inv]
            mul_mem := fun {a b} ha hb g => by
              show g * (a * b) * g⁻¹ = a * b
              have ha' := (thm_conj_fixed_iff_center a).mp ha g
              have hb' := (thm_conj_fixed_iff_center b).mp hb g
              rw [← gmul_assoc g a b, ← ha', gmul_assoc a g b, ← hb', ← gmul_assoc,
                gmul_assoc (a * b) g g⁻¹, gmul_inv, gmul_one]
            inv_mem := fun {a} ha g => by
              have ha' := (thm_conj_fixed_iff_center a).mp ha
              exact (thm_conj_fixed_iff_center a⁻¹).mpr (by
                intro h
                calc
                  a⁻¹ * h = a⁻¹ * (h * (a * a⁻¹)) := by rw [gmul_inv, gmul_one]
                  _ = a⁻¹ * ((h * a) * a⁻¹) := by rw [← gmul_assoc h a a⁻¹]
                  _ = a⁻¹ * ((a * h) * a⁻¹) := by rw [ha' h]
                  _ = (a⁻¹ * a) * (h * a⁻¹) := by
                    rw [← gmul_assoc a⁻¹ (a * h) a⁻¹, ← gmul_assoc a⁻¹ a h, gmul_assoc]
                  _ = h * a⁻¹ := by rw [inv_gmul, one_gmul]) g }
        obtain ⟨zcard, hZcard⟩ := hasCard_subtype_exists hG Z.carrier
        -- 軌道分解により n % p = zcard % p
        have hmod_Z : n % p = zcard % p := by
          have aux : ∀ rs : Nat, ∀ (S : Set G) {zs : Nat},
              (∀ g x : G, S x → S (g * x * g⁻¹)) →
              HasCard { x : G // S x } rs →
              HasCard { x : G // S x ∧ Z.carrier x } zs →
              rs % p = zs % p := by
            intro rs
            induction rs using Nat.strongRecOn with
            | ind rs ihr =>
              intro S zs hinv hS hSZ
              by_cases hall : ∀ x : G, S x → Z.carrier x
              · have heq : Equipotent { x : G // S x } { x : G // S x ∧ Z.carrier x } :=
                  ⟨fun x => ⟨x.val, x.property, hall x.val x.property⟩,
                    (thm_bijective_iff_exists_inverse _).mpr
                      ⟨fun x => ⟨x.val, x.property.1⟩, fun _ => rfl, fun _ => rfl⟩⟩
                have := hasCard_unique hS (prop_equipotent_trans heq hSZ)
                rw [this]
              · have hne : ∃ x : G, S x ∧ ¬ Z.carrier x :=
                  Classical.byContradiction fun h => hall fun x hx =>
                    Classical.byContradiction fun hnz => h ⟨x, hx, hnz⟩
                obtain ⟨x₀, hx₀S, hx₀NZ⟩ := hne
                let O : Set G := Orbit (conjAction G) x₀
                have hO_sub_S : ∀ y, O y → S y := by
                  rintro _ ⟨g, rfl⟩; exact hinv g x₀ hx₀S
                obtain ⟨d, hOd⟩ := hasCard_subtype_exists hG O
                obtain ⟨c, hCc⟩ := hasCard_subtype_exists hG (Centralizer x₀).carrier
                have ⟨hn_cd, _⟩ := thm_orbit_stabilizer_finite (conjAction G) x₀ hG hCc hOd
                have hd_gt1 : 1 < d := by
                  have hmv : ∃ g : G, g * x₀ * g⁻¹ ≠ x₀ :=
                    Classical.byContradiction fun h => hx₀NZ fun g =>
                      Classical.byContradiction fun h' => h ⟨g, h'⟩
                  obtain ⟨g₀, hg₀⟩ := hmv
                  have := hasCard_ge_two_of_ne hOd
                    (x := ⟨x₀, ⟨e, (conjAction G).one_smul x₀⟩⟩)
                    (y := ⟨g₀ * x₀ * g₀⁻¹, ⟨g₀, rfl⟩⟩)
                    (fun h => hg₀ (congrArg Subtype.val h).symm)
                  omega
                have hp_dvd_d : p ∣ d := by
                  have hc_lt : c < n := by
                    have hc_pos := hasCard_pos_of_nonempty hCc ⟨e, (Centralizer x₀).one_mem⟩
                    have : 1 * c < d * c := Nat.mul_lt_mul_of_pos_right hd_gt1 hc_pos
                    omega
                  have hnot_pk_c : ¬ (p ^ (k' + 1) ∣ c) := fun hpkc =>
                    hex ⟨x₀, hx₀NZ, c, hCc, hc_lt, hpkc⟩
                  by_cases hpd : p ∣ d
                  · exact hpd
                  · exfalso
                    have hcop : Nat.Coprime (p ^ (k' + 1)) d := by
                      have hcp : Nat.Coprime p d := by
                        cases hp.2 (Nat.gcd p d) (Nat.gcd_dvd_left p d) with
                        | inl h1 => exact h1
                        | inr hgp => exact False.elim (hpd (hgp ▸ Nat.gcd_dvd_right p d))
                      exact hcp.pow_left (k' + 1)
                    exact hnot_pk_c (hcop.dvd_of_dvd_mul_left (hn_cd ▸ hpk))
                let S' : Set G := fun x => S x ∧ ¬ O x
                have hS'_inv : ∀ g x : G, S' x → S' (g * x * g⁻¹) := fun g x ⟨hxS, hxNO⟩ =>
                  ⟨hinv g x hxS, fun ⟨g', hg'⟩ => hxNO ⟨g⁻¹ * g', by
                    show (g⁻¹ * g') * x₀ * (g⁻¹ * g')⁻¹ = x
                    rw [show (g⁻¹ * g') * x₀ * (g⁻¹ * g')⁻¹ = (conjAction G).smul (g⁻¹ * g') x₀ from rfl,
                      (conjAction G).mul_smul, hg']
                    change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x
                    rw [prop_inv_inv]
                    simp only [gmul_assoc]
                    rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one]⟩⟩
                obtain ⟨r', hSr'⟩ := hasCard_subtype_exists hG S'
                have hpart : rs = d + r' := by
                  have hO_eq : HasCard { y : { x : G // S x } // O y.val } d :=
                    prop_equipotent_trans
                      ⟨fun y => ⟨y.val.val, y.property⟩,
                        (thm_bijective_iff_exists_inverse _).mpr
                          ⟨fun y => ⟨⟨y.val, hO_sub_S y.val y.property⟩, y.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
                      hOd
                  have hS'_eq : HasCard { y : { x : G // S x } // ¬ O y.val } r' :=
                    prop_equipotent_trans
                      ⟨fun y => ⟨y.val.val, y.val.property, y.property⟩,
                        (thm_bijective_iff_exists_inverse _).mpr
                          ⟨fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩, fun _ => rfl, fun _ => rfl⟩⟩
                      hSr'
                  exact hasCard_partition (fun y : { x : G // S x } => O y.val) hS hO_eq hS'_eq
                have hSZ' : HasCard { x : G // S' x ∧ Z.carrier x } zs := by
                  refine hasCard_of_iff (fun x => ?_) hSZ
                  constructor
                  · rintro ⟨hxS, hxZ⟩
                    refine ⟨⟨hxS, fun ⟨g, hg⟩ => hx₀NZ fun g' => ?_⟩, hxZ⟩
                    have hx₀_eq : x₀ = x := by
                      calc
                        x₀ = (conjAction G).smul e x₀ := ((conjAction G).one_smul x₀).symm
                        _ = (conjAction G).smul (g⁻¹ * g) x₀ := by rw [inv_gmul]
                        _ = (conjAction G).smul g⁻¹ ((conjAction G).smul g x₀) := (conjAction G).mul_smul _ _ _
                        _ = (conjAction G).smul g⁻¹ x := by rw [hg]
                        _ = x := hxZ g⁻¹
                    rw [hx₀_eq]; exact hxZ g'
                  · rintro ⟨⟨hxS, _⟩, hxZ⟩; exact ⟨hxS, hxZ⟩
                have hmod' : r' % p = zs % p := ihr r' (by omega) S' hS'_inv hSr' hSZ'
                rw [hpart, Nat.add_mod, Nat.mod_eq_zero_of_dvd hp_dvd_d, Nat.zero_add, Nat.mod_mod]
                exact hmod'
          have hAll : HasCard { x : G // True } n :=
            prop_equipotent_trans ⟨Subtype.val, (thm_bijective_iff_exists_inverse _).mpr ⟨fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩⟩ hG
          have hZAll : HasCard { x : G // True ∧ Z.carrier x } zcard :=
            hasCard_of_iff (fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩) hZcard
          exact aux n (fun _ => True) (fun _ _ _ => trivial) hAll hZAll
        -- p ∣ zcard なのでコーシーの定理を Z に適用して位数 p の中心元 z を得る
        have hp_n : p ∣ n := Nat.dvd_trans ⟨p ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩ hpk
        have hp_z : p ∣ zcard := Nat.dvd_of_mod_eq_zero (by rw [← hmod_Z]; exact Nat.mod_eq_zero_of_dvd hp_n)
        let instZ : Group Z.Elem :=
          { mul := fun a b => ⟨a.val * b.val, Z.mul_mem a.property b.property⟩
            one := ⟨e, Z.one_mem⟩
            inv := fun a => ⟨a.val⁻¹, Z.inv_mem a.property⟩
            mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
            one_mul := fun a => Subtype.ext (one_gmul a.val)
            mul_one := fun a => Subtype.ext (gmul_one a.val)
            inv_mul := fun a => Subtype.ext (inv_gmul a.val)
            mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
        have hZab : ∀ a b : Z.Elem, @Group.mul Z.Elem instZ a b = @Group.mul Z.Elem instZ b a :=
          fun a b => Subtype.ext ((thm_conj_fixed_iff_center a.val).mp a.property b.val)
        obtain ⟨z, hzord⟩ := @thm_cauchy_abelian p hp zcard Z.Elem instZ hZab hZcard hp_z
        let N : Subgroup G :=
          { carrier := fun x => ∃ j : Nat, x = npow z.val j
            one_mem := ⟨0, rfl⟩
            mul_mem := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (prop_npow_add _ _ _).symm⟩
            inv_mem := by
              rintro _ ⟨i, rfl⟩
              refine ⟨(p - i % p) % p, ?_⟩
              symm
              apply prop_inv_unique
              rw [← prop_npow_add]
              have hval_pow : ∀ m, (npow z m).val = npow z.val m := fun m => by
                induction m with
                | zero => rfl
                | succ m' ih => show (npow z m').val * z.val = npow z.val m' * z.val; rw [ih]
              have hzval : HasOrder z.val p :=
                ⟨hzord.1, (hval_pow p).symm.trans (congrArg Subtype.val hzord.2.1),
                  fun k hk hkp heq => hzord.2.2 k hk hkp (Subtype.ext ((hval_pow k).trans heq))⟩
              apply (thm_order_divides hzval _).mpr
              have hmod : i % p < p := Nat.mod_lt i (by have := hp.1; omega)
              by_cases hz0 : i % p = 0
              · rw [hz0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact Nat.dvd_of_mod_eq_zero hz0
              · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨i / p + 1, by
                  have := Nat.div_add_mod i p; rw [Nat.mul_succ]; omega⟩ }
        have hNnorm : IsNormal N := by
          rintro g _ ⟨j, rfl⟩
          have hz_comm : ∀ m, g * npow z.val m = npow z.val m * g := by
            intro m
            induction m with
            | zero => rw [npow, gmul_one, one_gmul]
            | succ m' ih =>
              show g * (npow z.val m' * z.val) = (npow z.val m' * z.val) * g
              rw [← gmul_assoc, ih, gmul_assoc,
                ((thm_conj_fixed_iff_center z.val).mp z.property g).symm, ← gmul_assoc]
          refine ⟨j, ?_⟩
          rw [hz_comm j, gmul_assoc _ g g⁻¹, gmul_inv, gmul_one]
        have hzval_ord : HasOrder z.val p := by
          have hval_pow : ∀ m, (npow z m).val = npow z.val m := fun m => by
            induction m with
            | zero => rfl
            | succ m' ih => show (npow z m').val * z.val = npow z.val m' * z.val; rw [ih]
          exact ⟨hzord.1, (hval_pow p).symm.trans (congrArg Subtype.val hzord.2.1),
            fun k hk hkp heq => hzord.2.2 k hk hkp (Subtype.ext ((hval_pow k).trans heq))⟩
        have hNcard : HasCard N.Elem p := hasCard_cyclic_of_order hzval_ord
        obtain ⟨qcard, hQcard, hnqp⟩ := hasCard_quotient_exists N hG hNcard
        have hq_lt : qcard < n := by
          have hp_ge2 := hp.1
          have hq_pos := hasCard_pos_of_nonempty hQcard (Quotient.mk _ e)
          have : qcard * 1 < qcard * p := Nat.mul_lt_mul_of_pos_left (by omega) hq_pos
          omega
        have hpk'_q : p ^ k' ∣ qcard := by
          obtain ⟨t, ht⟩ := hpk
          refine ⟨t, ?_⟩
          have : qcard * p = (p ^ k' * t) * p := by
            rw [← hnqp, ht, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm p t, ← Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_right (by have := hp.1; omega) this
        let qG := quotientGroup N hNnorm
        obtain ⟨Q, hQ_ord⟩ := @ih qcard hq_lt _ qG k' hQcard hpk'_q
        -- π⁻¹(Q) を構成して位数が p^k' * p = p^(k'+1) であることを示す
        let π : @GroupHom G (Quotient (leftCosetSetoid N)) _ qG := quotientMkHom N hNnorm
        let H : Subgroup G :=
          { carrier := fun g => Q.carrier (π.toFun g)
            one_mem := by show Q.carrier (π.toFun e); rw [@prop_hom_map_one _ _ _ qG π]; exact Q.one_mem
            mul_mem := fun ha hb => by
              show Q.carrier (π.toFun (_ * _))
              rw [π.map_mul]; exact Q.mul_mem ha hb
            inv_mem := fun ha => by
              show Q.carrier (π.toFun _⁻¹)
              rw [@prop_hom_map_inv _ _ _ qG π]; exact Q.inv_mem ha }
        let instH : Group H.Elem :=
          { mul := fun a b => ⟨a.val * b.val, H.mul_mem a.property b.property⟩
            one := ⟨e, H.one_mem⟩
            inv := fun a => ⟨a.val⁻¹, H.inv_mem a.property⟩
            mul_assoc := fun a b c => Subtype.ext (gmul_assoc a.val b.val c.val)
            one_mul := fun a => Subtype.ext (one_gmul a.val)
            mul_one := fun a => Subtype.ext (gmul_one a.val)
            inv_mul := fun a => Subtype.ext (inv_gmul a.val)
            mul_inv := fun a => Subtype.ext (gmul_inv a.val) }
        let NinH : @Subgroup H.Elem instH :=
          { carrier := fun x => N.carrier x.val
            one_mem := N.one_mem
            mul_mem := fun ha hb => N.mul_mem ha hb
            inv_mem := fun ha => N.inv_mem ha }
        have hNinH_card : HasCard (@Subgroup.Elem H.Elem instH NinH) p :=
          prop_equipotent_trans
            ⟨fun x => ⟨x.val.val, x.property⟩,
              (thm_bijective_iff_exists_inverse _).mpr
                ⟨fun y => ⟨⟨y.val, by
                    show Q.carrier (π.toFun y.val)
                    have : π.toFun y.val = @e _ qG := by
                      change (@GroupHom.ker _ _ _ qG π).carrier y.val
                      rw [thm_quotient_mk_ker N hNnorm]; exact y.property
                    rw [this]; exact Q.one_mem⟩, y.property⟩,
                  fun _ => rfl, fun _ => rfl⟩⟩
            hNcard
        have hHQ_eq : Equipotent (Quotient (@leftCosetSetoid H.Elem instH NinH)) Q.Elem := by
          let fQ : Quotient (@leftCosetSetoid H.Elem instH NinH) → Q.Elem :=
            Quotient.lift (fun x => ⟨π.toFun x.val, x.property⟩) fun a b hab => by
              apply Subtype.ext
              apply Quotient.sound
              exact hab
          refine ⟨fQ, ?_, ?_⟩
          · intro q₁ q₂ heq
            refine Quotient.inductionOn₂ q₁ q₂ ?_ heq
            intro a b hab
            exact Quotient.sound (s := @leftCosetSetoid H.Elem instH NinH)
              (Quotient.exact (s := leftCosetSetoid N)
                (show Quotient.mk (leftCosetSetoid N) a.val =
                  Quotient.mk (leftCosetSetoid N) b.val from congrArg Subtype.val hab))
          · rintro ⟨q, hq⟩
            refine Quotient.inductionOn q (fun g hq => ?_) hq
            exact ⟨Quotient.mk (@leftCosetSetoid H.Elem instH NinH) ⟨g, hq⟩, rfl⟩
        have hHidx : HasCard (Quotient (@leftCosetSetoid H.Elem instH NinH)) (p ^ k') :=
          prop_equipotent_trans hHQ_eq hQ_ord
        obtain ⟨hcard, hHcard⟩ := hasCard_subtype_exists hG H.carrier
        have ⟨heq_card, _⟩ := @thm_lagrange H.Elem instH NinH hcard p (p ^ k') hHcard hNinH_card hHidx
        rw [Nat.pow_succ]
        exact ⟨H, heq_card ▸ hHcard⟩
-- @end:v1-c04-s05-thm-sylow-first

-- =========================================================================
-- 4.5.2 シローの第 2 定理（すべての p 部分群はシロー p 部分群の共役に含まれる）
-- =========================================================================

/-- 部分群 `P` の `g` による共役 `gPg⁻¹`。 -/
def conjSubgroup {G : Type u} [Group G] (g : G) (P : Subgroup G) : Subgroup G where
  carrier x := P.carrier (g⁻¹ * x * g)
  one_mem := by show P.carrier (g⁻¹ * e * g); rw [gmul_one, inv_gmul]; exact P.one_mem
  mul_mem := fun {a b} ha hb => by
    show P.carrier (g⁻¹ * (a * b) * g)
    have heq : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by
      calc
        g⁻¹ * (a * b) * g = g⁻¹ * (a * (e * b)) * g := by rw [one_gmul]
        _ = g⁻¹ * (a * ((g * g⁻¹) * b)) * g := by rw [gmul_inv]
        _ = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by simp only [gmul_assoc]
    rw [heq]; exact P.mul_mem ha hb
  inv_mem := fun {a} ha => by
    show P.carrier (g⁻¹ * a⁻¹ * g)
    have heq : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by
      rw [prop_inv_mul_rev, prop_inv_mul_rev, prop_inv_inv]; simp only [gmul_assoc]
    rw [heq]; exact P.inv_mem ha

-- @begin:v1-c04-s05-thm-sylow-second
theorem thm_sylow_second {p n : Nat} (hp : IsPrime p)
    {G : Type u} [Group G] (hG : HasCard G n)
    (P Q : Subgroup G) (hP : IsSylow p n P) (hQ : IsPGroup p Q.Elem) :
    ∃ g : G, Set.subset Q.carrier (conjSubgroup g P).carrier := by
  obtain ⟨k, ⟨hpk_n, hnpk1_n⟩, hPcard⟩ := hP
  obtain ⟨idx, hIdxCard, hmul⟩ := hasCard_quotient_exists P hG hPcard
  have hp_not_dvd_idx : ¬ (p ∣ idx) := fun hpi => by
    obtain ⟨t, ht⟩ := hpi
    refine hnpk1_n ⟨t, ?_⟩
    rw [hmul, ht, Nat.pow_succ]
    ac_rfl
  -- Q が左剰余類集合 G/P に左掛け算で作用する
  let act : GroupAction Q.Elem (Quotient (leftCosetSetoid P)) :=
    { smul := fun q => Quotient.lift (fun g => Quotient.mk (leftCosetSetoid P) (q.val * g))
        fun a b hab => by
          apply Quotient.sound
          show P.carrier ((q.val * a)⁻¹ * (q.val * b))
          rw [prop_inv_mul_rev]
          simp only [gmul_assoc]
          rw [← gmul_assoc q.val⁻¹ q.val b, inv_gmul, one_gmul]
          exact hab
      one_smul := fun c => Quotient.inductionOn c fun g =>
        congrArg (Quotient.mk (leftCosetSetoid P)) (one_gmul g)
      mul_smul := fun q₁ q₂ c => Quotient.inductionOn c fun g =>
        congrArg (Quotient.mk (leftCosetSetoid P)) (gmul_assoc q₁.val q₂.val g) }
  obtain ⟨fcard, hFcard⟩ := hasCard_subtype_exists hIdxCard (FixedPoints act)
  have hmod : idx % p = fcard % p := thm_pgroup_fixed_mod hp hQ act hIdxCard hFcard
  have hf_pos : 0 < fcard := by
    by_cases hz : fcard = 0
    · rw [hz, Nat.zero_mod] at hmod
      exact False.elim (hp_not_dvd_idx (Nat.dvd_of_mod_eq_zero hmod))
    · omega
  obtain ⟨ff, hff⟩ := hFcard
  obtain ⟨gg, _, _⟩ := (thm_bijective_iff_exists_inverse ff).mp hff
  let fixCoset := gg ⟨0, hf_pos⟩
  refine Quotient.inductionOn fixCoset.val (fun g hfix => ?_) fixCoset.property
  refine ⟨g, fun q hq => ?_⟩
  have hEq : Quotient.mk (leftCosetSetoid P) (q * g) = Quotient.mk (leftCosetSetoid P) g :=
    hfix ⟨q, hq⟩
  have hrel : P.carrier ((q * g)⁻¹ * g) := Quotient.exact hEq
  have hinv := P.inv_mem hrel
  rw [prop_inv_mul_rev, prop_inv_inv] at hinv
  show P.carrier (g⁻¹ * q * g)
  rwa [gmul_assoc]
-- @end:v1-c04-s05-thm-sylow-second

-- =========================================================================
-- 4.5.3 シローの第 3 定理（個数条件 n_p ≡ 1 (mod p) と n_p = 1 ⇔ P ◁ G）
-- =========================================================================

-- @begin:v1-c04-s05-thm-sylow-third
theorem thm_sylow_third_normal_iff {p n : Nat} (hp : IsPrime p)
    {G : Type u} [Group G] (hG : HasCard G n)
    (P : Subgroup G) (hP : IsSylow p n P) :
    (∀ Q : Subgroup G, IsSylow p n Q → Q = P) ↔ IsNormal P := by
  constructor
  · intro huniq g x hx
    have hconj_sylow : IsSylow p n (conjSubgroup g P) := by
      obtain ⟨k, hord, hcard⟩ := hP
      refine ⟨k, hord, ?_⟩
      refine prop_equipotent_trans ?_ hcard
      exact ⟨fun y => ⟨g⁻¹ * y.val * g, y.property⟩,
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
    have heq : conjSubgroup g P = P := huniq (conjSubgroup g P) hconj_sylow
    have : (conjSubgroup g P).carrier (g * x * g⁻¹) := by
      show P.carrier (g⁻¹ * (g * x * g⁻¹) * g)
      simp only [gmul_assoc]
      rw [← gmul_assoc g⁻¹ g _, inv_gmul, one_gmul, gmul_one]
      exact hx
    rwa [heq] at this
  · intro hN Q hQ
    obtain ⟨k, hord, hPcard⟩ := hP
    obtain ⟨k2, hord2, hQcard⟩ := hQ
    have hkeq : k2 = k := by
      apply Classical.byContradiction
      intro hne
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt =>
        have : p ^ (k2 + 1) ∣ p ^ k := by
          have : k2 + 1 ≤ k := hlt
          exact ⟨p ^ (k - (k2 + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' this]⟩
        exact hord2.2 (Nat.dvd_trans this hord.1)
      | inr hgt =>
        have : p ^ (k + 1) ∣ p ^ k2 := by
          have : k + 1 ≤ k2 := hgt
          exact ⟨p ^ (k2 - (k + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' this]⟩
        exact hord.2 (Nat.dvd_trans this hord2.1)
    subst hkeq
    obtain ⟨g, hsub⟩ := thm_sylow_second hp hG P Q ⟨k2, hord, hPcard⟩ ⟨k2, hQcard⟩
    have hsubP : Set.subset Q.carrier P.carrier := fun x hx => by
      have h1 : P.carrier (g⁻¹ * x * g) := hsub x hx
      have h2 := hN g (g⁻¹ * x * g) h1
      have heq : g * (g⁻¹ * x * g) * g⁻¹ = x := by
        simp only [gmul_assoc]
        rw [← gmul_assoc g g⁻¹ _, gmul_inv, one_gmul, gmul_one]
      rwa [heq] at h2
    apply Subgroup.ext
    intro x
    constructor
    · exact hsubP x
    · intro hxP
      apply Classical.byContradiction
      intro hnxQ
      obtain ⟨d, hd⟩ := hasCard_subtype_exists hPcard (fun y => ¬ Q.carrier y.val)
      have hQ_in_P : HasCard { y : P.Elem // Q.carrier y.val } (p ^ k2) :=
        prop_equipotent_trans
          ⟨(fun y : { y : P.Elem // Q.carrier y.val } => (⟨y.val.val, y.property⟩ : Q.Elem)),
            (thm_bijective_iff_exists_inverse _).mpr
              ⟨fun z : Q.Elem => ⟨⟨z.val, hsubP z.val z.property⟩, z.property⟩, fun _ => rfl, fun _ => rfl⟩⟩
          hQcard
      have hpart := hasCard_partition (fun y : P.Elem => Q.carrier y.val) hPcard hQ_in_P hd
      have hd_pos : 0 < d := hasCard_pos_of_nonempty hd ⟨⟨x, hxP⟩, hnxQ⟩
      omega
-- @end:v1-c04-s05-thm-sylow-third

end MathTextbook.Vol1.Ch04
