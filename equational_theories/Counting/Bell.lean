import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fin.Basic

/-! The Bell recurrence counts equivalence relations by the block containing a marked point. -/

namespace LawCounting

variable {α : Type*}

/-- Collapse the distinguished block to `none`, retaining each point outside it. -/
private noncomputable def collapse (s : Finset α) : Option α → Option {x // x ∉ s} := by
  classical
  exact fun a => Option.bind a (fun x => if h : x ∈ s then none else some ⟨x, h⟩)

private def liftRel {β : Type*} (r : Setoid β) : Setoid (Option β) where
  r a b := match a, b with
    | none, none => True
    | some x, some y => r.r x y
    | _, _ => False
  iseqv := {
    refl := by rintro (_ | x); exact True.intro; exact r.refl x
    symm := by rintro (_ | x) (_ | y) <;> simp_all [r.symm]
    trans := by rintro (_ | x) (_ | y) (_ | z) <;> simp_all; exact r.trans }

private noncomputable def assemble (p : Σ s : Finset α, Setoid {x // x ∉ s}) :
    Setoid (Option α) := Setoid.comap (collapse p.1) (liftRel p.2)

private theorem block_spec (s : Finset α) (r : Setoid {x // x ∉ s}) (x : α) :
    (assemble ⟨s, r⟩).r none (some x) ↔ x ∈ s := by
  classical
  change (liftRel r).r none (collapse s (some x)) ↔ _
  by_cases h : x ∈ s <;> simp [collapse, h, Option.bind]; exact id

private theorem outside_spec (s : Finset α) (r : Setoid {x // x ∉ s})
    (x y : {a // a ∉ s}) : (assemble ⟨s, r⟩).r (some x.val) (some y.val) ↔ r.r x y := by
  classical
  change (liftRel r).r (collapse s (some x.val)) (collapse s (some y.val)) ↔ _
  simp only [collapse, Option.bind, dif_neg x.property, dif_neg y.property]
  rfl

/-- A partition with a marked point consists of its block and a partition of the rest. -/
private noncomputable def setoidOptionEquiv [Fintype α] : (Σ s : Finset α, Setoid {x // x ∉ s}) ≃
    Setoid (Option α) := by
  classical
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨s, r⟩ ⟨t, q⟩ h
    have e : s = t := by
      ext x
      rw [← block_spec s r, h, block_spec]
    subst t
    congr 1
    ext x y
    rw [← outside_spec s r, h, outside_spec]
  · intro R
    let s := Finset.univ.filter (fun x => R.r none (some x))
    have hs (x : α) : x ∈ s ↔ R.r none (some x) := by simp [s]
    let r := Setoid.comap (fun x : {a // a ∉ s} => some x.val) R
    refine ⟨⟨s, r⟩, ?_⟩
    ext a b
    cases a with
    | none => cases b with
      | none => exact iff_of_true ((assemble ⟨s, r⟩).refl _) (R.refl _)
      | some y => exact (block_spec s r y).trans (hs y)
    | some x => cases b with
      | none =>
        have h := (block_spec s r x).trans (hs x)
        exact ⟨fun a ↦ R.symm (h.mp ((assemble ⟨s, r⟩).symm a)),
          fun a ↦ (assemble ⟨s, r⟩).symm (h.mpr (R.symm a))⟩
      | some y =>
        by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
        · exact iff_of_true
            ((assemble ⟨s, r⟩).trans ((assemble ⟨s, r⟩).symm ((block_spec _ _ _).2 hx))
              ((block_spec _ _ _).2 hy))
            (R.trans (R.symm ((hs _).1 hx)) ((hs _).1 hy))
        · constructor
          · intro h
            exact (hy ((block_spec s r y).1
              ((assemble ⟨s, r⟩).trans ((block_spec _ _ _).2 hx) h))).elim
          · intro h; exact (hy ((hs y).2 (R.trans ((hs x).1 hx) h))).elim
        · constructor
          · intro h
            exact (hx ((block_spec s r x).1 ((assemble ⟨s, r⟩).trans
              ((block_spec _ _ _).2 hy) ((assemble ⟨s, r⟩).symm h)))).elim
          · intro h; exact (hx ((hs x).2 (R.trans ((hs y).1 hy) (R.symm h)))).elim
        · exact outside_spec s r ⟨x, hx⟩ ⟨y, hy⟩

private def transport {β γ : Type*} (e : β ≃ γ) : Setoid β ≃ Setoid γ where
  toFun := Setoid.comap e.symm
  invFun := Setoid.comap e
  left_inv r := by apply Setoid.ext; intro x y; change r.r _ _ ↔ r.r x y; simp
  right_inv r := by apply Setoid.ext; intro x y; change r.r _ _ ↔ r.r x y; simp

/-- A relation on a finite type has finitely many possible truth tables. -/
theorem finiteSetoids (β : Type*) [Finite β] : Finite (Setoid β) :=
  Finite.of_injective (fun r : Setoid β ↦ r.r) fun _ _ h ↦
    Setoid.ext fun x y ↦ Iff.of_eq (congrFun (congrFun h x) y)

/-- Count equivalence relations by choosing the block of the distinguished point. -/
theorem card_setoid_fin (n : ℕ) : Nat.card (Setoid (Fin n)) = Nat.bell n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      haveI : Subsingleton (Setoid (Fin 0)) := ⟨fun r s => Setoid.ext fun x _ => Fin.elim0 x⟩
      simp
    | succ n =>
      letI (s : Finset (Fin n)) : Finite (Setoid {x // x ∉ s}) := finiteSetoids _
      rw [Nat.card_congr (transport (finSuccEquiv n)), Nat.card_congr setoidOptionEquiv.symm,
        Nat.card_sigma]
      have term (s : Finset (Fin n)) : Nat.card (Setoid {x // x ∉ s}) = Nat.bell (n - s.card) := by
        have e : {x // x ∉ s} ≃ Fin (n - s.card) := Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl]; simp)
        rw [Nat.card_congr (transport e), ih _ (by omega)]
      simp_rw [term]
      rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k => Nat.bell (n - k))]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.bell_succ]
      exact (Fin.sum_univ_eq_sum_range (fun i => n.choose i * Nat.bell (n - i)) (n + 1)).symm

end LawCounting
