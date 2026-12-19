import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Fintype

/-! Natural-number labelings of a finite type are classified up to permutation by their kernels. -/

namespace LawCounting

open Function

/-- Extend the matching between two finite ranges to a permutation of the alphabet. -/
private theorem exists_relabel {α : Type*} [Finite α] (f g : α → ℕ)
    (hf : Injective f) (hg : Injective g) : ∃ e : Equiv.Perm ℕ, g = e ∘ f := by
  classical
  let _ := Fintype.ofFinite α
  let s := Finset.univ.image f ∪ Finset.univ.image g
  let left (x : α) : ↥s :=
    ⟨f x, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let right (x : α) : ↥s :=
    ⟨g x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hl : Injective left := fun _ _ h ↦ hf (congrArg Subtype.val h)
  have hr : Injective right := fun _ _ h ↦ hg (congrArg Subtype.val h)
  let e := (Equiv.ofInjective left hl).symm.trans (Equiv.ofInjective right hr)
  let p : Equiv.Perm ↥s := e.extendSubtype
  let emb : ↥s ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨p.viaFintypeEmbedding emb, funext fun x ↦ ?_⟩
  have h : p (left x) = right x := by
    change e.extendSubtype (left x) = right x
    rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self x)]
    simp [e]
  exact ((Equiv.Perm.viaFintypeEmbedding_apply_image p emb (left x)).trans
    (congrArg emb h)).symm

variable {ι : Type*} [Fintype ι]

/-- Two labelings have the same equality pattern exactly when a permutation relabels them. -/
theorem ker_eq_iff (f g : ι → ℕ) :
    Setoid.ker f = Setoid.ker g ↔ ∃ e : Equiv.Perm ℕ, g = e ∘ f := by
  constructor
  · intro h
    let transport := Quotient.congrRight (fun x y ↦ show (Setoid.ker f).r x y ↔
      (Setoid.ker g).r x y from h ▸ Iff.rfl)
    obtain ⟨e, he⟩ := exists_relabel (Setoid.kerLift f) (Setoid.kerLift g ∘ transport)
      (Setoid.kerLift_injective f) ((Setoid.kerLift_injective g).comp transport.injective)
    exact ⟨e, funext fun i ↦ congrFun he (Quotient.mk (Setoid.ker f) i)⟩
  · rintro ⟨e, rfl⟩
    exact Setoid.ext fun _ _ ↦ e.injective.eq_iff.symm

/-- Every equivalence relation is the equality pattern of a natural-number labeling. -/
theorem ker_surjective : Surjective (Setoid.ker : (ι → ℕ) → Setoid ι) := by
  classical
  intro r
  let _ := Fintype.ofFinite (Quotient r)
  let number := Fintype.equivFin (Quotient r)
  refine ⟨fun i ↦ (number (Quotient.mk r i)).val, Setoid.ext fun x y ↦ ?_⟩
  exact (Fin.val_injective.eq_iff.trans number.injective.eq_iff).trans Quotient.eq

end LawCounting
