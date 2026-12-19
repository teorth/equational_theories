import equational_theories.Counting.Bell
import equational_theories.Counting.Laws
import equational_theories.Counting.Relabel
import equational_theories.Counting.Symmetry

namespace LawCounting

open Law.MagmaLaw EquationSymmetry

noncomputable section

private abbrev Patterns (n : ℕ) := OfOrder Unit n × Setoid (Fin (n + 2))

/-- The ordered shape and the equality pattern of the variable occurrences. -/
def invariant {n : ℕ} (E : OfOrder ℕ n) : Patterns n := (shape E, Setoid.ker (labelAt E))

private theorem invariant_surjective (n : ℕ) : Function.Surjective (@invariant n) := by
  rintro ⟨s, p⟩
  obtain ⟨f, rfl⟩ := ker_surjective p
  let e := shapeLabelsEquiv ℕ n
  exact ⟨e.symm (s, f), congrArg (fun x : OfOrder Unit n × (Fin (n + 2) → ℕ) ↦
    (x.1, Setoid.ker x.2)) (e.apply_symm_apply (s, f))⟩

/-- The equivalence relation on ordered laws induced by global variable renaming. -/
abbrev relabelSetoid (n : ℕ) := Setoid.ker (@invariant n)

theorem relabelSetoid_iff {n : ℕ} (E F : OfOrder ℕ n) :
    (relabelSetoid n).r E F ↔ ∃ e : Equiv.Perm ℕ, mapOfOrder e E = F := by
  change invariant E = invariant F ↔ _
  constructor
  · intro h
    obtain ⟨e, he⟩ := (ker_eq_iff _ _).mp (congrArg Prod.snd h)
    refine ⟨e, (shapeLabelsEquiv ℕ n).injective ?_⟩
    rw [shapeLabelsEquiv_map]
    have hs : shape E = shape F := congrArg Prod.fst h
    exact Prod.ext hs he.symm
  · rintro ⟨e, rfl⟩
    have h := shapeLabelsEquiv_map e E
    exact Prod.ext (congrArg Prod.fst h).symm ((ker_eq_iff _ _).mpr ⟨e, congrArg Prod.snd h⟩)

/-- The number of laws of total order `n` up to global variable renaming. -/
theorem card_relabel (n : ℕ) :
    Nat.card (Quotient (relabelSetoid n)) = catalan (n + 1) * Nat.bell (n + 2) := by
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (invariant_surjective n)),
    Nat.card_prod, card_shapes, card_setoid_fin]

private abbrev swapPatterns (n : ℕ) :=
  orbitSetoid (Prod.map (@symmOfOrder Unit n) (@reflectSetoid (n + 2)))
    (prodInvolutive symmOfOrder_symmOfOrder (reflectSetoid_involutive _))

private def unorderedInvariant {n : ℕ} (E : OfOrder ℕ n) : Quotient (swapPatterns n) :=
  Quotient.mk _ (invariant E)

private theorem invariant_symm {n : ℕ} (E : OfOrder ℕ n) :
    invariant (symmOfOrder E) = Prod.map symmOfOrder reflectSetoid (invariant E) :=
  congrArg (fun x : OfOrder Unit n × (Fin (n + 2) → ℕ) ↦ (x.1, Setoid.ker x.2))
    (shapeLabelsEquiv_symm E)

/-- Identify laws under global renaming and exchange of the two sides. -/
abbrev unorderedSetoid (n : ℕ) := Setoid.ker (@unorderedInvariant n)

theorem unorderedSetoid_iff {n : ℕ} (E F : OfOrder ℕ n) :
    (unorderedSetoid n).r E F ↔
      (∃ e : Equiv.Perm ℕ, mapOfOrder e E = F) ∨
      (∃ e : Equiv.Perm ℕ, mapOfOrder e (symmOfOrder E) = F) := by
  rw [← relabelSetoid_iff, ← relabelSetoid_iff]
  change Quotient.mk (swapPatterns n) (invariant E) = Quotient.mk _ (invariant F) ↔
    invariant E = invariant F ∨ invariant (symmOfOrder E) = invariant F
  rw [Quotient.eq, invariant_symm]
  rfl

/-- The number `D_m` of partitions of `Fin m` up to reversal. -/
def reflectionPartitionCount (m : ℕ) : ℕ :=
  Nat.card (Orbits (@reflectSetoid m) (reflectSetoid_involutive m))

private theorem card_unordered (n : ℕ) :
    Nat.card (Quotient (unorderedSetoid n)) = (catalan (n + 1) * Nat.bell (n + 2) +
      Nat.card (Fixed (@symmOfOrder Unit n)) *
        (2 * reflectionPartitionCount (n + 2) - Nat.bell (n + 2))) / 2 := by
  letI := finite_shapes n
  letI := finiteSetoids (Fin (n + 2))
  have h : Function.Surjective (@unorderedInvariant n) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ p =>
      obtain ⟨E, rfl⟩ := invariant_surjective n p
      exact ⟨E, rfl⟩
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ h)]
  simpa only [card_shapes, card_setoid_fin, reflectionPartitionCount] using
    (card_prod_orbits (@symmOfOrder Unit n) (@reflectSetoid (n + 2))
      symmOfOrder_symmOfOrder (reflectSetoid_involutive _)).symm

/-- Even total order admits fixed shapes with two identical sides. -/
theorem card_unordered_even (k : ℕ) :
    Nat.card (Quotient (unorderedSetoid (2 * k))) =
      (catalan (2 * k + 1) * Nat.bell (2 * k + 2) +
        catalan k * (2 * reflectionPartitionCount (2 * k + 2) - Nat.bell (2 * k + 2))) / 2 := by
  rw [card_unordered, card_fixed_shapes_even]

/-- At odd total order, exchanging the sides pairs the ordered classes. -/
theorem card_unordered_odd (k : ℕ) :
    Nat.card (Quotient (unorderedSetoid (2 * k + 1))) =
      catalan (2 * k + 1 + 1) * Nat.bell (2 * k + 1 + 2) / 2 := by
  rw [card_unordered, card_fixed_shapes_odd, Nat.zero_mul, Nat.add_zero]

end

end LawCounting
